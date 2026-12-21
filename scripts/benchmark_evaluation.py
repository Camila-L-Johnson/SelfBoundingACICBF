#!/usr/bin/env python3
"""
scripts/benchmark_evaluation.py
===============================
Reproducible empirical timing, latency, and multi-seed variance benchmark suite
for SelfBoundingACICBF.

Deliberately separate from `diagnostics/diagnostics_report.json` and
`diagnostics/z3_crosscheck_report.json` so those committed verification reports
remain byte-for-byte deterministic across CI runners while this script measures:
  1. Host OS, CPU model, core count, RAM, and runtime versions.
  2. `shield/reference_shield.py` exact-Fraction per-tick latency over N ticks
     (median, p95, p99, max) and `compute_safe_envelope` synthesis latency.
  3. Compiled Lean 4 `shield_oracle` cold `cert` latency and streaming N-tick
     `sim` throughput (when `--oracle-bin` is provided or present in `.lake`).
  4. Multi-seed (default 20 seeds) median [IQR] statistics for the 3-mode
     bounded-workspace simulation, Equal-beta Raw vs. Credit-Escrow sweep,
     and variable-lag ACK jitter traces.
  5. Optional per-audit Z3 dual-query wall-clock timings (`--with-z3`) paired
     with each audit's SMT logic, scope, and Lean theorem mapping.

Pure Python standard library by default (optional `z3-solver` when `--with-z3`
is passed). Safe under `python3 -O` (zero bare `assert` statements) and on
read-only mounts (`--no-write` / default stdout JSON).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(REPO_ROOT / "diagnostics") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "diagnostics"))

import run_diagnostics as rd  # noqa: E402
from shield.reference_shield import SelfBoundingShield, compute_safe_envelope  # noqa: E402


CFG_WITNESS5_ARGS: List[str] = [
    "1/50", "1/250", "1", "20", "1/5", "1/20", "1", "9",
    "1/4", "1/10000", "1/40", "2", "2", "6", "15/2", "75/76",
]

Z3_AUDIT_METADATA: List[Tuple[str, str, str, str, str]] = [
    ("1_two_rate_deficit_sign_guard", "audit_1_two_rate_step_and_sign_guard", "Thm. 4.4 (thm8a)", "QF_NRA", "Unbounded 1-step"),
    ("2_prop8c_damped_recharge_guard", "audit_2_prop8c_damped_guard", "Prop. 4.1 (prop8c)", "QF_NRA", "Unbounded 1-step"),
    ("3_pathwise_token_conservation", "audit_3_pathwise_conservation", "Thm. 5.1 (thm9a)", "QF_LRA", "Bounded T=8"),
    ("4_raw_delay_tight_suffix_and_dwell", "audit_4_raw_delay_tight_suffix_and_dwell", "Thm. 6.1 (thm11a)", "QF_LIRA", "Bounded tau in {1,2}, T<=10"),
    ("5_credit_escrow_guard_and_delay_free_dwell", "audit_5_credit_escrow_guard_and_delay_free_dwell", "Thm. 6.2 (thm11b FIFO)", "QF_LIRA", "Bounded tau<=3, T<=7"),
    ("6_ack_tracked_variable_delay_and_v1_reserve_floor", "audit_6_ack_tracked_variable_delay_and_v1_reserve_floor", "Thm. 6.2 & Prop. 4.1", "QF_LIRA/NRA", "Bounded T<=6 + 1-step"),
    ("7_two_rate_rounding_and_bonferroni", "audit_7_two_rate_rounding_and_bonferroni", "Thm. 4.4(3) & Cor. 5.1", "QF_NRA/LRA", "Unbounded + 16-atom simplex"),
    ("8_pre_and_post_clamp_rounding_and_dwell", "audit_8_pre_and_post_clamp_rounding_and_dwell", "Thm. 3.4 (thm7a,b)", "QF_LIRA", "Bounded T<=5"),
    ("9_flushed_entry_guard_three_mode_safety", "audit_9_flushed_entry_guard_three_mode_safety", "Thm. 5.5(2) (thm10c)", "QF_NRA/LIRA", "Bounded 4-tick epoch"),
    ("10_coupled_delay_rounding_escrow_and_cex", "audit_10_coupled_delay_rounding_escrow_and_cex", "Thm. 6.3(1)-(2) (thm11c)", "QF_LIRA", "Bounded T<=5"),
    ("11_outbound_actuation_lag_reserve_shift", "audit_11_outbound_actuation_lag_reserve_shift", "Thm. 6.3(3) (thm11d)", "QF_LIRA", "Bounded T<=5"),
    ("12_perturbed_staging_escape_and_deadlock", "audit_12_perturbed_staging_escape_and_deadlock", "Thm. 5.6 (thm10d)", "QF_NRA", "Unbounded + exact K_min"),
    ("13_delayed_foster_lyapunov_beff_drift", "audit_13_delayed_foster_lyapunov_beff_drift", "Thm. 6.4 (thm11e)", "QF_LRA", "Unbounded 1-step FIFO"),
    ("14_distinct_backup_target_and_cert_checker", "audit_14_distinct_backup_target_and_cert_checker", "Prop. 4.2 & Thm. 7.1", "QF_NRA", "Unbounded + exact Q pow"),
]


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def _reject_nonfinite(val: str) -> object:
    raise ValueError(f"Non-finite JSON constant rejected: {val}")


def _atomic_write_lf(out_path: Path, payload: str) -> None:
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=".tmp_", suffix=".json", dir=str(out_path.parent))
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(payload)
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp_path, out_path)
    except Exception:
        try:
            tmp_path.unlink(missing_ok=True)
        except OSError:
            pass
        raise


def _percentile(sorted_vals: Sequence[float], pct: float) -> float:
    _require(len(sorted_vals) > 0, "Cannot compute percentile of empty sample")
    if len(sorted_vals) == 1:
        return float(sorted_vals[0])
    pos = (pct / 100.0) * (len(sorted_vals) - 1)
    lo = int(math.floor(pos))
    hi = min(len(sorted_vals) - 1, lo + 1)
    frac = pos - lo
    return float(sorted_vals[lo] * (1.0 - frac) + sorted_vals[hi] * frac)


def _summary_iqr(vals: Sequence[float], digits: int = 4) -> Dict[str, float]:
    sv = sorted(float(v) for v in vals)
    q1 = _percentile(sv, 25.0)
    med = _percentile(sv, 50.0)
    q3 = _percentile(sv, 75.0)
    return {
        "n": len(sv),
        "median": round(med, digits),
        "q1": round(q1, digits),
        "q3": round(q3, digits),
        "iqr": round(q3 - q1, digits),
        "min": round(sv[0], digits),
        "max": round(sv[-1], digits),
    }


def collect_environment_info() -> Dict[str, Any]:
    cpu_model = platform.processor() or "unknown"
    mem_total_mb: Optional[float] = None
    if os.path.isfile("/proc/cpuinfo"):
        try:
            for ln in Path("/proc/cpuinfo").read_text(encoding="utf-8", errors="ignore").splitlines():
                if ln.lower().startswith("model name"):
                    cpu_model = ln.split(":", 1)[1].strip()
                    break
        except OSError:
            pass
    if os.path.isfile("/proc/meminfo"):
        try:
            for ln in Path("/proc/meminfo").read_text(encoding="utf-8", errors="ignore").splitlines():
                if ln.startswith("MemTotal:"):
                    kb = int(ln.split()[1])
                    mem_total_mb = round(kb / 1024.0, 1)
                    break
        except (OSError, ValueError, IndexError):
            pass
    return {
        "system": platform.system(),
        "release": platform.release(),
        "machine": platform.machine(),
        "cpu_model": cpu_model,
        "logical_cpus": os.cpu_count() or 1,
        "ram_total_mb": mem_total_mb,
        "python_version": platform.python_version(),
    }


def benchmark_reference_shield(n_ticks: int = 10000, env_calls: int = 1000) -> Dict[str, Any]:
    """Benchmarks exact-Fraction SelfBoundingShield per-tick latency and compute_safe_envelope."""
    sh = SelfBoundingShield(
        a_max=Fraction(1, 50),
        g_aci=Fraction(1, 250),
        a_tgt=Fraction(1, 20),
        tau_d=2,
        g_act=Fraction(1, 5),
        g_bak=Fraction(1, 20),
        B_max=Fraction(1, 1),
        m_buf=Fraction(9, 1),
        h_floor=Fraction(1, 4),
        d_a=Fraction(1, 10000),
        d_h=Fraction(1, 40),
        tau_act=2,
        h_handoff=Fraction(15, 2),
    )
    rng = random.Random(2026)
    pending: Dict[int, List[int]] = {}
    warmup = 200
    total = warmup + n_ticks
    lat_us: List[float] = []
    aci_active = 0
    for t in range(total):
        sf = (t % 250) < 20 and sh.in_flight == 0
        h_val = Fraction(16, 2) if (t % 17) != 0 else Fraction(15, 2)
        eta = Fraction(1, 20000) if (t % 3 == 0) else (Fraction(-1, 20000) if (t % 3 == 1) else Fraction(0, 1))
        t0 = time.perf_counter_ns()
        mode, act = sh.step_dispatch(h_val=h_val, simplex_feasible=sf)
        if act == 1:
            aci_active += 1
            lag = rng.randrange(3)
            br = 1 if rng.random() < 0.08 else 0
            pending.setdefault(t + lag, []).append(br)
        arr = pending.pop(t, [])
        sh.settle_tick(ack_count=len(arr), breach_count=sum(arr), eta=eta)
        dt_ns = time.perf_counter_ns() - t0
        if t >= warmup:
            lat_us.append(dt_ns / 1000.0)
    lat_us.sort()

    env_lat_us: List[float] = []
    for _ in range(env_calls):
        t0 = time.perf_counter_ns()
        ev = compute_safe_envelope(
            g_act=Fraction(1, 5),
            g_bak=Fraction(1, 20),
            a_tgt=Fraction(1, 20),
            a_max=Fraction(1, 50),
            g_aci=Fraction(1, 250),
            B_max=Fraction(1, 1),
            m_buf=Fraction(9, 1),
            h_floor=Fraction(1, 4),
            d_a=Fraction(1, 10000),
            d_h=Fraction(1, 40),
            tau_d=2,
            tau_act=2,
        )
        dt_ns = time.perf_counter_ns() - t0
        _require(ev.K_stage is not None, "cfgWitness5 K_stage synthesis failed")
        env_lat_us.append(dt_ns / 1000.0)
    env_lat_us.sort()

    return {
        "n_ticks": n_ticks,
        "aci_active_dispatches": aci_active,
        "tick_latency_us": {
            "median": round(_percentile(lat_us, 50.0), 3),
            "p95": round(_percentile(lat_us, 95.0), 3),
            "p99": round(_percentile(lat_us, 99.0), 3),
            "max": round(lat_us[-1], 3),
            "mean": round(statistics.fmean(lat_us), 3),
        },
        "envelope_synthesis_calls": env_calls,
        "envelope_synthesis_us": {
            "median": round(_percentile(env_lat_us, 50.0), 3),
            "p99": round(_percentile(env_lat_us, 99.0), 3),
            "max": round(env_lat_us[-1], 3),
        },
    }


def benchmark_shield_oracle(oracle_bin: Path, n_ticks: int = 10000, cert_runs: int = 50) -> Dict[str, Any]:
    """Benchmarks compiled Lean 4 `shield_oracle` cold `cert` and N-tick streaming `sim`."""
    _require(oracle_bin.is_file(), f"shield_oracle binary not found: {oracle_bin}")

    # 1. Cold CLI `cert` latency
    cert_ms: List[float] = []
    for _ in range(cert_runs):
        t0 = time.perf_counter_ns()
        p = subprocess.run(
            [str(oracle_bin), "cert", *CFG_WITNESS5_ARGS],
            capture_output=True,
            text=True,
            timeout=30,
        )
        dt_ms = (time.perf_counter_ns() - t0) / 1e6
        _require(p.returncode == 0, f"shield_oracle cert failed: {p.stderr}")
        parsed = json.loads(p.stdout, parse_constant=_reject_nonfinite)
        _require(parsed.get("cert_ok") is True, f"shield_oracle cert returned false: {parsed}")
        cert_ms.append(dt_ms)
    cert_ms.sort()

    # 2. Streaming N-tick `sim` execution (consistent valid ACK trace generated by reference shield)
    sh = SelfBoundingShield(
        a_max=Fraction(1, 50),
        g_aci=Fraction(1, 250),
        a_tgt=Fraction(1, 20),
        tau_d=2,
        g_act=Fraction(1, 5),
        g_bak=Fraction(1, 20),
        B_max=Fraction(1, 1),
        m_buf=Fraction(9, 1),
        h_floor=Fraction(1, 4),
        d_a=Fraction(1, 10000),
        d_h=Fraction(1, 40),
        tau_act=2,
        h_handoff=Fraction(15, 2),
    )
    rng = random.Random(2026)
    pending: Dict[int, List[int]] = {}
    stdin_lines: List[str] = []
    for t in range(n_ticks):
        sf = (t % 250) < 20 and sh.in_flight == 0
        h_val = Fraction(16, 2) if (t % 17) != 0 else Fraction(15, 2)
        eta = Fraction(1, 20000) if (t % 3 == 0) else (Fraction(-1, 20000) if (t % 3 == 1) else Fraction(0, 1))
        _, act = sh.step_dispatch(h_val=h_val, simplex_feasible=sf)
        if act == 1:
            lag = rng.randrange(3)
            br = 1 if rng.random() < 0.08 else 0
            pending.setdefault(t + lag, []).append(br)
        arr = pending.pop(t, [])
        ack_c = len(arr)
        br_c = sum(arr)
        sh.settle_tick(ack_count=ack_c, breach_count=br_c, eta=eta)
        h_str = f"{h_val.numerator}/{h_val.denominator}" if h_val.denominator != 1 else str(h_val.numerator)
        e_str = f"{eta.numerator}/{eta.denominator}" if eta.denominator != 1 else str(eta.numerator)
        stdin_lines.append(f"{h_str} {1 if sf else 0} {ack_c} {br_c} {e_str}")
    stdin_payload = "\n".join(stdin_lines) + "\n"

    # Measure 5 repeated full N-tick runs to capture stable median/min/max amortized per-tick cost
    sim_total_ms: List[float] = []
    sim_per_tick_us: List[float] = []
    for _ in range(5):
        t0 = time.perf_counter_ns()
        p = subprocess.run(
            [str(oracle_bin), "sim", *CFG_WITNESS5_ARGS],
            input=stdin_payload,
            capture_output=True,
            text=True,
            timeout=120,
        )
        dt_ms = (time.perf_counter_ns() - t0) / 1e6
        _require(p.returncode == 0, f"shield_oracle sim failed: {p.stderr}")
        parsed = json.loads(p.stdout, parse_constant=_reject_nonfinite)
        _require(parsed.get("cert_ok") is True and parsed.get("ticks") == n_ticks, "shield_oracle sim mismatch")
        sim_total_ms.append(dt_ms)
        sim_per_tick_us.append((dt_ms * 1000.0) / n_ticks)
    sim_total_ms.sort()
    sim_per_tick_us.sort()

    peak_rss_mb: Optional[float] = None
    if os.path.isfile("/usr/bin/time"):
        p_rss = subprocess.run(
            ["/usr/bin/time", "-f", "MAXRSS_KB=%M", str(oracle_bin), "sim", *CFG_WITNESS5_ARGS],
            input=stdin_payload,
            capture_output=True,
            text=True,
            timeout=120,
        )
        if p_rss.returncode == 0:
            for ln in p_rss.stderr.splitlines():
                if ln.startswith("MAXRSS_KB="):
                    peak_rss_mb = round(int(ln.split("=", 1)[1].strip()) / 1024.0, 2)

    return {
        "binary": oracle_bin.name,
        "cert_cold_runs": cert_runs,
        "cert_cold_ms": {
            "median": round(_percentile(cert_ms, 50.0), 3),
            "p99": round(_percentile(cert_ms, 99.0), 3),
            "max": round(cert_ms[-1], 3),
        },
        "sim_n_ticks": n_ticks,
        "sim_repeats": 5,
        "sim_total_ms_median": round(_percentile(sim_total_ms, 50.0), 2),
        "sim_amortized_us_per_tick": {
            "median": round(_percentile(sim_per_tick_us, 50.0), 3),
            "min": round(sim_per_tick_us[0], 3),
            "max": round(sim_per_tick_us[-1], 3),
        },
        "sim_peak_rss_mb": peak_rss_mb,
    }


def benchmark_multiseed_simulations(n_seeds: int = 20) -> Dict[str, Any]:
    """20-seed median [IQR] sweeps for Check 10 3-mode, Check 11 equal-beta, and variable-lag jitter."""
    # (1) Check 10: 3-Mode Composite Automaton (2,000 ticks/seed across seeds 1000..1000+n_seeds-1)
    g_act, g_bak = 0.20, 0.05
    at_f, am_f, ga_f = Fraction(1, 20), Fraction(1, 50), Fraction(1, 150)
    beta_f = am_f / ga_f + 1 - at_f
    h_handoff = rd.phi_two_rate_closed(g_act, g_bak, float(at_f), float(beta_f), 4)
    m_buf = 4.2

    c10_min_h: List[float] = []
    c10_aci_ticks: List[float] = []
    c10_staging_ticks: List[float] = []
    c10_breaches = 0
    for s_idx in range(n_seeds):
        rng = random.Random(1000 + s_idx)
        mode = "simplex"
        h_val = 0.05
        a_val = am_f
        min_h = h_val
        aci_t = 0
        stg_t = 0
        for t in range(2000):
            want_aci = ((t // 150) % 2) == 1
            if mode == "simplex":
                if want_aci:
                    if h_val >= h_handoff:
                        mode = "aci"
                        a_val = am_f
                    else:
                        mode = "staging"
                else:
                    h_val = max(0.02, h_val - 0.01)
            elif mode == "staging":
                stg_t += 1
                h_val = (1.0 - g_bak) * h_val + g_bak * m_buf
                if not want_aci:
                    mode = "simplex"
                elif h_val >= h_handoff:
                    mode = "aci"
                    a_val = am_f
            else:
                if not want_aci:
                    mode = "simplex"
                else:
                    aci_t += 1
                    err = (1 if rng.random() < 0.8 else 0) if a_val > 0 else 0
                    if err == 1:
                        h_val = (1.0 - g_act) * h_val + g_act * m_buf - 1.0
                    else:
                        h_val = (1.0 - g_bak) * h_val + g_bak * m_buf
                    a_val = min(am_f, a_val + ga_f * (at_f - err))
            min_h = min(min_h, h_val)
        if min_h < 0.0:
            c10_breaches += 1
        c10_min_h.append(min_h)
        c10_aci_ticks.append(float(aci_t))
        c10_staging_ticks.append(float(stg_t))

    # (2) Check 11D: Equal-beta Raw vs. Credit-Escrow (20 paired seeds x 20,000 ticks)
    at = Fraction(1, 20)
    T_sim = 20000
    pareto_multi: List[Dict[str, Any]] = []
    for td in (2, 5):
        for p_miss in (0.02, 0.05):
            B_eff = Fraction(1, 1)
            B_e = B_eff + td
            raw_up: List[float] = []
            esc_up: List[float] = []
            gains: List[float] = []
            raw_sw: List[float] = []
            esc_sw: List[float] = []
            esc_wins = 0
            for s_idx in range(n_seeds):
                seed = 5000 + td * 100 + int(p_miss * 1000) + s_idx
                rng_r = random.Random(seed)
                rng_e = random.Random(seed)
                br, er_h, lock_r, sw_r, prev_r = B_eff, [], 0, 0, 1
                for t in range(T_sim):
                    act = 1 if br > 0 else 0
                    if act != prev_r:
                        sw_r += 1
                        prev_r = act
                    if act == 0:
                        lock_r += 1
                    et = (1 if rng_r.random() < p_miss else 0) if act == 1 else 0
                    er_h.append(et)
                    eo = er_h[t - td] if t >= td else 0
                    br = min(B_eff, br + at - eo)
                be, ae_h, ee_h, lock_e, sw_e, prev_e = B_e, [], [], 0, 0, 1
                for t in range(T_sim):
                    p_in = sum(ae_h[max(0, t - td) : t])
                    act = 1 if (be - p_in) > 0 else 0
                    ae_h.append(act)
                    if act != prev_e:
                        sw_e += 1
                        prev_e = act
                    if act == 0:
                        lock_e += 1
                    et = (1 if rng_e.random() < p_miss else 0) if act == 1 else 0
                    ee_h.append(et)
                    eo = ee_h[t - td] if t >= td else 0
                    be = min(B_e, be + at - eo)
                ru = 100.0 * (T_sim - lock_r) / T_sim
                eu = 100.0 * (T_sim - lock_e) / T_sim
                if eu > ru:
                    esc_wins += 1
                raw_up.append(ru)
                esc_up.append(eu)
                gains.append(eu - ru)
                raw_sw.append(float(sw_r))
                esc_sw.append(float(sw_e))
            pareto_multi.append(
                {
                    "tau_d": td,
                    "p_miss": p_miss,
                    "equal_beta": float(B_eff + td + 1 - at),
                    "escrow_beats_raw_seeds": f"{esc_wins}/{n_seeds}",
                    "raw_uptime_pct": _summary_iqr(raw_up, 2),
                    "escrow_uptime_pct": _summary_iqr(esc_up, 2),
                    "uptime_gain_pp": _summary_iqr(gains, 2),
                    "raw_switches": _summary_iqr(raw_sw, 0),
                    "escrow_switches": _summary_iqr(esc_sw, 0),
                }
            )

    # (3) Check 11E: Variable-lag jitter (20 seeds x 4,000 ticks, B=5, tau_d=2)
    var_dwells: List[float] = []
    var_lag0: List[float] = []
    var_min_eobs: List[float] = []
    var_eobs_violations = 0
    for s_idx in range(n_seeds):
        tau_var = 2
        B_var = Fraction(5, 1)
        bc_v = B_var
        p_in_v = 0
        pending: Dict[int, List[int]] = {}
        rng_v = random.Random(1190 + s_idx)
        cur_lock = 0
        max_lock = 0
        lag0_cnt = 0
        min_e_obs = Fraction(100, 1)
        for t in range(4000):
            act = 1 if (bc_v - p_in_v) > 0 else 0
            et = (1 if rng_v.random() < 0.75 else 0) if act == 1 else 0
            if act == 0:
                cur_lock += 1
                max_lock = max(max_lock, cur_lock)
            else:
                cur_lock = 0
                lag = rng_v.randrange(tau_var + 1)
                if lag == 0:
                    lag0_cnt += 1
                pending.setdefault(t + lag, []).append(et)
            arr = pending.pop(t, [])
            p_in_v = p_in_v + act - len(arr)
            bc_v = min(B_var, bc_v + at - sum(arr))
            e_obs = bc_v - p_in_v
            if e_obs <= -(1 - at):
                var_eobs_violations += 1
            if e_obs < min_e_obs:
                min_e_obs = e_obs
        var_dwells.append(float(max_lock))
        var_lag0.append(float(lag0_cnt))
        var_min_eobs.append(float(min_e_obs))

    return {
        "n_seeds": n_seeds,
        "three_mode_2000tick": {
            "breaches": c10_breaches,
            "min_h": _summary_iqr(c10_min_h, 4),
            "aci_ticks": _summary_iqr(c10_aci_ticks, 1),
            "staging_ticks": _summary_iqr(c10_staging_ticks, 1),
        },
        "equal_beta_20000tick": pareto_multi,
        "variable_lag_4000tick_B5_tau2": {
            "e_obs_lower_violations": var_eobs_violations,
            "max_dwell": _summary_iqr(var_dwells, 1),
            "same_tick_lag0_acks": _summary_iqr(var_lag0, 1),
            "min_e_obs_tokens": _summary_iqr(var_min_eobs, 4),
        },
    }


def _count_z3_leaf_queries(obj: Any) -> int:
    """Recursively count leaf Z3 query results ('sat'/'unsat'/'unknown:...') in nested audit dicts."""
    if isinstance(obj, dict):
        total = 0
        for k, v in obj.items():
            if k == "passed":
                continue
            total += _count_z3_leaf_queries(v)
        return total
    if isinstance(obj, (list, tuple)):
        return sum(_count_z3_leaf_queries(item) for item in obj)
    if isinstance(obj, str) and (obj in ("sat", "unsat") or obj.startswith("unknown")):
        return 1
    return 0


def _frac_to_cli(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}" if val.denominator != 1 else str(val.numerator)


def benchmark_cert_scaling(oracle_bin: Optional[Path] = None) -> Dict[str, Any]:
    """Benchmark exact-Fraction compute_safe_envelope and shield_oracle cert across 4 complexity tiers."""
    tiers: List[Tuple[int, int, Fraction]] = [
        (2, 250, Fraction(3, 2)),
        (6, 10000, Fraction(5, 1)),
        (12, 1000000, Fraction(21, 2)),
        (24, 100000000, Fraction(43, 2)),
    ]
    g_act_f = Fraction(1, 5)
    g_bak_f = Fraction(1, 20)
    a_tgt_f = Fraction(1, 20)
    b_max_f = Fraction(1, 1)
    h_floor_f = Fraction(1, 4)
    d_h_f = Fraction(1, 40)
    tau_d = 1
    tau_act = 1
    h_handoff_f = Fraction(19, 2)
    q_lb_f = Fraction(75, 76)

    has_oracle = oracle_bin is not None and oracle_bin.is_file()
    py_runs = 100
    oracle_runs = 15
    rows: List[Dict[str, Any]] = []

    for m_target, den, b_ratio in tiers:
        g_aci_f = Fraction(1, den)
        a_max_f = b_ratio * g_aci_f
        d_a_f = Fraction(1, 40 * den)
        m_buf_f = Fraction(12 * den + 1, den)

        py_ms: List[float] = []
        py_ok = True
        for _ in range(py_runs):
            t0 = time.perf_counter_ns()
            ev = compute_safe_envelope(
                g_act=g_act_f,
                g_bak=g_bak_f,
                a_tgt=a_tgt_f,
                a_max=a_max_f,
                g_aci=g_aci_f,
                B_max=b_max_f,
                m_buf=m_buf_f,
                h_floor=h_floor_f,
                d_a=d_a_f,
                d_h=d_h_f,
                tau_d=tau_d,
                tau_act=tau_act,
            )
            dt_ms = (time.perf_counter_ns() - t0) / 1e6
            if ev.M_knee != m_target or ev.K_stage is None:
                py_ok = False
            py_ms.append(dt_ms)
        _require(py_ok, f"compute_safe_envelope scaling validation failed at M={m_target}, den={den}")
        py_ms.sort()

        tier_row: Dict[str, Any] = {
            "M": m_target,
            "den": den,
            "den_bits": den.bit_length(),
            "python_runs": py_runs,
            "python_ok": True,
            "python_ms": {
                "median": round(_percentile(py_ms, 50.0), 4),
                "p95": round(_percentile(py_ms, 95.0), 4),
            },
        }

        if has_oracle and oracle_bin is not None:
            cli_args = [
                str(oracle_bin),
                "cert",
                _frac_to_cli(a_max_f),
                _frac_to_cli(g_aci_f),
                str(a_tgt_f.numerator),
                str(a_tgt_f.denominator),
                _frac_to_cli(g_act_f),
                _frac_to_cli(g_bak_f),
                _frac_to_cli(b_max_f),
                _frac_to_cli(m_buf_f),
                _frac_to_cli(h_floor_f),
                _frac_to_cli(d_a_f),
                _frac_to_cli(d_h_f),
                str(tau_d),
                str(tau_act),
                str(m_target),
                _frac_to_cli(h_handoff_f),
                _frac_to_cli(q_lb_f),
            ]
            orc_ms: List[float] = []
            for _ in range(oracle_runs):
                t0 = time.perf_counter_ns()
                proc = subprocess.run(cli_args, capture_output=True, text=True, timeout=30)
                dt_ms = (time.perf_counter_ns() - t0) / 1e6
                _require(proc.returncode == 0, f"shield_oracle cert failed at M={m_target}: {proc.stderr}")
                parsed = json.loads(proc.stdout, parse_constant=_reject_nonfinite)
                _require(parsed.get("cert_ok") is True, f"shield_oracle cert_ok false at M={m_target}: {parsed}")
                orc_ms.append(dt_ms)
            orc_ms.sort()
            tier_row["oracle_runs"] = oracle_runs
            tier_row["oracle_ok"] = True
            tier_row["oracle_cert_ms"] = {
                "median": round(_percentile(orc_ms, 50.0), 3),
                "p95": round(_percentile(orc_ms, 95.0), 3),
            }
        else:
            tier_row["oracle_cert_ms"] = {"skipped": True}
        rows.append(tier_row)

    return {
        "ok": all(r["python_ok"] and r.get("oracle_ok", True) for r in rows),
        "tiers": rows,
    }


def benchmark_fl_montecarlo(n_seeds: int = 20, horizon: int = 20000) -> Dict[str, Any]:
    """20-seed Foster-Lyapunov Monte Carlo validation for zero-delay thm9b and delayed thm11e."""
    r = 0.05
    p = 0.02
    r_f = Fraction(1, 20)
    b_val = 5
    b_f = Fraction(b_val, 1)
    tau_d = 2
    b_eff = b_val - tau_d

    theta_min = math.log((r * (1.0 - p)) / (p * (1.0 - r)))
    theta_star = rd.lundberg_root(p, r)
    c_act = p * (math.exp(theta_min * (1.0 - r)) - 1.0)
    one_minus_exp = 1.0 - math.exp(-theta_min * r)

    # (a) Zero-delay analytical Theorem 5.2 / thm9b bounds
    c_lock_0 = math.exp(theta_min * b_val) * one_minus_exp
    bound_0_sharp = c_act / (c_lock_0 + c_act)
    bound_0_exp = (1.0 - p) / (math.exp(theta_min * b_val) + (1.0 - p))
    bound_0_star = (1.0 - p) / (math.exp(theta_star * b_val) + (1.0 - p))

    # (b) Delayed Credit-Escrow analytical Theorem 6.4 / thm11e bounds
    c_lock_del = math.exp(theta_min * (b_eff - tau_d * r)) * one_minus_exp
    bound_del_sharp = c_act / (c_lock_del + c_act)
    exp_del_factor = (1.0 - p) * math.exp(theta_min * tau_d * r)
    bound_del_exp = exp_del_factor / (math.exp(theta_min * b_eff) + exp_del_factor)
    exp_star_factor = (1.0 - p) * math.exp(theta_star * tau_d * r)
    bound_del_star = exp_star_factor / (math.exp(theta_star * b_eff) + exp_star_factor)

    zero_pcts: List[float] = []
    del_pcts: List[float] = []
    zero_all_ok = True
    del_all_ok = True

    for i in range(n_seeds):
        seed = 7000 + i
        rng0 = random.Random(seed)
        b_cur = b_f
        locked0 = 0
        for _ in range(horizon):
            act = 1 if b_cur > 0 else 0
            if act == 0:
                locked0 += 1
            err = (1 if rng0.random() < p else 0) if act == 1 else 0
            b_cur = min(b_f, b_cur + r_f - err)
        rate0 = locked0 / horizon
        if rate0 > bound_0_sharp:
            zero_all_ok = False
        zero_pcts.append(100.0 * rate0)

        rngd = random.Random(seed)
        b_conf = b_f
        fifo = [(0, 0)] * tau_d
        p_in = 0
        locked_d = 0
        for t in range(horizon):
            idx = t % tau_d
            old_a, old_e = fifo[idx]
            act = 1 if (b_conf - p_in) > 0 else 0
            et = (1 if rngd.random() < p else 0) if act == 1 else 0
            fifo[idx] = (act, et)
            p_in += act - old_a
            if act == 0:
                locked_d += 1
            b_conf = min(b_f, b_conf + r_f - old_e)
        rate_d = locked_d / horizon
        if rate_d > bound_del_sharp:
            del_all_ok = False
        del_pcts.append(100.0 * rate_d)

    return {
        "n_seeds": n_seeds,
        "horizon": horizon,
        "all_seeds_within_bound": bool(zero_all_ok and del_all_ok),
        "zero_delay_B5": {
            "n_seeds": n_seeds,
            "horizon": horizon,
            "tau_d": 0,
            "B": b_val,
            "r": r,
            "p": p,
            "empirical_lockout_pct": _summary_iqr(zero_pcts, 4),
            "max_seed_lockout_pct": round(max(zero_pcts), 4),
            "analytical_fl_upper_pct": round(100.0 * bound_0_sharp, 4),
            "analytical_exp_upper_pct": round(100.0 * bound_0_exp, 4),
            "analytical_theta_star_upper_pct": round(100.0 * bound_0_star, 4),
            "all_seeds_within_bound": zero_all_ok,
        },
        "delayed_credit_escrow_tau2_B5_Beff3": {
            "n_seeds": n_seeds,
            "horizon": horizon,
            "tau_d": tau_d,
            "B": b_val,
            "B_eff": b_eff,
            "r": r,
            "p": p,
            "empirical_lockout_pct": _summary_iqr(del_pcts, 4),
            "max_seed_lockout_pct": round(max(del_pcts), 4),
            "analytical_fl_upper_pct": round(100.0 * bound_del_sharp, 4),
            "analytical_exp_upper_pct": round(100.0 * bound_del_exp, 4),
            "analytical_theta_star_upper_pct": round(100.0 * bound_del_star, 4),
            "all_seeds_within_bound": del_all_ok,
        },
    }


def benchmark_z3_audits() -> Dict[str, Any]:
    """Times all 14 dual-query Z3 audits individually with full logic/scope metadata."""
    import z3  # type: ignore[import-not-found]
    import z3_smt_crosscheck as zc  # noqa: E402

    rows: List[Dict[str, Any]] = []
    total_ms = 0.0
    for audit_key, fn_name, paper_ref, logic, scope in Z3_AUDIT_METADATA:
        fn = getattr(zc, fn_name)
        t0 = time.perf_counter_ns()
        res = fn()
        dt_ms = (time.perf_counter_ns() - t0) / 1e6
        _require(bool(res.get("passed")), f"Z3 audit failed: {audit_key}")
        total_ms += dt_ms
        n_queries = _count_z3_leaf_queries(res)
        rows.append(
            {
                "audit": audit_key,
                "paper_ref": paper_ref,
                "logic": logic,
                "scope": scope,
                "timeout_ms": 30000,
                "sub_queries": n_queries,
                "passed": True,
                "elapsed_ms": round(dt_ms, 2),
            }
        )
    return {
        "z3_full_version": z3.get_full_version(),
        "encoding_provenance": "manual_python_z3_api_outside_lean_tcb",
        "all_passed": True,
        "audits_count": len(rows),
        "total_sub_queries": sum(r["sub_queries"] for r in rows),
        "total_elapsed_ms": round(total_ms, 2),
        "audits": rows,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Reproducible empirical evaluation benchmark suite for SelfBoundingACICBF.")
    parser.add_argument("--ticks", type=int, default=10000, help="Number of ticks for runtime shield latency benchmarks.")
    parser.add_argument("--seeds", type=int, default=20, help="Number of seeds for multi-seed IQR simulation sweeps.")
    parser.add_argument("--oracle-bin", type=Path, default=None, help="Optional path to compiled Lean 4 shield_oracle binary.")
    parser.add_argument("--with-z3", action="store_true", help="Also time all 14 dual-query Z3 SMT audits.")
    parser.add_argument("--skip-multiseed", action="store_true", help="Skip 20-seed simulation sweeps.")
    parser.add_argument("--no-write", action="store_true", help="Print JSON to stdout only (default unless --output is set).")
    parser.add_argument("--output", type=Path, default=None, help="Optional path to write JSON benchmark receipt.")
    args = parser.parse_args(argv)

    report: Dict[str, Any] = {
        "suite": "SelfBoundingACICBF_Empirical_Benchmark_v1",
        "environment": collect_environment_info(),
        "reference_shield": benchmark_reference_shield(n_ticks=max(100, args.ticks)),
    }

    oracle_path = args.oracle_bin
    if oracle_path is None:
        for cand in (
            REPO_ROOT / "lean4" / ".lake" / "build" / "bin" / "shield_oracle",
            REPO_ROOT / "lean4" / ".lake" / "build" / "bin" / "shield_oracle.exe",
        ):
            if cand.is_file():
                oracle_path = cand
                break
    if oracle_path is not None and oracle_path.is_file():
        report["shield_oracle"] = benchmark_shield_oracle(oracle_path, n_ticks=max(100, args.ticks))
    else:
        report["shield_oracle"] = {"skipped": True, "reason": "oracle binary not provided or not built"}

    report["cert_scaling"] = benchmark_cert_scaling(oracle_bin=oracle_path)

    if not args.skip_multiseed:
        n_seeds = max(2, args.seeds)
        report["multiseed_simulations"] = benchmark_multiseed_simulations(n_seeds=n_seeds)
        report["fl_montecarlo"] = benchmark_fl_montecarlo(n_seeds=n_seeds, horizon=20000)

    if args.with_z3:
        report["z3_timings"] = benchmark_z3_audits()

    payload = json.dumps(report, indent=2, allow_nan=False) + "\n"
    if args.output is not None and not args.no_write:
        _atomic_write_lf(args.output, payload)
    print(payload, end="")
    return 0


if __name__ == "__main__":
    sys.exit(main())
