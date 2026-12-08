#!/usr/bin/env python3
"""
diagnostics/z3_smt_crosscheck.py
================================
Optional dual-query Z3 SMT cross-verification suite accompanying SelfBoundingACICBF.

For every audited invariant, executes deterministic seeded dual-query checks:
  (1) Non-vacuous per-branch / sharpness SAT witness checks (proving every active
      branch and exact boundary is reachable), and
  (2) UNSAT counterexample-refutation checks (proving the negated safety/liveness
      claim has no counterexample), plus targeted SAT boundary counterexamples
      when mandatory hypotheses are dropped.

Requires: z3-solver (not required for run_diagnostics.py, which is pure stdlib).
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import sys
import tempfile
from typing import Any, Dict, List, Optional

import z3


def _atomic_write_lf(out_path: Path, payload: str) -> None:
    """Atomically write UTF-8 text with strict LF line endings."""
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


def make_solver(timeout_ms: int = 30000, seed: int = 42) -> z3.Solver:
    z3.set_param("smt.random_seed", seed)
    z3.set_param("nlsat.seed", seed)
    s = z3.Solver()
    s.set("timeout", timeout_ms)
    s.set("random_seed", seed)
    return s


def _check(s: z3.Solver) -> str:
    """Fail-closed solver invocation preserving `reason_unknown()` diagnostics."""
    res = s.check()
    if res == z3.unknown:
        return f"unknown:{s.reason_unknown()}"
    return str(res)


def audit_1_two_rate_step_and_sign_guard() -> Dict[str, Any]:
    """Dual-query check of nonnegative deficit recurrence d_t^+ = max(0, m_buf - h_t)."""
    s = make_solver()
    g_act, g_bak, m_buf, B_max, h, h_next = z3.Reals("g_act g_bak m_buf B_max h h_next")
    e = z3.Int("e")
    d = z3.If(m_buf - h >= 0, m_buf - h, 0)
    d_next = z3.If(m_buf - h_next >= 0, m_buf - h_next, 0)

    s.add(0 < g_bak, g_bak < g_act, g_act < 1, B_max >= 0)
    s.add(z3.Or(e == 0, e == 1))
    s.add(z3.Implies(e == 1, h_next >= (1 - g_act) * h + g_act * m_buf - B_max))
    s.add(z3.Implies(e == 0, h_next >= (1 - g_bak) * h + g_bak * m_buf))

    # (1a) Per-branch SAT witness for backup branch with h > m_buf (where raw d < 0 reverses sign)
    s.push()
    s.add(h > m_buf, e == 0)
    sat_bak = _check(s)
    s.pop()

    # (1b) Per-branch SAT witness for active shock branch (guards against vacuous e == 1 branch)
    s.push()
    s.add(e == 1, h < m_buf, B_max > 0)
    sat_act = _check(s)
    s.pop()

    # (2) UNSAT negation of unified nonnegative-deficit bound
    r = (1 - g_act) / (1 - g_bak)
    rhs = z3.If(e == 1, (1 - g_bak) * r * d + B_max, (1 - g_bak) * d)
    s.push()
    s.add(d_next > rhs)
    unsat_res = _check(s)
    s.pop()

    ok = (sat_bak == "sat") and (sat_act == "sat") and (unsat_res == "unsat")
    return {
        "passed": ok,
        "sat_witness_h_gt_mbuf": sat_bak,
        "sat_witness_active_branch": sat_act,
        "unsat_negation": unsat_res,
    }


def audit_2_prop8c_damped_guard() -> Dict[str, Any]:
    """Dual-query check of Prop 4.1 showing B_max < m_buf is necessary for strict recharge below h_gate."""
    s = make_solver()
    g_act, m_buf, B_max, h = z3.Reals("g_act m_buf B_max h")
    s.add(0 < g_act, g_act < 1, m_buf > 0, B_max > 0, g_act * m_buf < B_max)
    h_gate = (B_max - g_act * m_buf) / (1 - g_act)

    # Without B_max < m_buf: SAT counterexample where h < h_gate yet h >= m_buf (no strict recharge!)
    s.push()
    s.add(h >= 0, h < h_gate, (1 - g_act) * h + g_act * m_buf <= h)
    cex_without_guard = _check(s)
    s.pop()

    # With B_max < m_buf: SAT witness and UNSAT failure of strict recharge for h in [0, h_gate)
    s.push()
    s.add(B_max < m_buf, h >= 0, h < h_gate)
    sat_with_guard = _check(s)
    s.add((1 - g_act) * h + g_act * m_buf <= h)
    unsat_with_guard = _check(s)
    s.pop()

    ok = (cex_without_guard == "sat") and (sat_with_guard == "sat") and (unsat_with_guard == "unsat")
    return {
        "passed": ok,
        "cex_without_Bmax_lt_mbuf": cex_without_guard,
        "sat_with_guard": sat_with_guard,
        "unsat_with_guard": unsat_with_guard,
    }


def audit_3_pathwise_conservation() -> Dict[str, Any]:
    """Dual-query Z3 check of Theorem 5.1 pathwise token conservation over T=8 steps."""
    s = make_solver()
    B, r = z3.Reals("B r")
    s.add(B > 0, r > 0, r < 1)
    T = 8
    b = [z3.Real(f"b_{t}") for t in range(T + 1)]
    e = [z3.Real(f"e_{t}") for t in range(T)]
    cl = []
    for t in range(T):
        raw = b[t] + r - e[t]
        s.add(b[t + 1] == z3.If(B <= raw, B, raw))
        cl.append(z3.If(raw - B >= 0, raw - B, 0))

    s.push()
    s.add(z3.Or([e[t] > 0 for t in range(T)]), z3.Or([cl[t] > 0 for t in range(T)]))
    sat_res = _check(s)
    s.pop()

    s.push()
    s.add(z3.Sum(e) + z3.Sum(cl) != T * r - (b[T] - b[0]))
    unsat_res = _check(s)
    s.pop()

    ok = (sat_res == "sat") and (unsat_res == "unsat")
    return {"passed": ok, "sat_witness_with_breach_and_caploss": sat_res, "unsat_negation": unsat_res}


def audit_4_raw_delay_tight_suffix_and_dwell() -> Dict[str, Any]:
    """Dual-query QF_LIRA BMC of Theorem 6.1 tightened suffix bound and sharp dwell D_raw."""
    results = {}
    for td in (1, 2):
        s = make_solver()
        T_bmc = 10
        B, r = z3.Reals("B r")
        s.add(B > 0, r > 0, r < 1)
        b = [z3.Real(f"b_{t}") for t in range(T_bmc + 1)]
        e = [z3.Int(f"e_{t}") for t in range(T_bmc)]
        s.add(b[0] > -(1 - r), b[0] <= B)
        for t in range(T_bmc):
            s.add(z3.Or(e[t] == 0, e[t] == 1))
            s.add(z3.Implies(b[t] <= 0, e[t] == 0))
            eo = z3.ToReal(e[t - td]) if t >= td else z3.RealVal(0)
            nxt = b[t] + r - eo
            s.add(b[t + 1] == z3.If(B <= nxt, B, nxt))
        s.push()
        s.add(z3.Sum(e) >= 2)
        sat_w = _check(s)
        s.pop()
        viols = []
        for st in range(T_bmc):
            for k in range(1, T_bmc - st + 1):
                viols.append(z3.Sum([z3.ToReal(e[st + j]) for j in range(k)]) >= k * r + B + 1 - r + td)
        s.push()
        s.add(z3.Or(viols))
        unsat_v = _check(s)
        s.pop()
        results[f"tau_{td}"] = {"sat_witness": sat_w, "unsat_suffix_violation": unsat_v}

    # Verify BOTH reachability sharpness (exact D_raw = 9 locked ticks is SAT) AND D_raw+1 = 10 UNSAT
    s_d = make_solver()
    td_d, D_raw_d, st_d = 1, 9, 2
    T_d = st_d + D_raw_d + 1
    B_d = z3.Real("B_d")
    r_d = z3.RealVal(1) / z3.RealVal(5)
    s_d.add(B_d > 0)
    b_d = [z3.Real(f"bd_{t}") for t in range(T_d + 1)]
    e_d = [z3.Int(f"ed_{t}") for t in range(T_d)]
    s_d.add(b_d[0] > -(1 - r_d), b_d[0] <= B_d)
    for t in range(T_d):
        s_d.add(z3.Or(e_d[t] == 0, e_d[t] == 1))
        s_d.add(z3.Implies(b_d[t] <= 0, e_d[t] == 0))
        eo = z3.ToReal(e_d[t - td_d]) if t >= td_d else z3.RealVal(0)
        nxt = b_d[t] + r_d - eo
        s_d.add(b_d[t + 1] == z3.If(B_d <= nxt, B_d, nxt))

    # Sharpness SAT witness: breach occurs and exact D_raw = 9 consecutive locked ticks are achieved
    s_d.push()
    s_d.add(z3.Sum(e_d) >= 1, z3.And([b_d[st_d + k] <= 0 for k in range(D_raw_d)]))
    sat_dwell_sharp = _check(s_d)
    s_d.pop()

    # UNSAT refutation: D_raw + 1 = 10 consecutive locked ticks are impossible
    s_d.push()
    s_d.add(z3.And([b_d[st_d + k] <= 0 for k in range(D_raw_d + 1)]))
    unsat_dwell = _check(s_d)
    s_d.pop()

    ok = (
        all(v["sat_witness"] == "sat" and v["unsat_suffix_violation"] == "unsat" for v in results.values())
        and sat_dwell_sharp == "sat"
        and unsat_dwell == "unsat"
    )
    return {
        "passed": ok,
        "horizons": results,
        "sat_raw_dwell_sharp_tau1_D9": sat_dwell_sharp,
        "unsat_raw_dwell_tau1_D10": unsat_dwell,
    }


def audit_5_credit_escrow_guard_and_delay_free_dwell() -> Dict[str, Any]:
    """Dual-query QF_LIRA BMC of Theorem 6.2: B < tau_d CEX vs B >= tau_d UNSAT + sharp D_esc = D_0."""
    s = make_solver()
    td = 2
    T_bmc = 10
    B, r = z3.Reals("B r")
    s.add(B > 0, r > 0, r < 1)
    bc = [z3.Real(f"bc_{t}") for t in range(T_bmc + 1)]
    act = [z3.Int(f"act_{t}") for t in range(T_bmc)]
    et = [z3.Int(f"et_{t}") for t in range(T_bmc)]
    s.add(bc[0] > -(1 - r), bc[0] <= B)
    e_obs = []
    for t in range(T_bmc + 1):
        inf_a = z3.Sum([z3.ToReal(act[t - i]) for i in range(1, min(t, td) + 1)]) if t > 0 else z3.RealVal(0)
        e_obs.append(bc[t] - inf_a)
    for t in range(T_bmc):
        s.add(act[t] == z3.If(e_obs[t] > 0, 1, 0))
        s.add(z3.Or(et[t] == 0, et[t] == 1))
        s.add(et[t] <= act[t])
        eo = z3.ToReal(et[t - td]) if t >= td else z3.RealVal(0)
        nxt = bc[t] + r - eo
        s.add(bc[t + 1] == z3.If(B <= nxt, B, nxt))

    # Without B >= td: SAT counterexample violating e_obs > -(1 - r)
    s.push()
    s.add(z3.Or([e_obs[t] <= -(1 - r) for t in range(T_bmc + 1)]))
    cex_no_guard = _check(s)
    s.pop()

    # With B >= td: SAT witness (with breaches) + UNSAT lower-bound + UNSAT suffix violation
    s.push()
    s.add(B >= td)
    s.push()
    s.add(z3.Sum(et) >= 2)
    sat_guarded = _check(s)
    s.pop()
    s.push()
    s.add(z3.Or([e_obs[t] <= -(1 - r) for t in range(T_bmc + 1)]))
    unsat_lower = _check(s)
    s.pop()
    viols = []
    for st in range(T_bmc):
        for k in range(1, T_bmc - st + 1):
            viols.append(z3.Sum([z3.ToReal(et[st + j]) for j in range(k)]) >= k * r + B + 1 - r)
    s.push()
    s.add(z3.Or(viols))
    unsat_suffix = _check(s)
    s.pop()
    s.pop()

    # (B) Delay-free sharp dwell D_esc = D_0 = 4 for r = 1/5 at tau_d = 3 (sharp SAT at 4 + UNSAT at 5)
    s2 = make_solver()
    td2, D0, st2 = 3, 4, 3
    T2 = st2 + D0 + 1
    B2 = z3.Real("B2")
    r2 = z3.RealVal(1) / z3.RealVal(5)
    s2.add(B2 >= td2)
    bc2 = [z3.Real(f"bc2_{t}") for t in range(T2 + 1)]
    act2 = [z3.Int(f"act2_{t}") for t in range(T2)]
    et2 = [z3.Int(f"et2_{t}") for t in range(T2)]
    s2.add(bc2[0] > -(1 - r2), bc2[0] <= B2)
    for t in range(T2):
        inf_a = z3.Sum([z3.ToReal(act2[t - i]) for i in range(1, min(t, td2) + 1)]) if t > 0 else z3.RealVal(0)
        s2.add(act2[t] == z3.If(bc2[t] - inf_a > 0, 1, 0))
        s2.add(z3.Or(et2[t] == 0, et2[t] == 1))
        s2.add(et2[t] <= act2[t])
        eo = z3.ToReal(et2[t - td2]) if t >= td2 else z3.RealVal(0)
        nxt = bc2[t] + r2 - eo
        s2.add(bc2[t + 1] == z3.If(B2 <= nxt, B2, nxt))

    # Sharpness SAT witness: at least 1 breach and exact D_0 = 4 consecutive locked ticks
    s2.push()
    s2.add(z3.Sum(et2) >= 1, z3.And([act2[st2 + k] == 0 for k in range(D0)]))
    sat_dwell_sharp = _check(s2)
    s2.pop()

    # UNSAT refutation: D_0 + 1 = 5 consecutive locked ticks impossible
    s2.push()
    s2.add(z3.And([act2[st2 + k] == 0 for k in range(D0 + 1)]))
    unsat_dwell = _check(s2)
    s2.pop()

    ok = (
        cex_no_guard == "sat"
        and sat_guarded == "sat"
        and unsat_lower == "unsat"
        and unsat_suffix == "unsat"
        and sat_dwell_sharp == "sat"
        and unsat_dwell == "unsat"
    )
    return {
        "passed": ok,
        "cex_without_B_ge_tau": cex_no_guard,
        "sat_guarded": sat_guarded,
        "unsat_lower_bound": unsat_lower,
        "unsat_zero_delay_suffix": unsat_suffix,
        "sat_delay_free_dwell_sharp_D0_4": sat_dwell_sharp,
        "unsat_delay_free_dwell_tau3_D0_5": unsat_dwell,
    }


def audit_6_ack_tracked_variable_delay_and_v1_reserve_floor() -> Dict[str, Any]:
    """Dual-query QF_LIRA audit of Kung-1994 ACK-tracked variable delay (eo>=2, lag=0, D_0) & Prop 4.1 V1."""
    # (A) ACK-tracked variable delay with explicit batched breaches (eo >= 2), lag = 0, and dwell D_0
    s = make_solver()
    td, T_bmc = 2, 8
    B, r = z3.Reals("B r")
    s.add(B >= td, r > 0, r < 1)
    bc = [z3.Real(f"vbc_{t}") for t in range(T_bmc + 1)]
    act = [z3.Int(f"vact_{t}") for t in range(T_bmc)]
    et = [z3.Int(f"vet_{t}") for t in range(T_bmc)]
    ack = [z3.Int(f"vack_{t}") for t in range(T_bmc)]
    eo = [z3.Int(f"veo_{t}") for t in range(T_bmc)]
    p_in = [z3.Int(f"vp_{t}") for t in range(T_bmc + 1)]
    P_in = [z3.Int(f"vP_{t}") for t in range(T_bmc + 1)]
    s.add(bc[0] > -(1 - r), bc[0] <= B, p_in[0] == 0, P_in[0] == 0)
    e_obs = [bc[t] - z3.ToReal(p_in[t]) for t in range(T_bmc + 1)]
    for t in range(T_bmc):
        win = z3.Sum([act[t - i] for i in range(1, min(t, td) + 1)]) if t > 0 else z3.IntVal(0)
        s.add(p_in[t] >= 0, P_in[t] >= 0, P_in[t] <= p_in[t], p_in[t] <= win)
        s.add(act[t] == z3.If(e_obs[t] > 0, 1, 0))
        s.add(z3.Or(et[t] == 0, et[t] == 1), et[t] <= act[t])
        s.add(ack[t] >= 0, eo[t] >= 0, eo[t] <= ack[t])
        s.add(p_in[t + 1] + ack[t] == p_in[t] + act[t])
        s.add(P_in[t + 1] + eo[t] == P_in[t] + et[t])
        nxt = bc[t] + r - z3.ToReal(eo[t])
        s.add(bc[t + 1] == z3.If(B <= nxt, B, nxt))
    win_end = z3.Sum([act[T_bmc - i] for i in range(1, min(T_bmc, td) + 1)])
    s.add(p_in[T_bmc] >= 0, P_in[T_bmc] >= 0, P_in[T_bmc] <= p_in[T_bmc], p_in[T_bmc] <= win_end)

    # Explicit SAT witness with BOTH batched breaches (eo >= 2) AND same-tick lag = 0 ACK
    s.push()
    s.add(
        z3.Or([eo[t] >= 2 for t in range(T_bmc)]),
        z3.Or([z3.And(p_in[t] == 0, act[t] == 1, ack[t] >= 1) for t in range(T_bmc)]),
    )
    sat_batched_and_lag0 = _check(s)
    s.pop()

    s.push()
    s.add(z3.Or([e_obs[t] <= -(1 - r) for t in range(T_bmc + 1)]))
    unsat_lower = _check(s)
    s.pop()

    viols = [
        z3.Sum([z3.ToReal(et[st + j]) for j in range(k)]) >= k * r + B + 1 - r
        for st in range(T_bmc)
        for k in range(1, T_bmc - st + 1)
    ]
    s.push()
    s.add(z3.Or(viols))
    unsat_suffix = _check(s)
    s.pop()

    # Variable-delay delay-free dwell D_0 = 4 at r = 1/5, tau_d = 2 (sharp SAT at 4, UNSAT at 5)
    s.push()
    s.add(r == z3.RealVal(1) / z3.RealVal(5))
    s.push()
    s.add(z3.Sum(et) >= 1, z3.And([act[2 + k] == 0 for k in range(4)]))
    sat_var_dwell_4 = _check(s)
    s.pop()
    s.push()
    s.add(z3.And([act[2 + k] == 0 for k in range(5)]))
    unsat_var_dwell_5 = _check(s)
    s.pop()
    s.pop()

    # (B) Strengthened Prop 4.1 V1 Reserve-Floor Closed-Loop (strict h_fl > 0 + rho_min & h_gate cap coupling)
    sv = make_solver()
    g_act, m_buf, B_max, h_fl, h_t, rho = z3.Reals("g_act m_buf B_max h_fl h_t rho")
    sv.add(g_act > 0, g_act < 1, B_max > 0, h_fl >= 0, B_max + h_fl < m_buf)
    sv.add(g_act * (m_buf - h_fl) < B_max, h_t >= h_fl)
    h_gate = (B_max + h_fl - g_act * m_buf) / (1 - g_act)
    rho_min = g_act * (m_buf - h_fl) / B_max
    rho_cap = ((1 - g_act) * h_t + g_act * m_buf - h_fl) / B_max
    h_cov = (1 - g_act) * h_t + g_act * m_buf
    h_damp = h_cov - rho * B_max

    # SAT witness strictly exercising h_fl > 0 and damped branch
    sv.push()
    sv.add(h_fl > 0, rho >= 0, rho <= 1, rho <= rho_cap, h_t < h_gate)
    sat_v1 = _check(sv)
    sv.pop()

    # UNSAT refutation covering ordering, authority-cap coupling (rho_min <= rho_cap, h >= h_gate => rho_cap >= 1),
    # strict recovery below h_gate, and reserve-floor invariance
    sv.push()
    sv.add(rho >= 0, rho <= 1, rho <= rho_cap)
    sv.add(
        z3.Or(
            h_gate <= h_fl,
            h_gate >= m_buf,
            rho_min <= 0,
            rho_min >= 1,
            rho_cap < rho_min,
            z3.And(h_t >= h_gate, rho_cap < 1),
            z3.And(h_t < h_gate, h_cov <= h_t),
            h_cov < h_fl,
            h_damp < h_fl,
        )
    )
    unsat_v1 = _check(sv)
    sv.pop()

    ok = (
        sat_batched_and_lag0 == "sat"
        and unsat_lower == "unsat"
        and unsat_suffix == "unsat"
        and sat_var_dwell_4 == "sat"
        and unsat_var_dwell_5 == "unsat"
        and sat_v1 == "sat"
        and unsat_v1 == "unsat"
    )
    return {
        "passed": ok,
        "sat_ack_tracked_batched_breach_and_lag0": sat_batched_and_lag0,
        "unsat_ack_tracked_lower": unsat_lower,
        "unsat_ack_tracked_suffix": unsat_suffix,
        "sat_var_delay_dwell_sharp_D0_4": sat_var_dwell_4,
        "unsat_var_delay_dwell_D0_5": unsat_var_dwell_5,
        "sat_v1_reserve_floor_pos": sat_v1,
        "unsat_v1_reserve_floor_and_cap_coupling": unsat_v1,
    }


def audit_7_two_rate_rounding_and_bonferroni() -> Dict[str, Any]:
    """Dual-query Z3 audit of Theorem 4.4(3) (two-rate rounding) and Theorem 5.2(4) (16-atom Bonferroni simplex)."""
    # (A) Theorem 4.4(3): m_eff = m_buf - d_h / g_bak restores BOTH active & backup recurrences,
    # whereas naive m_buf - d_h / g_act fails on backup ticks (SAT CEX).
    s = make_solver()
    g_act, g_bak, m_buf, B_max, d_h, h = z3.Reals("g_act g_bak m_buf B_max d_h h")
    s.add(0 < g_bak, g_bak < g_act, g_act < 1, B_max >= 0, d_h >= 0, d_h < g_bak * m_buf)
    m_eff = m_buf - d_h / g_bak
    m_naive = m_buf - d_h / g_act

    s.push()
    s.add(d_h > 0)
    sat_8d = _check(s)
    s.pop()

    s.push()
    s.add(
        z3.Or(
            m_eff <= 0,
            (1 - g_act) * h + g_act * m_buf - B_max - d_h < (1 - g_act) * h + g_act * m_eff - B_max,
            (1 - g_bak) * h + g_bak * m_buf - d_h < (1 - g_bak) * h + g_bak * m_eff,
        )
    )
    unsat_8d = _check(s)
    s.pop()

    s.push()
    s.add(d_h > 0, (1 - g_bak) * h + g_bak * m_buf - d_h < (1 - g_bak) * h + g_bak * m_naive)
    cex_naive_gact = _check(s)
    s.pop()

    # (B) Theorem 5.2(4): genuine 2^4 = 16-atom joint probability simplex proving Boole's inequality
    # from probability axioms AND exhibiting a negatively correlated SAT CEX refuting Sidak 1 - prod(1-p_i)
    sb = make_solver()
    atoms = [z3.Real(f"atom_{mask}") for mask in range(16)]
    for a_i in atoms:
        sb.add(a_i >= 0)
    sb.add(z3.Sum(atoms) == 1)
    marg = [z3.Sum([atoms[m] for m in range(16) if (m >> i) & 1]) for i in range(4)]
    p_union = z3.Sum([atoms[m] for m in range(1, 16)])
    p_cap, r = z3.Reals("p_cap r")
    sb.add(z3.Sum(marg) <= p_cap, p_cap < r, r < 1, p_cap > 0)

    # SAT witness with all 4 marginals strictly positive
    sb.push()
    sb.add(*[p_i > 0 for p_i in marg])
    sat_9d = _check(sb)
    sb.pop()

    # UNSAT violation of Boole's inequality P(Union) <= sum P(E_i) <= p_cap < r
    sb.push()
    sb.add(z3.Or(p_union > z3.Sum(marg), p_union > p_cap, p_union >= r, p_union < 0))
    unsat_9d = _check(sb)
    sb.pop()

    # SAT counterexample proving negatively correlated barriers strictly exceed Sidak's 1 - prod(1 - p_i)
    sb.push()
    sidak = 1 - (1 - marg[0]) * (1 - marg[1]) * (1 - marg[2]) * (1 - marg[3])
    sb.add(*[p_i == z3.RealVal(1) / z3.RealVal(50) for p_i in marg], p_union > sidak)
    cex_sidak_exceeded = _check(sb)
    sb.pop()

    ok = (
        sat_8d == "sat"
        and unsat_8d == "unsat"
        and cex_naive_gact == "sat"
        and sat_9d == "sat"
        and unsat_9d == "unsat"
        and cex_sidak_exceeded == "sat"
    )
    return {
        "passed": ok,
        "sat_thm8d": sat_8d,
        "unsat_thm8d": unsat_8d,
        "cex_naive_gact_rounding": cex_naive_gact,
        "sat_thm9d_16atom_simplex": sat_9d,
        "unsat_thm9d_boole_simplex": unsat_9d,
        "cex_sidak_independence_refuted": cex_sidak_exceeded,
    }


def audit_8_pre_and_post_clamp_rounding_and_dwell() -> Dict[str, Any]:
    """Dual-query QF_LIRA BMC of Theorem 3.4 (pre-clamp, post-clamp, D_pert dwell, & d_a < a_max guard).

    Note on exact scale reduction for (A1)/(A2): all real states and parameters
    `(a_t, eta_t, a_max, d_a)` are strictly positively homogeneous of degree 1 in
    `g_aci > 0`. Rescaling by `1 / g_aci` (`M = a_max / g_aci`, `D = d_a / g_aci`,
    `u_t = a_t / g_aci`, `e_t = eta_t / g_aci`) is an exact bijection preserving
    every inequality, sign guard (`a_t <= 0 <=> u_t <= 0`), clamp (`min`), and
    suffix bound while eliminating symbolic `1 / g_aci` division so Z3 stays in
    pure QF_LIRA (avoiding nonlinear `nlsat` timeouts across Linux/Windows builds).
    """
    # (A1) Pre-clamp invariant & tighter beta_pre = M + 1 - a_eff over T=6 ticks
    s_pre = make_solver()
    T = 6
    M_p, at_p, D_p = z3.Reals("M_p at_p D_p")
    s_pre.add(M_p > 0, at_p > 0, at_p < 1)
    s_pre.add(D_p >= 0, D_p < at_p, D_p < 1 - at_p)
    up = [z3.Real(f"pu_{t}") for t in range(T + 1)]
    ep = [z3.Real(f"pe_{t}") for t in range(T)]
    errp = [z3.Int(f"perr_{t}") for t in range(T)]
    s_pre.add(up[0] > -(1 - at_p) - D_p, up[0] <= M_p)
    for t in range(T):
        s_pre.add(ep[t] >= -D_p, ep[t] <= D_p)
        s_pre.add(z3.Or(errp[t] == 0, errp[t] == 1), z3.Implies(up[t] <= 0, errp[t] == 0))
        nxt_p = up[t] + (at_p - z3.ToReal(errp[t])) + ep[t]
        s_pre.add(up[t + 1] == z3.If(M_p <= nxt_p, M_p, nxt_p))

    s_pre.push()
    s_pre.add(D_p > 0, z3.Sum(errp) >= 1)
    sat_pre = _check(s_pre)
    s_pre.pop()

    aeff_p = at_p + D_p
    beta_pre = M_p + 1 - aeff_p
    pre_inv_viols = [z3.Or(up[t] <= -(1 - at_p) - D_p, up[t] > M_p) for t in range(T + 1)]
    pre_suf_viols = [
        z3.Sum([z3.ToReal(errp[st + j]) for j in range(k)]) >= k * aeff_p + beta_pre
        for st in range(T)
        for k in range(1, T - st + 1)
    ]
    s_pre.push()
    s_pre.add(z3.Or(pre_inv_viols + pre_suf_viols))
    unsat_pre = _check(s_pre)
    s_pre.pop()

    # (A2) Post-clamp invariant & exact beta_post = M + 1 - a_tgt over T=6 ticks
    s = make_solver()
    M_q, a_tgt, D_q = z3.Reals("M_q a_tgt D_q")
    s.add(M_q > 0, a_tgt > 0, a_tgt < 1)
    s.add(D_q >= 0, D_q < a_tgt, D_q < 1 - a_tgt, D_q < M_q)
    u = [z3.Real(f"ru_{t}") for t in range(T + 1)]
    eq = [z3.Real(f"re_{t}") for t in range(T)]
    err = [z3.Int(f"rerr_{t}") for t in range(T)]
    s.add(u[0] > -(1 - a_tgt) - D_q, u[0] <= M_q + D_q)
    for t in range(T):
        s.add(eq[t] >= -D_q, eq[t] <= D_q)
        s.add(z3.Or(err[t] == 0, err[t] == 1), z3.Implies(u[t] <= 0, err[t] == 0))
        nxt_raw = u[t] + (a_tgt - z3.ToReal(err[t]))
        s.add(u[t + 1] == z3.If(M_q <= nxt_raw, M_q, nxt_raw) + eq[t])

    s.push()
    s.add(D_q > 0, z3.Sum(err) >= 1)
    sat_post = _check(s)
    s.pop()

    a_eff = a_tgt + D_q
    beta_post = M_q + 1 - a_tgt
    inv_viols = [
        z3.Or(u[t] <= -(1 - a_tgt) - D_q, u[t] > M_q + D_q) for t in range(T + 1)
    ]
    suf_viols = [
        z3.Sum([z3.ToReal(err[st + j]) for j in range(k)]) >= k * a_eff + beta_post
        for st in range(T)
        for k in range(1, T - st + 1)
    ]
    s.push()
    s.add(z3.Or(inv_viols + suf_viols))
    unsat_post = _check(s)
    s.pop()

    # (B) Sharp perturbed dwell escape D_pert = 4 (a_max=g_aci=1/10, a_tgt=1/4, d_a=1/200)
    #     (0.1*0.75 + 0.005) / (0.1*0.25 - 0.005) = 0.08 / 0.02 = 4 exact!
    s_dw = make_solver()
    am_d = z3.RealVal(1) / z3.RealVal(10)
    ga_d = z3.RealVal(1) / z3.RealVal(10)
    at_d = z3.RealVal(1) / z3.RealVal(4)
    da_d = z3.RealVal(1) / z3.RealVal(200)
    T_dw = 6
    ad = [z3.Real(f"da_{t}") for t in range(T_dw + 1)]
    etad = [z3.Real(f"deta_{t}") for t in range(T_dw)]
    errd = [z3.Int(f"derr_{t}") for t in range(T_dw)]
    s_dw.add(ad[0] > -ga_d * (1 - at_d) - da_d, ad[0] <= am_d + da_d)
    for t in range(T_dw):
        s_dw.add(etad[t] >= -da_d, etad[t] <= da_d)
        s_dw.add(z3.Or(errd[t] == 0, errd[t] == 1), z3.Implies(ad[t] <= 0, errd[t] == 0))
        nxt_d = ad[t] + ga_d * (at_d - z3.ToReal(errd[t]))
        s_dw.add(ad[t + 1] == z3.If(am_d <= nxt_d, am_d, nxt_d) + etad[t])

    s_dw.push()
    # Sharpness witness: 1 breach at t=0 followed by D_pert=4 consecutive locked ticks t=1..4
    s_dw.add(errd[0] == 1, ad[1] <= 0, ad[2] <= 0, ad[3] <= 0, ad[4] <= 0)
    sat_dwell_sharp = _check(s_dw)
    s_dw.pop()

    s_dw.push()
    # Refutation: D_pert + 1 = 5 consecutive locked ticks is UNSAT
    s_dw.add(ad[0] <= 0, ad[1] <= 0, ad[2] <= 0, ad[3] <= 0, ad[4] <= 0)
    unsat_dwell_exceed = _check(s_dw)
    s_dw.pop()

    # (C) Necessity of d_a < a_max guard under full standing hypotheses
    s_cex = make_solver()
    am2, ga2, at2, da2, a0_2, eta0_2 = z3.Reals("am2 ga2 at2 da2 a0_2 eta0_2")
    s_cex.add(am2 > 0, ga2 > 0, at2 > 0, at2 < 1, da2 >= am2, da2 < ga2 * at2, da2 < ga2 * (1 - at2))
    s_cex.add(a0_2 > -ga2 * (1 - at2) - da2, a0_2 <= 0, eta0_2 >= -da2, eta0_2 <= da2)
    nxt2 = a0_2 + ga2 * at2
    a1_2 = z3.If(am2 <= nxt2, am2, nxt2) + eta0_2
    s_cex.add(a1_2 <= 0, a1_2 <= a0_2)
    cex_no_da_lt_amax = _check(s_cex)

    ok = (
        sat_pre == "sat"
        and unsat_pre == "unsat"
        and sat_post == "sat"
        and unsat_post == "unsat"
        and sat_dwell_sharp == "sat"
        and unsat_dwell_exceed == "unsat"
        and cex_no_da_lt_amax == "sat"
    )
    return {
        "passed": ok,
        "sat_preclamp_rounding": sat_pre,
        "unsat_preclamp_invariant_and_suffix": unsat_pre,
        "sat_postclamp_rounding": sat_post,
        "unsat_postclamp_invariant_and_suffix": unsat_post,
        "sat_perturbed_dwell_sharp_4": sat_dwell_sharp,
        "unsat_perturbed_dwell_exceeds_4": unsat_dwell_exceed,
        "cex_without_da_lt_amax_stall": cex_no_da_lt_amax,
    }


def audit_9_flushed_entry_guard_three_mode_safety() -> Dict[str, Any]:
    """Dual-query audit of Theorem 5.5 Flushed Entry Guard (`h >= h_ho`, `p_in == 0`, multi-tick epoch)."""
    # (A) Necessity of h >= h_ho: even h_0 >= B_max = 1.0 (< h_ho = 3.39) crashes within the B=3 (M=4) burst!
    s_cex = make_solver()
    ga = z3.RealVal(1) / z3.RealVal(5)
    mb = z3.RealVal(21) / z3.RealVal(5)
    bm = z3.RealVal(1)
    h0 = z3.Real("h0")
    s_cex.add(h0 >= bm, h0 < z3.RealVal(339) / z3.RealVal(100))
    h1 = (1 - ga) * h0 + ga * mb - bm
    h2 = (1 - ga) * h1 + ga * mb - bm
    h3 = (1 - ga) * h2 + ga * mb - bm
    h4 = (1 - ga) * h3 + ga * mb - bm
    s_cex.add(h1 >= 0, h2 >= 0, h3 >= 0, h4 < 0)
    cex_unstaged_burst = _check(s_cex)

    # (B) Necessity of p_in == 0 flush under FULL Theorem 6.2 cap guard (p_in0 * g_aci <= a_max):
    #     entering ACI with unreset a_conf0 in (-g_aci*(1-a_tgt), a_max] and stale p_in0 >= 1 violates e_obs0!
    s_fl = make_solver()
    a_max, g_aci, a_tgt, a_conf0 = z3.Reals("a_max g_aci a_tgt a_conf0")
    p_in0 = z3.Int("p_in0")
    s_fl.add(a_max > 0, g_aci > 0, a_tgt > 0, a_tgt < 1, p_in0 >= 1)
    s_fl.add(z3.ToReal(p_in0) * g_aci <= a_max)  # standing B >= tau_d cap guard preserved
    s_fl.add(a_conf0 > -g_aci * (1 - a_tgt), a_conf0 <= a_max)
    e_obs0 = a_conf0 - g_aci * z3.ToReal(p_in0)
    s_fl.add(e_obs0 <= -g_aci * (1 - a_tgt))
    cex_unflushed_p_in = _check(s_fl)

    # (C) 4-tick multi-step flushed-entry delayed ACI epoch BMC (tau_d=1, B=3, h_0 >= h_ho=3.3902, p_in[0]=0)
    s_ep = make_solver()
    T = 4
    ga_e = z3.RealVal(1) / z3.RealVal(5)
    gb_e = z3.RealVal(1) / z3.RealVal(20)
    at_e = z3.RealVal(1) / z3.RealVal(20)
    am_e = z3.RealVal(1) / z3.RealVal(50)
    gaci_e = z3.RealVal(1) / z3.RealVal(150)
    mb_e = z3.RealVal(21) / z3.RealVal(5)
    h_ho_e = z3.RealVal(33902) / z3.RealVal(10000)

    ac = [z3.Real(f"fe_ac_{t}") for t in range(T + 1)]
    he = [z3.Real(f"fe_h_{t}") for t in range(T + 1)]
    act = [z3.Int(f"fe_act_{t}") for t in range(T)]
    et = [z3.Int(f"fe_et_{t}") for t in range(T)]
    ack = [z3.Int(f"fe_ack_{t}") for t in range(T)]
    eo = [z3.Int(f"fe_eo_{t}") for t in range(T)]
    pin = [z3.Int(f"fe_pin_{t}") for t in range(T + 1)]
    Pin = [z3.Int(f"fe_Pin_{t}") for t in range(T + 1)]

    # Flushed Entry Guard hypotheses: p_in[0] == 0, P_in[0] == 0, h[0] >= h_ho, a_conf[0] in (-g*(1-at), a_max]
    s_ep.add(pin[0] == 0, Pin[0] == 0, he[0] >= h_ho_e)
    s_ep.add(ac[0] > -gaci_e * (1 - at_e), ac[0] <= am_e)
    for t in range(T):
        s_ep.add(pin[t] >= 0, Pin[t] >= 0, Pin[t] <= pin[t])
        s_ep.add(ack[t] >= 0, eo[t] >= 0, eo[t] <= ack[t])
        win_act = act[t - 1] if t >= 1 else 0
        s_ep.add(pin[t] <= win_act)  # bounded lag tau_d = 1
        e_obs_t = ac[t] - gaci_e * z3.ToReal(pin[t])
        s_ep.add(act[t] == z3.If(e_obs_t > 0, 1, 0))
        s_ep.add(et[t] >= 0, et[t] <= act[t])
        s_ep.add(pin[t + 1] + ack[t] == pin[t] + act[t])
        s_ep.add(Pin[t + 1] + eo[t] == Pin[t] + et[t])
        nxt_ac = ac[t] + gaci_e * (at_e - z3.ToReal(eo[t]))
        s_ep.add(ac[t + 1] == z3.If(am_e <= nxt_ac, am_e, nxt_ac))
        s_ep.add(z3.Implies(et[t] == 1, he[t + 1] >= (1 - ga_e) * he[t] + ga_e * mb_e - 1))
        s_ep.add(z3.Implies(et[t] == 0, he[t + 1] >= (1 - gb_e) * he[t] + gb_e * mb_e))
    s_ep.add(pin[T] >= 0, Pin[T] >= 0, Pin[T] <= pin[T])

    s_ep.push()
    s_ep.add(z3.Sum(et) >= 2)
    sat_flushed_epoch = _check(s_ep)
    s_ep.pop()

    s_ep.push()
    s_ep.add(z3.Or([he[t] < 0 for t in range(1, T + 1)]))
    unsat_flushed_epoch = _check(s_ep)
    s_ep.pop()

    ok = (
        cex_unstaged_burst == "sat"
        and cex_unflushed_p_in == "sat"
        and sat_flushed_epoch == "sat"
        and unsat_flushed_epoch == "unsat"
    )
    return {
        "passed": ok,
        "cex_unstaged_entry_above_Bmax_crashes": cex_unstaged_burst,
        "cex_unflushed_p_in_gt_0_under_cap_guard": cex_unflushed_p_in,
        "sat_flushed_4tick_delayed_epoch": sat_flushed_epoch,
        "unsat_flushed_4tick_delayed_epoch_breach": unsat_flushed_epoch,
    }


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="SelfBoundingACICBF dual-query Z3 SMT cross-check suite.")
    parser.add_argument("--no-write", action="store_true", help="Do not write JSON report to disk (read-only mount safe).")
    parser.add_argument("--output", type=Path, default=None, help="Custom output JSON path (ignored when --no-write is set).")
    parser.add_argument("--write-on-fail", action="store_true", help="Allow overwriting report even if all_passed is False.")
    args = parser.parse_args(argv)

    report = {
        "suite": "SelfBoundingACICBF_Z3_DualQuery_Crosscheck_v4",
        "z3_version": z3.get_version_string(),
        "audits": {
            "1_two_rate_deficit_sign_guard": audit_1_two_rate_step_and_sign_guard(),
            "2_prop8c_damped_recharge_guard": audit_2_prop8c_damped_guard(),
            "3_pathwise_token_conservation": audit_3_pathwise_conservation(),
            "4_raw_delay_tight_suffix_and_dwell": audit_4_raw_delay_tight_suffix_and_dwell(),
            "5_credit_escrow_guard_and_delay_free_dwell": audit_5_credit_escrow_guard_and_delay_free_dwell(),
            "6_ack_tracked_variable_delay_and_v1_reserve_floor": audit_6_ack_tracked_variable_delay_and_v1_reserve_floor(),
            "7_two_rate_rounding_and_bonferroni": audit_7_two_rate_rounding_and_bonferroni(),
            "8_pre_and_post_clamp_rounding_and_dwell": audit_8_pre_and_post_clamp_rounding_and_dwell(),
            "9_flushed_entry_guard_three_mode_safety": audit_9_flushed_entry_guard_three_mode_safety(),
        },
    }
    report["all_passed"] = all(v["passed"] for v in report["audits"].values())
    payload = json.dumps(report, indent=2, allow_nan=False) + "\n"
    if not args.no_write and (report["all_passed"] or args.write_on_fail):
        out_path = args.output if args.output is not None else Path(__file__).resolve().parent / "z3_crosscheck_report.json"
        _atomic_write_lf(out_path, payload)
    print(payload, end="")
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
