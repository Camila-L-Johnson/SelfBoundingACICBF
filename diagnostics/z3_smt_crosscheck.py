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
from typing import Any, Dict, List, Optional, Tuple

import z3


_SMT2_RECORDS: Optional[List[Tuple[str, int, str]]] = None
_SMT2_CURRENT_AUDIT: str = "audit"
_SMT2_QUERY_IDX: int = 0


def _atomic_write_lf(out_path: Path, payload: str) -> None:
    """Atomically write UTF-8 text with strict LF line endings."""
    out_path.parent.mkdir(parents=True, exist_ok=True)
    suffix = out_path.suffix if out_path.suffix else ".tmp"
    fd, tmp_name = tempfile.mkstemp(prefix=".tmp_", suffix=suffix, dir=str(out_path.parent))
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


def _check(s: z3.Solver, label: Optional[str] = None) -> str:
    """Fail-closed solver invocation preserving `reason_unknown()` diagnostics."""
    global _SMT2_QUERY_IDX
    if _SMT2_RECORDS is not None:
        _SMT2_QUERY_IDX += 1
        smt2_body = s.to_smt2().replace("\r\n", "\n")
        if label:
            smt2_body = f"; label: {label}\n{smt2_body}"
        if not smt2_body.endswith("\n"):
            smt2_body += "\n"
        _SMT2_RECORDS.append((_SMT2_CURRENT_AUDIT, _SMT2_QUERY_IDX, smt2_body))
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
    """Dual-query Z3 audit of Theorem 4.4(3) (two-rate rounding) and Corollary 5.1 (16-atom Bonferroni simplex)."""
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

    # (B) Corollary 5.1: genuine 2^4 = 16-atom joint probability simplex proving Boole's inequality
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


def audit_10_coupled_delay_rounding_escrow_and_cex() -> Dict[str, Any]:
    """Audit 10 (Theorem 11c): Coupled (tau_d > 0, d_a > 0) Credit-Escrow invariance + exact-equality CEX."""
    am = z3.Q(1, 50)
    g = z3.Q(1, 250)
    at = z3.Q(1, 20)
    da = z3.Q(1, 10000)
    T = 4

    # 1. 4-tick coupled Credit-Escrow + post-clamp rounding BMC (tau_d = 2, tau_d*g + da < a_max)
    s = make_solver()
    ac = [z3.Real(f"c10_ac_{t}") for t in range(T + 1)]
    eta = [z3.Real(f"c10_eta_{t}") for t in range(T)]
    act = [z3.Int(f"c10_act_{t}") for t in range(T)]
    et = [z3.Int(f"c10_et_{t}") for t in range(T)]
    ack = [z3.Int(f"c10_ack_{t}") for t in range(T)]
    eo = [z3.Int(f"c10_eo_{t}") for t in range(T)]
    pin = [z3.Int(f"c10_pin_{t}") for t in range(T + 1)]
    Pin = [z3.Int(f"c10_Pin_{t}") for t in range(T + 1)]

    s.add(pin[0] == 0, Pin[0] == 0)
    s.add(ac[0] > -g * (1 - at) - da, ac[0] <= am + da)
    for t in range(T):
        s.add(eta[t] >= -da, eta[t] <= da)
        s.add(pin[t] >= 0, Pin[t] >= 0, Pin[t] <= pin[t])
        s.add(ack[t] >= 0, eo[t] >= 0, eo[t] <= ack[t])
        win_terms = [act[j] for j in range(max(0, t - 2), t)]
        s.add(pin[t] <= (z3.Sum(win_terms) if win_terms else 0))
        e_obs_t = ac[t] - g * z3.ToReal(pin[t])
        s.add(act[t] == z3.If(e_obs_t > 0, 1, 0))
        s.add(et[t] >= 0, et[t] <= act[t])
        s.add(pin[t + 1] + ack[t] == pin[t] + act[t])
        s.add(Pin[t + 1] + eo[t] == Pin[t] + et[t])
        nxt_raw = ac[t] + g * (at - z3.ToReal(eo[t]))
        s.add(ac[t + 1] == z3.If(am <= nxt_raw, am, nxt_raw) + eta[t])
    s.add(pin[T] >= 0, Pin[T] >= 0, Pin[T] <= pin[T])
    s.add(pin[T] <= z3.Sum([act[j] for j in range(max(0, T - 2), T)]))

    s.push()
    s.add(z3.Sum(et) >= 2, eta[0] == -da, ac[0] + g * (at - z3.ToReal(eo[0])) >= am)
    sat_coupled_witness = _check(s)
    s.pop()

    # Exact suffixCap(a_eff = 3/40, beta = 119/20, k) for k = 1..4:
    # k*a_eff + beta = 6.025, 6.100, 6.175, 6.250 -> ceil - 1 = 6 -> min(k, 6) = k
    # Stronger check on smaller cap am_cap = 1/100 (B = 2.5, beta = 3.45): k=4 -> 3.45 + 0.30 = 3.75 -> ceil - 1 = 3!
    s.push()
    bad_clauses = []
    for t in range(T + 1):
        e_obs_t = ac[t] - g * z3.ToReal(pin[t])
        a_true_t = ac[t] - g * z3.ToReal(Pin[t])
        bad_clauses.append(e_obs_t <= -g * (1 - at) - da)
        bad_clauses.append(a_true_t > am + da)
    for t in range(T):
        nxt_raw_t = ac[t] + g * (at - z3.ToReal(eo[t]))
        e_obs_nxt = ac[t + 1] - g * z3.ToReal(pin[t + 1])
        bad_clauses.append(z3.And(nxt_raw_t >= am, e_obs_nxt <= 0))
    s.add(z3.Or(bad_clauses))
    unsat_coupled_inv_breach = _check(s)
    s.pop()

    # 1b. Non-trivial coupled suffixCap refutation (am_s = 1/100 > tau_d*g + da = 81/10000; beta = 3.45 -> suffixCap(k=4) = 3)
    s_cap = make_solver()
    am_s = z3.Q(1, 100)
    ac_s = [z3.Real(f"c10s_ac_{t}") for t in range(T + 1)]
    eta_s = [z3.Real(f"c10s_eta_{t}") for t in range(T)]
    act_s = [z3.Int(f"c10s_act_{t}") for t in range(T)]
    et_s = [z3.Int(f"c10s_et_{t}") for t in range(T)]
    ack_s = [z3.Int(f"c10s_ack_{t}") for t in range(T)]
    eo_s = [z3.Int(f"c10s_eo_{t}") for t in range(T)]
    pin_s = [z3.Int(f"c10s_pin_{t}") for t in range(T + 1)]
    Pin_s = [z3.Int(f"c10s_Pin_{t}") for t in range(T + 1)]
    s_cap.add(pin_s[0] == 0, Pin_s[0] == 0, ac_s[0] > -g * (1 - at) - da, ac_s[0] <= am_s + da)
    for t in range(T):
        s_cap.add(eta_s[t] >= -da, eta_s[t] <= da, pin_s[t] >= 0, Pin_s[t] >= 0, Pin_s[t] <= pin_s[t])
        s_cap.add(ack_s[t] >= 0, eo_s[t] >= 0, eo_s[t] <= ack_s[t])
        w_s = [act_s[j] for j in range(max(0, t - 2), t)]
        s_cap.add(pin_s[t] <= (z3.Sum(w_s) if w_s else 0))
        s_cap.add(act_s[t] == z3.If(ac_s[t] - g * z3.ToReal(pin_s[t]) > 0, 1, 0))
        s_cap.add(et_s[t] >= 0, et_s[t] <= act_s[t])
        s_cap.add(pin_s[t + 1] + ack_s[t] == pin_s[t] + act_s[t])
        s_cap.add(Pin_s[t + 1] + eo_s[t] == Pin_s[t] + et_s[t])
        nr = ac_s[t] + g * (at - z3.ToReal(eo_s[t]))
        s_cap.add(ac_s[t + 1] == z3.If(am_s <= nr, am_s, nr) + eta_s[t])
    s_cap.add(pin_s[T] >= 0, Pin_s[T] >= 0, Pin_s[T] <= pin_s[T])
    s_cap.add(pin_s[T] <= z3.Sum([act_s[j] for j in range(max(0, T - 2), T)]))
    s_cap.push()
    s_cap.add(z3.Sum(et_s) == 3)
    sat_coupled_suffix_cap_3 = _check(s_cap)
    s_cap.pop()

    s_cap.push()
    s_cap.add(z3.Sum(et_s) > 3)
    unsat_coupled_suffix_cap_breach = _check(s_cap)
    s_cap.pop()

    # 1c. Multi-step coupled (tau_d=2, d_a=1/200, a_tgt=1/4, g_aci=1/10, a_max=1/4) QF_LIRA BMC dwell trajectory
    #     D_pert = ceil((0.1*0.75 + 0.005) / (0.1*0.25 - 0.005)) = 4 exact!
    s_dw = make_solver()
    am_dw = z3.Q(1, 4)
    g_dw = z3.Q(1, 10)
    at_dw = z3.Q(1, 4)
    da_dw = z3.Q(1, 200)
    T_dw = 7
    ac_d = [z3.Real(f"c10d_ac_{t}") for t in range(T_dw + 1)]
    eta_d = [z3.Real(f"c10d_eta_{t}") for t in range(T_dw)]
    act_d = [z3.Int(f"c10d_act_{t}") for t in range(T_dw)]
    et_d = [z3.Int(f"c10d_et_{t}") for t in range(T_dw)]
    ack_d = [z3.Int(f"c10d_ack_{t}") for t in range(T_dw)]
    eo_d = [z3.Int(f"c10d_eo_{t}") for t in range(T_dw)]
    pin_d = [z3.Int(f"c10d_pin_{t}") for t in range(T_dw + 1)]
    Pin_d = [z3.Int(f"c10d_Pin_{t}") for t in range(T_dw + 1)]
    s_dw.add(pin_d[0] == 0, Pin_d[0] == 0, ac_d[0] > -g_dw * (1 - at_dw) - da_dw, ac_d[0] <= am_dw + da_dw)
    for t in range(T_dw):
        s_dw.add(eta_d[t] >= -da_dw, eta_d[t] <= da_dw, pin_d[t] >= 0, Pin_d[t] >= 0, Pin_d[t] <= pin_d[t])
        s_dw.add(ack_d[t] >= 0, eo_d[t] >= 0, eo_d[t] <= ack_d[t])
        w_d = [act_d[j] for j in range(max(0, t - 2), t)]
        s_dw.add(pin_d[t] <= (z3.Sum(w_d) if w_d else 0))
        s_dw.add(act_d[t] == z3.If(ac_d[t] - g_dw * z3.ToReal(pin_d[t]) > 0, 1, 0))
        s_dw.add(et_d[t] >= 0, et_d[t] <= act_d[t])
        s_dw.add(pin_d[t + 1] + ack_d[t] == pin_d[t] + act_d[t])
        s_dw.add(Pin_d[t + 1] + eo_d[t] == Pin_d[t] + et_d[t])
        nr_d = ac_d[t] + g_dw * (at_dw - z3.ToReal(eo_d[t]))
        s_dw.add(ac_d[t + 1] == z3.If(am_dw <= nr_d, am_dw, nr_d) + eta_d[t])
    s_dw.add(pin_d[T_dw] >= 0, Pin_d[T_dw] >= 0, Pin_d[T_dw] <= pin_d[T_dw])
    s_dw.add(pin_d[T_dw] <= z3.Sum([act_d[j] for j in range(max(0, T_dw - 2), T_dw)]))

    s_dw.push()
    s_dw.add(z3.Sum(et_d) >= 1, z3.And([act_d[1 + k] == 0 for k in range(4)]))
    sat_dwell_reaches_4 = _check(s_dw)
    s_dw.pop()

    s_dw.push()
    s_dw.add(z3.And([act_d[1 + k] == 0 for k in range(5)]))
    unsat_dwell_exceeds_4 = _check(s_dw)
    s_dw.pop()

    # 2. Sharpness CEX at exact boundary equality a_max = tau_d * g + da = 81/10000 with zero misses
    s_cex = make_solver()
    am_eq = z3.Q(81, 10000)
    ac_c = [z3.Real(f"c10x_ac_{t}") for t in range(3)]
    eta_c = [z3.Real(f"c10x_eta_{t}") for t in range(2)]
    act_c = [z3.Int(f"c10x_act_{t}") for t in range(3)]
    pin_c = [z3.Int(f"c10x_pin_{t}") for t in range(3)]
    s_cex.add(ac_c[0] == am_eq, pin_c[0] == 0)
    for t in range(2):
        s_cex.add(eta_c[t] >= -da, eta_c[t] <= da)
        e_t = ac_c[t] - g * z3.ToReal(pin_c[t])
        s_cex.add(act_c[t] == z3.If(e_t > 0, 1, 0))
        s_cex.add(pin_c[t + 1] == pin_c[t] + act_c[t])
        nxt_c = ac_c[t] + g * at
        s_cex.add(ac_c[t + 1] == z3.If(am_eq <= nxt_c, am_eq, nxt_c) + eta_c[t])
    e_2 = ac_c[2] - g * z3.ToReal(pin_c[2])
    s_cex.add(act_c[2] == z3.If(e_2 > 0, 1, 0))
    s_cex.add(act_c[0] == 1, act_c[1] == 1, act_c[2] == 0, e_2 <= 0)
    cex_coupled_eq_lockout = _check(s_cex)

    ok = (
        sat_coupled_witness == "sat"
        and unsat_coupled_inv_breach == "unsat"
        and sat_coupled_suffix_cap_3 == "sat"
        and unsat_coupled_suffix_cap_breach == "unsat"
        and unsat_dwell_exceeds_4 == "unsat"
        and sat_dwell_reaches_4 == "sat"
        and cex_coupled_eq_lockout == "sat"
    )
    return {
        "passed": ok,
        "sat_coupled_4tick_clamped_witness": sat_coupled_witness,
        "unsat_coupled_4tick_inv_and_clamped_headroom_breach": unsat_coupled_inv_breach,
        "sat_coupled_suffix_cap_3": sat_coupled_suffix_cap_3,
        "unsat_coupled_suffix_cap_breach": unsat_coupled_suffix_cap_breach,
        "unsat_coupled_dwell_exceeds_D_pert_4": unsat_dwell_exceeds_4,
        "sat_coupled_dwell_sharp_at_4_ticks": sat_dwell_reaches_4,
        "cex_coupled_equality_zero_breach_lockout": cex_coupled_eq_lockout,
    }


def audit_11_outbound_actuation_lag_reserve_shift() -> Dict[str, Any]:
    """Audit 11 (Theorem 11d): Outbound actuation lag tau_act >= 1 falsification and shifted floor sufficiency."""
    h_floor = z3.Q(1, 4)
    B_max = z3.Q(1, 1)
    d_h = z3.Q(1, 40)
    tau_act = 2
    T = 4

    # 1. Zero-lag assumption falsification (cmd[2] = 0 yet err_true[2] = 1)
    s_lag = make_solver()
    cmd_f = [z3.Int(f"c11f_cmd_{t}") for t in range(T)]
    err_f = [z3.Int(f"c11f_err_{t}") for t in range(T)]
    for t in range(T):
        s_lag.add(z3.Or(cmd_f[t] == 0, cmd_f[t] == 1))
        s_lag.add(err_f[t] == (0 if t < tau_act else cmd_f[t - tau_act]))
    s_lag.add(cmd_f[tau_act] == 0, err_f[tau_act] == 1, err_f[tau_act] > cmd_f[tau_act])
    cex_zero_lag_falsified = _check(s_lag)

    # 2. Shifted reserve floor h[0] >= h_floor + tau_act*(B_max + d_h) keeps h[t] >= h_floor for t <= T
    s_safe = make_solver()
    h = [z3.Real(f"c11s_h_{t}") for t in range(T + 1)]
    cmd = [z3.Int(f"c11s_cmd_{t}") for t in range(T)]
    err = [z3.Int(f"c11s_err_{t}") for t in range(T)]
    s_safe.add(h[0] >= h_floor + tau_act * (B_max + d_h))
    for t in range(T):
        s_safe.add(cmd[t] == 0)  # t_cmd = 0 fallback issued immediately
        s_safe.add(z3.Or(err[t] == 0, err[t] == 1))
        if t >= tau_act:
            s_safe.add(err[t] <= cmd[t - tau_act])
        s_safe.add(z3.Implies(err[t] == 1, h[t + 1] >= h[t] - B_max - d_h))
        s_safe.add(z3.Implies(err[t] == 0, h[t + 1] >= h[t]))

    s_safe.push()
    s_safe.add(err[0] == 1, err[1] == 1, h[T] >= h_floor)
    sat_shifted_witness = _check(s_safe)
    s_safe.pop()

    s_safe.push()
    s_safe.add(z3.Or([h[t] < h_floor for t in range(T + 1)]))
    unsat_shifted_breach = _check(s_safe)
    s_safe.pop()

    # 3. Guard removal: omitting d_h from the lag shift breaches h_floor at t = tau_act (symbolic domain)
    s_bad = make_solver()
    hf_b, bm_b, dh_b = z3.Reals("c11b_hfloor c11b_Bmax c11b_dh")
    hb = [z3.Real(f"c11b_h_{t}") for t in range(tau_act + 1)]
    s_bad.add(bm_b > 0, dh_b > 0, hf_b >= 0)
    s_bad.add(hb[0] == hf_b + tau_act * bm_b)
    for t in range(tau_act):
        s_bad.add(hb[t + 1] == hb[t] - bm_b - dh_b)
    s_bad.push()
    s_bad.add(hb[tau_act] < hf_b)
    cex_omit_dh_breaches = _check(s_bad)
    s_bad.pop()
    s_bad.push()
    s_bad.add(hb[tau_act] >= hf_b)
    unsat_omit_dh_survives = _check(s_bad)
    s_bad.pop()

    ok = (
        cex_zero_lag_falsified == "sat"
        and sat_shifted_witness == "sat"
        and unsat_shifted_breach == "unsat"
        and cex_omit_dh_breaches == "sat"
        and unsat_omit_dh_survives == "unsat"
    )
    return {
        "passed": ok,
        "cex_zero_lag_assumption_falsified": cex_zero_lag_falsified,
        "sat_shifted_reserve_floor_witness": sat_shifted_witness,
        "unsat_shifted_reserve_floor_breach": unsat_shifted_breach,
        "cex_omit_dh_from_lag_shift_breaches": cex_omit_dh_breaches,
        "unsat_omit_dh_from_lag_shift_survives": unsat_omit_dh_survives,
    }


def audit_12_perturbed_staging_escape_and_deadlock() -> Dict[str, Any]:
    """Audit 12 (Theorem 10d): Perturbed staging escape vs. exact closed-endpoint deadlock & affine two-rate lifting."""
    g_act = z3.Q(1, 5)
    g_bak = z3.Q(1, 20)
    m_buf = z3.Q(21, 5)
    d_h = z3.Q(1, 40)
    B_max = z3.Q(1, 1)
    m_eff = m_buf - d_h / g_bak  # 37/10 = 3.7
    h_ho_valid = z3.Q(7, 2)      # 3.5 < 3.7

    # 1. Exact closed-endpoint deadlock (h_handoff == m_eff) AND zero-backup deadlock (g_bak == 0)
    s_dead = make_solver()
    ht = z3.Real("c12_ht")
    ht1 = z3.Real("c12_ht1")
    s_dead.add(ht < m_eff, ht1 == (1 - g_bak) * ht + g_bak * m_buf - d_h)
    s_dead.push()
    s_dead.add(ht == 0, ht1 < m_eff)
    sat_deadlock_step = _check(s_dead)
    s_dead.pop()

    s_dead.push()
    s_dead.add(ht1 >= m_eff)
    unsat_closed_endpoint_escape = _check(s_dead)
    s_dead.pop()

    s_gb0 = make_solver()
    hz0, hz1 = z3.Reals("c12_hz0 c12_hz1")
    s_gb0.add(hz0 < h_ho_valid, hz1 == hz0 - d_h, hz1 >= h_ho_valid)
    unsat_gbak0_escape = _check(s_gb0)

    # 2. Valid handoff strictly below m_eff: finite-step escape SAT + UNSAT non-escape at exact K_min + K_min - 1 sharpness
    # Starting at h0 >= 0 with m_eff = 3.7, h_ho = 3.5, q = 19/20: (19/20)^57 * 3.7 = 0.1988 <= 0.20 < (19/20)^56 * 3.7
    decay_56 = z3.Q(19**56, 20**56)
    decay_57 = z3.Q(19**57, 20**57)
    s_esc = make_solver()
    he0, he_km1, he_k = z3.Reals("c12_he0 c12_hekm1 c12_hek")
    s_esc.add(he0 >= 0, he_km1 == m_eff - decay_56 * (m_eff - he0), he_k >= m_eff - decay_57 * (m_eff - he0))
    s_esc.push()
    s_esc.add(he_km1 < h_ho_valid, he_k >= h_ho_valid)
    sat_valid_handoff_crosses = _check(s_esc)
    s_esc.pop()

    s_esc.push()
    s_esc.add(he_k < h_ho_valid)
    unsat_valid_handoff_misses_kmin = _check(s_esc)
    s_esc.pop()

    # 3. Affine two-rate reserve-floor lifting (Theorem 10d-1): dual-query shift invariance across BOTH err=1 & err=0
    # with symbolic (h_floor, B_max, d_h), plus symbolic guard-removal CEX.
    phi_ub = z3.Q(346, 100)
    s_aff = make_solver()
    h_fl, B_max_a, d_hl, m_lift = z3.Reals("c12_hfloor c12_Bmax c12_dh c12_mlift")
    h0_a, h1_a = z3.Reals("c12_ha0 c12_ha1")
    err_a = z3.Int("c12_erra")
    s_aff.add(B_max_a > 0, d_hl > 0, h_fl >= 0, m_lift >= h_fl + B_max_a * phi_ub + d_hl / g_bak)
    s_aff.add(z3.Or(err_a == 0, err_a == 1))
    s_aff.add(h0_a >= h_fl + B_max_a * phi_ub)
    # Exact shifted-barrier equivalence: (h1 - h_fl) vs raw two-rate dynamics on both active and backup branches
    rhs_act = (1 - g_act) * h0_a + g_act * m_lift - B_max_a - d_hl
    rhs_bak = (1 - g_bak) * h0_a + g_bak * m_lift - d_hl
    rhs_shift_act = (1 - g_act) * (h0_a - h_fl) + g_act * (m_lift - h_fl) - B_max_a - d_hl
    rhs_shift_bak = (1 - g_bak) * (h0_a - h_fl) + g_bak * (m_lift - h_fl) - d_hl
    s_aff.add(h1_a == z3.If(err_a == 1, rhs_act, rhs_bak))

    s_aff.push()
    s_aff.add(err_a == 1, h1_a >= h_fl, h_fl > 0)
    sat_affine_active_witness = _check(s_aff)
    s_aff.pop()

    s_aff.push()
    s_aff.add(
        z3.Or(
            z3.And(err_a == 1, (h1_a - h_fl) != rhs_shift_act),
            z3.And(err_a == 0, (h1_a - h_fl) != rhs_shift_bak),
            h1_a < h_fl,
        )
    )
    unsat_affine_shift_mismatch_or_drop = _check(s_aff)
    s_aff.pop()

    # Guard removal: omitting h_floor from reserve (initializing below h_floor + B_max) breaches h_floor on err=1
    s_aff_cex = make_solver()
    h_fl_x, B_max_x, d_hx, hx0, hx1 = z3.Reals("c12_x_hfloor c12_x_Bmax c12_x_dh c12_hx0 c12_hx1")
    s_aff_cex.add(B_max_x > 0, d_hx > 0, h_fl_x >= 0, hx0 >= 0, hx0 < h_fl_x + B_max_x)
    s_aff_cex.add(hx1 == (1 - g_act) * hx0 + g_act * (B_max_x * phi_ub) - B_max_x - d_hx, hx1 < h_fl_x)
    cex_unshifted_floor_breach = _check(s_aff_cex)

    ok = (
        sat_deadlock_step == "sat"
        and unsat_closed_endpoint_escape == "unsat"
        and unsat_gbak0_escape == "unsat"
        and sat_valid_handoff_crosses == "sat"
        and unsat_valid_handoff_misses_kmin == "unsat"
        and sat_affine_active_witness == "sat"
        and unsat_affine_shift_mismatch_or_drop == "unsat"
        and cex_unshifted_floor_breach == "sat"
    )
    return {
        "passed": ok,
        "sat_closed_endpoint_step_trapped": sat_deadlock_step,
        "unsat_closed_endpoint_escape": unsat_closed_endpoint_escape,
        "unsat_zero_backup_staging_escape": unsat_gbak0_escape,
        "sat_valid_handoff_kmin57_crosses_and_kmin56_short": sat_valid_handoff_crosses,
        "unsat_valid_handoff_kmin57_misses": unsat_valid_handoff_misses_kmin,
        "sat_affine_two_rate_active_witness": sat_affine_active_witness,
        "unsat_affine_two_rate_shift_or_floor_breach": unsat_affine_shift_mismatch_or_drop,
        "cex_unshifted_reserve_breaches_floor": cex_unshifted_floor_breach,
    }


def audit_13_delayed_foster_lyapunov_beff_drift() -> Dict[str, Any]:
    """Audit 13 (Theorem 11e): Delayed tau_d > 0 Foster-Lyapunov shift conservation, locked/clamped bounds, & B <= tau_d CEX."""
    tau_d = 2
    B = z3.Q(5, 1)
    B_eff = B - tau_d  # 3
    r = z3.Q(1, 20)
    T = 5

    s = make_solver()
    bc = [z3.Real(f"c13_bc_{t}") for t in range(T + 1)]
    act = [z3.Int(f"c13_act_{t}") for t in range(T)]
    et = [z3.Int(f"c13_et_{t}") for t in range(T)]
    # Initial 2-slot FIFO queue entries (a_m2, e_m2), (a_m1, e_m1)
    a_m2, a_m1 = z3.Ints("c13_am2 c13_am1")
    e_m2, e_m1 = z3.Ints("c13_em2 c13_em1")
    s.add(bc[0] >= 0, bc[0] <= B)
    for a_i, e_i in ((a_m2, e_m2), (a_m1, e_m1)):
        s.add(z3.Or(a_i == 0, a_i == 1), z3.Or(e_i == 0, e_i == 1), e_i <= a_i)

    def _a_at(idx: int) -> Any:
        if idx == -2:
            return a_m2
        if idx == -1:
            return a_m1
        return act[idx]

    def _e_at(idx: int) -> Any:
        if idx == -2:
            return e_m2
        if idx == -1:
            return e_m1
        return et[idx]

    def _min_B(x: Any) -> Any:
        return z3.If(B <= x, B, x)

    pin = []
    Pin = []
    b_true = []
    b_esc = []
    settled = []
    for t in range(T + 1):
        p_t = _a_at(t - 2) + _a_at(t - 1)
        P_t = _e_at(t - 2) + _e_at(t - 1)
        pin.append(p_t)
        Pin.append(P_t)
        b_true.append(bc[t] - z3.ToReal(P_t))
        b_esc.append(bc[t] - z3.ToReal(p_t))
        # Exact lookahead settledBucket over the 2-slot FIFO queue
        s1 = _min_B(bc[t] + r - z3.ToReal(_e_at(t - 2)))
        s2 = _min_B(s1 + r - z3.ToReal(_e_at(t - 1)))
        settled.append(s2)

    for t in range(T):
        s.add(act[t] == z3.If(b_esc[t] > 0, 1, 0))
        s.add(z3.Or(et[t] == 0, et[t] == 1), et[t] <= act[t])
        eo_t = _e_at(t - 2)
        s.add(bc[t + 1] == _min_B(bc[t] + r - z3.ToReal(eo_t)))

    # (1) Per-branch SAT witness: trajectory with BOTH locked tick (b_esc <= 0) and active breach
    s.push()
    s.add(z3.Or([b_esc[t] <= 0 for t in range(T)]), z3.Sum(et) >= 1)
    sat_locked_and_breach = _check(s)
    s.pop()

    # (2) Per-branch SAT witness: clamped active tick (bc[t] + r - eo_t >= B) with active dispatch
    s.push()
    s.add(z3.Or([z3.And(act[t] == 1, bc[t] + r - z3.ToReal(_e_at(t - 2)) >= B) for t in range(T)]))
    sat_clamped_active = _check(s)
    s.pop()

    # (3) UNSAT refutation of ANY violation of Theorem 11e structural & shift-conservation laws:
    #     - settled[t+1] == tokenBucketStep B r settled[t] et[t]
    #     - unclamped tick: b_true[t+1] == b_true[t] + r - et[t]
    #     - locked tick (b_esc[t] <= 0): b_true[t] <= tau_d, settled[t] <= tau_d*(1 + r), settled[t] + r <= B
    #     - clamped tick (bc[t+1] == B): b_true[t+1] >= B_eff
    bad = []
    for t in range(T):
        eo_t = _e_at(t - 2)
        bad.append(settled[t + 1] != _min_B(settled[t] + r - z3.ToReal(et[t])))
        bad.append(z3.And(bc[t] + r - z3.ToReal(eo_t) <= B, b_true[t + 1] != b_true[t] + r - z3.ToReal(et[t])))
        bad.append(z3.And(b_esc[t] <= 0, b_true[t] > tau_d))
        bad.append(z3.And(b_esc[t] <= 0, settled[t] > tau_d * (1 + r)))
        bad.append(z3.And(b_esc[t] <= 0, settled[t] + r > B))
        bad.append(z3.And(bc[t + 1] == B, b_true[t + 1] < B_eff))
    s.push()
    s.add(z3.Or(bad))
    unsat_delayed_fl_laws = _check(s)
    s.pop()

    # (4) Guard removal CEX when B <= tau_d (B = 2, tau_d = 2 => B_eff = 0):
    #     locked tick at bc = B clamps immediately on lockout (zero drift contraction) & B - b_true = 0!
    s_cex = make_solver()
    B_bad = z3.Q(2, 1)
    bc_b = z3.Real("c13x_bc")
    p_b, P_b = z3.Ints("c13x_p c13x_P")
    s_cex.add(bc_b == B_bad, p_b == 2, P_b == 0)
    s_cex.add(bc_b - z3.ToReal(p_b) <= 0)  # locked!
    s_cex.add(bc_b + r > B_bad)            # clamps even during lockout!
    s_cex.add(B_bad - (bc_b - z3.ToReal(P_b)) <= 0)  # zero B_eff margin!
    cex_B_le_tau = _check(s_cex)

    ok = (
        sat_locked_and_breach == "sat"
        and sat_clamped_active == "sat"
        and unsat_delayed_fl_laws == "unsat"
        and cex_B_le_tau == "sat"
    )
    return {
        "passed": ok,
        "sat_locked_and_breach_witness": sat_locked_and_breach,
        "sat_clamped_active_witness": sat_clamped_active,
        "unsat_delayed_fl_shift_and_bounds_violation": unsat_delayed_fl_laws,
        "cex_without_B_gt_tau_clamps_on_lockout": cex_B_le_tau,
    }


def audit_14_distinct_backup_target_and_cert_checker() -> Dict[str, Any]:
    """Audit 14 (Proposition 8d & Theorem 12a): Distinct m_bak / additive backup rate + rational power certificate."""
    # (A) Proposition 8d: distinct m_bak in (h_floor, m_buf] and constant additive rate Delta_bak
    s = make_solver()
    g_act, m_buf, m_bak, B_max, h_fl, Delta_bak, x = z3.Reals(
        "c14_gact c14_mbuf c14_mbak c14_Bmax c14_hfl c14_Delta c14_x"
    )
    s.add(0 < g_act, g_act < 1, B_max >= 0, h_fl < m_bak, m_bak <= m_buf)
    s.add(0 < Delta_bak, Delta_bak < g_act * (m_bak - h_fl))
    g_bak = Delta_bak / (m_bak - h_fl)
    add_step = z3.If(m_bak <= x + Delta_bak, m_bak, x + Delta_bak)
    mult_step = (1 - g_bak) * x + g_bak * m_bak

    s.push()
    s.add(h_fl < x, x < m_bak, m_bak < m_buf)
    sat_prop8d_interior = _check(s)
    s.pop()

    s.push()
    s.add(h_fl <= x, x <= m_bak)
    s.add(
        z3.Or(
            g_bak <= 0,
            g_bak >= g_act,
            add_step < mult_step,
            (1 - g_act) * x + g_act * m_buf - B_max < (1 - g_act) * x + g_act * m_bak - B_max,
        )
    )
    unsat_prop8d_domination = _check(s)
    s.pop()

    # Guard removal CEX: below h_floor (x < h_fl), additive step fails to dominate multiplicative step!
    s.push()
    s.add(x < h_fl, x + Delta_bak < mult_step)
    cex_below_hfloor_fails_additive = _check(s)
    s.pop()

    # (B) Theorem 12a: exact rational power certificate q_lb^den <= kappa^num vs over-optimistic q_bad CEX
    s_cert = make_solver()
    kappa = z3.Q(16, 19)
    q_w5 = z3.Q(75, 76)
    q_w2 = z3.Q(99, 100)
    q_bad = z3.Q(999, 1000)

    s_cert.push()
    s_cert.add(z3.Or(q_w5**40 > kappa**3, q_w2**20 > kappa**1))
    unsat_cert_power_valid = _check(s_cert)
    s_cert.pop()

    s_cert.push()
    s_cert.add(0 < q_bad, q_bad < 1, q_bad**40 > kappa**3)
    cex_overoptimistic_qlb_rejected = _check(s_cert)
    s_cert.pop()

    ok = (
        sat_prop8d_interior == "sat"
        and unsat_prop8d_domination == "unsat"
        and cex_below_hfloor_fails_additive == "sat"
        and unsat_cert_power_valid == "unsat"
        and cex_overoptimistic_qlb_rejected == "sat"
    )
    return {
        "passed": ok,
        "sat_prop8d_distinct_mbak_interior": sat_prop8d_interior,
        "unsat_prop8d_additive_domination_breach": unsat_prop8d_domination,
        "cex_below_hfloor_additive_fails": cex_below_hfloor_fails_additive,
        "unsat_cert_rational_power_valid": unsat_cert_power_valid,
        "cex_overoptimistic_qlb_rejected": cex_overoptimistic_qlb_rejected,
    }


def main(argv: Optional[List[str]] = None) -> int:
    global _SMT2_RECORDS, _SMT2_CURRENT_AUDIT, _SMT2_QUERY_IDX
    parser = argparse.ArgumentParser(description="SelfBoundingACICBF dual-query Z3 SMT cross-check suite.")
    parser.add_argument("--no-write", action="store_true", help="Do not write JSON report to disk (read-only mount safe).")
    parser.add_argument("--output", type=Path, default=None, help="Custom output JSON path (ignored when --no-write is set).")
    parser.add_argument("--write-on-fail", action="store_true", help="Allow overwriting report even if all_passed is False.")
    parser.add_argument(
        "--emit-smt2",
        type=Path,
        default=None,
        help="Optional directory to write deterministic UTF-8 LF .smt2 query files.",
    )
    args = parser.parse_args(argv)

    audit_specs = [
        ("1_two_rate_deficit_sign_guard", audit_1_two_rate_step_and_sign_guard),
        ("2_prop8c_damped_recharge_guard", audit_2_prop8c_damped_guard),
        ("3_pathwise_token_conservation", audit_3_pathwise_conservation),
        ("4_raw_delay_tight_suffix_and_dwell", audit_4_raw_delay_tight_suffix_and_dwell),
        ("5_credit_escrow_guard_and_delay_free_dwell", audit_5_credit_escrow_guard_and_delay_free_dwell),
        ("6_ack_tracked_variable_delay_and_v1_reserve_floor", audit_6_ack_tracked_variable_delay_and_v1_reserve_floor),
        ("7_two_rate_rounding_and_bonferroni", audit_7_two_rate_rounding_and_bonferroni),
        ("8_pre_and_post_clamp_rounding_and_dwell", audit_8_pre_and_post_clamp_rounding_and_dwell),
        ("9_flushed_entry_guard_three_mode_safety", audit_9_flushed_entry_guard_three_mode_safety),
        ("10_coupled_delay_rounding_escrow_and_cex", audit_10_coupled_delay_rounding_escrow_and_cex),
        ("11_outbound_actuation_lag_reserve_shift", audit_11_outbound_actuation_lag_reserve_shift),
        ("12_perturbed_staging_escape_and_deadlock", audit_12_perturbed_staging_escape_and_deadlock),
        ("13_delayed_foster_lyapunov_beff_drift", audit_13_delayed_foster_lyapunov_beff_drift),
        ("14_distinct_backup_target_and_cert_checker", audit_14_distinct_backup_target_and_cert_checker),
    ]

    audits_out: Dict[str, Any] = {}
    smt2_records: Optional[List[Tuple[str, int, str]]] = [] if args.emit_smt2 is not None else None
    _SMT2_RECORDS = smt2_records
    try:
        for audit_key, audit_fn in audit_specs:
            _SMT2_CURRENT_AUDIT = audit_key
            _SMT2_QUERY_IDX = 0
            audits_out[audit_key] = audit_fn()
    finally:
        _SMT2_RECORDS = None
        _SMT2_CURRENT_AUDIT = "audit"
        _SMT2_QUERY_IDX = 0

    if args.emit_smt2 is not None and smt2_records is not None:
        args.emit_smt2.mkdir(parents=True, exist_ok=True)
        for audit_key, idx, smt2_text in smt2_records:
            _atomic_write_lf(args.emit_smt2 / f"{audit_key}_{idx:02d}.smt2", smt2_text)

    report = {
        "suite": "SelfBoundingACICBF_Z3_DualQuery_Crosscheck_v5",
        "z3_version": z3.get_version_string(),
        "audits": audits_out,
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
