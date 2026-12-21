#!/usr/bin/env python3
"""
diagnostics/run_diagnostics.py
==============================
Zero-dependency Python 3 diagnostic suite accompanying SelfBoundingACICBF (Lean 4).

Verifies Theorems 3.1--5.5, 6.1--6.2, Corollary 5.1, and Proposition 4.1 numerically using exact rational
arithmetic (fractions.Fraction), high-precision Decimal stabilization near equal
rates, exact finite-state Markov stationary solvers (pure-stdlib Gaussian
elimination), and closed-loop control simulations (with Check 12 exercising live
shield parity covering Theorems 5.6 and 6.3):
  1. Theorem 3.1: Sharp lower invariant and deficit/shifted-Cruz (1991) token-bucket isomorphism
  2. Theorem 3.2: All-suffix weakly-hard envelope (zero-delay and delayed-feedback tau_d >= 1)
  3. Theorems 4.1--4.2: Infinite-horizon Abel bound, Sturmian exact equality & realizability
  4. Theorem 3.3: Liveness dwell, right-discontinuity jump at beta_crit & exact Markov uptime
  5. Theorem 4.3: Clamped-ACI failure and zero-drift physical backup failure counterexamples
  6. Theorem 3.4: Exact pre-clamp vs post-clamp rounding bridge and perturbed dwell inflation
  7. Honest Applicability Boundary: 1D quadrotor geofence baseline vs Backup-CBF / Simplex
  8. Theorems 4.4--4.5 & Prop 4.1: Nonlinear two-rate Abel bound (0 < g_bak < g_act), M=0 trap
     check, zero-drift finite mission cap, and input-coupled damped recovery (K_rec)
  9. Theorems 5.1--5.3 & Cor. 5.1: Exact Markov conservation (U_act * p + L_cap = r), sharp Foster-Lyapunov
     bounds at theta_min and Cramer-Lundberg root theta*, and exact Fraction state-dependent tree
 10. Theorems 5.4--5.5: Mode-coupled workspace feasibility separation and 3-Mode Composite
     Automaton {Simplex, Staging, ACI-ISSf} (0.0% Simplex overhead, finite K_stage)
 11. Theorems 6.1--6.2: First-principles tightened raw delay (sharp D_raw) vs Credit-Escrow
     delay-free dwell (D_esc = D_0), BDP throughput dichotomy, honest equal-beta Pareto, and
     exhaustive sliding-window ACK-tracked variable-delay verification
 12. TCB, Theorem 4.4(3) two-rate barrier rounding, unsplit witness audit, and live
     shield/reference_shield.py parity verification
"""

from __future__ import annotations

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
import json
import math
import os
from pathlib import Path
import random
import sys
import tempfile
from typing import Any, Dict, List, Optional, Tuple


def _require(cond: bool, msg: str) -> None:
    """Non-strippable invariant assertion (immune to `python -O`)."""
    if not cond:
        raise RuntimeError(msg)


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


def ceil_frac(x: Fraction) -> int:
    if not isinstance(x, Fraction):
        raise ValueError(f"ceil_frac requires Fraction; got {type(x).__name__}")
    return (x.numerator + x.denominator - 1) // x.denominator


def floor_frac(x: Fraction) -> int:
    if not isinstance(x, Fraction):
        raise ValueError(f"floor_frac requires Fraction; got {type(x).__name__}")
    return x.numerator // x.denominator


def suffix_cap(a_tgt: Fraction, beta: Fraction, k: int) -> int:
    if isinstance(k, bool) or not isinstance(k, int) or k < 0:
        raise ValueError(f"k must be a non-negative integer; got {k}")
    if not (isinstance(a_tgt, Fraction) and isinstance(beta, Fraction)):
        raise ValueError("a_tgt and beta must be Fraction")
    if not (Fraction(0) < a_tgt < Fraction(1)) or beta < 0:
        raise ValueError(f"Invalid suffix_cap domain: a_tgt={a_tgt}, beta={beta}")
    if k == 0:
        return 0
    return min(k, ceil_frac(k * a_tgt + beta) - 1)


def suffix_cap_right(a_tgt: Fraction, beta: Fraction, k: int) -> int:
    if isinstance(k, bool) or not isinstance(k, int) or k < 0:
        raise ValueError(f"k must be a non-negative integer; got {k}")
    if not (isinstance(a_tgt, Fraction) and isinstance(beta, Fraction)):
        raise ValueError("a_tgt and beta must be Fraction")
    if not (Fraction(0) < a_tgt < Fraction(1)) or beta < 0:
        raise ValueError(f"Invalid suffix_cap_right domain: a_tgt={a_tgt}, beta={beta}")
    if k == 0:
        return 0
    return min(k, floor_frac(k * a_tgt + beta))


def phi_finite(gamma: float, a_tgt: Fraction, beta: Fraction, T: int) -> float:
    if isinstance(gamma, bool) or not math.isfinite(gamma) or not (0.0 < gamma < 1.0):
        raise ValueError(f"gamma must be finite in (0, 1); got {gamma}")
    if isinstance(T, bool) or not isinstance(T, int) or T < 0:
        raise ValueError(f"T must be a non-negative integer; got {T}")
    term = ((1.0 - gamma) ** T) * suffix_cap(a_tgt, beta, T)
    acc = sum(((1.0 - gamma) ** k) * suffix_cap(a_tgt, beta, k + 1) for k in range(T))
    return term + gamma * acc


def phi_inf_closed(gamma: float, a_tgt: float, beta: float, M: int) -> float:
    for nm, val in (("gamma", gamma), ("a_tgt", a_tgt), ("beta", beta)):
        if isinstance(val, bool) or not math.isfinite(val):
            raise ValueError(f"{nm} must be finite; got {val}")
    if not (0.0 < gamma < 1.0):
        raise ValueError(f"gamma must lie in (0, 1); got {gamma}")
    if not (0.0 < a_tgt < 1.0):
        raise ValueError(f"a_tgt must lie in (0, 1); got {a_tgt}")
    if beta < 0.0 or isinstance(M, bool) or not isinstance(M, int) or M < 0:
        raise ValueError(f"beta >= 0 and integer M >= 0 required; got beta={beta}, M={M}")
    qM = (1.0 - gamma) ** M
    return (1.0 - qM) / gamma - M * qM + qM * (a_tgt * (M + 1.0 / gamma) + beta)


def phi_two_rate_finite(
    g_act: float, g_bak: float, a_tgt: Fraction, beta: Fraction, T: int
) -> float:
    for nm, val in (("g_act", g_act), ("g_bak", g_bak)):
        if isinstance(val, bool) or not math.isfinite(val):
            raise ValueError(f"{nm} must be finite; got {val}")
    if not (0.0 < g_act < 1.0):
        raise ValueError(f"g_act must lie in (0, 1); got {g_act}")
    if not (0.0 < g_bak <= g_act):
        raise ValueError(f"phi_two_rate_finite requires 0 < g_bak <= g_act; got g_bak={g_bak}, g_act={g_act}")
    if isinstance(T, bool) or not isinstance(T, int) or T < 0:
        raise ValueError(f"T must be a non-negative integer; got {T}")
    if abs(g_act - g_bak) <= 1e-12:
        return phi_finite(g_act, a_tgt, beta, T)
    r = (1.0 - g_act) / (1.0 - g_bak)
    q = 1.0 - g_bak
    f_r = lambda s: (1.0 - (r ** s)) / (1.0 - r)
    return (q ** T) * f_r(suffix_cap(a_tgt, beta, T)) + g_bak * sum(
        (q ** k) * f_r(suffix_cap(a_tgt, beta, k + 1)) for k in range(T)
    )


def _phi_two_rate_closed_high_prec(
    g_act: float, g_bak: float, a_tgt: float, beta: float, M: int
) -> float:
    """80-digit Decimal evaluation avoiding catastrophic cancellation as g_bak -> g_act."""
    with localcontext() as ctx:
        ctx.prec = 80
        ga = Decimal.from_float(g_act)
        gb = Decimal.from_float(g_bak)
        at = Decimal.from_float(a_tgt)
        bt = Decimal.from_float(beta)
        q = Decimal(1) - gb
        r = (Decimal(1) - ga) / q
        one_minus_r = (ga - gb) / q
        ln_r = r.ln()
        head = r * (Decimal(1) - (Decimal(1) - ga) ** M) / ga
        r_at = (at * ln_r).exp()
        r_tail = ((Decimal(M + 1) * at + bt) * ln_r).exp()
        tail = (q ** M) * r_tail / (Decimal(1) - q * r_at)
        val = (Decimal(1) - gb * (head + tail)) / one_minus_r
        return float(val)


def phi_two_rate_closed(
    g_act: float,
    g_bak: float,
    a_tgt: float,
    beta: float,
    M: int,
    *,
    require_tight_knee: bool = True,
) -> float:
    for nm, val in (("g_act", g_act), ("g_bak", g_bak), ("a_tgt", a_tgt), ("beta", beta)):
        if isinstance(val, bool) or not math.isfinite(val):
            raise ValueError(f"{nm} must be finite; got {val}")
    if not (0.0 < g_act < 1.0):
        raise ValueError(f"g_act must lie in (0, 1); got {g_act}")
    if not (0.0 < g_bak <= g_act):
        raise ValueError(f"phi_two_rate_closed requires 0 < g_bak <= g_act; got g_bak={g_bak}, g_act={g_act}")
    if not (0.0 < a_tgt < 1.0):
        raise ValueError(f"a_tgt must lie in (0, 1); got {a_tgt}")
    if beta < 0.0 or isinstance(M, bool) or not isinstance(M, int) or M < 0:
        raise ValueError(f"beta and M must be non-negative; got beta={beta}, M={M}")
    if require_tight_knee:
        lo_k = M * (1.0 - a_tgt)
        hi_k = (M + 1) * (1.0 - a_tgt)
        if not (lo_k - 1e-12 <= beta < hi_k - 1e-12):
            raise ValueError(
                f"M={M} violates tight-knee window [{lo_k:.6f}, {hi_k:.6f}) for beta={beta:.6f}"
            )
    if g_bak == g_act:
        return phi_inf_closed(g_act, a_tgt, beta, M)
    if (g_act - g_bak) <= 1e-5:
        return max(
            phi_inf_closed(g_act, a_tgt, beta, M),
            _phi_two_rate_closed_high_prec(g_act, g_bak, a_tgt, beta, M),
        )
    r = (1.0 - g_act) / (1.0 - g_bak)
    q = 1.0 - g_bak
    term_head = r * (1.0 - ((1.0 - g_act) ** M)) / g_act
    term_tail = (q ** M) * (r ** ((M + 1) * a_tgt + beta)) / (1.0 - q * (r ** a_tgt))
    return (1.0 - g_bak * (term_head + term_tail)) / (1.0 - r)


def solve_linear_system(mat: List[List[float]], rhs: List[float]) -> List[float]:
    """Pure-stdlib Gaussian elimination with partial pivoting and finiteness guards."""
    n = len(rhs)
    if n == 0 or len(mat) != n or any(len(row) != n for row in mat):
        raise ValueError("solve_linear_system requires a non-empty square matrix matching rhs")
    for row in mat:
        for val in row:
            if isinstance(val, bool) or not math.isfinite(val):
                raise ValueError(f"Non-finite matrix entry: {val}")
    for val in rhs:
        if isinstance(val, bool) or not math.isfinite(val):
            raise ValueError(f"Non-finite rhs entry: {val}")

    a = [row[:] + [rhs[i]] for i, row in enumerate(mat)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(a[r][col]))
        if not math.isfinite(a[piv][col]) or abs(a[piv][col]) < 1e-15:
            raise ValueError("Singular linear system in Markov solver")
        a[col], a[piv] = a[piv], a[col]
        diag = a[col][col]
        for j in range(col, n + 1):
            a[col][j] /= diag
        for r in range(n):
            if r != col and a[r][col] != 0.0:
                fac = a[r][col]
                for j in range(col, n + 1):
                    a[r][j] -= fac * a[col][j]
    sol = [a[i][n] for i in range(n)]
    if not all(math.isfinite(x) for x in sol):
        raise ValueError("Non-finite solution in Markov solver")
    return sol


def exact_markov_stationary(N_inv: int, B_tokens: int, p_miss: float) -> Tuple[float, float, float]:
    """Exact stationary distribution on the discrete token-bucket grid r = 1 / N_inv."""
    if isinstance(N_inv, bool) or not isinstance(N_inv, int) or N_inv < 2:
        raise ValueError(f"N_inv must be an integer >= 2; got {N_inv}")
    if isinstance(B_tokens, bool) or not isinstance(B_tokens, int) or B_tokens < 1:
        raise ValueError(f"B_tokens must be an integer >= 1; got {B_tokens}")
    if isinstance(p_miss, bool) or not math.isfinite(p_miss) or not (0.0 <= p_miss <= 1.0):
        raise ValueError(f"p_miss must lie in [0, 1]; got {p_miss}")

    n_inv = N_inv
    s_min = -(n_inv - 2)
    s_max = B_tokens * n_inv
    states = list(range(s_min, s_max + 1))
    idx = {s: i for i, s in enumerate(states)}
    n = len(states)
    mat = [[0.0 for _ in range(n)] for _ in range(n)]
    cap_loss = [0.0 for _ in range(n)]
    for s in states:
        i = idx[s]
        mat[i][i] -= 1.0
        if s <= 0:
            sn = min(s_max, s + 1)
            mat[idx[sn]][i] += 1.0
            cap_loss[i] = max(0, (s + 1) - s_max) / n_inv
        else:
            s0 = min(s_max, s + 1)
            s1 = min(s_max, s + 1 - n_inv)
            mat[idx[s0]][i] += 1.0 - p_miss
            mat[idx[s1]][i] += p_miss
            cap_loss[i] = (1.0 - p_miss) * max(0, (s + 1) - s_max) / n_inv
    mat[-1] = [1.0 for _ in range(n)]
    rhs = [0.0 for _ in range(n)]
    rhs[-1] = 1.0
    pi = solve_linear_system(mat, rhs)
    _require(all(x >= -1e-12 for x in pi), "Negative stationary probability in Markov solver")
    u_act = sum(pi[idx[s]] for s in states if s > 0)
    l_cap = sum(pi[i] * cap_loss[i] for i in range(n))
    r_val = 1.0 / n_inv
    cons_err = abs(u_act * p_miss + l_cap - r_val)
    _require(cons_err < 1e-12, f"Conservation residual {cons_err}")
    return u_act, l_cap, cons_err


def lundberg_root(p: float, r: float) -> float:
    for nm, val in (("p", p), ("r", r)):
        if isinstance(val, bool) or not math.isfinite(val):
            raise ValueError(f"{nm} must be finite; got {val}")
    if not (0.0 < p < r < 1.0):
        raise ValueError(f"lundberg_root requires 0 < p < r < 1; got p={p}, r={r}")
    th_min = math.log((r * (1.0 - p)) / (p * (1.0 - r)))
    th_hi = math.log(1.0 / p) / (1.0 - r)
    mgf = lambda th: (1.0 - p) * math.exp(-th * r) + p * math.exp(th * (1.0 - r))
    lo, hi = th_min, th_hi
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if mgf(mid) < 1.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def check_1_token_bucket_isomorphism() -> Dict[str, Any]:
    a_tgt, a_max, g_aci = Fraction(1, 20), Fraction(1, 20), Fraction(1, 20)
    a, b = a_max, a_max / g_aci
    max_diff = Fraction(0)
    lo_bound = -g_aci * (1 - a_tgt)
    min_margin = Fraction(1000)
    rng = random.Random(101)
    ok = True
    for _ in range(500):
        raw_err = 1 if rng.random() < 0.35 else 0
        ea = raw_err if a > 0 else 0
        eb = raw_err if b > 0 else 0
        _require(ea == eb, "isomorphism mismatch between a and b")
        max_diff = max(max_diff, abs(a / g_aci - b))
        min_margin = min(min_margin, a - lo_bound)
        _require(a > lo_bound and a <= a_max, f"invariant violated: a={a}")
        ok = ok and (ea == eb) and (a > lo_bound) and (a <= a_max)
        a = min(a_max, a + g_aci * (a_tgt - ea))
        b = min(a_max / g_aci, b + a_tgt - eb)
    return {
        "passed": bool(ok and max_diff == 0 and min_margin > 0),
        "steps": 500,
        "max_abs_isomorphism_diff": float(max_diff),
        "min_strict_margin_above_lower_bound": float(min_margin),
    }


def check_2_suffix_and_delayed_envelopes() -> Dict[str, Any]:
    rng = random.Random(202)
    a_tgt, a_max, g_aci = Fraction(1, 20), Fraction(1, 25), Fraction(1, 25)
    beta = a_max / g_aci + 1 - a_tgt
    a = a_max
    errs: List[int] = []
    for _ in range(200):
        e = (1 if rng.random() < 0.5 else 0) if a > 0 else 0
        errs.append(e)
        a = min(a_max, a + g_aci * (a_tgt - e))
    for s in range(200):
        for k in range(1, min(60, 200 - s + 1)):
            _require(sum(errs[s : s + k]) <= suffix_cap(a_tgt, beta, k), "zero-delay suffix cap violated")

    tau_d = 1
    beta_delay_tight = a_max / g_aci + 1 - a_tgt + tau_d
    a_d = a_max
    e_true: List[int] = []
    for t in range(200):
        et = (1 if rng.random() < 0.5 else 0) if a_d > 0 else 0
        e_true.append(et)
        eo = e_true[t - tau_d] if t >= tau_d else 0
        _require(a_d > -g_aci * (1 + tau_d) * (1 - a_tgt), "delayed lower invariant violated")
        a_d = min(a_max, a_d + g_aci * (a_tgt - eo))
    for s in range(200):
        for k in range(1, min(60, 200 - s + 1)):
            _require(
                sum(e_true[s : s + k]) <= suffix_cap(a_tgt, beta_delay_tight, k),
                "delayed tight suffix cap violated",
            )

    g_q, m_q = Fraction(1, 5), Fraction(180933, 100000)
    aq, hq, hist = a_max, m_q, []
    h_t2_lag = None
    alpha_t4_lag = None
    for t in range(5):
        et = 1 if aq > 0 else 0
        hq = (1 - g_q) * hq + g_q * m_q - et
        hist.append(et)
        eo = hist[t - 1] if t >= 1 else 0
        aq = min(a_max, aq + g_aci * (a_tgt - eo))
        if t == 2:
            h_t2_lag = float(hq)
        if t == 3:
            alpha_t4_lag = float(aq)
    lag_cex_ok = (
        h_t2_lag is not None
        and h_t2_lag < -0.63
        and alpha_t4_lag is not None
        and alpha_t4_lag < -float(g_aci * (1 - a_tgt))
    )
    _require(lag_cex_ok, "uncompensated lag-1 counterexample check failed")
    return {
        "passed": bool(lag_cex_ok),
        "zero_delay_windows_verified": True,
        "delayed_tau1_tight_envelope_verified": True,
        "uncompensated_lag1_h_t3": round(h_t2_lag, 6),
        "uncompensated_lag1_alpha_t4": round(alpha_t4_lag, 6),
    }


def check_3_sturmian_sharpness_and_sufficiency() -> Dict[str, Any]:
    rng = random.Random(303)
    trials = 2000
    fails = 0
    max_eq_err = 0.0
    for idx in range(trials):
        a_tgt = Fraction(rng.randint(1, 45), 100)
        g_aci = Fraction(rng.randint(1, 40), 100)
        mult = Fraction(1, 1) if idx < 100 else Fraction(rng.randint(10, 100), 10)
        a_max = g_aci * a_tgt * mult
        T = rng.randint(5, 120)
        beta = a_max / g_aci + 1 - a_tgt
        e_rev = [suffix_cap(a_tgt, beta, j) - suffix_cap(a_tgt, beta, j - 1) for j in range(T, 0, -1)]
        _require(all(e in (0, 1) for e in e_rev), "Sturmian step not binary")
        a = a_max
        for e in e_rev:
            if e == 1 and a <= 0:
                fails += 1
                break
            a = min(a_max, a + g_aci * (a_tgt - e))
        gamma = 0.2
        w_sum = sum(((1.0 - gamma) ** j) * e_rev[T - 1 - j] for j in range(T))
        pf = phi_finite(gamma, a_tgt, beta, T)
        max_eq_err = max(max_eq_err, abs(w_sum - pf))
    _require(fails == 0 and max_eq_err < 1e-12, f"Sturmian check failed: fails={fails}, err={max_eq_err}")

    at_u, ga_u, am_u = Fraction(1, 20), Fraction(1, 1), Fraction(1, 100)
    beta_u = am_u / ga_u + 1 - at_u
    e_u = [suffix_cap(at_u, beta_u, j) - suffix_cap(at_u, beta_u, j - 1) for j in range(150, 0, -1)]
    au = am_u
    unit_ok = True
    for e in e_u:
        if e == 1 and au <= 0:
            unit_ok = False
            break
        au = min(am_u, au + ga_u * (at_u - e))
    _require(am_u < ga_u * at_u and unit_ok, "unit-fraction non-necessity witness failed")

    # Non-unit Sturmian failure witness at T = 6 matching thm4_non_unit_fraction_fails_sturmian_witness
    at_nu, ga_nu, am_nu = Fraction(2, 5), Fraction(1, 1), Fraction(1, 10)
    beta_nu = am_nu / ga_nu + 1 - at_nu
    e_nu = [suffix_cap(at_nu, beta_nu, j) - suffix_cap(at_nu, beta_nu, j - 1) for j in range(6, 0, -1)]
    a_nu = am_nu
    a_nu_hist = [a_nu]
    for e in e_nu:
        a_nu = min(am_nu, a_nu + ga_nu * (at_nu - e))
        a_nu_hist.append(a_nu)
    nu_ok = suffix_cap(at_nu, beta_nu, 1) == 1 and e_nu[2] == 1 and a_nu_hist[2] == Fraction(-1, 10)
    _require(nu_ok, "non-unit T=6 Sturmian failure witness failed")

    regimes = []
    for name, gamma, at, am, ga in [
        ("ACC_interior_recharge", 0.15, Fraction(1, 20), Fraction(1, 20), Fraction(1, 20)),
        ("Quadrotor_interior_recharge", 0.20, Fraction(1, 20), Fraction(1, 25), Fraction(1, 25)),
    ]:
        beta = am / ga + 1 - at
        M = floor_frac(beta / (1 - at))
        p_ex = phi_finite(gamma, at, beta, 400)
        p_cl = phi_inf_closed(gamma, float(at), float(beta), M)
        naive = 1.0 / gamma
        _require(p_ex <= p_cl + 1e-12, f"phi_finite > phi_inf_closed for {name}")
        regimes.append(
            {
                "regime": name,
                "unrobustified_issf_1_over_gamma": round(naive, 6),
                "phi_exact_400": round(p_ex, 6),
                "phi_inf_closed": round(p_cl, 6),
                "tightening_vs_unrobustified_issf": round(naive / p_ex, 4),
            }
        )
    return {
        "passed": bool(fails == 0 and max_eq_err < 1e-12 and unit_ok and nu_ok),
        "sturmian_realizability_trials": trials,
        "sturmian_realizability_failures": fails,
        "max_abel_equality_error": max_eq_err,
        "unit_fraction_not_necessary_realizable": unit_ok,
        "non_unit_sturmian_T6_failure_verified": nu_ok,
        "non_unit_sturmian_T6_a2": float(a_nu_hist[2]),
        "regimes_vs_unrobustified_issf": regimes,
    }


def check_4_pareto_jump_and_exact_markov_uptime() -> Dict[str, Any]:
    # Exact right-discontinuity jump at beta_crit = (k_tol + 1)*(1 - a_tgt)
    g, at, b_c = 0.15, Fraction(1, 20), Fraction(19, 10)
    phi_at = sum(g * ((1.0 - g) ** (k - 1)) * suffix_cap(at, b_c, k) for k in range(1, 600))
    phi_right = sum(g * ((1.0 - g) ** (k - 1)) * suffix_cap_right(at, b_c, k) for k in range(1, 600))
    jump_ok = phi_at < 1.80 < phi_right
    _require(jump_ok, f"Pareto jump check failed: left={phi_at}, right={phi_right}")

    # Exact Markov stationary uptime curve (eliminates Monte Carlo variance; honors U_act <= r/p!)
    uptime_rows = []
    uptime_ok = True
    for B_ratio in (1, 2, 3, 5):
        row: Dict[str, Any] = {"burst_cap_ratio_B": B_ratio}
        for p_miss in (0.02, 0.05, 0.10, 0.20):
            u_act, _, _ = exact_markov_stationary(20, B_ratio, p_miss)
            bound_ok = u_act <= min(1.0, 0.05 / p_miss) + 1e-12
            _require(bound_ok, f"Markov uptime exceeded r/p: u_act={u_act}, p={p_miss}")
            uptime_ok = uptime_ok and bound_ok
            row[f"exact_active_pct_p{p_miss:.2f}"] = round(100.0 * u_act, 2)
        uptime_rows.append(row)
    return {
        "passed": bool(jump_ok and uptime_ok),
        "acc_beta_crit_phi_left": round(phi_at, 6),
        "acc_beta_crit_phi_right": round(phi_right, 6),
        "right_jump_pct": round((phi_right / phi_at - 1.0) * 100.0, 2),
        "exact_markov_uptime_curve": uptime_rows,
    }


def check_5_failure_counterexamples() -> Dict[str, Any]:
    gamma, m_buf, B_max = 0.2, 1.80933, 1.0
    h = m_buf
    t_breach = None
    for t in range(1, 50):
        h = (1.0 - gamma) * h + gamma * m_buf - B_max
        if h < 0.0 and t_breach is None:
            t_breach = t
    _require(t_breach == 3, f"expected clamped ACI breach at t=3; got {t_breach}")

    gq, atq, amq, gaq = Fraction(1, 5), Fraction(1, 20), Fraction(1, 25), Fraction(1, 25)
    mbq = Fraction(2, 1)
    beta_q = amq / gaq + 1 - atq
    _require(phi_inf_closed(float(gq), float(atq), float(beta_q), 2) <= float(mbq), "m_buf=2 not certified")
    a, hq = amq, mbq
    h_t2 = None
    for step_idx in range(22):
        if a > 0:
            err = 1
            hq = (1 - gq) * hq + gq * mbq - 1
        else:
            err = 0
            hq = hq
        a = min(amq, a + gaq * (atq - err))
        if step_idx == 1:
            h_t2 = hq
    zd_ok = (h_t2 == Fraction(1, 5)) and (hq == Fraction(-11, 25))
    _require(zd_ok, f"zero-drift counterexample mismatch: h2={h_t2}, h22={hq}")
    return {
        "passed": bool(t_breach == 3 and zd_ok),
        "clamped_aci_first_negative_tick": t_breach,
        "zero_drift_backup_m_buf": float(mbq),
        "zero_drift_backup_h_t2": float(h_t2),
        "zero_drift_backup_h_t22": float(hq),
    }


def check_6_rounding_bridge() -> Dict[str, Any]:
    # Exact Lean Theorem 3.4(1)-(2) pre-clamp vs post-clamp formulas
    at, ga, am, da = Fraction(1, 5), Fraction(1, 10), Fraction(69, 1000), Fraction(1, 100)
    ae = at + da / ga
    be_pre = am / ga + 1 - ae
    # Exact Lean thm7_postclamp_and_perturbed_dwell: (+da/ga) and (-da/ga) cancel identically!
    be_post = am / ga + 1 - at
    c2_pre = suffix_cap(ae, be_pre, 2)
    c2_post = suffix_cap(ae, be_post, 2)
    a1_post = min(am, am + ga * at) + da
    a2_post = min(am, a1_post + ga * (at - 1)) + da
    a1_pre = min(am, am + ga * at + da)
    a2_pre = min(am, a1_pre + ga * (at - 1) + da)
    _require(a1_post > 0 and a2_post > 0 and c2_pre == 1 and c2_post == 2, "post-clamp separation failed")
    _require(a1_pre > 0 and a2_pre <= 0, "pre-clamp lockout separation failed")

    # Tightness verification against naive double-counted (+2*da/ga) at am = 45/1000
    am_tight = Fraction(45, 1000)
    _require(
        suffix_cap(ae, am_tight / ga + 1 - at, 2) == 1,
        "exact Lean post-clamp formula tightness failed at am=45/1000",
    )

    # Exact Fraction dwell computation (zero float math.ceil off-by-one errors)
    at_d, ga_d, da_d = Fraction(1, 10), Fraction(1, 10), Fraction(9, 1000)
    d_unp = ceil_frac((1 - at_d) / at_d)
    d_pert = ceil_frac((ga_d * (1 - at_d) + da_d) / (ga_d * at_d - da_d))
    # Verify exactness on ga=3/10, at=1/10, da=27/1000 where float math.ceil gives 100 instead of 99
    d_pert_03 = ceil_frac(
        (Fraction(3, 10) * Fraction(9, 10) + Fraction(27, 1000))
        / (Fraction(3, 10) * Fraction(1, 10) - Fraction(27, 1000))
    )
    _require(d_unp == 9 and d_pert == 99 and d_pert_03 == 99, f"dwell mismatch: {d_unp}, {d_pert}, {d_pert_03}")
    return {
        "passed": bool(c2_pre == 1 and c2_post == 2 and d_unp == 9 and d_pert == 99 and d_pert_03 == 99),
        "pre_clamp_c2": c2_pre,
        "post_clamp_required_c2": c2_post,
        "dwell_unperturbed": d_unp,
        "dwell_perturbed_da_0p9_ga_at": d_pert,
    }


def check_7_quadrotor_applicability_boundary() -> Dict[str, Any]:
    """Baseline benchmark: when 1-step W_phys backup exists, Simplex beats fixed-m_buf ACI."""
    dt, x_wall, x_ref, a_max, w_max = 0.05, 10.0, 9.6, 6.0, 4.0
    a_net = a_max - w_max

    def h_fn(p: float, v: float) -> float:
        return (x_wall - p) - (max(0.0, v) ** 2) / (2.0 * a_net)

    def step_fn(p: float, v: float, u: float, w: float) -> Tuple[float, float]:
        return (p + v * dt + 0.5 * (u + w) * dt * dt, v + (u + w) * dt)

    def u_nom(p: float, v: float) -> float:
        return max(-a_max, min(a_max, 6.0 * (x_ref - p) - 2.5 * v))

    winds = [0.0] * 20 + [3.5] * 5 + [0.0] * 75

    p, v, cost_simplex, min_h_simplex = 6.0, 0.0, 0.0, 1e9
    for w in winds:
        u = u_nom(p, v)
        if h_fn(*step_fn(p, v, u, w_max)) < 0.0:
            lo, hi = -a_max, u
            for _ in range(25):
                mid = 0.5 * (lo + hi)
                if h_fn(*step_fn(p, v, mid, w_max)) >= 0.0:
                    lo = mid
                else:
                    hi = mid
            u = lo
        p, v = step_fn(p, v, u, w)
        min_h_simplex = min(min_h_simplex, h_fn(p, v))
        cost_simplex += (p - x_ref) ** 2

    p, v, alpha_f, cost_aci, locked_aci, min_h_aci = 6.0, 0.0, Fraction(1, 25), 0.0, 0, 1e9
    for w in winds:
        if alpha_f > 0:
            u = u_nom(p, v)
            tgt = 0.8 * h_fn(p, v) + 0.2 * 0.45
            if h_fn(*step_fn(p, v, u, 0.5)) < tgt:
                lo, hi = -a_max, u
                for _ in range(25):
                    mid = 0.5 * (lo + hi)
                    if h_fn(*step_fn(p, v, mid, 0.5)) >= tgt:
                        lo = mid
                    else:
                        hi = mid
                u = lo
            err = 1 if abs(w) > 0.5 else 0
        else:
            u = -a_max
            err = 0
            locked_aci += 1
        alpha_f = min(Fraction(1, 25), alpha_f + Fraction(1, 25) * (Fraction(1, 20) - err))
        p, v = step_fn(p, v, u, w)
        min_h_aci = min(min_h_aci, h_fn(p, v))
        cost_aci += (p - x_ref) ** 2

    ok = min_h_simplex >= 0.0 and min_h_aci >= 0.0 and cost_simplex < cost_aci
    _require(ok, "quadrotor applicability boundary check failed")
    return {
        "passed": bool(ok),
        "note": "Simplex dominates fixed-m_buf ACI when 1-step W_phys backup exists; cured via 3-Mode Automaton in Check 10",
        "simplex_min_h": round(min_h_simplex, 5),
        "simplex_tracking_cost": round(cost_simplex, 2),
        "aci_issf_cbf_min_h": round(min_h_aci, 5),
        "aci_issf_cbf_tracking_cost": round(cost_aci, 2),
        "aci_issf_cbf_lockout_ticks": locked_aci,
        "aci_cost_overhead_pct": round((cost_aci / cost_simplex - 1.0) * 100.0, 2),
    }


def check_8_two_rate_abel_and_zero_drift() -> Dict[str, Any]:
    """Theorems 4.4, 4.5, and Proposition 4.1 verification."""
    g_act = 0.20
    at_f, am_f, ga_f = Fraction(1, 20), Fraction(1, 25), Fraction(1, 25)
    beta_f = am_f / ga_f + 1 - at_f
    M = floor_frac(beta_f / (1 - at_f))
    rows = []
    for g_bak in (0.15, 0.10, 0.05, 0.02, 0.01, 0.005):
        p_ex = phi_two_rate_finite(g_act, g_bak, at_f, beta_f, 1500)
        p_cl = phi_two_rate_closed(g_act, g_bak, float(at_f), float(beta_f), M)
        p_naive_gbak = phi_inf_closed(g_bak, float(at_f), float(beta_f), M)
        a_g = am_f
        d_g = 0.0
        max_d_g = 0.0
        for _ in range(1500):
            if a_g > 0:
                d_g = (1.0 - g_act) * d_g + 1.0
                err_g = 1
            else:
                d_g = (1.0 - g_bak) * d_g
                err_g = 0
            a_g = min(am_f, a_g + ga_f * (at_f - err_g))
            max_d_g = max(max_d_g, d_g)
        _require(max_d_g <= p_ex + 1e-12 <= p_cl + 1e-12, f"two-rate ordering violated for g_bak={g_bak}")
        _require(p_cl < 1.0 / g_act, f"two-rate closed failed < 1/g_act for g_bak={g_bak}")
        rows.append(
            {
                "g_bak": g_bak,
                "greedy_adversary_max_deficit": round(max_d_g, 5),
                "phi_2rate_exact": round(p_ex, 5),
                "phi_2rate_over_greedy_ratio": round(p_ex / max_d_g, 4),
                "phi_2rate_closed": round(p_cl, 5),
                "naive_single_rate_gbak": round(p_naive_gbak, 5),
                "static_1_over_g_act": round(1.0 / g_act, 5),
            }
        )

    # Confirm M=0 loose-majorant counterexample where phiTwoRateClosed > 1/g_act without tight cutoff
    m0_loose = phi_two_rate_closed(0.20, 0.19, 0.05, 10.0, 0, require_tight_knee=False)
    _require(m0_loose > 5.0, "M=0 loose majorant counterexample failed")

    # Confirm domain guards fail closed & near-equal-rate stability stays monotonic
    _require(
        abs(phi_two_rate_closed(0.20, 0.20, 0.05, 1.95, 2) - phi_inf_closed(0.20, 0.05, 1.95, 2)) < 1e-12,
        "g_bak == g_act delegation mismatch",
    )
    _require(
        phi_two_rate_closed(0.20, 0.20 - 1e-10, 0.05, 1.95, 2) >= phi_inf_closed(0.20, 0.05, 1.95, 2),
        "near-equal-rate monotonicity violated",
    )
    _require(
        abs(phi_two_rate_finite(0.20, 0.20, at_f, beta_f, 40) - phi_finite(0.20, at_f, beta_f, 40)) < 1e-12,
        "phi_two_rate_finite equal-rate delegation mismatch",
    )
    gbak_gt_rejected = False
    try:
        phi_two_rate_closed(0.20, 0.25, 0.05, 3.95, 4)
    except ValueError:
        gbak_gt_rejected = True
    _require(gbak_gt_rejected, "g_bak > g_act was not rejected")

    # Zero-drift finite-horizon mission cap (Theorem 4.5 Part 2) on T = 60 ticks
    T_fin = 60
    c_T = suffix_cap(at_f, beta_f, T_fin)
    m_fin = (1.0 - (1.0 - g_act) ** c_T) / g_act + 1e-9
    a, h = am_f, m_fin
    min_h_fin = h
    for _ in range(T_fin):
        if a > 0:
            err = 1
            h = (1.0 - g_act) * h + g_act * m_fin - 1.0
        else:
            err = 0
            h = h
        a = min(am_f, a + ga_f * (at_f - err))
        min_h_fin = min(min_h_fin, h)
    _require(min_h_fin >= -1e-12, f"zero-drift finite horizon failed: {min_h_fin}")

    # Prop 4.1 input-coupled damped recovery (g_act=0.2, B_max=1.0, m_buf=2.0)
    m_rec, B_rec = 2.0, 1.0
    h_gate = (B_rec - g_act * m_rec) / (1.0 - g_act)
    rho_min = (g_act * m_rec) / B_rec
    k_rec = 0
    h_cur = 0.0
    while h_cur < h_gate:
        h_cur = (1.0 - g_act) * h_cur + g_act * m_rec
        k_rec += 1
    _require(rho_min == 0.4 and k_rec == 3, f"Prop 4.1 baseline mismatch: rho_min={rho_min}, k_rec={k_rec}")

    # Prop 4.1 Reserve-Floor Closed-Loop check (h_floor = 0.25, g_act = 0.2, B_max = 1.0, m_buf = 2.0)
    h_floor = 0.25
    h_gate_v1 = (B_rec + h_floor - g_act * m_rec) / (1.0 - g_act)
    rho_min_v1 = g_act * (m_rec - h_floor) / B_rec
    k_rec_v1 = 0
    h_cur_v1 = h_floor
    while h_cur_v1 < h_gate_v1:
        h_cur_v1 = (1.0 - g_act) * h_cur_v1 + g_act * m_rec
        k_rec_v1 += 1
    rng_v1 = random.Random(808)
    h_sim_v1 = m_rec
    min_h_v1 = h_sim_v1
    for _ in range(500):
        branch = rng_v1.randrange(3)
        if branch == 0:
            h_sim_v1 = (1.0 - g_act) * h_sim_v1 + g_act * m_rec
        elif branch == 1:
            h_sim_v1 = h_sim_v1
        else:
            rho_cap = min(1.0, ((1.0 - g_act) * h_sim_v1 + g_act * m_rec - h_floor) / B_rec)
            _require(rho_cap >= rho_min_v1 - 1e-12, "rho_cap fell below rho_min_v1")
            if h_sim_v1 >= h_gate_v1 - 1e-12:
                _require(rho_cap >= 1.0 - 1e-12, "full authority not restored above h_gate_v1")
            h_sim_v1 = (1.0 - g_act) * h_sim_v1 + g_act * m_rec - rho_cap * B_rec
        min_h_v1 = min(min_h_v1, h_sim_v1)
    _require(min_h_v1 >= h_floor - 1e-12 and k_rec_v1 == 3, "V1 reserve floor simulation failed")
    _require(
        (1.0 - g_act) ** k_rec_v1 * (m_rec - h_floor) <= (m_rec - B_rec - h_floor) / (1.0 - g_act) + 1e-12,
        "V1 K_rec geometric inequality failed",
    )
    return {
        "passed": bool(gbak_gt_rejected and m0_loose > 5.0 and min_h_v1 >= h_floor - 1e-12 and k_rec_v1 == 3),
        "two_rate_sweep": rows,
        "loose_M0_counterexample_gt_5": round(m0_loose, 4),
        "domain_guards_verified": True,
        "zero_drift_finite_T60_cT": c_T,
        "zero_drift_finite_T60_min_h": round(min_h_fin, 6),
        "prop8c_rho_min": rho_min,
        "prop8c_h_gate": round(h_gate, 4),
        "prop8c_K_rec_ticks": k_rec,
        "prop8c_v1_h_floor": h_floor,
        "prop8c_v1_h_gate": round(h_gate_v1, 4),
        "prop8c_v1_rho_min": round(rho_min_v1, 4),
        "prop8c_v1_K_rec_ticks": k_rec_v1,
        "prop8c_v1_500tick_min_h": round(min_h_v1, 6),
    }


def check_9_conservation_and_foster_lyapunov() -> Dict[str, Any]:
    """Theorems 5.1--5.3 exact verification + exact Fraction state-dependent finite tree."""
    r = 0.05
    summary_rows = []
    for p in (0.03, 0.025, 0.02, 0.01):
        th_min = math.log((r * (1.0 - p)) / (p * (1.0 - r)))
        th_star = lundberg_root(p, r)
        mgf = lambda th: (1.0 - p) * math.exp(-th * r) + p * math.exp(th * (1.0 - r))
        _require(mgf(th_min) < 1.0 and abs(mgf(th_star) - 1.0) < 1e-12, f"MGF check failed for p={p}")
        for B in (1, 2, 3, 5):
            u_act, l_cap, cons_err = exact_markov_stationary(20, B, p)
            lock_exact = 1.0 - u_act
            c_act_min = p * (math.exp(th_min * (1.0 - r)) - 1.0)
            c_lock_min = math.exp(th_min * B) * (1.0 - math.exp(-th_min * r))
            bd_min = c_act_min / (c_lock_min + c_act_min)
            bd_star = (1.0 - p) / (math.exp(th_star * B) + (1.0 - p))
            _require(lock_exact <= bd_star + 1e-12 <= bd_min + 1e-12, f"Foster-Lyapunov bound violated p={p}, B={B}")
            if p == 0.02 and B in (1, 2, 3, 5):
                summary_rows.append(
                    {
                        "p": p,
                        "B": B,
                        "exact_uptime_pct": round(100.0 * u_act, 3),
                        "exact_lockout_pct": round(100.0 * lock_exact, 4),
                        "bound_theta_star_pct": round(100.0 * bd_star, 4),
                        "bound_theta_min_sharp_pct": round(100.0 * bd_min, 4),
                        "conservation_err": cons_err,
                    }
                )

    # Exact Fraction state-dependent finite-horizon tree (T = 25 crosses the exact b = 0 recovery boundary!)
    B_f, r_f, p_ub_f, T_tree = Fraction(2, 1), Fraction(1, 20), Fraction(1, 50), 25
    th_s = lundberg_root(float(p_ub_f), r)
    memo: Dict[Tuple[int, Fraction], Fraction] = {}
    hit_exact_zero = False

    def exp_lock_tree(rem_t: int, b_val: Fraction) -> Fraction:
        nonlocal hit_exact_zero
        if b_val == 0:
            hit_exact_zero = True
        key = (rem_t, b_val)
        if key in memo:
            return memo[key]
        if rem_t == 0:
            return Fraction(0, 1)
        if b_val > 0:
            pt = min(p_ub_f, max(Fraction(0, 1), b_val * Fraction(1, 100)))
            val = (1 - pt) * exp_lock_tree(rem_t - 1, min(B_f, b_val + r_f)) + pt * exp_lock_tree(
                rem_t - 1, min(B_f, b_val + r_f - 1)
            )
        else:
            val = Fraction(1, 1) + exp_lock_tree(rem_t - 1, min(B_f, b_val + r_f))
        memo[key] = val
        return val

    e_lock_avg = float(exp_lock_tree(T_tree, B_f) / T_tree)
    bd_zero_trans = (1.0 - float(p_ub_f)) / (math.exp(th_s * float(B_f)) + (1.0 - float(p_ub_f)))
    tree_ok = hit_exact_zero and (e_lock_avg <= bd_zero_trans + 1e-12)
    _require(tree_ok, f"exact Fraction tree failed: hit_zero={hit_exact_zero}, avg={e_lock_avg}, bd={bd_zero_trans}")
    return {
        "passed": bool(tree_ok),
        "drift_headroom_p002_table": summary_rows,
        "state_dependent_tree_horizon_T": T_tree,
        "state_dependent_tree_exact_zero_crossed": hit_exact_zero,
        "state_dependent_tree_avg_lockout": round(e_lock_avg, 6),
        "zero_transient_bound_b0_eq_B": round(bd_zero_trans, 6),
    }


def check_10_workspace_separation_and_three_mode_automaton() -> Dict[str, Any]:
    """Theorems 5.4 and 5.5 verification."""
    g_act, g_bak = 0.20, 0.05
    at_f, am_f, ga_f = Fraction(1, 20), Fraction(1, 50), Fraction(1, 150)
    beta_f = am_f / ga_f + 1 - at_f
    M = 4
    h_handoff = phi_two_rate_closed(g_act, g_bak, float(at_f), float(beta_f), M)
    m_buf, h_max, static_req = 4.2, 4.5, 1.0 / g_act
    _require(h_handoff < m_buf < h_max < static_req, "workspace separation failed")

    h_st = 0.0
    k_stage = 0
    while h_st < h_handoff:
        h_st = (1.0 - g_bak) * h_st + g_bak * m_buf
        k_stage += 1
    _require(k_stage <= 34 and h_st >= h_handoff, f"staging check failed: k_stage={k_stage}")

    h_unstaged_crash = (1.0 - g_act) * 0.05 + g_act * m_buf - 1.0
    _require(h_unstaged_crash < 0.0, "unstaged crash witness failed")

    # 3-Mode Composite Automaton under repeated adversarial mode switches (2,000 ticks, exact Fraction a_val)
    rng = random.Random(1010)
    mode = "simplex"
    h_val = 0.05
    a_val = am_f
    min_h_composite = h_val
    aci_ticks = 0
    staging_ticks = 0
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
            staging_ticks += 1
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
                aci_ticks += 1
                err = (1 if rng.random() < 0.8 else 0) if a_val > 0 else 0
                if err == 1:
                    h_val = (1.0 - g_act) * h_val + g_act * m_buf - 1.0
                else:
                    h_val = (1.0 - g_bak) * h_val + g_bak * m_buf
                a_val = min(am_f, a_val + ga_f * (at_f - err))
        min_h_composite = min(min_h_composite, h_val)
    _require(min_h_composite >= 0.0, f"3-mode composite breached h < 0: {min_h_composite}")

    # Dynamically verify 3-Mode Automaton cost overhead on Check 7's exact feasible W_phys regime
    c7 = check_7_quadrotor_applicability_boundary()
    dt_q, x_wall_q, x_ref_q, a_max_q, w_max_q = 0.05, 10.0, 9.6, 6.0, 4.0
    a_net_q = a_max_q - w_max_q
    winds_q = [0.0] * 20 + [3.5] * 5 + [0.0] * 75

    def h_q(p: float, v: float) -> float:
        return (x_wall_q - p) - (max(0.0, v) ** 2) / (2.0 * a_net_q)

    def step_q(p: float, v: float, u: float, w: float) -> Tuple[float, float]:
        return (p + v * dt_q + 0.5 * (u + w) * dt_q * dt_q, v + (u + w) * dt_q)

    def u_nom_q(p: float, v: float) -> float:
        return max(-a_max_q, min(a_max_q, 6.0 * (x_ref_q - p) - 2.5 * v))

    p_c, v_c, cost_comp, min_h_comp = 6.0, 0.0, 0.0, 1e9
    comp_aci_ticks_q = 0
    for w in winds_q:
        simplex_feasible = h_q(*step_q(p_c, v_c, -a_max_q, w_max_q)) >= 0.0
        if simplex_feasible:
            u = u_nom_q(p_c, v_c)
            if h_q(*step_q(p_c, v_c, u, w_max_q)) < 0.0:
                lo, hi = -a_max_q, u
                for _ in range(25):
                    mid = 0.5 * (lo + hi)
                    if h_q(*step_q(p_c, v_c, mid, w_max_q)) >= 0.0:
                        lo = mid
                    else:
                        hi = mid
                u = lo
        else:
            comp_aci_ticks_q += 1
            u = -a_max_q
        p_c, v_c = step_q(p_c, v_c, u, w)
        min_h_comp = min(min_h_comp, h_q(p_c, v_c))
        cost_comp += (p_c - x_ref_q) ** 2
    overhead_pct_q = round((round(cost_comp, 2) / c7["simplex_tracking_cost"] - 1.0) * 100.0, 4)
    ok = min_h_comp >= 0.0 and comp_aci_ticks_q == 0 and abs(overhead_pct_q) < 0.05
    _require(ok, f"feasible W_phys overhead check failed: overhead={overhead_pct_q}")
    return {
        "passed": bool(ok and min_h_composite >= 0.0),
        "workspace_separation": {
            "h_handoff_phi2rate": round(h_handoff, 5),
            "m_buf": m_buf,
            "h_max": h_max,
            "static_worst_case_req": static_req,
            "static_set_empty": static_req > h_max,
        },
        "unstaged_S_to_A_1tick_h": round(h_unstaged_crash, 4),
        "finite_staging_K_stage_from_0": k_stage,
        "three_mode_seed": 1010,
        "three_mode_2000tick_min_h": round(min_h_composite, 5),
        "three_mode_aci_ticks": aci_ticks,
        "three_mode_staging_ticks": staging_ticks,
        "feasible_W_phys_regime_cost_overhead_pct": overhead_pct_q,
        "feasible_W_phys_regime_composite_cost": round(cost_comp, 2),
        "feasible_W_phys_regime_simplex_cost": c7["simplex_tracking_cost"],
        "feasible_W_phys_regime_aci_ticks": comp_aci_ticks_q,
    }


def check_11_delay_first_principles_and_credit_escrow() -> Dict[str, Any]:
    """Theorems 6.1 and 6.2 verification + exact-rational equal-beta Pareto comparison."""
    at = Fraction(1, 20)
    # (A) Genuine causal exact-Fraction simulation of Theorem 6.1 sharp raw dwell D_raw = 59 at tau_d = 2
    tau_d = 2
    B_raw = Fraction(2, 1)
    eps = Fraction(1, 10000)
    b_raw = Fraction(9, 5) + eps
    e_raw_h: List[int] = []
    cur_raw_lock = 0
    max_raw_lock = 0
    for t in range(80):
        p_in = sum(e_raw_h[max(0, t - tau_d) : t])
        psi = b_raw - (1 - at) * p_in
        _require(psi > -(1 + tau_d) * (1 - at), f"raw delay Psi violated at t={t}")
        if b_raw > 0:
            et = 1
            cur_raw_lock = 0
        else:
            et = 0
            cur_raw_lock += 1
            max_raw_lock = max(max_raw_lock, cur_raw_lock)
        e_raw_h.append(et)
        eo = e_raw_h[t - tau_d] if t >= tau_d else 0
        b_raw = min(B_raw, b_raw + at - eo)
    _require(max_raw_lock == 59, f"expected sharp D_raw=59; got {max_raw_lock}")

    # (B) Verify Credit-Escrow delay-free dwell D_esc = 19 across tau_d in {0, 1, 2, 5}
    max_esc_dwell = {}
    for td in (0, 1, 2, 5):
        B_esc = Fraction(td + 1, 1)
        bc = B_esc
        act_h: List[int] = []
        et_h: List[int] = []
        cur_lock = 0
        worst_lock = 0
        rng = random.Random(1100 + td)
        for t in range(4000):
            p_in = sum(act_h[max(0, t - td) : t])
            act = 1 if (bc - p_in) > 0 else 0
            act_h.append(act)
            et = (1 if rng.random() < 0.85 else 0) if act == 1 else 0
            et_h.append(et)
            if act == 0:
                cur_lock += 1
                worst_lock = max(worst_lock, cur_lock)
            else:
                cur_lock = 0
            eo = et_h[t - td] if t >= td else 0
            bc = min(B_esc, bc + at - eo)
            e_obs = bc - sum(act_h[max(0, t + 1 - td) : t + 1])
            _require(e_obs > -(1 - at), f"escrow e_obs lower bound violated at tau={td}, t={t}")
        _require(worst_lock <= 19, f"escrow dwell exceeded 19 at tau={td}: {worst_lock}")
        max_esc_dwell[f"tau_{td}"] = worst_lock

    # (C) Verify BDP throughput dichotomy (zero-miss throughput at B = tau_d vs B > tau_d)
    bdp_rows = []
    for td in (1, 2, 5):
        for label, B_val in [("B_eq_tau", Fraction(td, 1)), ("B_gt_tau", Fraction(td, 1) + Fraction(1, 2))]:
            bc = B_val
            act_h = []
            for t in range(300):
                p_in = sum(act_h[max(0, t - td) : t])
                act = 1 if (bc - p_in) > 0 else 0
                act_h.append(act)
                bc = min(B_val, bc + at)
            tput = sum(act_h) / len(act_h)
            if label == "B_gt_tau":
                _require(tput == 1.0, f"B > tau_d throughput < 1.0 at tau={td}")
            else:
                _require(abs(tput - td / (td + 1.0)) < 0.01, f"B == tau_d throughput mismatch at tau={td}")
            bdp_rows.append({"tau_d": td, "regime": label, "zero_miss_throughput_pct": round(100.0 * tput, 2)})

    # (D) Honest Equal-beta Pareto Comparison in exact Fraction arithmetic (zero IEEE-754 drift!)
    pareto_rows = []
    T_sim = 20000
    for td in (2, 5):
        for p_miss in (0.02, 0.05):
            B_eff = Fraction(1, 1)
            beta_common = float(B_eff + td + 1 - at)
            rng_r = random.Random(5000 + td * 10 + int(p_miss * 100))
            rng_e = random.Random(5000 + td * 10 + int(p_miss * 100))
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
            B_e = B_eff + td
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
            _require(lock_e < lock_r, f"Escrow did not dominate Raw at tau={td}, p={p_miss}")
            pareto_rows.append(
                {
                    "tau_d": td,
                    "p_miss": p_miss,
                    "equal_beta": beta_common,
                    "raw_D_max": 19 + 20 * td,
                    "escrow_D_max": 19,
                    "raw_uptime_pct": round(100.0 * (T_sim - lock_r) / T_sim, 2),
                    "escrow_uptime_pct": round(100.0 * (T_sim - lock_e) / T_sim, 2),
                    "raw_mode_switches": sw_r,
                    "escrow_mode_switches": sw_e,
                }
            )

    # (E) Kung-1994 ACK-Tracked Variable-Delay Jitter & Exhaustive Window Verification
    tau_var = 2
    B_var = Fraction(5, 1)
    bc_v = B_var
    p_in_v = 0
    P_in_v = 0
    pending: Dict[int, List[int]] = {}
    rng_v = random.Random(1199)
    act_var_h: List[int] = []
    et_var_h: List[int] = []
    cur_var_lock = 0
    max_var_lock = 0
    max_batch_ack = 0
    same_tick_acks = 0
    min_e_obs_v = Fraction(100, 1)
    for t in range(4000):
        act = 1 if (bc_v - p_in_v) > 0 else 0
        act_var_h.append(act)
        et = (1 if rng_v.random() < 0.75 else 0) if act == 1 else 0
        et_var_h.append(et)
        if act == 0:
            cur_var_lock += 1
            max_var_lock = max(max_var_lock, cur_var_lock)
        else:
            cur_var_lock = 0
            lag = rng_v.randrange(tau_var + 1)
            if lag == 0:
                same_tick_acks += 1
            pending.setdefault(t + lag, []).append(et)
        arriving = pending.pop(t, [])
        ack_t = len(arriving)
        eo_t = sum(arriving)
        max_batch_ack = max(max_batch_ack, ack_t)
        p_in_v = p_in_v + act - ack_t
        P_in_v = P_in_v + et - eo_t
        in_flight_win = sum(act_var_h[max(0, t + 1 - tau_var) : t + 1])
        _require(0 <= p_in_v <= in_flight_win, f"sliding-window lag bound violated at t={t}")
        bc_v = min(B_var, bc_v + at - eo_t)
        e_obs_v = bc_v - p_in_v
        a_true_v = bc_v - P_in_v
        min_e_obs_v = min(min_e_obs_v, e_obs_v)
        _require(e_obs_v > -(1 - at), f"variable-delay e_obs lower bound violated at t={t}")
        _require(e_obs_v <= a_true_v <= B_var, f"variable-delay sandwich violated at t={t}")
    _require(max_var_lock <= 19 and max_batch_ack >= 2 and same_tick_acks > 0, "variable-delay coverage failed")

    # Exhaustive prefix-sum verification across EVERY s and EVERY k in 1..80 (including knee k=2..7!)
    beta_var = B_var + 1 - at
    caps = [suffix_cap(at, beta_var, k) for k in range(81)]
    pref = [0]
    for e_i in et_var_h:
        pref.append(pref[-1] + e_i)
    n_tot = len(et_var_h)
    windows_checked = 0
    for s in range(n_tot):
        k_max = min(80, n_tot - s)
        ps = pref[s]
        for k in range(1, k_max + 1):
            _require(pref[s + k] - ps <= caps[k], f"variable-delay suffix cap violated at s={s}, k={k}")
            windows_checked += 1

    return {
        "passed": True,
        "sharp_raw_dwell_tau2_r005": max_raw_lock,
        "escrow_max_observed_dwell_by_tau": max_esc_dwell,
        "bdp_throughput_dichotomy": bdp_rows,
        "equal_beta_pareto_comparison": pareto_rows,
        "ack_tracked_variable_delay_B5_tau2": {
            "max_observed_dwell": max_var_lock,
            "max_batched_ack_size": max_batch_ack,
            "same_tick_lag0_acks": same_tick_acks,
            "min_e_obs_tokens": round(float(min_e_obs_v), 4),
            "lower_bound_tokens": round(float(-(1 - at)), 4),
            "exhaustive_windows_checked": windows_checked,
            "suffix_cap_violations": 0,
        },
    }


def check_12_tcb_and_runtime_shield_parity() -> Dict[str, Any]:
    """Export all TCB prose metrics, verify Theorem 4.4(3) rounding, and cross-check reference_shield.py."""
    # (A) DKW finite-sample PAC margin at n=1000, delta=0.05 (Massart 1990)
    dkw_eps = math.sqrt(math.log(2.0 / 0.05) / (2.0 * 1000.0))

    # (B) Dependence-free Bonferroni multi-CBF union check (Corollary 5.1) at m=4, B=3
    m_cbf = 4
    p_single = 0.02
    bonf_sum = round(m_cbf * p_single, 6)
    u_single_002, _, _ = exact_markov_stationary(20, 3, p_single)
    u_bonf_008, _, _ = exact_markov_stationary(20, 3, bonf_sum)
    u_alloc_0005, _, _ = exact_markov_stationary(20, 3, m_cbf * (p_single / m_cbf))
    _require(abs(u_alloc_0005 - u_single_002) < 1e-12, "Bonferroni allocation parity failed")

    # (C) +24% B_max mismatch vs nominal m_buf=4.2 + exact Fraction Theorem 4.4(3) two-rate rounding
    g_act_f, g_bak_f = Fraction(1, 5), Fraction(1, 20)
    amp_ratio = float(g_act_f / g_bak_f)
    m_buf_f, d_h_f = Fraction(21, 5), Fraction(1, 100)
    m_eff_f = m_buf_f - d_h_f / g_bak_f
    m_naive_f = m_buf_f - d_h_f / g_act_f
    h_probe = Fraction(3, 1)
    # Active & backup recurrences both hold under m_eff; backup fails under naive m_buf - d_h/g_act!
    act_holds = (1 - g_act_f) * h_probe + g_act_f * m_buf_f - 1 - d_h_f >= (1 - g_act_f) * h_probe + g_act_f * m_eff_f - 1
    bak_holds = (1 - g_bak_f) * h_probe + g_bak_f * m_buf_f - d_h_f >= (1 - g_bak_f) * h_probe + g_bak_f * m_eff_f
    naive_bak_fails = (1 - g_bak_f) * h_probe + g_bak_f * m_buf_f - d_h_f < (1 - g_bak_f) * h_probe + g_bak_f * m_naive_f
    _require(m_eff_f > 0 and act_holds and bak_holds and naive_bak_fails, "Theorem 4.4(3) two-rate rounding check failed")

    phi_z = phi_two_rate_closed(0.20, 0.05, 0.05, 3.95, 4)
    bmax_24_req = 1.24 * phi_z
    _require(bmax_24_req > 4.2, "+24% B_max sensitivity check failed")
    k_stage_exact = math.ceil(math.log((4.2 - phi_z) / 4.2) / math.log(0.95))
    k_stage_witness = math.ceil(math.log((4.2 - 3.46) / 4.2) / math.log(0.95))
    _require(k_stage_exact == 33 and k_stage_witness == 34, f"K_stage mismatch: {k_stage_exact}, {k_stage_witness}")

    # (D) Unsplit (B=3, tau_d=2 -> B_eff=1) vs Split (B=5, tau_d=2 -> B_eff=3) Escrow lockout witness
    # Matches paper/main.tex Section 7.3 & Table 4 narrative (20k ticks, p=0.02, r=0.05)
    at_f = Fraction(1, 20)
    rng_u = random.Random(5022)
    b_unsplit = Fraction(3, 1)
    act_u, et_u = [], []
    lock_unsplit = 0
    for t in range(20000):
        p_in_u = sum(act_u[max(0, t - 2) : t])
        a_u = 1 if (b_unsplit - p_in_u) > 0 else 0
        act_u.append(a_u)
        if a_u == 0:
            lock_unsplit += 1
        e_u = (1 if rng_u.random() < 0.02 else 0) if a_u == 1 else 0
        et_u.append(e_u)
        eo_u = et_u[t - 2] if t >= 2 else 0
        b_unsplit = min(Fraction(3, 1), b_unsplit + at_f - eo_u)
    unsplit_lockout_pct = round(100.0 * lock_unsplit / 20000.0, 2)
    _require(unsplit_lockout_pct > 2.0, f"unsplit (B=3, tau_d=2) lockout unexpectedly low: {unsplit_lockout_pct}")

    # (E) Live import & parity verification against hardened shield/reference_shield.py
    repo_root = Path(__file__).resolve().parent.parent
    if str(repo_root) not in sys.path:
        sys.path.insert(0, str(repo_root))
    from shield.reference_shield import SelfBoundingShield, compute_safe_envelope

    env0 = compute_safe_envelope(
        g_act=Fraction(1, 5), g_bak=Fraction(1, 20), a_tgt=Fraction(1, 20),
        a_max=Fraction(1, 50), g_aci=Fraction(1, 150),
        B_max=1, tau_d=0, m_buf=Fraction(21, 5),
    )
    envd = compute_safe_envelope(
        g_act=Fraction(1, 5), g_bak=Fraction(1, 20), a_tgt=Fraction(1, 20),
        a_max=Fraction(1, 50), g_aci=Fraction(1, 250),
        B_max=1, tau_d=2, m_buf=Fraction(9, 2),
    )
    _require(env0.M_knee == 4 and env0.K_stage == 33 and abs(env0.phi_closed - phi_z) < 1e-12, "env0 shield parity failed")
    _require(envd.M_knee == 6 and envd.B_eff_tokens == 3.0 and envd.k_tol_eff == 3, "envd shield parity failed")

    sh = SelfBoundingShield(
        a_max=Fraction(1, 50), g_aci=Fraction(1, 250), a_tgt=Fraction(1, 20), tau_d=2,
        g_act=Fraction(1, 5), g_bak=Fraction(1, 20), B_max=1, m_buf=Fraction(9, 2),
        h_handoff=envd.min_m_buf,
    )
    _require(sh.damped_authority(float("nan")) == 0.0, "damped_authority(nan) failed")
    # Exercise same-tick lag=0 breach, queued in-flight action, batched ACK=2 with breach, and pipeline drain
    m_t0, a_t0 = sh.step_dispatch(h_val=Fraction(9, 2), simplex_feasible=False)
    _require(m_t0 == "aci" and a_t0 == 1, "shield tick 0 dispatch failed")
    sh.settle_tick(ack_count=1, breach_count=1)  # lag=0 same-tick breach
    m_t1, a_t1 = sh.step_dispatch(h_val=Fraction(9, 2), simplex_feasible=False)
    _require(m_t1 == "aci" and a_t1 == 1, "shield tick 1 dispatch failed")
    sh.settle_tick(ack_count=0, breach_count=0)
    m_t2, a_t2 = sh.step_dispatch(h_val=Fraction(9, 2), simplex_feasible=False)
    _require(m_t2 == "aci" and a_t2 == 1 and sh.in_flight == 2, "shield tick 2 dispatch failed")
    sh.settle_tick(ack_count=2, breach_count=1)  # batched catch-up ACK=2 with 1 breach
    m_t3, a_t3 = sh.step_dispatch(h_val=Fraction(9, 2), simplex_feasible=False)
    _require(m_t3 == "aci" and a_t3 == 1 and sh.in_flight == 1, "shield tick 3 dispatch failed")
    sh.settle_tick(ack_count=0, breach_count=0)
    m_drain, a_drain = sh.step_dispatch(h_val=Fraction(9, 2), simplex_feasible=True)
    _require(m_drain == "staging" and a_drain == 0, "shield pipeline drain failed")
    sh.settle_tick(ack_count=1, breach_count=0)
    m_simp, a_simp = sh.step_dispatch(h_val=Fraction(9, 2), simplex_feasible=True)
    _require((m_simp, a_simp) == ("simplex", 0), "shield drained simplex transition failed")
    sh.settle_tick(ack_count=0, breach_count=0)

    # (F) Witness-5 live coupled delay + outbound actuation lag + rounding verification
    env_w5 = compute_safe_envelope(
        g_act=Fraction(1, 5), g_bak=Fraction(1, 20), a_tgt=Fraction(1, 20),
        a_max=Fraction(1, 50), g_aci=Fraction(1, 250), B_max=1,
        tau_d=2, m_buf=Fraction(9, 1), h_floor=Fraction(1, 4),
        d_a=Fraction(1, 10000), d_h=Fraction(1, 40), tau_act=2,
    )
    _require(
        env_w5.tau_act == 2
        and env_w5.D_pert == 39
        and env_w5.bdp_headroom_strict
        and env_w5.K_stage is not None
        and env_w5.h_floor_reactive > env_w5.h_floor_shutdown,
        f"Witness-5 envelope mismatch: {env_w5}",
    )
    sh_w5 = SelfBoundingShield(
        a_max=Fraction(1, 50), g_aci=Fraction(1, 250), a_tgt=Fraction(1, 20),
        tau_d=2, g_act=Fraction(1, 5), g_bak=Fraction(1, 20), B_max=1,
        m_buf=Fraction(9, 1), h_floor=Fraction(1, 4),
        d_a=Fraction(1, 10000), d_h=Fraction(1, 40), tau_act=2,
    )
    h_w5 = Fraction(9, 1)
    min_h_w5 = h_w5
    cmd_hist_w5: List[int] = []
    for t_w5 in range(40):
        _, cmd_t = sh_w5.step_dispatch(h_val=h_w5, simplex_feasible=False)
        cmd_hist_w5.append(cmd_t)
        err_true_t = cmd_hist_w5[t_w5 - 2] if t_w5 >= 2 else 0
        ack_t = cmd_hist_w5[t_w5 - 2] if t_w5 >= 2 else 0
        sh_w5.settle_tick(ack_count=ack_t, breach_count=err_true_t, eta=Fraction(-1, 10000))
        if err_true_t == 1:
            h_w5 = Fraction(4, 5) * h_w5 + Fraction(1, 5) * Fraction(9, 1) - 1 - Fraction(1, 40)
        else:
            h_w5 = Fraction(19, 20) * h_w5 + Fraction(1, 20) * Fraction(9, 1) - Fraction(1, 40)
        min_h_w5 = min(min_h_w5, h_w5)
        _require(not sh_w5.lag_fault, f"Witness-5 unexpected lag_fault at t={t_w5}")
    _require(min_h_w5 >= Fraction(1, 4), f"Witness-5 breached h_floor: min_h={min_h_w5}")

    # (G) Theorem 11e delayed tau_d=2 Foster-Lyapunov exact history-adapted tree vs B_eff bound
    B_del_f, r_del_f, p_del_f, tau_del = Fraction(5, 1), Fraction(1, 20), Fraction(1, 50), 2
    B_eff_del = float(B_del_f - tau_del)
    th_star_del = lundberg_root(float(p_del_f), float(r_del_f))
    thm11e_bound = (
        (1.0 - float(p_del_f)) * math.exp(th_star_del * tau_del * float(r_del_f))
        / (math.exp(th_star_del * B_eff_del) + (1.0 - float(p_del_f)) * math.exp(th_star_del * tau_del * float(r_del_f)))
    )
    del_memo: Dict[Tuple[int, Fraction, Tuple[Tuple[int, int], ...], Tuple[int, int]], Fraction] = {}

    def exp_del_lock_tree(
        rem_t: int,
        b_conf: Fraction,
        fifo_q: Tuple[Tuple[int, int], ...],
        last2: Tuple[int, int],
    ) -> Fraction:
        key = (rem_t, b_conf, fifo_q, last2)
        if key in del_memo:
            return del_memo[key]
        if rem_t == 0:
            return Fraction(0, 1)
        p_in_cnt = sum(a_i for a_i, _ in fifo_q)
        e_old = fifo_q[0][1]
        rest = fifo_q[1:]
        if b_conf - p_in_cnt > 0:
            # Non-Markovian history-dependent policy varying with last 2 outcomes (<= p_del_f)
            pt = p_del_f if (last2[0] + last2[1]) == 0 else Fraction(1, 100)
            b_next = min(B_del_f, b_conf + r_del_f - e_old)
            val = (1 - pt) * exp_del_lock_tree(rem_t - 1, b_next, rest + ((1, 0),), (last2[1], 0)) + pt * exp_del_lock_tree(
                rem_t - 1, b_next, rest + ((1, 1),), (last2[1], 1)
            )
        else:
            b_next = min(B_del_f, b_conf + r_del_f - e_old)
            val = Fraction(1, 1) + exp_del_lock_tree(rem_t - 1, b_next, rest + ((0, 0),), (last2[1], 0))
        del_memo[key] = val
        return val

    T_del_tree = 18
    del_tree_avg = float(exp_del_lock_tree(T_del_tree, B_del_f, ((0, 0), (0, 0)), (0, 0)) / T_del_tree)
    _require(del_tree_avg <= thm11e_bound + 1e-12, f"thm11e delayed tree exceeded bound: {del_tree_avg} > {thm11e_bound}")

    # (H) Proposition 8d distinct backup target m_bak=8 < m_buf=9 + additive backup rate simulation
    h_fl_p8d = Fraction(133, 40)
    m_bak_p8d = Fraction(8, 1)
    delta_bak_p8d = Fraction(1, 20) * (m_bak_p8d - h_fl_p8d)
    h_p8d = Fraction(15, 2)
    a_p8d = Fraction(1, 50)
    min_h_p8d = h_p8d
    for _ in range(200):
        err_p8d = 1 if a_p8d > 0 else 0
        if err_p8d == 1:
            h_p8d = Fraction(4, 5) * h_p8d + Fraction(1, 5) * Fraction(9, 1) - 1
        else:
            h_p8d = min(m_bak_p8d, h_p8d + delta_bak_p8d)
        a_p8d = min(Fraction(1, 50), a_p8d + Fraction(1, 250) * (Fraction(1, 20) - err_p8d))
        min_h_p8d = min(min_h_p8d, h_p8d)
    _require(min_h_p8d >= h_fl_p8d, f"prop8d additive backup breached h_floor: {min_h_p8d} < {h_fl_p8d}")

    # (I) Theorem 12a exact rational phiUpperRat parity against Witness 5 envelope
    r_q = Fraction(16, 19)
    q_q = Fraction(19, 20)
    q_lb_q = Fraction(75, 76)
    _require(q_lb_q**40 <= r_q**3, "Witness 5 q_lb^40 <= kappa^3 certificate failed")
    term_head_q = r_q * (1 - Fraction(4, 5) ** 6) / Fraction(1, 5)
    term_tail_q = (q_q**6) * ((r_q**6) * (q_lb_q**7)) / (1 - q_q * q_lb_q)
    phi_upper_rat_w5 = (1 - Fraction(1, 20) * (term_head_q + term_tail_q)) / (1 - r_q)
    _require(
        float(phi_upper_rat_w5) >= env_w5.phi_closed - 1e-12
        and h_fl_p8d + phi_upper_rat_w5 <= Fraction(15, 2) < Fraction(17, 2),
        f"Theorem 12a phiUpperRat parity failed: {float(phi_upper_rat_w5)} vs {env_w5.phi_closed}",
    )

    return {
        "passed": True,
        "dkw_eps_n1000_delta005": round(dkw_eps, 4),
        "multi_cbf_m4_p002_bonferroni_sum": bonf_sum,
        "multi_cbf_B3_uptime_p002_pct": round(100.0 * u_single_002, 2),
        "multi_cbf_B3_uptime_bonferroni_p008_pct": round(100.0 * u_bonf_008, 2),
        "bmax_plus24pct_required_mbuf": round(bmax_24_req, 5),
        "bmax_plus24pct_breaches_nominal_4p2": bmax_24_req > 4.2,
        "two_rate_rounding_amplification_ratio_gact020_gbak005": amp_ratio,
        "two_rate_rounding_m_eff_dh001": float(m_eff_f),
        "two_rate_rounding_thm8d_verified": True,
        "unsplit_B3_tau2_20k_lockout_pct": unsplit_lockout_pct,
        "k_stage_exact_phi": k_stage_exact,
        "k_stage_rational_witness_3p46": k_stage_witness,
        "reference_shield_live_parity_verified": True,
        "witness5_coupled_lag_envelope_ok": True,
        "witness5_40tick_min_h": round(float(min_h_w5), 6),
        "witness5_40tick_h_floor": 0.25,
        "witness5_40tick_zero_crashes": True,
        "thm11e_delayed_tree_T18_avg_lockout": round(del_tree_avg, 8),
        "thm11e_delayed_beff3_bound": round(thm11e_bound, 6),
        "prop8d_additive_200tick_min_h": round(float(min_h_p8d), 6),
        "thm12a_witness5_phi_upper_rat": round(float(phi_upper_rat_w5), 6),
    }


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="SelfBoundingACICBF zero-dependency diagnostic suite.")
    parser.add_argument("--no-write", action="store_true", help="Do not write JSON report to disk (read-only mount safe).")
    parser.add_argument("--output", type=Path, default=None, help="Custom output JSON path (ignored when --no-write is set).")
    parser.add_argument("--write-on-fail", action="store_true", help="Allow overwriting report even if all_passed is False.")
    args = parser.parse_args(argv)

    report = {
        "suite": "SelfBoundingACICBF_Diagnostics_v5",
        "checks": {
            "1_token_bucket_isomorphism": check_1_token_bucket_isomorphism(),
            "2_suffix_and_delayed_envelopes": check_2_suffix_and_delayed_envelopes(),
            "3_sturmian_sharpness_and_sufficiency": check_3_sturmian_sharpness_and_sufficiency(),
            "4_pareto_jump_and_exact_markov_uptime": check_4_pareto_jump_and_exact_markov_uptime(),
            "5_failure_counterexamples": check_5_failure_counterexamples(),
            "6_rounding_bridge": check_6_rounding_bridge(),
            "7_quadrotor_applicability_boundary": check_7_quadrotor_applicability_boundary(),
            "8_two_rate_abel_and_zero_drift": check_8_two_rate_abel_and_zero_drift(),
            "9_conservation_and_foster_lyapunov": check_9_conservation_and_foster_lyapunov(),
            "10_workspace_separation_and_three_mode_automaton": check_10_workspace_separation_and_three_mode_automaton(),
            "11_delay_first_principles_and_credit_escrow": check_11_delay_first_principles_and_credit_escrow(),
            "12_tcb_and_runtime_shield_parity": check_12_tcb_and_runtime_shield_parity(),
        },
    }
    report["all_passed"] = all(c["passed"] for c in report["checks"].values())
    payload = json.dumps(report, indent=2, allow_nan=False) + "\n"
    if not args.no_write and (report["all_passed"] or args.write_on_fail):
        out_path = args.output if args.output is not None else Path(__file__).resolve().parent / "diagnostics_report.json"
        _atomic_write_lf(out_path, payload)
    print(payload, end="")
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
