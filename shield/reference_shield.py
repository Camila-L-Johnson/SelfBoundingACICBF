#!/usr/bin/env python3
"""
shield/reference_shield.py
==========================
Zero-dependency pure-stdlib O(1) runtime reference shield and parameter
synthesizer accompanying SelfBoundingACICBF (Lean 4 v4.30.0).

Implements:
  - `compute_safe_envelope(...)`: fail-closed synthesis (exact Fraction
    boundary arithmetic + 70-digit outward-safe Decimal envelopes) of tight
    knee M, two-rate/uniform ISSf-CBF safety margin phi_closed, lockout dwell
    D_0 / perturbed D_pert (Thm 3.4), two-rate barrier rounding m_eff (Thm 4.4),
    Bonferroni multi-CBF drift headroom (Thm 5.2), effective post-escrow
    anti-chatter k_tol, exact post-verified staging horizon K_stage, and
    Proposition 4.1 reserve-floor damping parameters
    (h_gate, rho_min, K_rec).
  - `SelfBoundingShield`: O(1) per-tick Kung-1994 ACK-tracked Credit-Escrow
    gate (`0 <= lag(t) <= tau_d`, batched/out-of-order ACKs, sliding-window
    inFlightCount ring-buffer enforcement with `lag_fault` latch), exact
    Fraction internal token-bucket state (zero IEEE-754 drift, plus optional
    explicit Theorem 3.4 `d_a` post-clamp perturbation support), 3-mode `{simplex, staging, aci}`
    safety filter (certified Flushed Entry Guard, barrier-floor guard, and safe
    pipeline drain), symmetric single-tick open/settle protocol (`step_dispatch`
    / `settle_tick`), strict input-type/finiteness guards, and downward-rounded
    Proposition 4.1 reserve-floor authority damping (`damped_authority`).
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, ROUND_CEILING, localcontext
from fractions import Fraction
import math
import random
import sys
from typing import Optional, Union
import warnings

Number = Union[int, float, Fraction, Decimal]

_DEC_BASE_PREC = 70


def _require(cond: bool, msg: str) -> None:
    """Non-strippable runtime/verification assertion (immune to `python -O`)."""
    if not cond:
        raise AssertionError(msg)


def _to_exact_fraction(value: Number, name: str) -> Fraction:
    """Convert numeric input to an exact Fraction with zero denominator snapping.

    Binary64 floats are converted via exact `Fraction(value)` so IEEE-754
    inequalities (`g_bak <= g_act`, `tau_d * g_aci <= a_max`, `M*(1-a_tgt) <= beta`)
    are never silently inverted or zeroed. Pass `Fraction` or `Decimal` when
    exact non-dyadic rationals (such as `Fraction(1, 150)`) are intended.
    """
    if isinstance(value, bool):
        raise ValueError(f"{name} must be numeric, not bool")
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int):
        return Fraction(value, 1)
    if isinstance(value, Decimal):
        if not value.is_finite():
            raise ValueError(f"{name} must be finite; got {value}")
        return Fraction(value)
    if isinstance(value, float):
        if not math.isfinite(value):
            raise ValueError(f"{name} must be finite; got {value}")
        return Fraction(value)
    raise ValueError(f"{name} has unsupported type {type(value).__name__}")


def _try_exact_fraction(value: object) -> Optional[Fraction]:
    """Fail-closed exact conversion returning None for non-numeric/non-finite inputs."""
    if isinstance(value, bool):
        return None
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int):
        return Fraction(value, 1)
    if isinstance(value, Decimal):
        return Fraction(value) if value.is_finite() else None
    if isinstance(value, float):
        return Fraction(value) if math.isfinite(value) else None
    return None


def _floor_frac(x: Fraction) -> int:
    return x.numerator // x.denominator


def _ceil_frac(x: Fraction) -> int:
    return -((-x.numerator) // x.denominator)


def _require_finite(value: Number, name: str) -> float:
    frac = _to_exact_fraction(value, name)
    try:
        out = float(frac)
    except OverflowError as exc:
        raise ValueError(f"{name} overflows IEEE-754 float64; got {value}") from exc
    if not math.isfinite(out):
        raise ValueError(f"{name} overflows IEEE-754 float64; got {value}")
    return out


def _safe_float_upper(val: Union[Decimal, Fraction]) -> float:
    """Convert positive Decimal/Fraction to a float64 upper bound (inf on overflow)."""
    try:
        f = float(val)
    except OverflowError:
        return float("inf")
    if not math.isfinite(f):
        return float("inf")
    if isinstance(val, Fraction):
        if Fraction(f) < val:
            f = math.nextafter(f, math.inf)
    else:
        if val.is_finite() and Decimal.from_float(f) < val:
            f = math.nextafter(f, math.inf)
    return f


def _safe_float_exact(val: Union[Decimal, Fraction]) -> float:
    try:
        f = float(val)
    except OverflowError:
        return float("inf") if val > 0 else float("-inf")
    return f


def _dec_from_frac(x: Fraction) -> Decimal:
    return Decimal(x.numerator) / Decimal(x.denominator)


def _dec_pow_1_minus(g: Decimal, m: int) -> Decimal:
    """High-precision `(1 - g) ** m` for `0 < g < 1` and integer `m >= 0`."""
    if m == 0:
        return Decimal(1)
    q = Decimal(1) - g
    if m <= 10**6:
        return q ** m
    # For huge M, use exact high-precision exp(M * ln(1 - g))
    return (Decimal(m) * q.ln()).exp()


def _dec_precision_for_gap(gap: Fraction, scale: Fraction) -> int:
    """Select Decimal precision sufficient to avoid cancellation for tiny gaps."""
    if gap <= 0:
        return _DEC_BASE_PREC
    ratio = gap / scale if scale > 0 else gap
    bit_diff = max(0, ratio.denominator.bit_length() - ratio.numerator.bit_length())
    dec_digits = (bit_diff * 302) // 1000 + 1
    return min(400, max(_DEC_BASE_PREC, dec_digits + 50))


def _phi_uniform_dec(g_f: Fraction, a_tgt_f: Fraction, beta_f: Fraction, M: int) -> Decimal:
    """High-precision uniform single-rate Abel ceiling `Phi_inf^{closed}`."""
    prec = _dec_precision_for_gap(min(g_f, Fraction(1, 1) - g_f), Fraction(1, 1))
    with localcontext() as ctx:
        ctx.prec = prec
        g = _dec_from_frac(g_f)
        at = _dec_from_frac(a_tgt_f)
        beta = _dec_from_frac(beta_f)
        qM = _dec_pow_1_minus(g, M)
        term1 = (Decimal(1) - qM) / g - Decimal(M) * qM
        if term1 < 0:
            term1 = Decimal(0)
        phi = term1 + qM * (at * (Decimal(M) + Decimal(1) / g) + beta)
        # Apply outward 1e-45 relative safety padding within high precision
        static_cap = _dec_from_frac(Fraction(1, 1) / g_f) * (Decimal(1) + Decimal("1e-55"))
        padded = phi * (Decimal(1) + Decimal("1e-45"))
        return min(static_cap, padded)


def _phi_two_rate_dec(
    g_act_f: Fraction,
    g_bak_f: Fraction,
    a_tgt_f: Fraction,
    beta_f: Fraction,
    M: int,
) -> Decimal:
    """High-precision outward-safe two-rate nonlinear Abel ceiling `Phi_2rate^{closed}`."""
    phi_unif_act = _phi_uniform_dec(g_act_f, a_tgt_f, beta_f, M)
    if g_bak_f == g_act_f:
        return phi_unif_act

    gap_rates = g_act_f - g_bak_f
    min_scale = min(g_bak_f, a_tgt_f, gap_rates, Fraction(1, 1) - g_act_f)
    prec = _dec_precision_for_gap(min_scale, Fraction(1, 1))

    # If g_bak is astronomically close to g_act (beyond 350 digits), bound
    # monotonically from above by uniform single-rate at g_bak (and 1 / g_act).
    if prec >= 400 and gap_rates < g_act_f * Fraction(1, 10**320):
        with localcontext() as ctx:
            ctx.prec = max(96, _dec_precision_for_gap(Fraction(1, 1) - g_act_f, Fraction(1, 1)))
            static_cap = _dec_from_frac(Fraction(1, 1) / g_act_f) * (Decimal(1) + Decimal("1e-55"))
            return min(static_cap, _phi_uniform_dec(g_bak_f, a_tgt_f, beta_f, M))

    with localcontext() as ctx:
        ctx.prec = prec
        ga = _dec_from_frac(g_act_f)
        gb = _dec_from_frac(g_bak_f)
        at = _dec_from_frac(a_tgt_f)
        beta = _dec_from_frac(beta_f)
        q = Decimal(1) - gb
        r = (Decimal(1) - ga) / q
        one_minus_r = (ga - gb) / q
        ln_r = r.ln()
        head = r * (Decimal(1) - _dec_pow_1_minus(ga, M)) / ga
        r_at = (at * ln_r).exp()
        r_tail = ((Decimal(M + 1) * at + beta) * ln_r).exp()
        denom_tail = Decimal(1) - q * r_at
        tail = _dec_pow_1_minus(gb, M) * r_tail / denom_tail
        phi = (Decimal(1) - gb * (head + tail)) / one_minus_r
        static_cap = _dec_from_frac(Fraction(1, 1) / g_act_f) * (Decimal(1) + Decimal("1e-55"))
        # Enforce mathematical sandwich: phi_uniform(g_act) <= phi_2rate <= 1 / g_act
        padded = phi * (Decimal(1) + Decimal("1e-45"))
        return min(static_cap, max(phi_unif_act, padded))


def _phi_uniform(
    gamma: Number,
    a_tgt: Number,
    beta: Number,
    M: int,
    *,
    require_tight_knee: bool = False,
) -> float:
    """High-precision uniform single-rate Abel ceiling (prefer exact Fraction/Decimal inputs)."""
    if isinstance(M, bool) or not isinstance(M, int) or M < 0:
        raise ValueError(f"M must be a non-negative integer; got {M}")
    if not isinstance(require_tight_knee, bool):
        raise ValueError("require_tight_knee must be a bool")
    g_f = _to_exact_fraction(gamma, "gamma")
    at_f = _to_exact_fraction(a_tgt, "a_tgt")
    b_f = _to_exact_fraction(beta, "beta")
    if not (Fraction(0) < g_f < Fraction(1)):
        raise ValueError(f"gamma must lie in (0, 1); got {gamma}")
    if not (Fraction(0) < at_f < Fraction(1)):
        raise ValueError(f"a_tgt must lie in (0, 1); got {a_tgt}")
    if b_f < 0:
        raise ValueError(f"beta must be non-negative; got {beta}")
    if Fraction(M, 1) * (Fraction(1, 1) - at_f) > b_f:
        raise ValueError(
            f"Theorem 4.1 knee guard violated: M*(1-a_tgt) > beta "
            f"(M={M}, a_tgt={a_tgt}, beta={beta})"
        )
    if require_tight_knee and b_f >= Fraction(M + 1, 1) * (Fraction(1, 1) - at_f):
        raise ValueError(
            f"Theorem 4.1 tight-knee upper guard violated: beta >= (M+1)*(1-a_tgt) "
            f"(M={M}, a_tgt={a_tgt}, beta={beta})"
        )
    return _safe_float_upper(_phi_uniform_dec(g_f, at_f, b_f, M))


def _compute_k_stage_dec(m_buf_f: Fraction, g_bak_f: Fraction, h_ho_dec: Decimal) -> Optional[int]:
    """Post-verified exact staging horizon K_stage satisfying `(1-g_bak)^K * m_buf <= m_buf - h_ho`."""
    if g_bak_f <= 0 or not h_ho_dec.is_finite():
        return None
    prec = _dec_precision_for_gap(g_bak_f, Fraction(1, 1))
    with localcontext() as ctx:
        ctx.prec = max(prec, 80)
        m_dec = _dec_from_frac(m_buf_f)
        if m_dec <= h_ho_dec:
            return None
        gb = _dec_from_frac(g_bak_f)
        q = Decimal(1) - gb
        target_rem = m_dec - h_ho_dec
        gap = target_rem / m_dec
        est = (gap.ln() / q.ln()).to_integral_value(rounding=ROUND_CEILING)
        k = max(0, int(est))
        while k > 0 and _dec_pow_1_minus(gb, k - 1) * m_dec <= target_rem:
            k -= 1
        while _dec_pow_1_minus(gb, k) * m_dec > target_rem:
            k += 1
        return k


def _compute_v1_k_rec_exact(
    g_act_f: Fraction,
    m_buf_f: Fraction,
    B_max_f: Fraction,
    h_floor_f: Fraction,
) -> int:
    """Post-verified Proposition 4.1 recovery horizon `K_rec` (exact Fraction or high-prec Decimal)."""
    q_f = Fraction(1, 1) - g_act_f
    span_f = m_buf_f - h_floor_f
    rhs_target_f = (m_buf_f - B_max_f - h_floor_f) / q_f
    prec = _dec_precision_for_gap(min(g_act_f, q_f), Fraction(1, 1))
    with localcontext() as ctx:
        ctx.prec = max(prec, 100)
        q_d = _dec_from_frac(q_f)
        ratio_d = _dec_from_frac(rhs_target_f / span_f)
        est = (ratio_d.ln() / q_d.ln()).to_integral_value(rounding=ROUND_CEILING)
        k = max(0, int(est))
        if k <= 10_000:
            while k > 0 and (q_f ** (k - 1)) * span_f <= rhs_target_f:
                k -= 1
            while (q_f ** k) * span_f > rhs_target_f:
                k += 1
            return k
        # For huge k (tiny g_act), avoid O(k^2) big-int Fraction power blowup using outward Decimal check
        ga_d = _dec_from_frac(g_act_f)
        span_d = _dec_from_frac(span_f)
        rhs_d = _dec_from_frac(rhs_target_f)
        pad = Decimal(1) + Decimal("1e-60")
        while _dec_pow_1_minus(ga_d, k) * span_d * pad > rhs_d:
            k += 1
        return k


@dataclass(frozen=True)
class EnvelopeResult:
    B_tokens: float
    B_eff_tokens: float
    beta: float
    M_knee: int
    phi_closed: float
    min_m_buf: float
    static_m_buf: float
    D_0: int
    k_tol_eff: int
    K_stage: Optional[int]
    bdp_headroom_strict: bool
    v1_h_gate: Optional[float]
    v1_rho_min: Optional[float]
    v1_K_rec: Optional[int]
    a_eff: float = 0.0
    D_pert: int = 0
    m_eff: Optional[float] = None
    bonferroni_drift_headroom: Optional[bool] = None
    h_handoff_min: Optional[float] = None
    coupled_delay_rounding_ok: bool = True
    static_two_rate_m_buf: Optional[float] = None
    a_eff_exact: Optional[Fraction] = None
    beta_exact: Optional[Fraction] = None
    D_delayed_pert: int = 0
    tau_act: int = 0
    h_floor_eff: float = 0.0
    h_ho_upper: Optional[float] = None
    k_stage_float64_safe: Optional[bool] = None
    ieee754_boundary_drift: bool = False
    h_floor_shutdown: float = 0.0
    h_floor_reactive: float = 0.0
    bdp_headroom_2da: bool = False
    bonferroni_delayed_b_eff_headroom: Optional[bool] = None


def compute_safe_envelope(
    *,
    g_act: Number,
    g_bak: Number,
    a_tgt: Number,
    a_max: Number,
    g_aci: Number,
    B_max: Number = 1.0,
    tau_d: int = 0,
    m_buf: Optional[Number] = None,
    h_floor: Number = 0.0,
    d_a: Number = 0.0,
    d_h: Number = 0.0,
    p_bar_sum: Optional[Number] = None,
    tau_act: int = 0,
    reject_float_boundary_drift: bool = False,
    require_float64_k_stage_margin: bool = False,
) -> EnvelopeResult:
    """Fail-closed parameter synthesizer matching Lean Theorems 3.1-6.3 and Proposition 4.1.

    Note on combined delay and perturbation (`tau_d > 0` and `d_a > 0`):
    Mechanized in Lean 4 by `thm11c_coupled_delay_rounding_escrow` (with exact-equality
    sharpness `thm11c_coupled_cap_violation_cex` at `a_max <= tau_d * g_aci + d_a`).
    `compute_safe_envelope` enforces the strict coupled cap `tau_d * g_aci + d_a < a_max`
    for active clamped-tick dispatch; `D_pert` is the delay-free Credit-Escrow perturbed
    dwell bound (`thm11c`), `D_delayed_pert` is the conservative raw-delay (non-escrow)
    perturbed dwell upper bound, `bdp_headroom_strict` checks `thm11c`'s exact threshold
    `a_max - tau_d * g_aci > d_a`, and `bdp_headroom_2da` exposes the `> 2 * d_a` margin.
    """
    if isinstance(tau_d, bool) or not isinstance(tau_d, int) or tau_d < 0:
        raise ValueError(f"tau_d must be a non-negative integer; got {tau_d}")
    if isinstance(tau_act, bool) or not isinstance(tau_act, int) or tau_act < 0:
        raise ValueError(f"tau_act must be a non-negative integer; got {tau_act}")
    if not isinstance(reject_float_boundary_drift, bool):
        raise ValueError("reject_float_boundary_drift must be a bool")
    if not isinstance(require_float64_k_stage_margin, bool):
        raise ValueError("require_float64_k_stage_margin must be a bool")

    g_act_f = _to_exact_fraction(g_act, "g_act")
    g_bak_f = _to_exact_fraction(g_bak, "g_bak")
    a_tgt_f = _to_exact_fraction(a_tgt, "a_tgt")
    a_max_f = _to_exact_fraction(a_max, "a_max")
    g_aci_f = _to_exact_fraction(g_aci, "g_aci")
    B_max_f = _to_exact_fraction(B_max, "B_max")
    h_floor_f = _to_exact_fraction(h_floor, "h_floor")
    d_a_f = _to_exact_fraction(d_a, "d_a")
    d_h_f = _to_exact_fraction(d_h, "d_h")
    m_buf_f = _to_exact_fraction(m_buf, "m_buf") if m_buf is not None else None
    p_bar_f = _to_exact_fraction(p_bar_sum, "p_bar_sum") if p_bar_sum is not None else None

    if not (Fraction(0) < g_act_f < Fraction(1)):
        raise ValueError(f"g_act must lie in (0, 1); got {g_act}")
    if not (Fraction(0) <= g_bak_f <= g_act_f):
        raise ValueError(f"g_bak must satisfy 0 <= g_bak <= g_act; got {g_bak} > {g_act}")
    if not (Fraction(0) < a_tgt_f < Fraction(1)):
        raise ValueError(f"a_tgt must lie in (0, 1); got {a_tgt}")
    if not (a_max_f > 0 and g_aci_f > 0 and B_max_f > 0):
        raise ValueError("a_max, g_aci, and B_max must be strictly positive")
    if h_floor_f < 0:
        raise ValueError(f"h_floor must be non-negative; got {h_floor}")
    if d_a_f < 0 or d_h_f < 0:
        raise ValueError(f"d_a and d_h must be non-negative; got d_a={d_a}, d_h={d_h}")
    if m_buf_f is not None and m_buf_f <= 0:
        raise ValueError(f"m_buf must be strictly positive when supplied; got {m_buf}")
    if p_bar_f is not None and not (Fraction(0) <= p_bar_f <= Fraction(1)):
        raise ValueError(f"p_bar_sum must lie in [0, 1]; got {p_bar_sum}")

    # Theorem 3.4 rounding guards on ACI perturbation d_a
    def _dec_intent(v: Number) -> Fraction:
        return Fraction(str(v)) if isinstance(v, float) else _to_exact_fraction(v, "param")

    ieee754_drift_reasons: list[str] = []
    if d_a_f > 0:
        if d_a_f >= g_aci_f * a_tgt_f or d_a_f >= g_aci_f * (1 - a_tgt_f):
            raise ValueError(
                f"Theorem 3.4 guard violated: d_a={d_a} must be < g_aci*min(a_tgt, 1-a_tgt)"
            )
        if d_a_f >= a_max_f:
            raise ValueError(f"Theorem 3.4(2) guard violated: d_a={d_a} must be < a_max={a_max}")
        if any(isinstance(v, float) for v in (d_a, g_aci, a_tgt)):
            try:
                da_dec_f = _dec_intent(d_a)
                ga_dec_f = _dec_intent(g_aci)
                at_dec_f = _dec_intent(a_tgt)
                if da_dec_f >= ga_dec_f * at_dec_f or da_dec_f >= ga_dec_f * (1 - at_dec_f):
                    ieee754_drift_reasons.append("d_a >= g_aci*min(a_tgt, 1-a_tgt)")
            except (ValueError, ZeroDivisionError):
                pass
        if any(isinstance(v, float) for v in (d_a, a_max)):
            try:
                if _dec_intent(d_a) >= _dec_intent(a_max):
                    ieee754_drift_reasons.append("d_a >= a_max")
            except (ValueError, ZeroDivisionError):
                pass

    a_eff_f = a_tgt_f + d_a_f / g_aci_f
    a_live_f = a_tgt_f - d_a_f / g_aci_f

    B_tokens_f = a_max_f / g_aci_f
    if B_tokens_f < Fraction(tau_d, 1):
        raise ValueError(
            f"Credit-Escrow guard violated: B={_safe_float_exact(B_tokens_f):.6g} < tau_d={tau_d}"
        )
    if tau_d > 0 and any(isinstance(v, float) for v in (a_max, g_aci)):
        try:
            if _dec_intent(a_max) < Fraction(tau_d, 1) * _dec_intent(g_aci):
                ieee754_drift_reasons.append("a_max < tau_d*g_aci")
        except (ValueError, ZeroDivisionError):
            pass
    coupled_ok = (
        (Fraction(tau_d, 1) * g_aci_f + d_a_f < a_max_f)
        if (tau_d > 0 and d_a_f > 0)
        else (Fraction(tau_d, 1) * g_aci_f + d_a_f <= a_max_f)
    )
    if tau_d > 0 and d_a_f > 0 and not coupled_ok:
        raise ValueError(
            f"Strict coupled delay-rounding cap guard violated: tau_d*g_aci + d_a >= a_max "
            f"(tau_d={tau_d}, g_aci={_safe_float_exact(g_aci_f):.6g}, d_a={_safe_float_exact(d_a_f):.6g}, a_max={_safe_float_exact(a_max_f):.6g})"
        )
    if tau_d > 0 and d_a_f > 0 and any(isinstance(v, float) for v in (g_aci, d_a, a_max)):
        try:
            if Fraction(tau_d, 1) * _dec_intent(g_aci) + _dec_intent(d_a) >= _dec_intent(a_max):
                ieee754_drift_reasons.append("tau_d*g_aci + d_a >= a_max")
        except (ValueError, ZeroDivisionError):
            pass

    # Conservative post-clamp beta_eff = B + 1 - a_tgt covers both pre- and post-clamp (Thm 3.4)
    beta_f = B_tokens_f + 1 - a_tgt_f
    M = _floor_frac(beta_f / (1 - a_eff_f))
    B_eff_f = B_tokens_f - tau_d
    D_0 = _ceil_frac((1 - a_tgt_f) / a_tgt_f)
    step_lo_f = g_aci_f * a_tgt_f - d_a_f
    trough_one_f = g_aci_f * (1 - a_tgt_f) + d_a_f
    D_pert = _ceil_frac(trough_one_f / step_lo_f)
    # Conservative raw-delay (non-escrow) perturbed dwell upper bound; Credit-Escrow obeys D_pert (Thm 6.3(1))
    D_delayed_pert = (
        D_pert
        if tau_d == 0
        else tau_d + _ceil_frac((Fraction(tau_d + 1, 1) * trough_one_f) / step_lo_f)
    )
    # Liveness/anti-chatter headroom under worst-case downward perturbation eta = -d_a
    headroom_f = a_max_f - tau_d * g_aci_f - d_a_f
    k_tol_eff = (
        max(0, _ceil_frac(headroom_f / (g_aci_f * (1 - a_live_f))) - 1)
        if headroom_f > 0
        else 0
    )
    if any(isinstance(v, float) for v in (a_max, g_aci, a_tgt, d_a)):
        try:
            am_dec = _dec_intent(a_max)
            ga_dec = _dec_intent(g_aci)
            at_dec = _dec_intent(a_tgt)
            da_dec = _dec_intent(d_a)
            if ga_dec > 0 and Fraction(0) < at_dec < Fraction(1):
                a_eff_dec = at_dec + da_dec / ga_dec
                a_live_dec = at_dec - da_dec / ga_dec
                if a_eff_dec < Fraction(1):
                    beta_dec = am_dec / ga_dec + Fraction(1) - at_dec
                    M_dec = _floor_frac(beta_dec / (Fraction(1) - a_eff_dec))
                    if M != M_dec:
                        ieee754_drift_reasons.append("M_knee_decimal_intent")
                if a_live_dec < Fraction(1):
                    hr_dec = am_dec - Fraction(tau_d, 1) * ga_dec - da_dec
                    k_tol_dec = (
                        max(0, _ceil_frac(hr_dec / (ga_dec * (Fraction(1) - a_live_dec))) - 1)
                        if hr_dec > 0
                        else 0
                    )
                    if k_tol_eff > k_tol_dec:
                        ieee754_drift_reasons.append("k_tol_eff_decimal_intent")
                        k_tol_eff = k_tol_dec
        except (ValueError, ZeroDivisionError):
            pass

    # Theorem 3.4(3) / Theorem 4.4(3) barrier rounding effective target margin m_eff
    m_eff_f: Optional[Fraction] = m_buf_f
    if d_h_f > 0 and g_bak_f == 0:
        raise ValueError(
            f"Theorem 4.4(3) barrier-rounding guard violated: d_h={d_h} > 0 is unabsorbable when g_bak == 0"
        )
    if m_buf_f is not None and d_h_f > 0:
        if d_h_f >= g_bak_f * m_buf_f:
            raise ValueError(
                f"Theorem 4.4(3) barrier-rounding guard violated: d_h={d_h} >= g_bak*m_buf"
            )
        if any(isinstance(v, float) for v in (d_h, g_bak, m_buf)):
            try:
                if _dec_intent(d_h) >= _dec_intent(g_bak) * _dec_intent(m_buf):
                    ieee754_drift_reasons.append("d_h >= g_bak*m_buf")
            except (ValueError, ZeroDivisionError):
                pass
        m_eff_f = m_buf_f - d_h_f / g_bak_f

    # Zero-delay Theorem 5.2 / Corollary 5.1 drift headroom requires tau_d == 0 and d_a == 0,
    # with r <= B_tokens and 0 < p_bar_sum < a_tgt. Delayed Credit-Escrow Foster-Lyapunov
    # readiness (Theorem 6.4, tau_d > 0, d_a == 0) requires (tau_d + 1) * a_tgt <= B_eff
    # (equivalently tau_d * r + r <= B - tau_d) and is exposed via bonferroni_delayed_b_eff_headroom.
    bonf_ok: Optional[bool] = None
    bonf_delayed_ok: Optional[bool] = None
    if p_bar_f is not None:
        bonf_ok = (
            tau_d == 0
            and d_a_f == 0
            and Fraction(0, 1) < p_bar_f < a_tgt_f
            and a_tgt_f <= B_eff_f
        )
        bonf_delayed_ok = (
            tau_d > 0
            and d_a_f == 0
            and Fraction(0, 1) < p_bar_f < a_tgt_f
            and B_eff_f >= Fraction(tau_d + 1, 1) * a_tgt_f
        )
        if bonf_ok and any(isinstance(v, float) for v in (p_bar_sum, a_tgt, g_aci, a_max)):
            try:
                pb_dec = _dec_intent(p_bar_sum)
                at_dec = _dec_intent(a_tgt)
                ga_dec = _dec_intent(g_aci)
                am_dec = _dec_intent(a_max)
                b_eff_dec = am_dec / ga_dec - Fraction(tau_d, 1)
                if not (Fraction(0, 1) < pb_dec < at_dec and at_dec <= b_eff_dec):
                    ieee754_drift_reasons.append("bonferroni_drift_headroom_decimal_intent")
                    bonf_ok = False
            except (ValueError, ZeroDivisionError):
                pass
        if bonf_delayed_ok and any(isinstance(v, float) for v in (p_bar_sum, a_tgt, g_aci, a_max)):
            try:
                pb_dec = _dec_intent(p_bar_sum)
                at_dec = _dec_intent(a_tgt)
                ga_dec = _dec_intent(g_aci)
                am_dec = _dec_intent(a_max)
                b_eff_dec = am_dec / ga_dec - Fraction(tau_d, 1)
                if not (Fraction(0, 1) < pb_dec < at_dec and b_eff_dec >= Fraction(tau_d + 1, 1) * at_dec):
                    ieee754_drift_reasons.append("bonferroni_delayed_b_eff_headroom_decimal_intent")
                    bonf_delayed_ok = False
            except (ValueError, ZeroDivisionError):
                pass

    h_floor_shutdown_f = h_floor_f + Fraction(tau_act, 1) * (B_max_f + d_h_f)
    h_floor_reactive_f = (
        h_floor_f + Fraction(tau_act + 1, 1) * (B_max_f + d_h_f)
        if tau_act > 0
        else h_floor_f
    )
    h_floor_eff_f = h_floor_reactive_f
    h_ho_upper_f64: Optional[float] = None
    if g_bak_f == 0:
        phi_dec: Optional[Decimal] = None
        phi = float("inf")
        h_ho_dec: Optional[Decimal] = None
        h_ho_upper_f64 = float("inf")
        h_handoff_min = float("inf")
        min_m_buf = float("inf")
        static_two_rate_m_buf = float("inf")
    else:
        phi_dec = _phi_two_rate_dec(g_act_f, g_bak_f, a_eff_f, beta_f, M)
        phi = _safe_float_upper(phi_dec)
        with localcontext() as ctx:
            ctx.prec = max(96, _DEC_BASE_PREC)
            h_ho_dec = _dec_from_frac(h_floor_eff_f) + _dec_from_frac(B_max_f) * phi_dec
            # Theorem 4.4(3) + outbound actuation lag reserve shift (tau_act * (B_max + d_h))
            min_m_buf_dec = h_ho_dec + _dec_from_frac(d_h_f / g_bak_f)
        h_ho_upper_f64 = _safe_float_upper(h_ho_dec)
        h_handoff_min = h_ho_upper_f64
        min_m_buf = _safe_float_upper(min_m_buf_dec)
        static_two_rate_m_buf = _safe_float_upper(h_floor_eff_f + B_max_f / g_act_f + d_h_f / g_bak_f)

    def _check_f64_k_stage_progress(target_h_f64: float) -> tuple[bool, float]:
        if m_eff_f is None or m_buf_f is None:
            return False, float("inf")
        try:
            m_eff_64 = _safe_float_exact(m_eff_f)
            m_buf_64 = float(m_buf_f)
            d_h_64 = float(d_h_f)
            g_bak_64 = float(g_bak_f)
        except OverflowError:
            return False, float("inf")
        if (
            not all(math.isfinite(x) for x in (target_h_f64, m_eff_64, m_buf_64, d_h_64, g_bak_64))
            or g_bak_64 <= 0.0
            or (1.0 - g_bak_64) >= 1.0
        ):
            return False, float("inf")
        scale = max(1.0, abs(target_h_f64), abs(g_bak_64 * m_buf_64), abs(d_h_64))
        ulp_gap_val = 32.0 * math.ulp(scale) / g_bak_64
        h_prev = math.nextafter(target_h_f64, -math.inf)
        f64_next = (1.0 - g_bak_64) * h_prev + g_bak_64 * m_buf_64 - d_h_64
        ok_step = bool(
            math.isfinite(ulp_gap_val)
            and math.isfinite(f64_next)
            and m_eff_64 > target_h_f64 + ulp_gap_val
            and f64_next > h_prev
            and f64_next >= target_h_f64
        )
        return ok_step, ulp_gap_val

    K_stage: Optional[int] = None
    k_stage_f64_safe: Optional[bool] = None
    if m_eff_f is not None and g_bak_f > 0 and h_ho_dec is not None and h_ho_upper_f64 is not None:
        K_stage = _compute_k_stage_dec(m_eff_f, g_bak_f, h_ho_dec)
        if K_stage is not None:
            k_stage_f64_safe, ulp_gap = _check_f64_k_stage_progress(h_ho_upper_f64)
        else:
            k_stage_f64_safe = False
            ulp_gap = float("inf")
        if require_float64_k_stage_margin and not k_stage_f64_safe:
            raise ValueError(
                f"Float64 K_stage ULP stall or cancellation risk: m_eff={_safe_float_exact(m_eff_f)!r} "
                f"vs h_ho={h_ho_upper_f64!r} (required margin > {ulp_gap:.3e})"
            )

    v1_h_gate: Optional[float] = None
    v1_rho_min: Optional[float] = None
    v1_K_rec: Optional[int] = None
    if (
        m_eff_f is not None
        and B_max_f + h_floor_eff_f < m_eff_f
        and g_act_f * (m_eff_f - h_floor_eff_f) < B_max_f
    ):
        prop41_dec_ok = True
        if any(isinstance(v, float) for v in (g_act, g_bak, B_max, m_buf, h_floor, d_h)):
            try:
                ga_dec = _dec_intent(g_act)
                gb_dec = _dec_intent(g_bak)
                bm_dec = _dec_intent(B_max)
                mb_dec = _dec_intent(m_buf)
                hf_dec = _dec_intent(h_floor)
                dh_dec = _dec_intent(d_h)
                me_dec = mb_dec - (dh_dec / gb_dec if dh_dec > 0 else Fraction(0))
                shift_mul = Fraction(tau_act + 1, 1) if tau_act > 0 else Fraction(0, 1)
                hfe_dec = hf_dec + shift_mul * (bm_dec + dh_dec)
                if not (bm_dec + hfe_dec < me_dec and ga_dec * (me_dec - hfe_dec) < bm_dec):
                    ieee754_drift_reasons.append("prop41_reserve_floor_decimal_intent")
                    prop41_dec_ok = False
            except (ValueError, ZeroDivisionError):
                pass
        if prop41_dec_ok:
            v1_h_gate = _safe_float_upper((B_max_f + h_floor_eff_f - g_act_f * m_eff_f) / (1 - g_act_f))
            v1_rho_min = _safe_float_exact(g_act_f * (m_eff_f - h_floor_eff_f) / B_max_f)
            v1_K_rec = _compute_v1_k_rec_exact(g_act_f, m_eff_f, B_max_f, h_floor_eff_f)

    bdp_strict = (a_max_f - tau_d * g_aci_f > d_a_f)
    if bdp_strict and any(isinstance(v, float) for v in (a_max, g_aci, d_a)):
        try:
            if not (_dec_intent(a_max) - Fraction(tau_d, 1) * _dec_intent(g_aci) > _dec_intent(d_a)):
                ieee754_drift_reasons.append("bdp_headroom_strict_decimal_intent")
                bdp_strict = False
        except (ValueError, ZeroDivisionError):
            pass

    bdp_2da = (a_max_f - tau_d * g_aci_f > 2 * d_a_f)
    if bdp_2da and any(isinstance(v, float) for v in (a_max, g_aci, d_a)):
        try:
            if not (_dec_intent(a_max) - Fraction(tau_d, 1) * _dec_intent(g_aci) > 2 * _dec_intent(d_a)):
                ieee754_drift_reasons.append("bdp_headroom_2da_decimal_intent")
                bdp_2da = False
        except (ValueError, ZeroDivisionError):
            pass

    ieee754_drift = bool(ieee754_drift_reasons)
    if ieee754_drift:
        msg_drift = (
            "IEEE-754 binary64 boundary drift detected: decimal intent violated ("
            + ", ".join(ieee754_drift_reasons)
            + ") via float64 representation."
        )
        if reject_float_boundary_drift:
            raise ValueError(msg_drift)
        warnings.warn(msg_drift, UserWarning, stacklevel=2)

    return EnvelopeResult(
        B_tokens=_safe_float_exact(B_tokens_f),
        B_eff_tokens=_safe_float_exact(B_eff_f),
        beta=_safe_float_exact(beta_f),
        M_knee=M,
        phi_closed=phi,
        min_m_buf=min_m_buf,
        static_m_buf=_safe_float_upper(h_floor_eff_f + B_max_f / g_act_f + d_h_f / g_act_f),
        D_0=D_0,
        k_tol_eff=k_tol_eff,
        K_stage=K_stage,
        bdp_headroom_strict=bdp_strict,
        v1_h_gate=v1_h_gate,
        v1_rho_min=v1_rho_min,
        v1_K_rec=v1_K_rec,
        a_eff=_safe_float_exact(a_eff_f),
        D_pert=D_pert,
        m_eff=_safe_float_exact(m_eff_f) if m_eff_f is not None else None,
        bonferroni_drift_headroom=bonf_ok,
        h_handoff_min=h_handoff_min,
        coupled_delay_rounding_ok=coupled_ok,
        static_two_rate_m_buf=static_two_rate_m_buf,
        a_eff_exact=a_eff_f,
        beta_exact=beta_f,
        D_delayed_pert=D_delayed_pert,
        tau_act=tau_act,
        h_floor_eff=_safe_float_exact(h_floor_eff_f),
        h_ho_upper=h_ho_upper_f64,
        k_stage_float64_safe=k_stage_f64_safe,
        ieee754_boundary_drift=ieee754_drift,
        h_floor_shutdown=_safe_float_exact(h_floor_shutdown_f),
        h_floor_reactive=_safe_float_exact(h_floor_reactive_f),
        bdp_headroom_2da=bdp_2da,
        bonferroni_delayed_b_eff_headroom=bonf_delayed_ok,
    )


class SelfBoundingShield:
    """O(1) exact-Fraction ACK-tracked Credit-Escrow, 3-mode automaton, and Proposition 4.1 reserve-floor shield."""

    __slots__ = (
        "a_max", "g_aci", "a_tgt", "tau_d", "g_act", "g_bak", "B_max", "m_buf",
        "h_floor", "h_floor_raw", "h_floor_shutdown", "h_floor_reactive",
        "h_handoff", "d_a", "d_h", "tau_act", "in_flight", "mode", "lag_fault",
        "_tick_open", "_pending_act", "_act_ring", "_ring_pos", "_window_act",
        "_a_max_f", "_g_aci_f", "_a_tgt_f", "_g_act_f", "_g_bak_f", "_B_max_f",
        "_m_buf_f", "_h_floor_f", "_h_floor_shutdown_f", "_h_floor_reactive_f",
        "_h_handoff_f", "_d_a_f", "_d_h_f", "_a_conf_f",
        "_zero_drift_aci_blocked", "_allow_unbounded_zero_drift_aci",
    )

    def __init__(
        self,
        *,
        a_max: Number,
        g_aci: Number,
        a_tgt: Number,
        tau_d: int = 0,
        g_act: Number = Fraction(1, 5),
        g_bak: Optional[Number] = None,
        B_max: Number = Fraction(1, 1),
        m_buf: Number = Fraction(21, 5),
        h_floor: Number = Fraction(0, 1),
        h_handoff: Optional[Number] = None,
        d_a: Number = Fraction(0, 1),
        d_h: Number = Fraction(0, 1),
        tau_act: int = 0,
        reject_float_boundary_drift: bool = False,
        require_float64_k_stage_margin: bool = False,
        allow_unbounded_zero_drift_aci: bool = False,
    ) -> None:
        """Initialize the O(1) exact-Fraction runtime shield.

        Note on outbound actuation lag (`tau_act > 0`):
        When `tau_act > 0`, Credit-Escrow feedback tracking requires `tau_d >= tau_act`
        so unexecuted outbound commands remain tracked inside `in_flight`.
        `self.h_floor_raw` stores the unshifted caller floor `h_floor`,
        `self.h_floor_shutdown = h_floor + tau_act * (B_max + d_h)` is the one-shot
        pre-commanded `t_cmd = 0` permanent shutdown floor (Theorem 6.3(3)), and
        `self.h_floor_reactive = h_floor + (tau_act + 1) * (B_max + d_h)` (equal to
        `self.h_floor`) is the reactive crossing margin enforced by `step_dispatch`
        and `damped_authority` (when `tau_act == 0`, both equal `h_floor`).

        Note on combined `(tau_d > 0, d_a > 0)`:
        The Lean 4 formalization mechanizes coupled variable-delay Credit-Escrow
        plus post-clamp rounding (`thm11c_coupled_delay_rounding_escrow` and
        `thm11c_coupled_cap_violation_cex`) under the coupled cap
        `tau_d * g_aci + d_a <= a_max` (strict `<` for zero-breach clamped
        dispatch). A `UserWarning` is still emitted in combined mode advising
        callers to verify `bdp_headroom_2da` (`a_max - tau_d * g_aci > 2 * d_a`)
        for continuous zero-miss operational margin.
        """
        if isinstance(tau_d, bool) or not isinstance(tau_d, int) or tau_d < 0:
            raise ValueError(f"tau_d must be a non-negative integer; got {tau_d}")
        if isinstance(tau_act, bool) or not isinstance(tau_act, int) or tau_act < 0:
            raise ValueError(f"tau_act must be a non-negative integer; got {tau_act}")
        if tau_act > 0 and tau_d < tau_act:
            raise ValueError(
                f"Outbound actuation lag tau_act={tau_act} requires tau_d >= tau_act "
                f"so outbound unexecuted commands remain tracked in in_flight (got tau_d={tau_d})"
            )
        if not isinstance(reject_float_boundary_drift, bool):
            raise ValueError("reject_float_boundary_drift must be a bool")
        if not isinstance(require_float64_k_stage_margin, bool):
            raise ValueError("require_float64_k_stage_margin must be a bool")
        if not isinstance(allow_unbounded_zero_drift_aci, bool):
            raise ValueError("allow_unbounded_zero_drift_aci must be a bool")

        def _dec_intent(v: Number) -> Fraction:
            return Fraction(str(v)) if isinstance(v, float) else _to_exact_fraction(v, "param")

        a_max_f = _to_exact_fraction(a_max, "a_max")
        g_aci_f = _to_exact_fraction(g_aci, "g_aci")
        a_tgt_f = _to_exact_fraction(a_tgt, "a_tgt")
        g_act_f = _to_exact_fraction(g_act, "g_act")
        g_bak_f = _to_exact_fraction(g_bak, "g_bak") if g_bak is not None else g_act_f
        B_max_f = _to_exact_fraction(B_max, "B_max")
        m_buf_f = _to_exact_fraction(m_buf, "m_buf")
        h_floor_f = _to_exact_fraction(h_floor, "h_floor")
        d_a_f = _to_exact_fraction(d_a, "d_a")
        d_h_f = _to_exact_fraction(d_h, "d_h")

        if a_max_f <= 0 or g_aci_f <= 0 or not (Fraction(0) < a_tgt_f < Fraction(1)):
            raise ValueError("Invalid ACI parameters")
        if not (Fraction(0) < g_act_f < Fraction(1)) or not (Fraction(0) <= g_bak_f <= g_act_f):
            raise ValueError("Invalid barrier recharge parameters")
        if B_max_f <= 0 or m_buf_f <= 0 or h_floor_f < 0:
            raise ValueError("Invalid barrier parameters")
        if d_a_f < 0:
            raise ValueError(f"d_a must be non-negative; got {d_a}")
        if d_h_f < 0:
            raise ValueError(f"d_h must be non-negative; got {d_h}")
        h_floor_shutdown_f = h_floor_f + Fraction(tau_act, 1) * (B_max_f + d_h_f)
        h_floor_reactive_f = (
            h_floor_f + Fraction(tau_act + 1, 1) * (B_max_f + d_h_f)
            if tau_act > 0
            else h_floor_f
        )
        h_floor_eff_f = h_floor_reactive_f
        if h_floor_eff_f > m_buf_f:
            raise ValueError(
                f"effective reactive h_floor={_safe_float_exact(h_floor_eff_f):.6f} (with tau_act={tau_act}) "
                f"must satisfy <= m_buf={_safe_float_exact(m_buf_f):.6f}"
            )
        if any(isinstance(v, float) for v in (h_floor, B_max, d_h, m_buf)):
            try:
                shift_mul = Fraction(tau_act + 1, 1) if tau_act > 0 else Fraction(0, 1)
                if _dec_intent(h_floor) + shift_mul * (_dec_intent(B_max) + _dec_intent(d_h)) > _dec_intent(m_buf):
                    msg_hf = "IEEE-754 binary64 boundary drift detected: decimal intent violated (h_floor_eff > m_buf)."
                    if reject_float_boundary_drift:
                        raise ValueError(msg_hf)
                    warnings.warn(msg_hf, UserWarning, stacklevel=2)
            except ZeroDivisionError:
                pass
        if d_a_f > 0 and (
            d_a_f >= g_aci_f * a_tgt_f
            or d_a_f >= g_aci_f * (1 - a_tgt_f)
            or d_a_f >= a_max_f
        ):
            raise ValueError(f"Theorem 3.4 guard violated for d_a={d_a}")
        if a_max_f < tau_d * g_aci_f:
            raise ValueError(
                f"Escrow cap guard violated: a_max={a_max} < tau_d*g_aci={_safe_float_exact(Fraction(tau_d, 1) * g_aci_f)}"
            )
        if tau_d > 0 and d_a_f > 0 and Fraction(tau_d, 1) * g_aci_f + d_a_f >= a_max_f:
            raise ValueError(
                f"Strict coupled delay-rounding cap guard violated: tau_d*g_aci + d_a >= a_max "
                f"(tau_d={tau_d}, g_aci={_safe_float_exact(g_aci_f):.6g}, d_a={_safe_float_exact(d_a_f):.6g}, a_max={_safe_float_exact(a_max_f):.6g})"
            )

        self.tau_act = tau_act
        # Forward raw caller inputs so compute_safe_envelope sees float types for IEEE-754 drift checks
        env = compute_safe_envelope(
            g_act=g_act,
            g_bak=(g_bak if g_bak is not None else g_act),
            a_tgt=a_tgt,
            a_max=a_max,
            g_aci=g_aci,
            B_max=B_max,
            tau_d=tau_d,
            m_buf=m_buf,
            h_floor=h_floor,
            d_a=d_a,
            d_h=d_h,
            tau_act=tau_act,
            reject_float_boundary_drift=reject_float_boundary_drift,
            require_float64_k_stage_margin=require_float64_k_stage_margin,
        )

        if g_bak_f > 0:
            min_req_f = _to_exact_fraction(env.min_m_buf, "min_m_buf")
            if env.h_ho_upper is None:
                raise ValueError("h_ho_upper unavailable when g_bak > 0")
            h_ho_unshifted_f = _to_exact_fraction(env.h_ho_upper, "h_ho_upper")
            m_eff_f = m_buf_f - (d_h_f / g_bak_f if d_h_f > 0 else Fraction(0, 1))
            if m_buf_f <= min_req_f:
                raise ValueError(
                    f"Theorem 5.5 buffer guard violated: m_buf={_safe_float_exact(m_buf_f):.6f} <= "
                    f"certified min_m_buf={env.min_m_buf:.6f} (strict slack required for finite staging)"
                )
            if h_handoff is None:
                h_handoff_f = h_ho_unshifted_f
            else:
                h_handoff_f = _to_exact_fraction(h_handoff, "h_handoff")
                if h_handoff_f < 0:
                    raise ValueError("h_handoff must be non-negative")
                if h_handoff_f < h_ho_unshifted_f:
                    raise ValueError(
                        f"Theorem 5.5 Flushed Entry Guard violated: h_handoff={_safe_float_exact(h_handoff_f):.6f} "
                        f"< certified h_ho={_safe_float_exact(h_ho_unshifted_f):.6f}"
                    )
            if h_handoff_f >= m_eff_f:
                raise ValueError(
                    f"Theorem 5.5 / 4.4(3) finite-staging guard violated: h_handoff={_safe_float_exact(h_handoff_f):.6f} "
                    f">= m_eff={_safe_float_exact(m_eff_f):.6f} (causes asymptotic staging deadlock under d_h={_safe_float_exact(d_h_f):.6f})"
                )
            if h_handoff is not None and any(
                isinstance(v, float) for v in (h_handoff, m_buf, d_h, g_bak if g_bak is not None else g_act)
            ):
                try:
                    gb_raw = g_bak if g_bak is not None else g_act
                    me_dec = _dec_intent(m_buf) - (_dec_intent(d_h) / _dec_intent(gb_raw) if _dec_intent(d_h) > 0 else Fraction(0))
                    if _dec_intent(h_handoff) >= me_dec:
                        msg_ho = "IEEE-754 binary64 boundary drift detected: decimal intent violated (h_handoff >= m_eff)."
                        if reject_float_boundary_drift:
                            raise ValueError(msg_ho)
                        warnings.warn(msg_ho, UserWarning, stacklevel=2)
                except ZeroDivisionError:
                    pass
            if require_float64_k_stage_margin:
                try:
                    hh_64 = _safe_float_upper(h_handoff_f)
                    me_64 = _safe_float_exact(m_eff_f)
                    mb_64 = float(m_buf_f)
                    dh_64 = float(d_h_f)
                    gb_64 = float(g_bak_f)
                except OverflowError:
                    raise ValueError("Float64 K_stage overflow on explicit h_handoff")
                scale_h = max(1.0, abs(hh_64), abs(gb_64 * mb_64), abs(dh_64))
                ulp_h = 32.0 * math.ulp(scale_h) / gb_64 if gb_64 > 0.0 else float("inf")
                h_prev_64 = math.nextafter(hh_64, -math.inf)
                h_next_64 = (1.0 - gb_64) * h_prev_64 + gb_64 * mb_64 - dh_64
                if (
                    not all(math.isfinite(x) for x in (hh_64, me_64, mb_64, dh_64, gb_64, ulp_h, h_next_64))
                    or not (me_64 > hh_64 + ulp_h and h_next_64 > h_prev_64 and h_next_64 >= hh_64)
                ):
                    raise ValueError(
                        f"Float64 K_stage ULP stall risk on resolved h_handoff={hh_64!r} vs m_eff={me_64!r}"
                    )
        else:
            # Zero-drift (g_bak == 0): Proposition 4.1 reserve-floor or explicit finite-horizon mode
            if h_handoff is None:
                h_handoff_f = m_buf_f
            else:
                h_handoff_f = _to_exact_fraction(h_handoff, "h_handoff")
                if h_handoff_f < h_floor_eff_f:
                    raise ValueError(
                        f"h_handoff={_safe_float_exact(h_handoff_f):.6f} must be >= effective h_floor={_safe_float_exact(h_floor_eff_f):.6f}"
                    )

        if tau_d > 0 and d_a_f > 0:
            warnings.warn(
                "Combined (tau_d > 0, d_a > 0) regime certified by thm11c_coupled_delay_rounding_escrow "
                "(strict coupled cap tau_d*g_aci + d_a < a_max); verify bdp_headroom_strict before deployment.",
                UserWarning,
                stacklevel=2,
            )

        self._a_max_f = a_max_f
        self._g_aci_f = g_aci_f
        self._a_tgt_f = a_tgt_f
        self._g_act_f = g_act_f
        self._g_bak_f = g_bak_f
        self._B_max_f = B_max_f
        self._m_buf_f = m_buf_f
        self._h_floor_f = h_floor_eff_f
        self._h_floor_shutdown_f = h_floor_shutdown_f
        self._h_floor_reactive_f = h_floor_reactive_f
        self._h_handoff_f = h_handoff_f
        self._d_a_f = d_a_f
        self._d_h_f = d_h_f
        self._a_conf_f = a_max_f
        self._allow_unbounded_zero_drift_aci = allow_unbounded_zero_drift_aci
        self._zero_drift_aci_blocked = (
            g_bak_f == 0
            and g_act_f * (m_buf_f - h_floor_eff_f) < B_max_f
            and not allow_unbounded_zero_drift_aci
        )

        self.a_max = _require_finite(a_max_f, "a_max")
        self.g_aci = _require_finite(g_aci_f, "g_aci")
        self.a_tgt = _require_finite(a_tgt_f, "a_tgt")
        self.tau_d = tau_d
        self.g_act = _require_finite(g_act_f, "g_act")
        self.g_bak = _require_finite(g_bak_f, "g_bak")
        self.B_max = _require_finite(B_max_f, "B_max")
        self.m_buf = _require_finite(m_buf_f, "m_buf")
        self.h_floor_raw = _require_finite(h_floor_f, "h_floor")
        self.h_floor_shutdown = _require_finite(h_floor_shutdown_f, "h_floor_shutdown")
        self.h_floor_reactive = _require_finite(h_floor_reactive_f, "h_floor_reactive")
        self.h_floor = self.h_floor_reactive
        self.h_handoff = _require_finite(h_handoff_f, "h_handoff")
        self.d_a = _require_finite(d_a_f, "d_a")
        self.d_h = _require_finite(d_h_f, "d_h")

        self.in_flight = 0
        self.mode = "simplex"
        self.lag_fault = False
        self._tick_open = False
        self._pending_act = 0
        self._act_ring = [0] * tau_d
        self._ring_pos = 0
        self._window_act = 0

    @property
    def allow_unbounded_zero_drift_aci(self) -> bool:
        return self._allow_unbounded_zero_drift_aci

    @property
    def a_conf(self) -> float:
        return float(self._a_conf_f)

    @property
    def a_conf_exact(self) -> Fraction:
        return self._a_conf_f

    @property
    def e_obs_exact(self) -> Fraction:
        return self._a_conf_f - self._g_aci_f * self.in_flight

    @property
    def e_obs(self) -> float:
        return float(self.e_obs_exact)

    def _reset_window(self) -> None:
        for i in range(self.tau_d):
            self._act_ring[i] = 0
        self._ring_pos = 0
        self._window_act = 0

    def _push_window_act(self, act: int) -> None:
        if self.tau_d == 0:
            self._window_act = 0
            return
        old = self._act_ring[self._ring_pos]
        self._act_ring[self._ring_pos] = act
        self._ring_pos = (self._ring_pos + 1) % self.tau_d
        self._window_act += act - old

    def step_dispatch(self, *, h_val: Number, simplex_feasible: bool) -> tuple[str, int]:
        """O(1) fail-closed tick decision returning `(mode, act_bit in {0, 1})`.

        Fail-closed guarantees:
          - Rejects double `step_dispatch()` before `settle_tick()` (`RuntimeError`).
          - Rejects non-`bool` `simplex_feasible` (`ValueError`) before mutating state.
          - Non-numeric / non-finite `h_val` -> hold `"staging", 0` (or `"simplex", 0`
            only if `simplex_feasible is True` and `in_flight == 0`).
          - `h_val < h_floor_reactive` -> fail closed to `"staging", 0` even inside `"aci"`.
          - Sliding-window lag violation (`in_flight > _window_act` or `lag_fault`) ->
            latch `lag_fault = True`, fail closed to `"staging", 0` until `in_flight == 0`.
          - Entry into `"aci"` strictly enforces Flushed Entry Guard
            (`h_val >= h_handoff`, `in_flight == 0`, `not lag_fault`).
        """
        if self._tick_open:
            raise RuntimeError(
                "step_dispatch() called before previous tick was settled via settle_tick()"
            )
        if not isinstance(simplex_feasible, bool):
            raise ValueError(
                f"simplex_feasible must be a bool; got {type(simplex_feasible).__name__}"
            )

        h_f = _try_exact_fraction(h_val)
        self._tick_open = True
        self._pending_act = 0

        if self.in_flight == 0 and self.lag_fault:
            self.lag_fault = False
            self._reset_window()

        if self.in_flight > self._window_act:
            self.lag_fault = True
            self.mode = "staging"
            return self.mode, 0

        if h_f is None:
            if simplex_feasible and self.in_flight == 0 and not self.lag_fault:
                self.mode = "simplex"
                return self.mode, 0
            self.mode = "staging"
            return self.mode, 0

        if simplex_feasible:
            if self.in_flight == 0 and not self.lag_fault:
                self.mode = "simplex"
                return self.mode, 0
            self.mode = "staging"
            return self.mode, 0

        if h_f < self._h_floor_reactive_f:
            self.mode = "staging"
            return self.mode, 0

        if self.lag_fault:
            self.mode = "staging"
            return self.mode, 0

        if self._zero_drift_aci_blocked:
            self.mode = "staging"
            return self.mode, 0

        if self.mode == "simplex":
            self.mode = "staging"

        if self.mode == "staging":
            if h_f >= self._h_handoff_f and self.in_flight == 0:
                self.mode = "aci"
                self._a_conf_f = self._a_max_f
                self._reset_window()
            else:
                return self.mode, 0

        # Exact Fraction dispatch gate matching Lean Theorem 6.2/6.3 (0 < e_obs)
        act = 1 if self.e_obs_exact > 0 else 0
        self._pending_act = act
        self.in_flight += act
        return self.mode, act

    def settle_tick(
        self,
        *,
        ack_count: int = 0,
        breach_count: int = 0,
        eta: Number = 0,
    ) -> float:
        """Single-tick O(1) ACK settlement (strictly one refill per control tick).

        Supports `lag = 0` same-tick ACKs, variable lag `<= tau_d`, zero-ACK ticks
        (`ack_count = 0`), batched catch-up ACKs (`ack_count >= 2`), and optional
        bounded Theorem 3.4 perturbation `|eta| <= d_a`.
        """
        if not self._tick_open:
            raise RuntimeError(
                "settle_tick() called without a preceding step_dispatch(); "
                "aggregate all arriving ACKs into one settle_tick() call per tick"
            )
        if (
            isinstance(ack_count, bool)
            or isinstance(breach_count, bool)
            or not isinstance(ack_count, int)
            or not isinstance(breach_count, int)
        ):
            raise ValueError("ack_count and breach_count must be exact integers")
        if ack_count < 0 or breach_count < 0 or breach_count > ack_count:
            raise ValueError(f"Invalid ACK counts: ack={ack_count}, breach={breach_count}")
        if ack_count > self.in_flight:
            raise ValueError(f"ACK count {ack_count} exceeds in_flight {self.in_flight}")

        eta_f = _to_exact_fraction(eta, "eta")
        if abs(eta_f) > self._d_a_f:
            raise ValueError(f"Perturbation |eta|={abs(_safe_float_exact(eta_f))} exceeds d_a={self.d_a}")

        prev_mode = self.mode
        act_t = self._pending_act
        self.in_flight -= ack_count
        self._pending_act = 0
        self._tick_open = False
        self._push_window_act(act_t)

        if prev_mode == "aci" or ack_count > 0:
            nxt = self._a_conf_f + self._g_aci_f * (self._a_tgt_f - breach_count)
            self._a_conf_f = min(self._a_max_f, nxt) + eta_f

        if self.in_flight > self._window_act:
            self.lag_fault = True
            self.mode = "staging"
        elif self.in_flight == 0 and self.lag_fault:
            self.lag_fault = False
            self._reset_window()

        return self.e_obs

    def on_ack(self, *, ack_count: int = 1, breach_count: int = 0, eta: Number = 0) -> float:
        """Backward-compatible single-tick alias for `settle_tick()`."""
        return self.settle_tick(ack_count=ack_count, breach_count=breach_count, eta=eta)

    def damped_authority(self, h_val: Number) -> float:
        """Proposition 4.1 input-coupled authority cap rho_floor(h) in [0, 1].

        Strictly O(1) and fail-closed: returns `0.0` on non-numeric/non-finite
        `h_val` or whenever binary64 evaluation at `rho = 0.0` falls below
        `h_floor`, and rounds downward so `(1 - g_act)*h + g_act*m_buf - rho*B_max
        >= h_floor` holds in both exact rational arithmetic and IEEE-754 float64
        (including at the upper saturation boundary `rho = 1.0`).
        """
        h_f = _try_exact_fraction(h_val)
        if h_f is None:
            return 0.0
        raw_f = (
            (1 - self._g_act_f) * h_f + self._g_act_f * self._m_buf_f - self._h_floor_f - self._d_h_f
        ) / self._B_max_f
        if raw_f <= 0:
            return 0.0
        cand_exact_f = min(Fraction(1, 1), raw_f)
        h_flt = float(h_f) if abs(h_f) < Fraction(10**300, 1) else None
        if h_flt is not None:
            base_flt = (1.0 - self.g_act) * h_flt + self.g_act * self.m_buf - self.d_h
            if not math.isfinite(base_flt) or base_flt < self.h_floor:
                return 0.0
            if not math.isfinite(self.B_max) or self.B_max <= 0.0:
                return 0.0
            rho_flt = (base_flt - self.h_floor) / self.B_max
            if not math.isfinite(rho_flt) or rho_flt <= 0.0:
                return 0.0
            rho = min(1.0, float(cand_exact_f), rho_flt)
        else:
            rho = min(1.0, float(cand_exact_f))
        if not math.isfinite(rho) or rho <= 0.0:
            return 0.0
        # Strictly O(1) bounded directed downward rounding (at most 16 ULPs)
        for _ in range(16):
            exact_ok = (
                (1 - self._g_act_f) * h_f + self._g_act_f * self._m_buf_f
                - Fraction(rho) * self._B_max_f - self._d_h_f
                >= self._h_floor_f
            )
            flt_ok = (
                True
                if h_flt is None
                else (
                    (1.0 - self.g_act) * h_flt + self.g_act * self.m_buf
                    - rho * self.B_max - self.d_h
                    >= self.h_floor
                )
            )
            if exact_ok and flt_ok:
                return max(0.0, min(1.0, rho))
            if rho <= 0.0:
                return 0.0
            rho = math.nextafter(rho, -math.inf)
        return 0.0


def _run_self_tests() -> None:
    # 1. Zero-Delay Compositional Witness (B=3, tau_d=0, M=4, K_stage=33 exact / <=34 witness)
    w0 = compute_safe_envelope(
        g_act=Fraction(1, 5), g_bak=Fraction(1, 20), a_tgt=Fraction(1, 20),
        a_max=Fraction(1, 50), g_aci=Fraction(1, 150),
        B_max=1, tau_d=0, m_buf=Fraction(21, 5),
    )
    _require(w0.M_knee == 4 and w0.D_0 == 19 and w0.k_tol_eff == 3, f"w0 mismatch: {w0}")
    _require(w0.phi_closed < 3.46 and w0.K_stage == 33, f"w0 phi/K_stage mismatch: {w0}")

    # Exact integer boundary stress test (exact Fraction: 57/1000 / (1/50) = 57/20, beta = 19/5 = 4 * 19/20)
    w_exact = compute_safe_envelope(
        g_act=Fraction(1, 5), g_bak=Fraction(1, 20), a_tgt=Fraction(1, 20),
        a_max=Fraction(57, 1000), g_aci=Fraction(1, 50),
        B_max=1, tau_d=0, m_buf=Fraction(21, 5),
    )
    _require(w_exact.M_knee == 4 and w_exact.D_0 == 19, f"w_exact mismatch: {w_exact}")

    # 2. Delayed Credit-Escrow Witness (B=5, tau_d=2, B_eff=3, M=6, K_stage<=45)
    wd = compute_safe_envelope(
        g_act=Fraction(1, 5), g_bak=Fraction(1, 20), a_tgt=Fraction(1, 20),
        a_max=Fraction(1, 50), g_aci=Fraction(1, 250),
        B_max=1, tau_d=2, m_buf=Fraction(9, 2),
    )
    _require(
        wd.M_knee == 6 and wd.B_eff_tokens == 3.0 and wd.k_tol_eff == 3 and wd.bdp_headroom_strict,
        f"wd mismatch: {wd}",
    )
    _require(wd.phi_closed < 4.04 and wd.K_stage is not None and wd.K_stage <= 45, f"wd stage: {wd}")

    # 3. O(1) ACK-tracked variable jitter (lag in {0, 1, 2}, batched ACKs) + 3-mode transitions
    sh = SelfBoundingShield(
        a_max=Fraction(1, 50), g_aci=Fraction(1, 250), a_tgt=Fraction(1, 20), tau_d=2,
        g_act=Fraction(1, 5), g_bak=Fraction(1, 20), B_max=1, m_buf=Fraction(9, 2),
        h_floor=Fraction(1, 4),
    )
    rng = random.Random(2026)
    pending: dict[int, list[int]] = {}
    max_lock, cur_lock, batched = 0, 0, 0
    for t in range(1500):
        mode, act = sh.step_dispatch(h_val=Fraction(9, 2), simplex_feasible=(t < 10))
        if mode == "aci":
            if act == 1:
                cur_lock = 0
                et = 1 if rng.random() < 0.70 else 0
                lag = rng.randrange(3)
                pending.setdefault(t + lag, []).append(et)
            else:
                cur_lock += 1
                max_lock = max(max_lock, cur_lock)
        arr = pending.pop(t, [])
        if len(arr) >= 2:
            batched += 1
        sh.settle_tick(ack_count=len(arr), breach_count=sum(arr))
        _require(
            sh.e_obs_exact > -sh._g_aci_f * (1 - sh._a_tgt_f),
            f"exact lower invariant violated at t={t}: {sh.e_obs_exact}",
        )
        _require(not sh.lag_fault, f"unexpected lag_fault at t={t}")
    _require(max_lock <= 19 and batched > 0, f"max_lock={max_lock}, batched={batched}")

    # 4. Exact Fraction zero-drift regression (0.057 boundary, Witness 1, and a_tgt = 1/9)
    sh_057 = SelfBoundingShield(
        a_max=Fraction(57, 1000), g_aci=Fraction(1, 50), a_tgt=Fraction(1, 20),
        tau_d=0, g_act=Fraction(1, 2), g_bak=Fraction(1, 2),
        B_max=1, m_buf=Fraction(19, 10),
    )
    h_057 = Fraction(19, 10)
    acts_057 = []
    for _ in range(4):
        _, act_057 = sh_057.step_dispatch(h_val=h_057, simplex_feasible=False)
        sh_057.settle_tick(ack_count=act_057, breach_count=act_057)
        acts_057.append(act_057)
        h_057 = Fraction(1, 2) * h_057 + Fraction(1, 2) * Fraction(19, 10) - act_057
    _require(sum(acts_057) == 3 and h_057 >= Fraction(1, 10), f"0.057 drift regression: {acts_057}, h={h_057}")

    sh_19 = SelfBoundingShield(
        a_max=Fraction(1, 150), g_aci=Fraction(1, 150), a_tgt=Fraction(1, 9),
        tau_d=0, g_act=Fraction(1, 5), g_bak=Fraction(1, 5), m_buf=Fraction(5, 1),
    )
    cur_l, max_l = 0, 0
    for _ in range(200):
        _, a_19 = sh_19.step_dispatch(h_val=Fraction(5, 1), simplex_feasible=False)
        sh_19.settle_tick(ack_count=a_19, breach_count=a_19)
        if a_19 == 0:
            cur_l += 1
            max_l = max(max_l, cur_l)
        else:
            cur_l = 0
    _require(max_l == 8, f"exact 1/9 dwell must equal D_0=8; got {max_l}")

    # 5. Runtime safety guards: drain, NaN/None/bool/int, re-entry, sliding-window lag, floor
    sh_drain = SelfBoundingShield(
        a_max=Fraction(1, 50), g_aci=Fraction(1, 250), a_tgt=Fraction(1, 20), tau_d=2,
        g_act=Fraction(1, 5), g_bak=Fraction(1, 20), m_buf=Fraction(9, 2),
    )
    m1, a1 = sh_drain.step_dispatch(h_val=Fraction(9, 2), simplex_feasible=False)
    _require(m1 == "aci" and a1 == 1 and sh_drain.in_flight == 1, "drain step 1 failed")
    # Double step_dispatch before settle_tick must raise RuntimeError
    reentry_raised = False
    try:
        sh_drain.step_dispatch(h_val=Fraction(9, 2), simplex_feasible=False)
    except RuntimeError:
        reentry_raised = True
    _require(reentry_raised, "double step_dispatch did not raise RuntimeError")
    # NaN breach_count / float ack_count must raise ValueError without mutating state
    for bad_ack, bad_br in ((0, float("nan")), (float("nan"), 0), (0.5, 0)):
        bad_raised = False
        try:
            sh_drain.settle_tick(ack_count=bad_ack, breach_count=bad_br)  # type: ignore[arg-type]
        except ValueError:
            bad_raised = True
        _require(bad_raised, f"bad settle_tick({bad_ack}, {bad_br}) did not raise")
    sh_drain.settle_tick(ack_count=0, breach_count=0)

    # Non-bool simplex_feasible must raise ValueError without opening tick
    nonbool_raised = False
    try:
        sh_drain.step_dispatch(h_val=Fraction(9, 2), simplex_feasible="false")  # type: ignore[arg-type]
    except ValueError:
        nonbool_raised = True
    _require(nonbool_raised and not sh_drain._tick_open, "non-bool simplex_feasible guard failed")

    # Pipeline drain on simplex_feasible=True while in_flight > 0
    m2, a2 = sh_drain.step_dispatch(h_val=Fraction(9, 2), simplex_feasible=True)
    _require(m2 == "staging" and a2 == 0 and sh_drain.in_flight == 1, "drain step 2 failed")
    sh_drain.settle_tick(ack_count=1, breach_count=0)
    m3, a3 = sh_drain.step_dispatch(h_val=Fraction(9, 2), simplex_feasible=True)
    _require(m3 == "simplex" and a3 == 0 and sh_drain.in_flight == 0, "drain step 3 failed")
    sh_drain.settle_tick(ack_count=0, breach_count=0)

    # NaN / None / Inf fail-closed from simplex with simplex_feasible=False -> ("staging", 0)
    for bad_h in (float("nan"), float("inf"), float("-inf"), None, "nan"):
        _require(sh_drain.damped_authority(bad_h) == 0.0, f"damped_authority({bad_h}) != 0.0")  # type: ignore[arg-type]
        mn, an = sh_drain.step_dispatch(h_val=bad_h, simplex_feasible=False)  # type: ignore[arg-type]
        _require(mn == "staging" and an == 0, f"step_dispatch({bad_h}) returned ({mn}, {an})")
        sh_drain.settle_tick(ack_count=0, breach_count=0)

    # Sliding-window lag fault detection (catches both overdue tau_d=1 and B=tau_d=2 deadlock)
    sh_lag = SelfBoundingShield(
        a_max=Fraction(1, 50), g_aci=Fraction(1, 100), a_tgt=Fraction(1, 20), tau_d=2,
        g_act=Fraction(1, 5), g_bak=Fraction(1, 5), m_buf=Fraction(4, 1),
    )
    r_l0 = sh_lag.step_dispatch(h_val=Fraction(4, 1), simplex_feasible=False)
    _require(r_l0 == ("aci", 1), f"lag step 0: {r_l0}")
    sh_lag.settle_tick(ack_count=0, breach_count=0)
    r_l1 = sh_lag.step_dispatch(h_val=Fraction(4, 1), simplex_feasible=False)
    _require(r_l1 == ("aci", 1), f"lag step 1: {r_l1}")
    sh_lag.settle_tick(ack_count=0, breach_count=0)
    r_l2 = sh_lag.step_dispatch(h_val=Fraction(4, 1), simplex_feasible=False)
    _require(r_l2 == ("aci", 0), f"lag step 2: {r_l2}")
    sh_lag.settle_tick(ack_count=0, breach_count=0)
    _require(sh_lag.lag_fault and sh_lag.mode == "staging", "sliding-window lag_fault did not latch")
    r_l3 = sh_lag.step_dispatch(h_val=Fraction(4, 1), simplex_feasible=False)
    _require(r_l3 == ("staging", 0), f"lag_fault hold failed: {r_l3}")
    sh_lag.settle_tick(ack_count=2, breach_count=0)
    _require(not sh_lag.lag_fault and sh_lag.in_flight == 0, "lag_fault did not clear on drain")

    # Double-refill protection
    dup_raised = False
    try:
        sh_lag.on_ack(ack_count=0, breach_count=0)
    except RuntimeError:
        dup_raised = True
    _require(dup_raised, "double settle_tick did not raise RuntimeError")

    # 6. Downward-rounded Reserve-Floor invariance (including non-dyadic, raw_f>=1, & near-floor O(1))
    sh_nd = SelfBoundingShield(
        a_max=Fraction(1, 25), g_aci=Fraction(1, 25), a_tgt=Fraction(1, 20),
        g_act=Fraction(1, 5), g_bak=0, B_max=Fraction(3, 10), m_buf=Fraction(7, 10), h_floor=0,
    )
    rho_nd = sh_nd.damped_authority(0.0128)
    _require(
        (1.0 - 0.20) * 0.0128 + 0.20 * 0.7 - rho_nd * 0.3 >= 0.0,
        f"damped_authority rounded up: rho={rho_nd}",
    )
    sh_sat = SelfBoundingShield(
        a_max=Fraction(1, 25), g_aci=Fraction(1, 25), a_tgt=Fraction(1, 20),
        g_act=0.1, g_bak=0, B_max=0.3, m_buf=0.7, h_floor=0.25,
    )
    rho_sat = sh_sat.damped_authority(0.5333333333333333)
    _require(
        (1.0 - 0.1) * 0.5333333333333333 + 0.1 * 0.7 - rho_sat * 0.3 >= 0.25,
        f"damped_authority raw_f>=1 floor bypass: rho={rho_sat}",
    )
    sh_near = SelfBoundingShield(
        a_max=Fraction(1, 25), g_aci=Fraction(1, 25), a_tgt=Fraction(1, 20),
        g_act=0.05, g_bak=0, B_max=1.0, m_buf=2.0, h_floor=3 / 7,
    )
    _require(sh_near.damped_authority(0.3458646616541353) == 0.0, "near-floor O(1) fail-closed failed")

    # 7. Theorem 3.4 d_a > 0 perturbation mode & Theorem 4.4(3) d_h > 0 synthesis parity
    ev_pert = compute_safe_envelope(
        g_act=Fraction(1, 5), g_bak=Fraction(1, 5), a_tgt=Fraction(1, 2),
        a_max=Fraction(1, 10), g_aci=Fraction(1, 10),
        d_a=Fraction(4, 100), d_h=Fraction(1, 20), p_bar_sum=Fraction(6, 10),
    )
    _require(
        ev_pert.bonferroni_drift_headroom is False and ev_pert.k_tol_eff == 0,
        f"d_a > 0 liveness regression: {ev_pert}",
    )
    sh_pert = SelfBoundingShield(
        a_max=Fraction(1, 10), g_aci=Fraction(1, 10), a_tgt=Fraction(1, 2),
        g_act=Fraction(1, 5), g_bak=Fraction(1, 5), m_buf=5, d_a=Fraction(4, 100),
    )
    _, a_p0 = sh_pert.step_dispatch(h_val=5, simplex_feasible=False)
    sh_pert.on_ack(ack_count=a_p0, breach_count=a_p0, eta=Fraction(-4, 100))
    _, a_p1 = sh_pert.step_dispatch(h_val=5, simplex_feasible=False)
    sh_pert.on_ack(ack_count=a_p1, breach_count=a_p1, eta=Fraction(-4, 100))
    _, a_p2 = sh_pert.step_dispatch(h_val=5, simplex_feasible=False)
    sh_pert.on_ack(ack_count=a_p2, breach_count=a_p2, eta=Fraction(-4, 100))
    _require((a_p0, a_p1, a_p2) == (1, 1, 0), f"d_a > 0 shield trajectory mismatch: {(a_p0, a_p1, a_p2)}")

    # Zero-deadlock check on legal Theorem 3.4(2) strip d_a < a_max <= 2*d_a
    ev_strip = compute_safe_envelope(
        g_act=Fraction(1, 5), g_bak=Fraction(1, 5), a_tgt=Fraction(1, 2),
        a_max=Fraction(7, 100), g_aci=Fraction(1, 10), d_a=Fraction(4, 100), m_buf=5,
    )
    _require(ev_strip.D_pert == 9, f"Unexpected D_pert on strip: {ev_strip.D_pert}")
    sh_strip = SelfBoundingShield(
        a_max=Fraction(7, 100), g_aci=Fraction(1, 10), a_tgt=Fraction(1, 2),
        tau_d=0, g_act=Fraction(1, 5), g_bak=Fraction(1, 5), m_buf=5, d_a=Fraction(4, 100),
    )
    strip_acts = []
    for _ in range(20):
        _, a_st = sh_strip.step_dispatch(h_val=5, simplex_feasible=False)
        sh_strip.settle_tick(ack_count=a_st, breach_count=0, eta=Fraction(-4, 100))
        strip_acts.append(a_st)
    _require(all(a == 1 for a in strip_acts), f"Deadlock on d_a < a_max <= 2*d_a strip: {strip_acts}")

    h = 2.0
    sh_v1 = SelfBoundingShield(
        a_max=Fraction(1, 25), g_aci=Fraction(1, 25), a_tgt=Fraction(1, 20),
        g_act=Fraction(1, 5), g_bak=0, B_max=1, m_buf=2, h_floor=Fraction(1, 4),
    )
    for _ in range(200):
        rho = sh_v1.damped_authority(h)
        h = (1.0 - 0.20) * h + 0.20 * 2.0 - rho * 1.0
        _require(h >= 0.25, f"reserve floor violated: h={h}")

    print(
        "reference_shield.py self-tests PASSED "
        "(exact Fraction state, high-prec Decimal phi, O(1) sliding-window lag, "
        "drain/NaN/re-entry/refill/floor/perturbation guards, O(1) downward-rounded reserve floor)."
    )


if __name__ == "__main__":
    _run_self_tests()
    sys.exit(0)
