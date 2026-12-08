#!/usr/bin/env python3
"""
tests/test_hardening_regressions.py
===================================
Zero-dependency pure-stdlib `unittest` regression suite verifying runtime
shield, diagnostics, parity, formal-audit, and packaging invariants across:
  - `shield/reference_shield.py`
  - `diagnostics/run_diagnostics.py`
  - `scripts/check_paper_parity.py`
  - `lean4/SelfBoundingACICBF/AxiomCheck.lean` & domain modules
  - `paper/main.tex`, `paper/references.bib`, CI supply-chain, and PDF hygiene

Safe under both `python3 -m unittest` and `python3 -O -m unittest` (uses
`TestCase.assert*` methods exclusively, never bare `assert` statements).
"""

from __future__ import annotations

import ast
from decimal import Decimal
from fractions import Fraction
import json
import math
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
import warnings

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(REPO_ROOT / "diagnostics") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "diagnostics"))
if str(REPO_ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "scripts"))

import check_paper_parity as cpp  # noqa: E402
import run_diagnostics as rd  # noqa: E402
from shield.reference_shield import SelfBoundingShield, compute_safe_envelope  # noqa: E402


class TestShieldHardening(unittest.TestCase):
    """Runtime shield exact-arithmetic, guard, and envelope regressions."""

    def test_settle_tick_rejects_nan_and_float_counts(self) -> None:
        sh = SelfBoundingShield(
            a_max=Fraction(1, 25), g_aci=Fraction(1, 25), a_tgt=Fraction(1, 20),
            tau_d=0, g_act=Fraction(1, 5), g_bak=Fraction(1, 5), m_buf=2,
        )
        for _ in range(2):
            sh.step_dispatch(h_val=2, simplex_feasible=False)
            sh.settle_tick(ack_count=1, breach_count=1)
        self.assertLess(sh.a_conf_exact, 0)
        sh.step_dispatch(h_val=2, simplex_feasible=False)
        for bad_ack, bad_br in ((0, float("nan")), (float("nan"), 0), (0.5, 0), (0, 0.5), (True, 0)):
            with self.assertRaises(ValueError):
                sh.settle_tick(ack_count=bad_ack, breach_count=bad_br)  # type: ignore[arg-type]
        # Shield remains locked and state uncorrupted
        self.assertLess(sh.a_conf_exact, 0)
        self.assertEqual(sh.in_flight, 0)
        sh.settle_tick(ack_count=0, breach_count=0)
        self.assertEqual(sh.step_dispatch(h_val=2, simplex_feasible=False), ("aci", 0))

    def test_exact_fraction_eliminates_float64_drift(self) -> None:
        # (a) 0.057 exact boundary: 3 breaches then lockout (no 4th breach)
        sh_057 = SelfBoundingShield(
            a_max=Fraction(57, 1000), g_aci=Fraction(1, 50), a_tgt=Fraction(1, 20),
            tau_d=0, g_act=Fraction(1, 2), g_bak=Fraction(1, 2), m_buf=Fraction(19, 10),
        )
        acts = []
        for _ in range(4):
            _, a = sh_057.step_dispatch(h_val=Fraction(19, 10), simplex_feasible=False)
            sh_057.settle_tick(ack_count=a, breach_count=a)
            acts.append(a)
        self.assertEqual(acts, [1, 1, 1, 0])

        # (b) Witness 1: fires at t=0, 1, 21 (NOT t=20)
        sh_w1 = SelfBoundingShield(
            a_max=Fraction(1, 25), g_aci=Fraction(1, 25), a_tgt=Fraction(1, 20),
            tau_d=0, g_act=Fraction(1, 5), g_bak=Fraction(1, 5), m_buf=2,
        )
        w1_acts = []
        for _ in range(22):
            _, a = sh_w1.step_dispatch(h_val=2, simplex_feasible=False)
            sh_w1.settle_tick(ack_count=a, breach_count=a)
            w1_acts.append(a)
        self.assertEqual([i for i, v in enumerate(w1_acts) if v], [0, 1, 21])
        self.assertEqual(sum(w1_acts[:21]), 2)

        # (c) a_tgt = 1/9: exact dwell D_0 == 8
        sh_19 = SelfBoundingShield(
            a_max=Fraction(1, 150), g_aci=Fraction(1, 150), a_tgt=Fraction(1, 9),
            tau_d=0, g_act=Fraction(1, 5), g_bak=Fraction(1, 5), m_buf=5,
        )
        cur_l, max_l = 0, 0
        for _ in range(200):
            _, a = sh_19.step_dispatch(h_val=5, simplex_feasible=False)
            sh_19.settle_tick(ack_count=a, breach_count=a)
            if a == 0:
                cur_l += 1
                max_l = max(max_l, cur_l)
            else:
                cur_l = 0
        self.assertEqual(max_l, 8)

    def test_sliding_window_lag_fault_prevents_overshoot_and_deadlock(self) -> None:
        # B = tau_d = 2 overdue ACK must latch lag_fault and transition to staging
        sh = SelfBoundingShield(
            a_max=Fraction(1, 50), g_aci=Fraction(1, 100), a_tgt=Fraction(1, 20),
            tau_d=2, g_act=Fraction(1, 5), g_bak=Fraction(1, 5), m_buf=4,
        )
        for _ in range(2):
            self.assertEqual(sh.step_dispatch(h_val=4, simplex_feasible=False), ("aci", 1))
            sh.settle_tick(ack_count=0, breach_count=0)
        self.assertFalse(sh.lag_fault)
        # Tick 2: e_obs == 0 -> act=0; tick 0 action is now overdue (> tau_d=2)
        self.assertEqual(sh.step_dispatch(h_val=4, simplex_feasible=False), ("aci", 0))
        sh.settle_tick(ack_count=0, breach_count=0)
        self.assertTrue(sh.lag_fault)
        self.assertEqual(sh.mode, "staging")
        # Holds staging until pipeline drains to 0
        self.assertEqual(sh.step_dispatch(h_val=4, simplex_feasible=False), ("staging", 0))
        sh.settle_tick(ack_count=2, breach_count=0)
        self.assertFalse(sh.lag_fault)
        self.assertEqual(sh.in_flight, 0)

    def test_dispatch_reentry_nan_floor_and_types(self) -> None:
        # Uncertified h_handoff rejected at construction (Theorem 5.5 Flushed Entry Guard)
        with self.assertRaises(ValueError):
            SelfBoundingShield(
                a_max=Fraction(1, 50), g_aci=Fraction(1, 150), a_tgt=Fraction(1, 20),
                g_act=Fraction(1, 5), g_bak=Fraction(1, 20), m_buf=Fraction(21, 5), h_handoff=0,
            )
        sh = SelfBoundingShield(
            a_max=Fraction(1, 50), g_aci=Fraction(1, 150), a_tgt=Fraction(1, 20),
            g_act=Fraction(1, 5), g_bak=Fraction(1, 20), m_buf=Fraction(21, 5), h_floor=Fraction(1, 4),
        )
        # Non-finite or non-numeric h_val with simplex_feasible=False fails closed to ("staging", 0)
        for bad_h in (float("nan"), float("inf"), float("-inf"), None, "nan"):
            self.assertEqual(sh.damped_authority(bad_h), 0.0)  # type: ignore[arg-type]
            self.assertEqual(sh.step_dispatch(h_val=bad_h, simplex_feasible=False), ("staging", 0))  # type: ignore[arg-type]
            sh.settle_tick(ack_count=0, breach_count=0)
        # Non-bool simplex_feasible raises ValueError without opening tick
        with self.assertRaises(ValueError):
            sh.step_dispatch(h_val=Fraction(21, 5), simplex_feasible="false")  # type: ignore[arg-type]
        self.assertFalse(sh._tick_open)
        # Double step_dispatch raises RuntimeError
        self.assertEqual(sh.step_dispatch(h_val=Fraction(21, 5), simplex_feasible=False), ("aci", 1))
        with self.assertRaises(RuntimeError):
            sh.step_dispatch(h_val=Fraction(21, 5), simplex_feasible=False)
        sh.settle_tick(ack_count=1, breach_count=0)
        # Barrier below h_floor inside aci fails closed to ("staging", 0)
        self.assertEqual(sh.step_dispatch(h_val=Fraction(1, 10), simplex_feasible=False), ("staging", 0))
        sh.settle_tick(ack_count=0, breach_count=0)
        # Huge ints handled without OverflowError
        self.assertEqual(sh.damped_authority(10**400), 1.0)
        self.assertEqual(sh.damped_authority(-10**400), 0.0)

    def test_perturbed_postclamp_no_deadlock_and_dpert_recovery(self) -> None:
        # Legal Theorem 3.4(2) strip: d_a < a_max <= 2*d_a must not deadlock and must obey D_pert
        ev = compute_safe_envelope(
            g_act=Fraction(1, 5), g_bak=Fraction(1, 5), a_tgt=Fraction(1, 2),
            a_max=Fraction(7, 100), g_aci=Fraction(1, 10), d_a=Fraction(4, 100), m_buf=5,
        )
        self.assertEqual(ev.D_pert, 9)
        sh = SelfBoundingShield(
            a_max=Fraction(7, 100), g_aci=Fraction(1, 10), a_tgt=Fraction(1, 2),
            tau_d=0, g_act=Fraction(1, 5), g_bak=Fraction(1, 5), m_buf=5, d_a=Fraction(4, 100),
        )
        acts = []
        for _ in range(30):
            _, act = sh.step_dispatch(h_val=5, simplex_feasible=False)
            sh.settle_tick(ack_count=act, breach_count=0, eta=Fraction(-4, 100))
            acts.append(act)
        self.assertEqual(acts, [1] * 30)

        # Single breach with worst-case eta=-d_a enters lockout and escapes within <= D_pert ticks
        sh2 = SelfBoundingShield(
            a_max=Fraction(7, 100), g_aci=Fraction(1, 10), a_tgt=Fraction(1, 2),
            tau_d=0, g_act=Fraction(1, 5), g_bak=Fraction(1, 5), m_buf=5, d_a=Fraction(4, 100),
        )
        _, a0 = sh2.step_dispatch(h_val=5, simplex_feasible=False)
        self.assertEqual(a0, 1)
        sh2.settle_tick(ack_count=1, breach_count=1, eta=Fraction(-4, 100))
        locked = 0
        for _ in range(ev.D_pert + 2):
            _, a_k = sh2.step_dispatch(h_val=5, simplex_feasible=False)
            sh2.settle_tick(ack_count=a_k, breach_count=0, eta=Fraction(-4, 100))
            if a_k == 1:
                break
            locked += 1
        self.assertGreaterEqual(locked, 1)
        self.assertLessEqual(locked, ev.D_pert)

    def test_envelope_and_damped_authority(self) -> None:
        # Exact Fraction conversion without limit_denominator snapping
        with self.assertRaises(ValueError):
            compute_safe_envelope(g_act=0.2, g_bak=0.2 + 1e-11, a_tgt=0.05, a_max=0.02, g_aci=0.01)
        with self.assertRaises(ValueError):
            compute_safe_envelope(g_act=0.2, g_bak=0.05, a_tgt=0.05, a_max=0.01 - 1e-12, g_aci=0.01, tau_d=1)
        ev_m = compute_safe_envelope(g_act=0.2, g_bak=0.05, a_tgt=0.05, a_max=0.057 - 1e-13, g_aci=0.02)
        self.assertEqual(ev_m.M_knee, 3)
        ev_dec = compute_safe_envelope(
            g_act=Decimal("0.2"), g_bak=Decimal("0.05"), a_tgt=Decimal("0.05"),
            a_max=Decimal("0.057"), g_aci=Decimal("0.02"),
        )
        self.assertEqual(ev_dec.M_knee, 4)
        self.assertTrue(math.isfinite(compute_safe_envelope(g_act=0.2, g_bak=4e-10, a_tgt=0.05, a_max=0.02, g_aci=0.01).phi_closed))

        # Near-equal rates monotonic, tiny rates no ZDE, huge B_max no OverflowError
        e_u = compute_safe_envelope(g_act=0.5, g_bak=0.5, a_tgt=0.05, a_max=0.02, g_aci=Fraction(1, 150))
        e_c = compute_safe_envelope(g_act=0.5, g_bak=0.5 - 1e-9, a_tgt=0.05, a_max=0.02, g_aci=Fraction(1, 150))
        self.assertGreaterEqual(e_c.phi_closed, e_u.phi_closed)
        e_tiny = compute_safe_envelope(
            g_act=Fraction(1, 10**17), g_bak=Fraction(1, 10**17),
            a_tgt=Fraction(1, 10**18), a_max=Fraction(1, 25), g_aci=Fraction(1, 25),
        )
        self.assertGreater(e_tiny.phi_closed, 2.0)
        e_huge = compute_safe_envelope(g_act=0.2, g_bak=0.05, a_tgt=0.05, a_max=0.02, g_aci=0.01, B_max=1e308)
        self.assertTrue(math.isinf(e_huge.static_m_buf))

        # Exact post-verification of v1_K_rec and K_stage
        B_f = Fraction(15, 8) + Fraction(1, 10**18)
        ev_k1 = compute_safe_envelope(
            g_act=Fraction(1, 2), g_bak=0, a_tgt=Fraction(1, 20),
            a_max=Fraction(1, 25), g_aci=Fraction(1, 25), B_max=B_f, m_buf=2,
        )
        self.assertEqual(ev_k1.v1_K_rec, 4)
        self.assertLessEqual((Fraction(1, 2) ** 4) * 2, (2 - B_f) / Fraction(1, 2))

        m_f = Fraction(5, 2) - Fraction(1, 10**18)
        ev_k2 = compute_safe_envelope(
            g_act=Fraction(1, 2), g_bak=Fraction(1, 2), a_tgt=Fraction(1, 2),
            a_max=Fraction(1, 2), g_aci=Fraction(1, 2), m_buf=m_f,
        )
        self.assertEqual(ev_k2.K_stage, 3)

        # Downward-rounded damped_authority & reject h_floor > m_buf
        with self.assertRaises(ValueError):
            SelfBoundingShield(a_max=Fraction(1, 25), g_aci=Fraction(1, 25), a_tgt=Fraction(1, 20), g_bak=0, m_buf=2, h_floor=5)
        sh_nd = SelfBoundingShield(
            a_max=Fraction(1, 25), g_aci=Fraction(1, 25), a_tgt=Fraction(1, 20),
            g_act=Fraction(1, 5), g_bak=0, B_max=Fraction(3, 10), m_buf=Fraction(7, 10), h_floor=0,
        )
        rho = sh_nd.damped_authority(0.0128)
        self.assertGreaterEqual((1.0 - 0.20) * 0.0128 + 0.20 * 0.7 - rho * 0.3, 0.0)

        # h_floor, d_a (liveness sign), d_h (two-rate & static), and p_bar_sum synthesis
        ev_fl = compute_safe_envelope(
            g_act=Fraction(1, 5), g_bak=Fraction(1, 20), a_tgt=Fraction(1, 20),
            a_max=Fraction(1, 50), g_aci=Fraction(1, 150), m_buf=Fraction(21, 5), h_floor=1,
        )
        self.assertIsNone(ev_fl.K_stage)
        self.assertGreater(ev_fl.min_m_buf, 4.39)
        # At a_tgt=0.1, g_aci=0.1, d_a=0.009, worst-case drift-headroom threshold is a_live = 0.01:
        # p_bar_sum = 0.05 >= 0.01 MUST be False, while p_bar_sum = 0.005 < 0.01 MUST be True.
        ev_rnd_bad = compute_safe_envelope(
            g_act=Fraction(1, 5), g_bak=Fraction(1, 20), a_tgt=Fraction(1, 10),
            a_max=Fraction(1, 10), g_aci=Fraction(1, 10), m_buf=5,
            d_a=Fraction(9, 1000), d_h=Fraction(1, 100), p_bar_sum=Fraction(1, 20),
        )
        self.assertEqual(ev_rnd_bad.D_pert, 99)
        self.assertAlmostEqual(ev_rnd_bad.m_eff or 0.0, 4.8, places=12)
        self.assertFalse(ev_rnd_bad.bonferroni_drift_headroom)
        ev_rnd_ok = compute_safe_envelope(
            g_act=Fraction(1, 5), g_bak=Fraction(1, 20), a_tgt=Fraction(1, 10),
            a_max=Fraction(1, 10), g_aci=Fraction(1, 10), m_buf=5,
            d_a=Fraction(9, 1000), d_h=Fraction(1, 100), p_bar_sum=Fraction(1, 200),
        )
        self.assertTrue(ev_rnd_ok.bonferroni_drift_headroom)

    def test_damped_authority_o1_near_floor_and_upper_cap(self) -> None:
        # (a) Near-floor subnormal/tiny positive raw_f MUST finish in O(1) without ULP loop hang
        sh = SelfBoundingShield(
            a_max=Fraction(1, 25), g_aci=Fraction(1, 25), a_tgt=Fraction(1, 20),
            g_act=Fraction(1, 5), g_bak=0, B_max=1, m_buf=2, h_floor=Fraction(1, 4),
        )
        # h_exact where (1-0.2)*h + 0.2*2 - 0.25 = 0 is h = -0.1875; test h_floor=1/4, B_max=1, m_buf=2
        sh_tiny = SelfBoundingShield(
            a_max=Fraction(1, 25), g_aci=Fraction(1, 25), a_tgt=Fraction(1, 20),
            g_act=Fraction(1, 5), g_bak=0, B_max=Fraction(7, 10), m_buf=Fraction(21, 20), h_floor=Fraction(7, 20),
        )
        # (1 - 0.2)*h + 0.2*1.05 - 0.35 = 0.8*h - 0.14; h = 0.175 + 1e-16 gives raw_f ~ 1.14e-16
        t0 = time.perf_counter()
        rho_tiny = sh_tiny.damped_authority(0.175 + 1e-16)
        elapsed = time.perf_counter() - t0
        self.assertLess(elapsed, 0.25)
        self.assertGreaterEqual(rho_tiny, 0.0)
        self.assertLessEqual(rho_tiny, 1.0)
        # Exact Fraction safety invariant holds for returned float rho_tiny
        h_q = Fraction(0.175 + 1e-16)
        self.assertGreaterEqual(
            Fraction(4, 5) * h_q + Fraction(1, 5) * Fraction(21, 20) - Fraction(rho_tiny) * Fraction(7, 10),
            Fraction(7, 20),
        )
        # (b) Exact raw_f = 1 - 1e-20 (float rounds to 1.0!) MUST NOT return 1.0
        sh_cap = SelfBoundingShield(
            a_max=Fraction(1, 25), g_aci=Fraction(1, 25), a_tgt=Fraction(1, 20),
            g_act=Fraction(1, 5), g_bak=0, B_max=1, m_buf=2, h_floor=0,
        )
        # raw_f = (0.8*h + 0.4) / 1.0 = 1 - 1e-20 => h = (0.6 - 1e-20) / 0.8 = 0.75 - 1.25e-20
        h_just_below = Fraction(3, 4) - Fraction(1, 10**20)
        rho_cap = sh_cap.damped_authority(h_just_below)
        self.assertLess(rho_cap, 1.0)
        self.assertGreaterEqual(
            Fraction(4, 5) * h_just_below + Fraction(1, 5) * 2 - Fraction(rho_cap),
            0,
        )
        # Exact raw_f >= 1 returns 1.0
        self.assertEqual(sh_cap.damped_authority(Fraction(3, 4)), 1.0)
        self.assertGreaterEqual(sh.damped_authority(Fraction(1, 4)), 0.0)

    def test_envelope_rounding_and_precision(self) -> None:
        # bdp_headroom_strict & k_tol conservative under d_a > 0, plus on_ack eta forwarding
        # g_aci=1/100, a_tgt=1/20 => g_aci*a_tgt = 5e-4; a_max - tau_d*g_aci = 5e-4
        ev_bdp_bad = compute_safe_envelope(
            g_act=Fraction(1, 5), g_bak=Fraction(1, 20), a_tgt=Fraction(1, 20),
            a_max=Fraction(105, 10000), g_aci=Fraction(1, 100), tau_d=1, d_a=Fraction(3, 10000),
        )
        self.assertFalse(ev_bdp_bad.bdp_headroom_strict)
        ev_bdp_ok = compute_safe_envelope(
            g_act=Fraction(1, 5), g_bak=Fraction(1, 20), a_tgt=Fraction(1, 20),
            a_max=Fraction(105, 10000), g_aci=Fraction(1, 100), tau_d=1, d_a=Fraction(2, 10000),
        )
        self.assertTrue(ev_bdp_ok.bdp_headroom_strict)
        ev_ktol_0 = compute_safe_envelope(
            g_act=Fraction(1, 5), g_bak=Fraction(1, 20), a_tgt=Fraction(1, 20),
            a_max=Fraction(1, 50), g_aci=Fraction(1, 150), d_a=0,
        )
        ev_ktol_da = compute_safe_envelope(
            g_act=Fraction(1, 5), g_bak=Fraction(1, 20), a_tgt=Fraction(1, 20),
            a_max=Fraction(1, 50), g_aci=Fraction(1, 150), d_a=Fraction(1, 4000),
        )
        self.assertLessEqual(ev_ktol_da.k_tol_eff, ev_ktol_0.k_tol_eff)
        # SelfBoundingShield eta forwarding & |eta| > d_a rejection (m_buf=3 clears perturbed min_m_buf=2.104)
        sh_eta = SelfBoundingShield(
            a_max=Fraction(1, 25), g_aci=Fraction(1, 25), a_tgt=Fraction(1, 20),
            tau_d=0, g_act=Fraction(1, 5), g_bak=Fraction(1, 5), m_buf=3, d_a=Fraction(1, 1000),
        )
        sh_eta.step_dispatch(h_val=3, simplex_feasible=False)
        with self.assertRaises(ValueError):
            sh_eta.settle_tick(ack_count=1, breach_count=0, eta=Fraction(2, 1000))
        sh_eta.on_ack(ack_count=1, breach_count=0, eta=Fraction(-1, 1000))
        self.assertEqual(sh_eta.a_conf_exact, Fraction(1, 25) - Fraction(1, 1000))

        # d_h / g_bak included in min_m_buf (with & without m_buf) and h_floor + d_h/g_act in static_m_buf
        ev_base = compute_safe_envelope(
            g_act=Fraction(1, 5), g_bak=Fraction(1, 20), a_tgt=Fraction(1, 20),
            a_max=Fraction(1, 50), g_aci=Fraction(1, 150), h_floor=Fraction(1, 4), d_h=0,
        )
        ev_dh_none = compute_safe_envelope(
            g_act=Fraction(1, 5), g_bak=Fraction(1, 20), a_tgt=Fraction(1, 20),
            a_max=Fraction(1, 50), g_aci=Fraction(1, 150), h_floor=Fraction(1, 4), d_h=Fraction(1, 100),
        )
        ev_dh_set = compute_safe_envelope(
            g_act=Fraction(1, 5), g_bak=Fraction(1, 20), a_tgt=Fraction(1, 20),
            a_max=Fraction(1, 50), g_aci=Fraction(1, 150), m_buf=5, h_floor=Fraction(1, 4), d_h=Fraction(1, 100),
        )
        # d_h / g_bak = 0.01 / 0.05 = 0.20; d_h / g_act = 0.01 / 0.20 = 0.05
        self.assertAlmostEqual(ev_dh_none.min_m_buf - ev_base.min_m_buf, 0.20, places=10)
        self.assertAlmostEqual(ev_dh_set.min_m_buf - ev_base.min_m_buf, 0.20, places=10)
        self.assertAlmostEqual(ev_base.static_m_buf, 5.25, places=12)
        self.assertAlmostEqual(ev_dh_none.static_m_buf, 5.30, places=12)

        # Extreme g_act -> 1 precision scaling & large v1_K_rec Decimal fallback
        ev_hi_g = compute_safe_envelope(
            g_act=Fraction(1) - Fraction(1, 10**80),
            g_bak=Fraction(1) - Fraction(1, 10**80),
            a_tgt=Fraction(1, 20), a_max=Fraction(1, 25), g_aci=Fraction(1, 25),
        )
        self.assertGreater(ev_hi_g.phi_closed, 1.0)
        t0 = time.perf_counter()
        ev_big_k = compute_safe_envelope(
            g_act=Fraction(1, 10**6), g_bak=0, a_tgt=Fraction(1, 20),
            a_max=Fraction(1, 25), g_aci=Fraction(1, 25), B_max=1, m_buf=2,
        )
        self.assertLess(time.perf_counter() - t0, 1.0)
        self.assertIsNotNone(ev_big_k.v1_K_rec)
        self.assertGreater(ev_big_k.v1_K_rec or 0, 690000)
        self.assertLess(ev_big_k.v1_K_rec or 0, 700000)

    def test_shield_dh_and_combined_tau_da_boundary(self) -> None:
        # SelfBoundingShield accepts d_h and forwards it to compute_safe_envelope (min_m_buf includes d_h / g_bak)
        with self.assertRaises(ValueError):
            SelfBoundingShield(
                a_max=Fraction(1, 50), g_aci=Fraction(1, 150), a_tgt=Fraction(1, 20),
                g_act=Fraction(1, 5), g_bak=Fraction(1, 20), m_buf=Fraction(340, 100),
                d_h=Fraction(1, 100),
            )
        sh_dh = SelfBoundingShield(
            a_max=Fraction(1, 50), g_aci=Fraction(1, 150), a_tgt=Fraction(1, 20),
            g_act=Fraction(1, 5), g_bak=Fraction(1, 20), m_buf=Fraction(21, 5),
            d_h=Fraction(1, 100),
        )
        self.assertAlmostEqual(sh_dh.d_h, 0.01, places=12)
        with self.assertRaises(ValueError):
            SelfBoundingShield(
                a_max=Fraction(1, 50), g_aci=Fraction(1, 150), a_tgt=Fraction(1, 20),
                g_act=Fraction(1, 5), g_bak=Fraction(1, 20), m_buf=Fraction(21, 5),
                d_h=Fraction(-1, 100),
            )
        with self.assertRaises(ValueError):
            SelfBoundingShield(
                a_max=Fraction(1, 50), g_aci=Fraction(1, 150), a_tgt=Fraction(1, 20),
                g_act=Fraction(1, 5), g_bak=Fraction(1, 20), m_buf=Fraction(21, 5),
                d_h=Fraction(1, 2),
            )
        # Combined (tau_d > 0, d_a > 0) lies outside individually mechanized Lean theorems -> UserWarning
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always")
            sh_comb = SelfBoundingShield(
                a_max=Fraction(1, 25), g_aci=Fraction(1, 50), a_tgt=Fraction(1, 2),
                tau_d=1, g_act=Fraction(1, 5), g_bak=Fraction(1, 5), m_buf=5,
                d_a=Fraction(1, 1000),
            )
            self.assertEqual(sh_comb.tau_d, 1)
        self.assertTrue(any("outside individually mechanized" in str(w.message) for w in caught))

    def test_dh_damped_authority_unabsorbable_zero_drift_and_staging_deadlock_guards(self) -> None:
        # Unabsorbable (g_bak == 0, d_h > 0) must be rejected by compute_safe_envelope & SelfBoundingShield
        with self.assertRaises(ValueError):
            compute_safe_envelope(
                g_act=Fraction(1, 5), g_bak=0, a_tgt=Fraction(1, 20),
                a_max=Fraction(1, 25), g_aci=Fraction(1, 25), B_max=1, m_buf=2, d_h=Fraction(1, 20),
            )
        with self.assertRaises(ValueError):
            SelfBoundingShield(
                a_max=Fraction(1, 25), g_aci=Fraction(1, 25), a_tgt=Fraction(1, 20),
                g_act=Fraction(1, 5), g_bak=0, B_max=1, m_buf=2, d_h=Fraction(1, 20),
            )

        # damped_authority must subtract d_h so tick-1 next barrier stays >= h_floor under worst-case -d_h
        sh_dh_da = SelfBoundingShield(
            a_max=Fraction(1, 50), g_aci=Fraction(1, 150), a_tgt=Fraction(1, 20),
            g_act=Fraction(1, 5), g_bak=Fraction(1, 20), B_max=1, m_buf=5,
            h_floor=Fraction(1, 4), d_h=Fraction(1, 20),
        )
        for h_in in (Fraction(1, 4), Fraction(1, 2), Fraction(1, 1)):
            rho = sh_dh_da.damped_authority(h_in)
            h_next = Fraction(4, 5) * h_in + Fraction(1, 5) * 5 - Fraction(rho) * 1 - Fraction(1, 20)
            self.assertGreaterEqual(h_next, Fraction(1, 4), f"h_in={h_in}, rho={rho}, h_next={h_next}")

        # Asymptotic staging deadlock guard: h_handoff >= m_buf when g_bak > 0 must be rejected
        with self.assertRaises(ValueError):
            SelfBoundingShield(
                a_max=Fraction(1, 50), g_aci=Fraction(1, 150), a_tgt=Fraction(1, 20),
                g_act=Fraction(1, 5), g_bak=Fraction(1, 20), m_buf=Fraction(21, 5),
                h_handoff=Fraction(21, 5),
            )


class TestDiagnosticsAndParityHardening(unittest.TestCase):
    """Diagnostics, parity, CI supply-chain, and manuscript hygiene regressions."""

    def test_zero_bare_asserts_in_verification_scripts(self) -> None:
        for rel in (
            "shield/reference_shield.py",
            "diagnostics/run_diagnostics.py",
            "scripts/generate_figures.py",
            "scripts/check_paper_parity.py",
        ):
            src = (REPO_ROOT / rel).read_text(encoding="utf-8")
            n_asserts = sum(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(src)))
            self.assertEqual(n_asserts, 0, f"Bare assert found in {rel}: {n_asserts}")

    def test_committed_reports_are_lf_and_atomic_output_creates_parent(self) -> None:
        for rel in ("diagnostics/diagnostics_report.json", "diagnostics/z3_crosscheck_report.json"):
            raw = (REPO_ROOT / rel).read_bytes()
            self.assertEqual(raw.count(b"\r\n"), 0, f"CRLF found in {rel}")
        self.assertTrue((REPO_ROOT / ".gitattributes").is_file())
        with tempfile.TemporaryDirectory() as td:
            nested = Path(td) / "sub" / "diag.json"
            rd._atomic_write_lf(nested, '{"ok": true}\n')
            self.assertEqual(nested.read_bytes(), b'{"ok": true}\n')

    def test_diagnostics_helper_guards(self) -> None:
        p_u = rd.phi_inf_closed(0.20, 0.05, 1.95, 2)
        p_n = rd.phi_two_rate_closed(0.20, 0.20 - 1e-10, 0.05, 1.95, 2)
        self.assertGreaterEqual(p_n, p_u)
        with self.assertRaises(ValueError):
            rd.phi_two_rate_closed(0.20, 0.05, 0.05, float("nan"), 0, require_tight_knee=False)
        with self.assertRaises(ValueError):
            rd.phi_two_rate_closed(0.20, 0.05, 0.05, 2.85, 2)  # invalid right endpoint
        self.assertAlmostEqual(
            rd.phi_two_rate_finite(0.20, 0.20, Fraction(1, 20), Fraction(39, 20), 20),
            rd.phi_finite(0.20, Fraction(1, 20), Fraction(39, 20), 20),
            places=12,
        )
        with self.assertRaises(ValueError):
            rd.lundberg_root(0.10, 0.05)
        with self.assertRaises(ValueError):
            rd.exact_markov_stationary(20, 1, -0.5)
        with self.assertRaises(ValueError):
            rd.solve_linear_system([[float("nan")]], [1.0])
        with self.assertRaises(ValueError):
            rd.suffix_cap(Fraction(1, 20), Fraction(39, 20), -1)

    def test_parity_comment_stripping_and_cite_optional_args(self) -> None:
        self.assertEqual(cpp.strip_lean_comments("a -- comment\nb /- block /- nested -/ -/ c"), "a \nb  c")
        self.assertEqual(cpp.strip_tex_comments("real % \\leanid{fake}\n50\\% kept % comment"), "real \n50\\% kept ")
        leanids, _ = cpp.extract_tex_lean_ids(cpp.strip_tex_comments("% \\leanid{thm1_self_bounding_lower_invariant}"))
        self.assertEqual(leanids, set())
        res = cpp.check_parity(REPO_ROOT)
        self.assertTrue(res["ok"], f"Parity check failed: {res['errors']}")
        self.assertEqual(res["audited_decls_count"], 51)
        self.assertEqual(res["z3_audits"], 9)

    def test_cli_under_optimize_flag(self) -> None:
        p = subprocess.run(
            [sys.executable, "-O", str(REPO_ROOT / "shield/reference_shield.py")],
            capture_output=True, text=True, timeout=30,
        )
        self.assertEqual(p.returncode, 0, p.stderr)
        p2 = subprocess.run(
            [sys.executable, "-O", str(REPO_ROOT / "scripts/check_paper_parity.py"), "--repo-root", str(REPO_ROOT)],
            capture_output=True, text=True, timeout=30,
        )
        self.assertEqual(p2.returncode, 0, p2.stderr)
        self.assertTrue(json.loads(p2.stdout)["ok"])

    def test_ci_supply_chain_and_pdf_hygiene(self) -> None:
        ci_path = REPO_ROOT / ".github" / "workflows" / "verify.yml"
        req_path = REPO_ROOT / "requirements-ci.txt"
        self.assertTrue(ci_path.is_file())
        self.assertTrue(req_path.is_file())
        ci_raw = ci_path.read_bytes()
        req_raw = req_path.read_bytes()
        self.assertEqual(ci_raw.count(b"\r\n"), 0, "CRLF found in verify.yml")
        self.assertEqual(req_raw.count(b"\r\n"), 0, "CRLF found in requirements-ci.txt")
        ci = ci_raw.decode("utf-8")
        req = req_raw.decode("utf-8")

        # Least-privilege permissions, timeouts, 40-char SHA pins, sha256sum, hash-locked pip
        self.assertIn("permissions:\n  contents: read", ci)
        self.assertGreaterEqual(ci.count("timeout-minutes:"), 3)
        self.assertIn("actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1", ci)
        self.assertIn("actions/setup-python@6d4fd22b20465ccc0f7354476588e8df7c9ca0e0", ci)
        self.assertNotIn("actions/checkout@v4", ci)
        self.assertNotIn("actions/checkout@v7", ci)
        self.assertNotIn("actions/setup-python@v5", ci)
        self.assertNotIn("actions/setup-python@v7", ci)
        self.assertNotIn("raw.githubusercontent.com/leanprover/elan/master", ci)
        self.assertGreaterEqual(ci.count("sha256sum -c"), 1)
        self.assertIn("--require-hashes -r requirements-ci.txt", ci)
        self.assertIn("z3-solver==5.1.0.0", req)
        self.assertIn("matplotlib==3.11.1", req)
        self.assertIn("--hash=sha256:", req)
        req_z3 = REPO_ROOT / "requirements-z3.txt"
        self.assertTrue(req_z3.is_file())
        self.assertEqual(req_z3.read_bytes().count(b"\r\n"), 0)
        self.assertIn("z3-solver==5.1.0.0", req_z3.read_text(encoding="utf-8"))

        # -O mode, 5x --stdin negative tests, figure parity, tz regex
        self.assertIn("python3 -O shield/reference_shield.py", ci)
        self.assertIn("python3 -O diagnostics/run_diagnostics.py --no-write", ci)
        self.assertIn("python3 -O scripts/generate_figures.py", ci)
        self.assertIn("lake env lean -DwarningAsError=true SelfBoundingACICBF/AxiomCheck.lean", ci)
        self.assertIn('["lake", "env", "lean", "--stdin", "-DwarningAsError=true"]', ci)
        self.assertIn("root_unlisted_thm", ci)
        self.assertIn("AXIOM AUDIT FAILED:", ci)
        self.assertIn("paper/figures", ci)
        self.assertIn(r"[+-]\d{2}'\d{2}'", ci)

        # Rollover-immune Ubuntu LTS apt-get LaTeX build + main.bbl '???' check
        self.assertIn("latex-build:", ci)
        self.assertIn("lmodern", ci)
        self.assertIn("-outdir=build/pdf1", ci)
        self.assertIn("latexmk -pdf -r paper/.latexmkrc", ci)
        self.assertIn("texlive-latex-extra", ci)
        self.assertIn("texlive-fonts-recommended", ci)
        self.assertIn('grep -Fq "???"', ci)
        self.assertNotIn("TinyTeX-1.tar.gz", ci)

        # Zero stray root PDFs and deterministic metadata-scrubbed paper/main.pdf
        self.assertEqual(list(REPO_ROOT.glob("*.pdf")), [])
        pdf_path = REPO_ROOT / "paper" / "main.pdf"
        self.assertTrue(pdf_path.is_file())
        pdf_bytes = pdf_path.read_bytes()
        self.assertTrue(pdf_bytes.startswith(b"%PDF-"))
        self.assertNotIn(b"/CreationDate", pdf_bytes)
        self.assertNotIn(b"/ModDate", pdf_bytes)
        self.assertIsNone(re.search(rb"D:\d{14}[+-]\d{2}'\d{2}'", pdf_bytes))

    def test_parity_negative_mutations_and_manuscript_hygiene(self) -> None:
        # Verify manuscript & packaging invariants directly
        tex = (REPO_ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
        for req_tok in (
            r"\usepackage{upquote}",
            r"\DisableLigatures",
            r"\pacs[MSC Classification]",
            r"\unboldmath",
            r"\section{Conclusion and Future Work}",
            "Author Contributions",
            "245.38",
            "53.34",
        ):
            self.assertIn(req_tok, tex)
        self.assertNotIn("to be inserted", tex.lower())
        self.assertNotIn("???", tex)
        self.assertTrue(all(ord(ch) < 128 for ch in tex), "Non-ASCII byte in paper/main.tex")

        # Negative-mutation tests on check_paper_parity.check_parity() in an isolated temp copy
        with tempfile.TemporaryDirectory() as td:
            copy_root = Path(td) / "repo"
            shutil.copytree(
                REPO_ROOT,
                copy_root,
                ignore=shutil.ignore_patterns(".git", ".lake", "__pycache__", "*.olean"),
            )
            self.assertTrue(cpp.check_parity(copy_root)["ok"])

            # Mutation 1: missing Check 4 key right_jump_pct must fail closed
            dp = copy_root / "diagnostics" / "diagnostics_report.json"
            orig_dp = dp.read_bytes()
            d_obj = json.loads(orig_dp.decode("utf-8"))
            del d_obj["checks"]["4_pareto_jump_and_exact_markov_uptime"]["right_jump_pct"]
            dp.write_bytes((json.dumps(d_obj, indent=2) + "\n").encode("utf-8"))
            r1 = cpp.check_parity(copy_root)
            self.assertFalse(r1["ok"])
            dp.write_bytes(orig_dp)

            # Mutation 2: missing Check 7 aci_issf_cbf_tracking_cost must fail closed
            d_obj2 = json.loads(orig_dp.decode("utf-8"))
            del d_obj2["checks"]["7_quadrotor_applicability_boundary"]["aci_issf_cbf_tracking_cost"]
            dp.write_bytes((json.dumps(d_obj2, indent=2) + "\n").encode("utf-8"))
            r2 = cpp.check_parity(copy_root)
            self.assertFalse(r2["ok"])
            dp.write_bytes(orig_dp)

            # Mutation 3: undeclared \texttt{thm99_fake_decl} in main.tex must fail closed
            tp = copy_root / "paper" / "main.tex"
            orig_tp = tp.read_bytes()
            tp.write_bytes(orig_tp.replace(b"\\end{document}", b"\\texttt{thm99\\_fake\\_decl}\n\\end{document}"))
            r3 = cpp.check_parity(copy_root)
            self.assertFalse(r3["ok"])
            tp.write_bytes(orig_tp)

            # Mutation 4: publisher without address in references.bib must fail closed
            bp = copy_root / "paper" / "references.bib"
            orig_bp = bp.read_bytes()
            bp.write_bytes(orig_bp.replace(b"  address   = {Cham},\n", b""))
            r4 = cpp.check_parity(copy_root)
            self.assertFalse(r4["ok"])
            bp.write_bytes(orig_bp)

            # Mutation 5: internal tag in lean4/ must fail closed
            lp = copy_root / "lean4" / "SelfBoundingACICBF" / "FosterLyapunov.lean"
            orig_lp = lp.read_bytes()
            lp.write_bytes(orig_lp + b"\n-- " + b"Iss" + b"ue 99 internal tag\n")
            r5 = cpp.check_parity(copy_root)
            self.assertFalse(r5["ok"])
            lp.write_bytes(orig_lp)

        # Nested Lean block-comment stripper parity in generate_figures.py
        fig_py = REPO_ROOT / "scripts" / "generate_figures.py"
        if fig_py.is_file():
            fig_src = fig_py.read_text(encoding="utf-8")
            self.assertIn("def _strip_lean_comments(", fig_src)
            self.assertNotIn(r're.sub(r"/-.*?-/"', fig_src)
            try:
                import generate_figures as gf  # noqa: E402
            except ImportError:
                pass
            else:
                stripped = gf._strip_lean_comments("/- outer /- inner -/ theorem fake -/\ntheorem real : True := trivial")
                self.assertNotIn("theorem fake", stripped)
                self.assertIn("theorem real", stripped)

        # Clean-room article-class arXiv TeX conversion check (hyperref strictly after amsmath/amsthm/listings)
        arxiv_py = REPO_ROOT / "scripts" / "build_arxiv_bundle.py"
        if arxiv_py.is_file():
            import build_arxiv_bundle as bab  # noqa: E402
            conv = bab.convert_to_article_tex(tex)
            self.assertIn(r"\pdfoutput=1", "\n".join(conv.splitlines()[:5]))
            self.assertIn(r"\documentclass[11pt]{article}", conv)
            self.assertIn(r"\bibliographystyle{plainnat}", conv)
            self.assertNotIn(r"\equalcont", conv)
            self.assertNotIn("thmstyleone", conv)
            self.assertLess(conv.index(r"\usepackage{amsmath"), conv.index("{hyperref}"))
            self.assertLess(conv.index(r"\usepackage{amsthm}"), conv.index("{hyperref}"))
            self.assertLess(conv.index(r"\usepackage{listings}"), conv.index("{hyperref}"))
            self.assertTrue(all(ord(ch) < 128 for ch in conv))


if __name__ == "__main__":
    unittest.main()
