/-
SelfBoundingACICBF/ExecutableShield.lean
========================================
Module 7 of 8: Verified Computable Rational Configuration Certificate Checker
(`checkConfigCert`, `thm12a_checkConfigCert_sound`) and Exact-Rational
Executable Runtime Shield State Machine (`ExecShieldState`, `execStepDispatch`,
`execSettleTick`, `thm12b_exec_shield_refines_real_model`).

100% pure total kernel-verified computable code over `ℚ` / `ℕ` / `Bool` with
zero transcendental runtime arithmetic, zero `native_decide`, and strictly
standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

import SelfBoundingACICBF.CompositeAutomaton

namespace SelfBoundingACICBF

/-! ## Section 1: Computable Rational Plant Configuration & Certificate Checker -/

/-- Exact rational plant and shield configuration tuple for kernel-decidable certification. -/
structure RatConfig where
  a_max : ℚ
  g_aci : ℚ
  a_tgt_num : ℕ
  a_tgt_den : ℕ
  g_act : ℚ
  g_bak : ℚ
  B_max : ℚ
  m_buf : ℚ
  h_floor : ℚ
  d_a : ℚ
  d_h : ℚ
  tau_d : ℕ
  tau_act : ℕ
  M : ℕ
  h_handoff : ℚ
  deriving DecidableEq, Repr

/-- Exact rational target miscoverage rate `a_tgt = a_tgt_num / a_tgt_den`. -/
def RatConfig.a_tgt (c : RatConfig) : ℚ :=
  (c.a_tgt_num : ℚ) / (c.a_tgt_den : ℚ)

/-- Effective post-rounding miscoverage rate `a_eff = a_tgt + d_a / g_aci`. -/
def RatConfig.a_eff (c : RatConfig) : ℚ :=
  c.a_tgt + c.d_a / c.g_aci

/-- Post-clamp burst constant `beta = a_max / g_aci + 1 - a_tgt`. -/
def RatConfig.beta (c : RatConfig) : ℚ :=
  c.a_max / c.g_aci + 1 - c.a_tgt

/-- Two-rate contraction ratio `kappa = (1 - g_act) / (1 - g_bak)`. -/
def RatConfig.kappa (c : RatConfig) : ℚ :=
  (1 - c.g_act) / (1 - c.g_bak)

/-- Outbound actuation-lag reactive reserve floor `h_floor_reactive`. -/
def RatConfig.h_floor_reactive (c : RatConfig) : ℚ :=
  if c.tau_act > 0 then
    c.h_floor + ((c.tau_act + 1 : ℕ) : ℚ) * (c.B_max + c.d_h)
  else
    c.h_floor

/-- Effective perturbed staging asymptote `m_eff = m_buf - d_h / g_bak`. -/
def RatConfig.m_eff (c : RatConfig) : ℚ :=
  c.m_buf - c.d_h / c.g_bak

/-- Pure-integer floor of a nonnegative rational `x ≥ 0`. -/
def ratFloorNat (x : ℚ) : ℕ :=
  (x.num / (x.den : ℤ)).toNat

/-- Pure-integer ceiling of a nonnegative rational `x ≥ 0`. -/
def ratCeilNat (x : ℚ) : ℕ :=
  ((x.num + (x.den : ℤ) - 1) / (x.den : ℤ)).toNat

/--
Pure-rational certified upper bound `phiUpperRat c q_lb` on `phiTwoRateClosed`
using ONLY rational arithmetic and integer exponentiation given a certified lower
bound `q_lb ≤ kappa ^ a_eff`.
-/
def RatConfig.phiUpperRat (c : RatConfig) (q_lb : ℚ) : ℚ :=
  let r := c.kappa
  let q := 1 - c.g_bak
  let a_eff_q := c.a_eff
  let exp_q := ((c.M + 1 : ℕ) : ℚ) * a_eff_q + c.beta
  let n_whole := ratFloorNat exp_q
  let rem := exp_q - (n_whole : ℚ)
  let k_rem := ratCeilNat (rem / a_eff_q)
  let term_head := r * (1 - (1 - c.g_act) ^ c.M) / c.g_act
  let term_tail_lb := q ^ c.M * (r ^ n_whole * q_lb ^ k_rem) / (1 - q * q_lb)
  (1 - c.g_bak * (term_head + term_tail_lb)) / (1 - r)

/--
Computable fail-closed configuration certificate checker over `ℚ`:
verifies positivity, coupled delay-rounding cap (`tau_d * g_aci + d_a < a_max`),
outbound lag tracking (`tau_act ≤ tau_d`), knee guard, exact integer-power
transcendental certificate (`q_lb ^ a_tgt_den ≤ kappa ^ a_tgt_num` when `d_a = 0`,
or `q_lb ^ a_eff.den ≤ kappa ^ a_eff.num.toNat` when `d_a > 0`), affine reserve
lifting (`h_floor_reactive + B_max * phiUpperRat q_lb ≤ h_handoff`), and strict
perturbed staging slack (`h_handoff < m_buf - d_h / g_bak`).
-/
def checkConfigCert (c : RatConfig) (q_lb : ℚ) : Bool :=
  let a_tgt_q := c.a_tgt
  let a_eff_q := c.a_eff
  let h_fl_eff := c.h_floor_reactive
  let powCert : Bool :=
    if c.d_a == 0 then
      decide (q_lb ^ c.a_tgt_den ≤ c.kappa ^ c.a_tgt_num)
    else
      decide (q_lb ^ a_eff_q.den ≤ c.kappa ^ a_eff_q.num.toNat)
  decide (0 < c.a_max) &&
  decide (0 < c.g_aci) &&
  decide (0 < c.a_tgt_num) &&
  decide (c.a_tgt_num < c.a_tgt_den) &&
  decide (0 < c.g_bak) &&
  decide (c.g_bak < c.g_act) &&
  decide (c.g_act < 1) &&
  decide (0 < c.B_max) &&
  decide (0 ≤ c.h_floor) &&
  decide (0 ≤ c.d_a) &&
  decide (c.d_a < c.a_max) &&
  decide (c.d_a < c.g_aci * a_tgt_q) &&
  decide (c.d_a < c.g_aci * (1 - a_tgt_q)) &&
  decide (0 ≤ c.d_h) &&
  decide ((c.tau_d : ℚ) * c.g_aci + c.d_a < c.a_max) &&
  decide (c.tau_act ≤ c.tau_d) &&
  decide ((c.M : ℚ) * (1 - a_eff_q) ≤ c.beta) &&
  decide (c.beta < ((c.M + 1 : ℕ) : ℚ) * (1 - a_eff_q)) &&
  decide (0 < q_lb) &&
  decide (q_lb < 1) &&
  powCert &&
  decide (c.d_h < c.g_bak * (c.m_buf - h_fl_eff)) &&
  decide (h_fl_eff ≤ c.h_handoff) &&
  decide (h_fl_eff + c.B_max * c.phiUpperRat q_lb ≤ c.h_handoff) &&
  decide (c.h_handoff < c.m_buf - c.d_h / c.g_bak)

private lemma rpow_rat_ge_of_pow_le
    (r q_lb : ℝ) (num den : ℕ)
    (hr_nn : 0 ≤ r) (hq_nn : 0 ≤ q_lb) (hden_pos : 0 < den)
    (hpow : q_lb ^ den ≤ r ^ num) :
    q_lb ≤ r ^ ((num : ℝ) / (den : ℝ)) := by
  have hden_r : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden_pos
  have hinv_nn : (0 : ℝ) ≤ (1 : ℝ) / (den : ℝ) := by positivity
  have h1 : (q_lb ^ den) ^ ((1 : ℝ) / (den : ℝ)) ≤ (r ^ num) ^ ((1 : ℝ) / (den : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hq_nn den) hpow hinv_nn
  have h2 : (q_lb ^ den) ^ ((1 : ℝ) / (den : ℝ)) = q_lb := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_nn]
    have hmul : (den : ℝ) * ((1 : ℝ) / (den : ℝ)) = 1 := mul_one_div_cancel (ne_of_gt hden_r)
    rw [hmul, Real.rpow_one]
  have h3 : (r ^ num) ^ ((1 : ℝ) / (den : ℝ)) = r ^ ((num : ℝ) / (den : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_nn]
    congr 1; ring
  linarith

private lemma ratFloorNat_le (x : ℚ) (hx : 0 ≤ x) : ((ratFloorNat x : ℕ) : ℝ) ≤ (x : ℝ) := by
  have hnum_nn : 0 ≤ x.num := Rat.num_nonneg.mpr hx
  have hden_pos : (0 : ℤ) < (x.den : ℤ) := Int.natCast_pos.mpr x.pos
  have hdiv_nn : 0 ≤ x.num / (x.den : ℤ) := Int.ediv_nonneg hnum_nn (le_of_lt hden_pos)
  have hmul_le : (x.num / (x.den : ℤ)) * (x.den : ℤ) ≤ x.num := Int.ediv_mul_le x.num (ne_of_gt hden_pos)
  have hcast_eq : ((ratFloorNat x : ℕ) : ℤ) = x.num / (x.den : ℤ) := by
    unfold ratFloorNat
    exact Int.toNat_of_nonneg hdiv_nn
  have h1 : ((ratFloorNat x : ℕ) : ℤ) * (x.den : ℤ) ≤ x.num := by
    rw [hcast_eq]; exact hmul_le
  have hmul_r : ((ratFloorNat x : ℕ) : ℝ) * (x.den : ℝ) ≤ (x.num : ℝ) := by
    have h2 : ((((ratFloorNat x : ℕ) : ℤ) * (x.den : ℤ) : ℤ) : ℝ) ≤ (x.num : ℝ) := by exact_mod_cast h1
    simpa using h2
  rw [Rat.cast_def]
  exact (le_div_iff₀ (Nat.cast_pos.mpr x.pos)).mpr hmul_r

private lemma le_ratCeilNat (x : ℚ) (hx : 0 ≤ x) : (x : ℝ) ≤ ((ratCeilNat x : ℕ) : ℝ) := by
  have hnum_nn : 0 ≤ x.num := Rat.num_nonneg.mpr hx
  have hden_pos : (0 : ℤ) < (x.den : ℤ) := Int.natCast_pos.mpr x.pos
  have htop_nn : 0 ≤ x.num + (x.den : ℤ) - 1 := by omega
  have hdiv_nn : 0 ≤ (x.num + (x.den : ℤ) - 1) / (x.den : ℤ) :=
    Int.ediv_nonneg htop_nn (le_of_lt hden_pos)
  have hle_mul : x.num ≤ ((x.num + (x.den : ℤ) - 1) / (x.den : ℤ)) * (x.den : ℤ) := by
    have hmod : (x.num + (x.den : ℤ) - 1) % (x.den : ℤ) < (x.den : ℤ) := Int.emod_lt_of_pos _ hden_pos
    have hdm := Int.mul_ediv_add_emod (x.num + (x.den : ℤ) - 1) (x.den : ℤ)
    nlinarith
  have hcast_eq : ((ratCeilNat x : ℕ) : ℤ) = (x.num + (x.den : ℤ) - 1) / (x.den : ℤ) := by
    unfold ratCeilNat
    exact Int.toNat_of_nonneg hdiv_nn
  have h1 : x.num ≤ ((ratCeilNat x : ℕ) : ℤ) * (x.den : ℤ) := by
    rw [hcast_eq]; exact hle_mul
  have hle_r : (x.num : ℝ) ≤ ((ratCeilNat x : ℕ) : ℝ) * (x.den : ℝ) := by
    have h2 : (x.num : ℝ) ≤ ((((ratCeilNat x : ℕ) : ℤ) * (x.den : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
    simpa using h2
  rw [Rat.cast_def]
  exact (div_le_iff₀ (Nat.cast_pos.mpr x.pos)).mpr hle_r

private lemma rat_cast_eq_toNat_div_den (x : ℚ) (hx : 0 ≤ x) :
    (x : ℝ) = ((x.num.toNat : ℕ) : ℝ) / (x.den : ℝ) := by
  have hnum_nn : 0 ≤ x.num := Rat.num_nonneg.mpr hx
  have htoNat : ((x.num.toNat : ℕ) : ℤ) = x.num := Int.toNat_of_nonneg hnum_nn
  rw [Rat.cast_def]
  congr 1
  exact_mod_cast htoNat.symm

private lemma phiTwoRateClosed_le_phiUpperRat
    (c : RatConfig) (q_lb : ℚ)
    (ha_max : (0 : ℝ) < (c.a_max : ℝ))
    (hg_aci : (0 : ℝ) < (c.g_aci : ℝ))
    (ha_tgt_lt : (c.a_tgt : ℝ) < 1)
    (hg_bak : (0 : ℝ) < (c.g_bak : ℝ))
    (hg_lt : (c.g_bak : ℝ) < (c.g_act : ℝ))
    (hg_act_lt : (c.g_act : ℝ) < 1)
    (ha_eff_pos_q : (0 : ℚ) < c.a_eff)
    (hq_pos : (0 : ℝ) < (q_lb : ℝ))
    (hq_lt1 : (q_lb : ℝ) < 1)
    (hq_le_rpow : (q_lb : ℝ) ≤ (twoRateRatio (c.g_act : ℝ) (c.g_bak : ℝ)) ^ (c.a_eff : ℝ)) :
    phiTwoRateClosed (c.g_act : ℝ) (c.g_bak : ℝ) (c.a_eff : ℝ) (c.beta : ℝ) c.M ≤
      (c.phiUpperRat q_lb : ℝ) := by
  set r : ℝ := twoRateRatio (c.g_act : ℝ) (c.g_bak : ℝ)
  set q : ℝ := 1 - (c.g_bak : ℝ)
  set a_eff_r : ℝ := (c.a_eff : ℝ)
  set beta_r : ℝ := (c.beta : ℝ)
  set exp_q : ℚ := ((c.M + 1 : ℕ) : ℚ) * c.a_eff + c.beta
  set n_whole : ℕ := ratFloorNat exp_q
  set rem_q : ℚ := exp_q - (n_whole : ℚ)
  set k_rem : ℕ := ratCeilNat (rem_q / c.a_eff)
  have h1gb_pos : (0 : ℝ) < q := by dsimp only [q]; linarith
  have h1ga_pos : (0 : ℝ) < 1 - (c.g_act : ℝ) := by linarith
  have hr_pos : (0 : ℝ) < r := div_pos h1ga_pos h1gb_pos
  have hr_lt1 : r < 1 := (div_lt_one h1gb_pos).mpr (by linarith)
  have ha_eff_pos : (0 : ℝ) < a_eff_r := by dsimp only [a_eff_r]; exact_mod_cast ha_eff_pos_q
  have hbeta_cast : beta_r = (c.a_max : ℝ) / (c.g_aci : ℝ) + 1 - (c.a_tgt : ℝ) := by
    dsimp only [beta_r]; unfold RatConfig.beta; push_cast; rfl
  have hbeta_pos : (0 : ℝ) < beta_r := by
    rw [hbeta_cast]; have : 0 < (c.a_max : ℝ) / (c.g_aci : ℝ) := div_pos ha_max hg_aci; linarith
  have hexp_cast : (exp_q : ℝ) = ((c.M + 1 : ℕ) : ℝ) * a_eff_r + beta_r := by
    dsimp only [exp_q, a_eff_r, beta_r]; push_cast; rfl
  have hexp_nn_q : (0 : ℚ) ≤ exp_q := by
    have : (0 : ℝ) ≤ (exp_q : ℝ) := by rw [hexp_cast]; positivity
    exact_mod_cast this
  have hn_le : (n_whole : ℝ) ≤ (exp_q : ℝ) := ratFloorNat_le exp_q hexp_nn_q
  have hrem_nn_q : (0 : ℚ) ≤ rem_q := by
    have : (0 : ℝ) ≤ (rem_q : ℝ) := by dsimp only [rem_q]; push_cast; linarith
    exact_mod_cast this
  have hk_ge : (rem_q : ℝ) / a_eff_r ≤ (k_rem : ℝ) := by
    have h1 := le_ratCeilNat (rem_q / c.a_eff) (div_nonneg hrem_nn_q (le_of_lt ha_eff_pos_q))
    simpa [a_eff_r] using h1
  have hexp_le_decomp : ((c.M + 1 : ℕ) : ℝ) * a_eff_r + beta_r ≤
      (n_whole : ℝ) + (k_rem : ℝ) * a_eff_r := by
    have hrem_cast : (rem_q : ℝ) = (exp_q : ℝ) - (n_whole : ℝ) := by dsimp only [rem_q]; push_cast; rfl
    have hmul : (rem_q : ℝ) ≤ (k_rem : ℝ) * a_eff_r := (div_le_iff₀ ha_eff_pos).mp hk_ge
    linarith [hexp_cast, hrem_cast, hmul]
  have hr_tail_ge : r ^ n_whole * (q_lb : ℝ) ^ k_rem ≤
      r ^ (((c.M + 1 : ℕ) : ℝ) * a_eff_r + beta_r) := by
    have h1 : r ^ ((n_whole : ℝ) + (k_rem : ℝ) * a_eff_r) ≤
        r ^ (((c.M + 1 : ℕ) : ℝ) * a_eff_r + beta_r) :=
      Real.rpow_le_rpow_of_exponent_ge hr_pos (le_of_lt hr_lt1) hexp_le_decomp
    have h2 : r ^ ((n_whole : ℝ) + (k_rem : ℝ) * a_eff_r) =
        r ^ n_whole * (r ^ a_eff_r) ^ k_rem := by
      rw [Real.rpow_add hr_pos, Real.rpow_natCast]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr_pos)]
      congr 1; ring
    have h3 : (q_lb : ℝ) ^ k_rem ≤ (r ^ a_eff_r) ^ k_rem :=
      pow_le_pow_left₀ (le_of_lt hq_pos) hq_le_rpow k_rem
    have h4 : r ^ n_whole * (q_lb : ℝ) ^ k_rem ≤ r ^ n_whole * (r ^ a_eff_r) ^ k_rem :=
      mul_le_mul_of_nonneg_left h3 (pow_nonneg (le_of_lt hr_pos) n_whole)
    linarith
  have hr_at_lt1 : r ^ a_eff_r < 1 := Real.rpow_lt_one (le_of_lt hr_pos) hr_lt1 ha_eff_pos
  have hden_pos : 0 < 1 - q * r ^ a_eff_r := by nlinarith [h1gb_pos, hr_at_lt1]
  have hden_lb_pos : 0 < 1 - q * (q_lb : ℝ) := by nlinarith [h1gb_pos, hq_lt1, hg_bak]
  have hden_le : 1 - q * r ^ a_eff_r ≤ 1 - q * (q_lb : ℝ) := by nlinarith [h1gb_pos, hq_le_rpow]
  have hfrac_ge :
      q ^ c.M * (r ^ n_whole * (q_lb : ℝ) ^ k_rem) / (1 - q * (q_lb : ℝ)) ≤
      q ^ c.M * r ^ (((c.M + 1 : ℕ) : ℝ) * a_eff_r + beta_r) / (1 - q * r ^ a_eff_r) := by
    calc
      q ^ c.M * (r ^ n_whole * (q_lb : ℝ) ^ k_rem) / (1 - q * (q_lb : ℝ))
        ≤ q ^ c.M * r ^ (((c.M + 1 : ℕ) : ℝ) * a_eff_r + beta_r) / (1 - q * (q_lb : ℝ)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hr_tail_ge (pow_nonneg (le_of_lt h1gb_pos) c.M))
            (le_of_lt hden_lb_pos)
      _ ≤ q ^ c.M * r ^ (((c.M + 1 : ℕ) : ℝ) * a_eff_r + beta_r) / (1 - q * r ^ a_eff_r) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (pow_nonneg (le_of_lt h1gb_pos) c.M) (Real.rpow_nonneg (le_of_lt hr_pos) _))
            hden_pos hden_le
  have hkappa_cast : (c.kappa : ℝ) = r := by unfold RatConfig.kappa; dsimp only [r, twoRateRatio]; push_cast; rfl
  have hphi_rat_cast : (c.phiUpperRat q_lb : ℝ) =
      (1 - (c.g_bak : ℝ) * (r * (1 - (1 - (c.g_act : ℝ)) ^ c.M) / (c.g_act : ℝ) +
        q ^ c.M * (r ^ n_whole * (q_lb : ℝ) ^ k_rem) / (1 - q * (q_lb : ℝ)))) / (1 - r) := by
    unfold RatConfig.phiUpperRat
    dsimp only [n_whole, k_rem, rem_q, exp_q, q]
    push_cast
    rw [hkappa_cast]
  rw [hphi_rat_cast]
  unfold phiTwoRateClosed
  dsimp only
  exact div_le_div_of_nonneg_right (by nlinarith [hg_bak, hfrac_ge]) (by linarith [hr_lt1])

/--
Theorem 12a (Soundness of the Computable Rational Configuration Certificate Checker):
Whenever `checkConfigCert c q_lb = true`, every real-valued scalar parameter inequality
required by Theorems 4.4 (`thm8a`, `thm8a_two_rate_strictly_tighter_than_static`, `thm8d`),
5.6(1) (`thm10d_affine_zoh_reserve_lifting`), 5.6(2)
(`thm10d_perturbed_staging_escape_and_deadlock` Part 1), 6.3(1)
(`thm11c_coupled_delay_rounding_escrow` scalar guards; `D_pert` is parameterized separately),
and `thm10e_perturbed_flushed_delayed_composite_safety` holds over `ℝ` — including the
tight-knee window `M * (1 - a_eff) ≤ beta < (M + 1) * (1 - a_eff)`, the reserve-floor
ordering `h_fl_eff ≤ h_ho`, and the exact transcendental inequalities
`(q_lb : ℝ) ≤ twoRateRatio(g_act, g_bak) ^ a_eff` and
`phiTwoRateClosed(g_act, g_bak, a_eff, beta, M) ≤ (c.phiUpperRat q_lb : ℝ)`.
-/
theorem thm12a_checkConfigCert_sound (c : RatConfig) (q_lb : ℚ)
    (hcert : checkConfigCert c q_lb = true) :
    let a_max : ℝ := (c.a_max : ℝ)
    let g_aci : ℝ := (c.g_aci : ℝ)
    let a_tgt : ℝ := (c.a_tgt : ℝ)
    let a_eff : ℝ := a_tgt + (c.d_a : ℝ) / g_aci
    let beta : ℝ := a_max / g_aci + 1 - a_tgt
    let g_act : ℝ := (c.g_act : ℝ)
    let g_bak : ℝ := (c.g_bak : ℝ)
    let B_max : ℝ := (c.B_max : ℝ)
    let m_buf : ℝ := (c.m_buf : ℝ)
    let h_fl_eff : ℝ := (c.h_floor_reactive : ℝ)
    let d_a : ℝ := (c.d_a : ℝ)
    let d_h : ℝ := (c.d_h : ℝ)
    let h_ho : ℝ := (c.h_handoff : ℝ)
    (0 < a_max ∧ 0 < g_aci ∧ 0 < a_tgt ∧ a_tgt < 1) ∧
    (0 < g_bak ∧ g_bak < g_act ∧ g_act < 1 ∧ 0 < B_max) ∧
    (0 ≤ (c.h_floor : ℝ) ∧ (c.h_floor : ℝ) ≤ h_fl_eff) ∧
    (0 ≤ d_a ∧ d_a < a_max ∧ d_a < g_aci * a_tgt ∧ d_a < g_aci * (1 - a_tgt) ∧ 0 ≤ d_h) ∧
    ((c.tau_d : ℝ) * g_aci + d_a < a_max ∧ c.tau_act ≤ c.tau_d) ∧
    ((c.M : ℝ) * (1 - a_eff) ≤ beta ∧ beta < ((c.M + 1 : ℕ) : ℝ) * (1 - a_eff)) ∧
    ((q_lb : ℝ) ≤ (twoRateRatio g_act g_bak) ^ a_eff ∧
      phiTwoRateClosed g_act g_bak a_eff beta c.M ≤ (c.phiUpperRat q_lb : ℝ)) ∧
    (d_h < g_bak * (m_buf - h_fl_eff) ∧
      h_fl_eff ≤ h_ho ∧
      h_fl_eff + B_max * phiTwoRateClosed g_act g_bak a_eff beta c.M ≤ h_ho ∧
      h_ho < m_buf - d_h / g_bak ∧
      m_buf - d_h / g_bak ≥ h_fl_eff + B_max * phiTwoRateClosed g_act g_bak a_eff beta c.M) := by
  unfold checkConfigCert at hcert
  dsimp only at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ham_q, hga_q⟩, hnum_q⟩, hnum_lt⟩, hgb_q⟩, hgb_lt⟩, hga_lt1⟩, hB_q⟩, hfl_q⟩, hda_nn_q⟩, hda_am_q⟩, hda_lo_q⟩, hda_hi_q⟩, hdh_nn_q⟩, hcap_q⟩, htau_le⟩, hM_q⟩, hM_hi_q⟩, hq_pos_q⟩, hq_lt1_q⟩, hpow_b⟩, hdh_lt_q⟩, hfl_le_ho_q⟩, hho_lo_q⟩, hho_hi_q⟩
  have ha_max : (0 : ℝ) < (c.a_max : ℝ) := by exact_mod_cast ham_q
  have hg_aci : (0 : ℝ) < (c.g_aci : ℝ) := by exact_mod_cast hga_q
  have hden_pos : 0 < c.a_tgt_den := by omega
  have ha_tgt_pos : (0 : ℝ) < (c.a_tgt : ℝ) := by
    unfold RatConfig.a_tgt; push_cast
    exact div_pos (Nat.cast_pos.mpr hnum_q) (Nat.cast_pos.mpr hden_pos)
  have ha_tgt_lt : (c.a_tgt : ℝ) < 1 := by
    unfold RatConfig.a_tgt; push_cast
    exact (div_lt_one (Nat.cast_pos.mpr hden_pos)).mpr (by exact_mod_cast hnum_lt)
  have hg_bak : (0 : ℝ) < (c.g_bak : ℝ) := by exact_mod_cast hgb_q
  have hg_lt : (c.g_bak : ℝ) < (c.g_act : ℝ) := by exact_mod_cast hgb_lt
  have hg_act_lt : (c.g_act : ℝ) < 1 := by exact_mod_cast hga_lt1
  have hB_pos : (0 : ℝ) < (c.B_max : ℝ) := by exact_mod_cast hB_q
  have hfl_nn : (0 : ℝ) ≤ (c.h_floor : ℝ) := by exact_mod_cast hfl_q
  have hda_nn : (0 : ℝ) ≤ (c.d_a : ℝ) := by exact_mod_cast hda_nn_q
  have hda_am : (c.d_a : ℝ) < (c.a_max : ℝ) := by exact_mod_cast hda_am_q
  have hda_lo : (c.d_a : ℝ) < (c.g_aci : ℝ) * (c.a_tgt : ℝ) := by exact_mod_cast hda_lo_q
  have hda_hi : (c.d_a : ℝ) < (c.g_aci : ℝ) * (1 - (c.a_tgt : ℝ)) := by exact_mod_cast hda_hi_q
  have hdh_nn : (0 : ℝ) ≤ (c.d_h : ℝ) := by exact_mod_cast hdh_nn_q
  have hcap_r : (c.tau_d : ℝ) * (c.g_aci : ℝ) + (c.d_a : ℝ) < (c.a_max : ℝ) := by exact_mod_cast hcap_q
  have hfl_le_eff : (c.h_floor : ℝ) ≤ (c.h_floor_reactive : ℝ) := by
    unfold RatConfig.h_floor_reactive
    split_ifs
    · push_cast; nlinarith [hB_pos, hdh_nn, Nat.cast_nonneg (α := ℝ) (c.tau_act + 1)]
    · exact le_refl _
  have ha_eff_cast : (c.a_eff : ℝ) = (c.a_tgt : ℝ) + (c.d_a : ℝ) / (c.g_aci : ℝ) := by
    unfold RatConfig.a_eff; push_cast; rfl
  have hbeta_cast : (c.beta : ℝ) = (c.a_max : ℝ) / (c.g_aci : ℝ) + 1 - (c.a_tgt : ℝ) := by
    unfold RatConfig.beta; push_cast; rfl
  have hkappa_cast : (c.kappa : ℝ) = twoRateRatio (c.g_act : ℝ) (c.g_bak : ℝ) := by
    unfold RatConfig.kappa twoRateRatio; push_cast; rfl
  have hM_r : (c.M : ℝ) * (1 - ((c.a_tgt : ℝ) + (c.d_a : ℝ) / (c.g_aci : ℝ))) ≤
      (c.a_max : ℝ) / (c.g_aci : ℝ) + 1 - (c.a_tgt : ℝ) := by
    rw [← ha_eff_cast, ← hbeta_cast]; exact_mod_cast hM_q
  have hM_hi_r : (c.a_max : ℝ) / (c.g_aci : ℝ) + 1 - (c.a_tgt : ℝ) <
      ((c.M + 1 : ℕ) : ℝ) * (1 - ((c.a_tgt : ℝ) + (c.d_a : ℝ) / (c.g_aci : ℝ))) := by
    rw [← ha_eff_cast, ← hbeta_cast]; exact_mod_cast hM_hi_q
  have hq_pos : (0 : ℝ) < (q_lb : ℝ) := by exact_mod_cast hq_pos_q
  have hq_lt1 : (q_lb : ℝ) < 1 := by exact_mod_cast hq_lt1_q
  have hr_pos : (0 : ℝ) < twoRateRatio (c.g_act : ℝ) (c.g_bak : ℝ) :=
    div_pos (by linarith) (by linarith)
  have ha_eff_pos_q : (0 : ℚ) < c.a_eff := by
    have : (0 : ℝ) < (c.a_eff : ℝ) := by
      rw [ha_eff_cast]; have : 0 ≤ (c.d_a : ℝ) / (c.g_aci : ℝ) := div_nonneg hda_nn (le_of_lt hg_aci); linarith
    exact_mod_cast this
  have hq_le_rpow_q : (q_lb : ℝ) ≤ (twoRateRatio (c.g_act : ℝ) (c.g_bak : ℝ)) ^ (c.a_eff : ℝ) := by
    by_cases hda0 : c.d_a == 0
    · simp only [hda0, ↓reduceIte, decide_eq_true_eq] at hpow_b
      have hda_eq0 : c.d_a = 0 := by simpa using hda0
      have hpow_r : (q_lb : ℝ) ^ c.a_tgt_den ≤ (twoRateRatio (c.g_act : ℝ) (c.g_bak : ℝ)) ^ c.a_tgt_num := by
        rw [← hkappa_cast]; exact_mod_cast hpow_b
      have h1 := rpow_rat_ge_of_pow_le (twoRateRatio (c.g_act : ℝ) (c.g_bak : ℝ)) (q_lb : ℝ)
        c.a_tgt_num c.a_tgt_den (le_of_lt hr_pos) (le_of_lt hq_pos) hden_pos hpow_r
      have hexp_eq : ((c.a_tgt_num : ℝ) / (c.a_tgt_den : ℝ)) = (c.a_eff : ℝ) := by
        rw [ha_eff_cast, hda_eq0]; unfold RatConfig.a_tgt; push_cast; simp
      rwa [hexp_eq] at h1
    · simp only [hda0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hpow_b
      have hpow_r : (q_lb : ℝ) ^ c.a_eff.den ≤
          (twoRateRatio (c.g_act : ℝ) (c.g_bak : ℝ)) ^ c.a_eff.num.toNat := by
        rw [← hkappa_cast]; exact_mod_cast hpow_b
      have h1 := rpow_rat_ge_of_pow_le (twoRateRatio (c.g_act : ℝ) (c.g_bak : ℝ)) (q_lb : ℝ)
        c.a_eff.num.toNat c.a_eff.den (le_of_lt hr_pos) (le_of_lt hq_pos) c.a_eff.pos hpow_r
      have hexp_eq : ((c.a_eff.num.toNat : ℕ) : ℝ) / (c.a_eff.den : ℝ) = (c.a_eff : ℝ) :=
        (rat_cast_eq_toNat_div_den c.a_eff (le_of_lt ha_eff_pos_q)).symm
      rwa [hexp_eq] at h1
  have hphi_le_q := phiTwoRateClosed_le_phiUpperRat c q_lb ha_max hg_aci ha_tgt_lt hg_bak hg_lt
    hg_act_lt ha_eff_pos_q hq_pos hq_lt1 hq_le_rpow_q
  have hq_le_rpow : (q_lb : ℝ) ≤ (twoRateRatio (c.g_act : ℝ) (c.g_bak : ℝ)) ^
      ((c.a_tgt : ℝ) + (c.d_a : ℝ) / (c.g_aci : ℝ)) := by rwa [← ha_eff_cast]
  have hphi_le : phiTwoRateClosed (c.g_act : ℝ) (c.g_bak : ℝ)
      ((c.a_tgt : ℝ) + (c.d_a : ℝ) / (c.g_aci : ℝ))
      ((c.a_max : ℝ) / (c.g_aci : ℝ) + 1 - (c.a_tgt : ℝ)) c.M ≤ (c.phiUpperRat q_lb : ℝ) := by
    rwa [← ha_eff_cast, ← hbeta_cast]
  have hdh_lt_r : (c.d_h : ℝ) < (c.g_bak : ℝ) * ((c.m_buf : ℝ) - (c.h_floor_reactive : ℝ)) := by
    exact_mod_cast hdh_lt_q
  have hfl_le_ho_r : (c.h_floor_reactive : ℝ) ≤ (c.h_handoff : ℝ) := by
    exact_mod_cast hfl_le_ho_q
  have hho_lo_r : (c.h_floor_reactive : ℝ) + (c.B_max : ℝ) * (c.phiUpperRat q_lb : ℝ) ≤ (c.h_handoff : ℝ) := by
    exact_mod_cast hho_lo_q
  have hho_hi_r : (c.h_handoff : ℝ) < (c.m_buf : ℝ) - (c.d_h : ℝ) / (c.g_bak : ℝ) := by
    exact_mod_cast hho_hi_q
  have hho_cert : (c.h_floor_reactive : ℝ) + (c.B_max : ℝ) *
      phiTwoRateClosed (c.g_act : ℝ) (c.g_bak : ℝ)
        ((c.a_tgt : ℝ) + (c.d_a : ℝ) / (c.g_aci : ℝ))
        ((c.a_max : ℝ) / (c.g_aci : ℝ) + 1 - (c.a_tgt : ℝ)) c.M ≤ (c.h_handoff : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hphi_le (le_of_lt hB_pos)
    linarith
  refine ⟨⟨ha_max, hg_aci, ha_tgt_pos, ha_tgt_lt⟩,
    ⟨hg_bak, hg_lt, hg_act_lt, hB_pos⟩,
    ⟨hfl_nn, hfl_le_eff⟩,
    ⟨hda_nn, hda_am, hda_lo, hda_hi, hdh_nn⟩,
    ⟨hcap_r, htau_le⟩,
    ⟨hM_r, hM_hi_r⟩,
    ⟨hq_le_rpow, hphi_le⟩,
    ⟨hdh_lt_r, hfl_le_ho_r, hho_cert, hho_hi_r, by linarith⟩⟩


/-! ## Section 2: Computable Exact-Rational Runtime Shield State Machine & Refinement Theorem -/

/-- Exact-rational executable runtime shield state matching `SelfBoundingShield`. -/
structure ExecShieldState where
  mode : CompositeMode
  a_conf : ℚ
  in_flight : ℕ
  inflight_ring : List ℕ
  tau_d : ℕ
  tau_act : ℕ
  h_floor_reactive : ℚ
  h_handoff : ℚ
  lag_fault : Bool
  tick_open : Bool
  pending_act : ℕ
  deriving DecidableEq

/-- Initialize an executable shield state from a `RatConfig`. -/
def execInitShield (c : RatConfig) : ExecShieldState :=
  { mode := CompositeMode.simplex
    a_conf := c.a_max
    in_flight := 0
    inflight_ring := List.replicate c.tau_d 0
    tau_d := c.tau_d
    tau_act := c.tau_act
    h_floor_reactive := c.h_floor_reactive
    h_handoff := c.h_handoff
    lag_fault := false
    tick_open := false
    pending_act := 0 }

/-- Exact observable Credit-Escrow balance `e_obs = a_conf - g_aci * in_flight` over `ℚ`. -/
def execEObs (c : RatConfig) (s : ExecShieldState) : ℚ :=
  s.a_conf - c.g_aci * (s.in_flight : ℚ)

/-- Sliding-window active dispatch sum over the last `tau_d` ticks. -/
def execWindowAct (s : ExecShieldState) : ℕ :=
  s.inflight_ring.sum

/-- Push one dispatch bit into the length-`tau_d` sliding window ring. -/
def execPushRing (tau_d : ℕ) (ring : List ℕ) (act : ℕ) : List ℕ :=
  if tau_d == 0 then [] else (ring.drop 1) ++ [act]

/-- Computable O(1) fail-closed tick dispatch returning `(next_state, mode, act ∈ {0, 1})`.
    Enforces the single-open-tick protocol (`tick_open`): calling dispatch while a previous
    tick remains unsettled fails closed to `(staging, act = 0)` with `lag_fault = true`. -/
def execStepDispatch (c : RatConfig) (s : ExecShieldState) (h_val : ℚ) (simplex_feasible : Bool) :
    ExecShieldState × CompositeMode × ℕ :=
  if s.tick_open then
    ({ s with mode := CompositeMode.staging, lag_fault := true, pending_act := 0 },
      CompositeMode.staging, 0)
  else
    let s1 :=
      if s.in_flight == 0 && s.lag_fault then
        { s with lag_fault := false, inflight_ring := List.replicate s.tau_d 0 }
      else
        s
    if s1.in_flight > execWindowAct s1 then
      ({ s1 with lag_fault := true, mode := CompositeMode.staging, tick_open := true, pending_act := 0 },
        CompositeMode.staging, 0)
    else if simplex_feasible then
      if s1.in_flight == 0 && !s1.lag_fault then
        ({ s1 with mode := CompositeMode.simplex, tick_open := true, pending_act := 0 },
          CompositeMode.simplex, 0)
      else
        ({ s1 with mode := CompositeMode.staging, tick_open := true, pending_act := 0 },
          CompositeMode.staging, 0)
    else if h_val < s1.h_floor_reactive then
      ({ s1 with mode := CompositeMode.staging, tick_open := true, pending_act := 0 },
        CompositeMode.staging, 0)
    else if s1.lag_fault then
      ({ s1 with mode := CompositeMode.staging, tick_open := true, pending_act := 0 },
        CompositeMode.staging, 0)
    else
      let mode2 := if s1.mode == CompositeMode.simplex then CompositeMode.staging else s1.mode
      if mode2 == CompositeMode.staging then
        if decide (s1.h_handoff ≤ h_val) && (s1.in_flight == 0) then
          let s_aci :=
            { s1 with
              mode := CompositeMode.aci
              a_conf := c.a_max
              inflight_ring := List.replicate s1.tau_d 0 }
          let e_obs := execEObs c s_aci
          let act : ℕ := if 0 < e_obs then 1 else 0
          ({ s_aci with tick_open := true, pending_act := act, in_flight := s_aci.in_flight + act },
            CompositeMode.aci, act)
        else
          ({ s1 with mode := CompositeMode.staging, tick_open := true, pending_act := 0 },
            CompositeMode.staging, 0)
      else
        let e_obs := execEObs c s1
        let act : ℕ := if 0 < e_obs then 1 else 0
        ({ s1 with mode := CompositeMode.aci, tick_open := true, pending_act := act, in_flight := s1.in_flight + act },
          CompositeMode.aci, act)

/-- Computable single-tick ACK settlement matching `SelfBoundingShield.settle_tick`,
    with fail-closed runtime input guards against unsettled ticks (`!tick_open`) and
    invalid ACK/breach/perturbation inputs. -/
def execSettleTick (c : RatConfig) (s : ExecShieldState) (ack_count breach_count : ℕ) (eta : ℚ) :
    ExecShieldState :=
  let invalid_input :=
    !s.tick_open ||
    decide (breach_count > ack_count) ||
    decide (ack_count > s.in_flight) ||
    decide (eta < -c.d_a) ||
    decide (c.d_a < eta)
  if invalid_input then
    { s with
      mode := CompositeMode.staging
      lag_fault := true
      tick_open := false
      pending_act := 0 }
  else
    let prev_mode := s.mode
    let act_t := s.pending_act
    let in_flight' := s.in_flight - ack_count
    let ring' := execPushRing s.tau_d s.inflight_ring act_t
    let a_conf' :=
      if prev_mode == CompositeMode.aci || decide (ack_count > 0) then
        min c.a_max (s.a_conf + c.g_aci * (c.a_tgt - (breach_count : ℚ))) + eta
      else
        s.a_conf
    let (lag_fault', mode', ring'') :=
      if in_flight' > ring'.sum then
        (true, CompositeMode.staging, ring')
      else if in_flight' == 0 && s.lag_fault then
        (false, prev_mode, List.replicate s.tau_d 0)
      else
        (s.lag_fault, prev_mode, ring')
    { s with
      mode := mode'
      a_conf := a_conf'
      in_flight := in_flight'
      inflight_ring := ring''
      lag_fault := lag_fault'
      tick_open := false
      pending_act := 0 }

private lemma execPushRing_length (tau_d : ℕ) (ring : List ℕ) (act : ℕ)
    (hlen : ring.length = tau_d) : (execPushRing tau_d ring act).length = tau_d := by
  unfold execPushRing
  cases tau_d with
  | zero => simp
  | succ k => simp [hlen]

/--
Theorem 12b (Single-Step Exact-Rational Transition Refinement):
Proves that casting a single dispatch-and-settle transition of the computable rational
shield state into `ℝ` refines the formalized Credit-Escrow and 3-mode composite step
equations with zero drift (multi-step trace transfer into Theorem 5.7, sliding-window
ring equivalence `inflight_ring.sum = inFlightCount`, and `ℚ` denominator growth under
arbitrary varying external `eta` are outside this local theorem):
1. **Exact Real-Cast Escrow Conservation & Tick-Protocol Closure**:
   `((execEObs c s : ℚ) : ℝ) = (s.a_conf : ℝ) - (c.g_aci : ℝ) * (s.in_flight : ℝ)`,
   `s_mid.in_flight = s.in_flight + act`, `s_mid.tick_open = true`, `s_post.tick_open = false`,
   and for any valid settlement inputs (`breach_count ≤ ack_count`, `ack_count ≤ s_mid.in_flight`,
   `-c.d_a ≤ eta ≤ c.d_a`), settling after dispatch satisfies exact Kung-1994
   conservation `s_post.in_flight + ack_count = s.in_flight + act` and exact real-cast ACI update
   `(s_post.a_conf : ℝ) = sbAciStep (c.a_max : ℝ) (c.g_aci : ℝ) (c.a_tgt : ℝ) (s_mid.a_conf : ℝ) (breach_count : ℝ) + (eta : ℝ)`
   whenever `s_mid.mode = CompositeMode.aci ∨ ack_count > 0`.
2. **`tau_act ≤ tau_d`, Tick-Init, and Ring-Length Invariants**: preserved by `execInitShield`
   (`tick_open = false`, `tau_act ≤ tau_d`, `inflight_ring.length = tau_d`), `execStepDispatch`,
   and `execSettleTick`.
3. **Flushed Entry Guard**: when `s.tick_open = false`, `s.mode ≠ CompositeMode.aci`, and
   `execStepDispatch` enters `CompositeMode.aci`, `s.in_flight = 0`,
   `(s.h_handoff : ℝ) ≤ (h_val : ℝ)`, `(s.h_floor_reactive : ℝ) ≤ (h_val : ℝ)`,
   `simplex_feasible = false`, and `s_mid.a_conf = c.a_max`.
4. **Fail-Closed Lockout Rule & Binary Dispatch**: `act ≤ 1`; `m_out ≠ CompositeMode.aci → act = 0`;
   when `s.tick_open = false` and continuing inside `CompositeMode.aci`,
   `act = if 0 < (s.a_conf : ℝ) - (c.g_aci : ℝ) * (s.in_flight : ℝ) then 1 else 0`
   (in particular `(s.a_conf : ℝ) - (c.g_aci : ℝ) * (s.in_flight : ℝ) ≤ 0 → act = 0`);
   and `(h_val : ℝ) < (s.h_floor_reactive : ℝ) → simplex_feasible = false → m_out = CompositeMode.staging ∧ act = 0`.
5. **Fail-Closed Runtime & Tick-Protocol Defense**:
   (a) double-dispatch (`s.tick_open = true`) fails closed to `m_out = CompositeMode.staging`,
       `act = 0`, `s_mid.lag_fault = true`, preserving `a_conf` and `in_flight`;
   (b) settling an unsettled state (`s.tick_open = false` directly into `execSettleTick`) or
       supplying invalid settlement inputs (`ack_count < breach_count`, `s_mid.in_flight < ack_count`,
       `eta < -c.d_a`, or `c.d_a < eta`) latches `mode = CompositeMode.staging` and
       `lag_fault = true` while preserving `a_conf` and `in_flight` unchanged.
-/
theorem thm12b_exec_shield_refines_real_model
    (c : RatConfig) (s : ExecShieldState) (h_val : ℚ) (simplex_feasible : Bool)
    (ack_count breach_count : ℕ) (eta : ℚ) :
    let res := execStepDispatch c s h_val simplex_feasible
    let s_mid := res.1
    let m_out := res.2.1
    let act := res.2.2
    let s_post := execSettleTick c s_mid ack_count breach_count eta
    -- (1) Exact real-cast escrow conservation, tick closure & ACI step refinement
    (((execEObs c s : ℚ) : ℝ) = (s.a_conf : ℝ) - (c.g_aci : ℝ) * (s.in_flight : ℝ)) ∧
    (s_mid.in_flight = s.in_flight + act ∧ s_mid.tick_open = true ∧ s_post.tick_open = false) ∧
    (breach_count ≤ ack_count ∧ ack_count ≤ s_mid.in_flight ∧ -c.d_a ≤ eta ∧ eta ≤ c.d_a →
      s_post.in_flight + ack_count = s.in_flight + act) ∧
    (breach_count ≤ ack_count ∧ ack_count ≤ s_mid.in_flight ∧ -c.d_a ≤ eta ∧ eta ≤ c.d_a →
      (s_mid.mode = CompositeMode.aci ∨ 0 < ack_count) →
      (s_post.a_conf : ℝ) =
        sbAciStep (c.a_max : ℝ) (c.g_aci : ℝ) (c.a_tgt : ℝ) (s_mid.a_conf : ℝ) (breach_count : ℝ) + (eta : ℝ)) ∧
    -- (2) `tau_act <= tau_d`, `tick_open = false` init, and sliding-window ring length invariants
    ((c.tau_act ≤ c.tau_d → (execInitShield c).tau_act ≤ (execInitShield c).tau_d) ∧
      (execInitShield c).inflight_ring.length = (execInitShield c).tau_d ∧
      (execInitShield c).tick_open = false) ∧
    ((s.tau_act ≤ s.tau_d → s_mid.tau_act ≤ s_mid.tau_d ∧ s_post.tau_act ≤ s_post.tau_d) ∧
      (s.inflight_ring.length = s.tau_d →
        s_mid.inflight_ring.length = s_mid.tau_d ∧ s_post.inflight_ring.length = s_post.tau_d)) ∧
    -- (3) Flushed Entry Guard on transition into `aci`
    (s.mode ≠ CompositeMode.aci → m_out = CompositeMode.aci →
      s.tick_open = false ∧
      s.in_flight = 0 ∧
      (s.h_handoff : ℝ) ≤ (h_val : ℝ) ∧
      (s.h_floor_reactive : ℝ) ≤ (h_val : ℝ) ∧
      simplex_feasible = false ∧
      s_mid.a_conf = c.a_max) ∧
    -- (4) Fail-closed lockout rule, binary dispatch, & reactive barrier floor
    (act ≤ 1 ∧
      (m_out ≠ CompositeMode.aci → act = 0) ∧
      (s.mode = CompositeMode.aci → m_out = CompositeMode.aci →
        act = if 0 < (s.a_conf : ℝ) - (c.g_aci : ℝ) * (s.in_flight : ℝ) then 1 else 0) ∧
      (s.mode = CompositeMode.aci → (s.a_conf : ℝ) - (c.g_aci : ℝ) * (s.in_flight : ℝ) ≤ 0 → act = 0) ∧
      ((h_val : ℝ) < (s.h_floor_reactive : ℝ) → simplex_feasible = false →
        m_out = CompositeMode.staging ∧ act = 0)) ∧
    -- (5) Fail-closed runtime defense under double-dispatch, unsettled settle, or invalid inputs
    ((s.tick_open = true →
      m_out = CompositeMode.staging ∧ act = 0 ∧
      s_mid.mode = CompositeMode.staging ∧ s_mid.lag_fault = true ∧
      s_mid.a_conf = s.a_conf ∧ s_mid.in_flight = s.in_flight) ∧
     (s.tick_open = false →
      (execSettleTick c s ack_count breach_count eta).mode = CompositeMode.staging ∧
      (execSettleTick c s ack_count breach_count eta).lag_fault = true ∧
      (execSettleTick c s ack_count breach_count eta).a_conf = s.a_conf ∧
      (execSettleTick c s ack_count breach_count eta).in_flight = s.in_flight) ∧
     ((ack_count < breach_count ∨ s_mid.in_flight < ack_count ∨ eta < -c.d_a ∨ c.d_a < eta) →
      s_post.mode = CompositeMode.staging ∧
      s_post.lag_fault = true ∧
      s_post.a_conf = s_mid.a_conf ∧
      s_post.in_flight = s_mid.in_flight)) := by
  intro res s_mid m_out act s_post
  have h_eobs_cast : ((execEObs c s : ℚ) : ℝ) = (s.a_conf : ℝ) - (c.g_aci : ℝ) * (s.in_flight : ℝ) := by
    unfold execEObs; push_cast; rfl
  have h_mid_props :
      s_mid.in_flight = s.in_flight + act ∧
      s_mid.tick_open = true ∧
      s_mid.tau_d = s.tau_d ∧
      s_mid.tau_act = s.tau_act ∧
      (s.inflight_ring.length = s.tau_d → s_mid.inflight_ring.length = s_mid.tau_d) ∧
      (s.mode ≠ CompositeMode.aci → m_out = CompositeMode.aci →
        s.tick_open = false ∧ s.in_flight = 0 ∧ (s.h_handoff : ℝ) ≤ (h_val : ℝ) ∧
        (s.h_floor_reactive : ℝ) ≤ (h_val : ℝ) ∧ simplex_feasible = false ∧
        s_mid.a_conf = c.a_max) ∧
      act ≤ 1 ∧
      (m_out ≠ CompositeMode.aci → act = 0) ∧
      (s.mode = CompositeMode.aci → m_out = CompositeMode.aci →
        act = if 0 < (s.a_conf : ℝ) - (c.g_aci : ℝ) * (s.in_flight : ℝ) then 1 else 0) ∧
      ((h_val : ℝ) < (s.h_floor_reactive : ℝ) → simplex_feasible = false →
        m_out = CompositeMode.staging ∧ act = 0) ∧
      (s.tick_open = true →
        m_out = CompositeMode.staging ∧ act = 0 ∧
        s_mid.mode = CompositeMode.staging ∧ s_mid.lag_fault = true ∧
        s_mid.a_conf = s.a_conf ∧ s_mid.in_flight = s.in_flight) := by
    dsimp only [s_mid, m_out, act, res, execStepDispatch]
    by_cases hopen : s.tick_open = true
    · simp [hopen]
    · simp only [if_neg hopen]
      have hopen_f : s.tick_open = false := Bool.eq_false_iff.mpr hopen
      set s1 := if s.in_flight == 0 && s.lag_fault then
        { s with lag_fault := false, inflight_ring := List.replicate s.tau_d 0 } else s
      have hs1_if : s1.in_flight = s.in_flight := by dsimp only [s1]; split_ifs <;> rfl
      have hs1_td : s1.tau_d = s.tau_d := by dsimp only [s1]; split_ifs <;> rfl
      have hs1_ta : s1.tau_act = s.tau_act := by dsimp only [s1]; split_ifs <;> rfl
      have hs1_mode : s1.mode = s.mode := by dsimp only [s1]; split_ifs <;> rfl
      have hs1_ac : s1.a_conf = s.a_conf := by dsimp only [s1]; split_ifs <;> rfl
      have hs1_ho : s1.h_handoff = s.h_handoff := by dsimp only [s1]; split_ifs <;> rfl
      have hs1_fl : s1.h_floor_reactive = s.h_floor_reactive := by dsimp only [s1]; split_ifs <;> rfl
      have hs1_len : s.inflight_ring.length = s.tau_d → s1.inflight_ring.length = s.tau_d := by
        intro h; dsimp only [s1]; split_ifs
        · simp
        · exact h
      by_cases hlag : s1.in_flight > execWindowAct s1
      · simp only [hlag, ↓reduceIte]
        refine ⟨(by rw [hs1_if, add_zero]), trivial, hs1_td, hs1_ta, (fun h => by rw [hs1_td]; exact hs1_len h),
          (by simp), (by omega), (by simp), (by simp), (by simp), (fun h => absurd h hopen)⟩
      · simp only [hlag, ↓reduceIte]
        by_cases hsimp : simplex_feasible = true
        · simp only [hsimp, ↓reduceIte]
          by_cases hclr : (s1.in_flight == 0 && !s1.lag_fault) = true
          · simp only [hclr, ↓reduceIte]
            refine ⟨(by rw [hs1_if, add_zero]), trivial, hs1_td, hs1_ta, (fun h => by rw [hs1_td]; exact hs1_len h),
              (by simp), (by omega), (by simp), (by simp), (by simp), (fun h => absurd h hopen)⟩
          · simp only [hclr, Bool.false_eq_true, ↓reduceIte]
            refine ⟨(by rw [hs1_if, add_zero]), trivial, hs1_td, hs1_ta, (fun h => by rw [hs1_td]; exact hs1_len h),
              (by simp), (by omega), (by simp), (by simp), (by simp), (fun h => absurd h hopen)⟩
        · simp only [hsimp, Bool.false_eq_true, ↓reduceIte]
          by_cases hfl : h_val < s1.h_floor_reactive
          · simp only [hfl, ↓reduceIte]
            refine ⟨(by rw [hs1_if, add_zero]), trivial, hs1_td, hs1_ta, (fun h => by rw [hs1_td]; exact hs1_len h),
              (by simp), (by omega), (by simp), (by simp), (by simp), (fun h => absurd h hopen)⟩
          · simp only [hfl, ↓reduceIte]
            have hfl_ge_r : (s.h_floor_reactive : ℝ) ≤ (h_val : ℝ) := by
              rw [← hs1_fl]; exact_mod_cast (not_lt.mp hfl)
            by_cases hlf : s1.lag_fault = true
            · simp only [hlf, ↓reduceIte]
              refine ⟨(by rw [hs1_if, add_zero]), trivial, hs1_td, hs1_ta, (fun h => by rw [hs1_td]; exact hs1_len h),
                (by simp), (by omega), (by simp), (by simp), (by simp), (fun h => absurd h hopen)⟩
            · simp only [hlf, Bool.false_eq_true, ↓reduceIte]
              cases hm : s.mode with
              | aci =>
                have hm1 : s1.mode = CompositeMode.aci := by rw [hs1_mode, hm]
                simp only [hm1, beq_iff_eq, reduceCtorEq, ↓reduceIte]
                have he_iff : (0 < execEObs c s1) ↔
                    0 < (s.a_conf : ℝ) - (c.g_aci : ℝ) * (s.in_flight : ℝ) := by
                  unfold execEObs
                  rw [hs1_ac, hs1_if]
                  have hcast : ((s.a_conf - c.g_aci * (s.in_flight : ℚ) : ℚ) : ℝ) =
                      (s.a_conf : ℝ) - (c.g_aci : ℝ) * (s.in_flight : ℝ) := by push_cast; rfl
                  rw [← hcast]
                  exact_mod_cast Iff.rfl
                refine ⟨(by rw [hs1_if]), trivial, hs1_td, hs1_ta, (fun h => by rw [hs1_td]; exact hs1_len h),
                  (by simp),
                  (by split_ifs <;> omega),
                  (by simp),
                  (fun _ _ => by simp only [he_iff]),
                  (fun hlt _ => by linarith),
                  (fun h => absurd h hopen)⟩
              | simplex =>
                have hm1 : s1.mode = CompositeMode.simplex := by rw [hs1_mode, hm]
                simp only [hm1, beq_self_eq_true, ↓reduceIte]
                by_cases hentry : (decide (s1.h_handoff ≤ h_val) && (s1.in_flight == 0)) = true
                · simp only [hentry, ↓reduceIte]
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hentry
                  refine ⟨(by rw [hs1_if]), trivial, hs1_td, hs1_ta, (fun _ => by simp [hs1_td]),
                    (fun _ _ => ⟨hopen_f, by rw [← hs1_if]; exact hentry.2,
                      by rw [← hs1_ho]; exact_mod_cast hentry.1, hfl_ge_r, trivial, trivial⟩),
                    (by split_ifs <;> omega),
                    (by simp),
                    (by simp),
                    (fun hlt _ => by linarith),
                    (fun h => absurd h hopen)⟩
                · simp only [hentry, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨(by rw [hs1_if, add_zero]), trivial, hs1_td, hs1_ta, (fun h => by rw [hs1_td]; exact hs1_len h),
                    (by simp), (by omega), (by simp), (by simp), (by simp), (fun h => absurd h hopen)⟩
              | staging =>
                have hm1 : s1.mode = CompositeMode.staging := by rw [hs1_mode, hm]
                simp only [hm1, beq_iff_eq, reduceCtorEq, ↓reduceIte]
                by_cases hentry : (decide (s1.h_handoff ≤ h_val) && (s1.in_flight == 0)) = true
                · simp only [hentry, ↓reduceIte]
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hentry
                  refine ⟨(by rw [hs1_if]), trivial, hs1_td, hs1_ta, (fun _ => by simp [hs1_td]),
                    (fun _ _ => ⟨hopen_f, by rw [← hs1_if]; exact hentry.2,
                      by rw [← hs1_ho]; exact_mod_cast hentry.1, hfl_ge_r, trivial, trivial⟩),
                    (by split_ifs <;> omega),
                    (by simp),
                    (by simp),
                    (fun hlt _ => by linarith),
                    (fun h => absurd h hopen)⟩
                · simp only [hentry, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨(by rw [hs1_if, add_zero]), trivial, hs1_td, hs1_ta, (fun h => by rw [hs1_td]; exact hs1_len h),
                    (by simp), (by omega), (by simp), (by simp), (by simp), (fun h => absurd h hopen)⟩
  rcases h_mid_props with ⟨hmid_if, hmid_open, hmid_td, hmid_ta, hmid_len, hmid_entry, hmid_bin, hmid_nonaci, hmid_aci_rule, hmid_floor, hmid_dbl⟩
  have hpost_open : s_post.tick_open = false := by
    dsimp only [s_post, execSettleTick]
    split_ifs <;> rfl
  have h_inv_false :
      breach_count ≤ ack_count ∧ ack_count ≤ s_mid.in_flight ∧ -c.d_a ≤ eta ∧ eta ≤ c.d_a →
      (!s_mid.tick_open || decide (breach_count > ack_count) || decide (ack_count > s_mid.in_flight) ||
        decide (eta < -c.d_a) || decide (c.d_a < eta)) = false := by
    rintro ⟨hbr, hack, helo, hehi⟩
    have h1 : ¬ (breach_count > ack_count) := Nat.not_lt.mpr hbr
    have h2 : ¬ (ack_count > s_mid.in_flight) := Nat.not_lt.mpr hack
    have h3 : ¬ (eta < -c.d_a) := not_lt.mpr helo
    have h4 : ¬ (c.d_a < eta) := not_lt.mpr hehi
    simp [hmid_open, h1, h2, h3, h4]
  have h_inv_true :
      (ack_count < breach_count ∨ s_mid.in_flight < ack_count ∨ eta < -c.d_a ∨ c.d_a < eta) →
      (!s_mid.tick_open || decide (breach_count > ack_count) || decide (ack_count > s_mid.in_flight) ||
        decide (eta < -c.d_a) || decide (c.d_a < eta)) = true := by
    intro hinv
    rcases hinv with h1 | h2 | h3 | h4
    · simp [gt_iff_lt, h1]
    · simp [gt_iff_lt, h2]
    · simp [h3]
    · simp [h4]
  refine ⟨h_eobs_cast, ⟨hmid_if, hmid_open, hpost_open⟩, ?_, ?_,
    ⟨fun h => h, by simp [execInitShield], rfl⟩, ⟨?_, ?_⟩, hmid_entry,
    ⟨hmid_bin, hmid_nonaci, hmid_aci_rule, ?_, hmid_floor⟩, ⟨hmid_dbl, ?_, ?_⟩⟩
  · intro hvalid
    have hsp : s_post.in_flight = s_mid.in_flight - ack_count := by
      dsimp only [s_post, execSettleTick]
      rw [h_inv_false hvalid]
      rfl
    have hack := hvalid.2.1
    omega
  · intro hvalid htrig
    have hcond : (s_mid.mode == CompositeMode.aci || decide (ack_count > 0)) = true := by
      rcases htrig with hm | hpos
      · simp [hm]
      · simp [hpos]
    have ha_post : s_post.a_conf =
        min c.a_max (s_mid.a_conf + c.g_aci * (c.a_tgt - (breach_count : ℚ))) + eta := by
      dsimp only [s_post, execSettleTick]
      rw [h_inv_false hvalid]
      simp [hcond]
    rw [ha_post]
    unfold sbAciStep
    push_cast
    rfl
  · intro htau
    have hpost_ta : s_post.tau_act = s_mid.tau_act := by
      dsimp only [s_post, execSettleTick]
      split_ifs <;> rfl
    have hpost_td : s_post.tau_d = s_mid.tau_d := by
      dsimp only [s_post, execSettleTick]
      split_ifs <;> rfl
    rw [hpost_ta, hpost_td, hmid_ta, hmid_td]
    exact ⟨htau, htau⟩
  · intro hlen
    have hml := hmid_len hlen
    refine ⟨hml, ?_⟩
    dsimp only [s_post, execSettleTick]
    cases (!s_mid.tick_open || decide (breach_count > ack_count) || decide (ack_count > s_mid.in_flight) ||
        decide (eta < -c.d_a) || decide (c.d_a < eta))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact execPushRing_length s_mid.tau_d s_mid.inflight_ring s_mid.pending_act hml
      · simp
      · exact execPushRing_length s_mid.tau_d s_mid.inflight_ring s_mid.pending_act hml
    · simp only [↓reduceIte]
      exact hml
  · intro hm hle
    by_cases hmo : m_out = CompositeMode.aci
    · rw [hmid_aci_rule hm hmo, if_neg (not_lt.mpr hle)]
    · exact hmid_nonaci hmo
  · intro hclosed
    dsimp only [execSettleTick]
    simp [hclosed]
  · intro hinv
    dsimp only [s_post, execSettleTick]
    rw [h_inv_true hinv]
    simp

end SelfBoundingACICBF
