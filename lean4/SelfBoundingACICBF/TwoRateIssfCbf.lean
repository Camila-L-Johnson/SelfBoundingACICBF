/-
SelfBoundingACICBF/TwoRateIssfCbf.lean
======================================
Module 3 of 8: Nonlinear Two-Rate Abel Summation & Asymmetric Backup Safety
(Theorem 8a), Zero-Drift Backup Impossibility Dichotomy (Theorem 8b), and
Reserve-Floor Closed-Loop Safe Latch & Damped Recovery (Proposition 4.1).
-/

import SelfBoundingACICBF.LinearIssfCbf

namespace SelfBoundingACICBF

open Finset

/-! ## Section 1: Asymmetric Two-Rate Recharge & Zero-Drift Dichotomy (Theorems 8a, 8b, Prop 4.1) -/

/-- Two-rate contraction ratio `r = (1 - g_act) / (1 - g_bak) in (0, 1)`. -/
noncomputable def twoRateRatio (g_act g_bak : ℝ) : ℝ :=
  (1 - g_act) / (1 - g_bak)

/-- Concave geometric-accumulation transform `F_r(s) = (1 - r^s) / (1 - r)`. -/
noncomputable def twoRateF (r s : ℝ) : ℝ :=
  (1 - r ^ s) / (1 - r)

/-- Finite-horizon nonlinear two-rate Abel envelope `Phi_T^{2rate}`. -/
noncomputable def phiTwoRateFinite (g_act g_bak a_tgt beta : ℝ) (T : ℕ) : ℝ :=
  let r := twoRateRatio g_act g_bak
  (1 - g_bak) ^ T * twoRateF r (suffixCap a_tgt beta T : ℝ) +
    g_bak * (Finset.range T).sum (fun k => (1 - g_bak) ^ k * twoRateF r (suffixCap a_tgt beta (k + 1) : ℝ))

/-- Closed-form infinite-horizon two-rate Abel ceiling `Phi_inf^{2rate}(g_act, g_bak, a_tgt, beta, M)`. -/
noncomputable def phiTwoRateClosed (g_act g_bak a_tgt beta : ℝ) (M : ℕ) : ℝ :=
  let r := twoRateRatio g_act g_bak
  let q := 1 - g_bak
  let term_head := r * (1 - (1 - g_act) ^ M) / g_act
  let term_tail := q ^ M * r ^ (((M + 1 : ℕ) : ℝ) * a_tgt + beta) / (1 - q * r ^ a_tgt)
  (1 - g_bak * (term_head + term_tail)) / (1 - r)

lemma twoRateF_mono {r x y : ℝ} (hr_pos : 0 < r) (hr_lt : r < 1) (hxy : x ≤ y) :
    twoRateF r x ≤ twoRateF r y := by
  unfold twoRateF
  have h1r : 0 < 1 - r := by linarith
  have hpow : r ^ y ≤ r ^ x := Real.rpow_le_rpow_of_exponent_ge hr_pos (le_of_lt hr_lt) hxy
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1r)

lemma twoRateF_zero (r : ℝ) : twoRateF r 0 = 0 := by
  unfold twoRateF
  simp [Real.rpow_zero]

lemma twoRateF_nat_step {r : ℝ} (hr_lt : r < 1) (s e : ℕ) (he : e ≤ 1) :
    twoRateF r ((s + e : ℕ) : ℝ) - twoRateF r (s : ℝ) = r ^ s * (e : ℝ) := by
  have h1r_ne : 1 - r ≠ 0 := by linarith
  have he_cases : e = 0 ∨ e = 1 := by omega
  rcases he_cases with rfl | rfl
  · simp
  · unfold twoRateF
    rw [Real.rpow_natCast, Real.rpow_natCast, pow_succ]
    field_simp [h1r_ne]
    ring

/--
Exact Nonlinear Two-Rate Abel Summation Identity (binary sequences `e j in {0, 1}`):
Transforms the breach-contracted two-rate sum into a nonnegative-weight Abel sum over
`F_r(S_k)`, unifying all backup recharge rates `g_bak in [0, g_act)`.
-/
theorem nonlinear_abel_two_rate
    (g_bak r : ℝ)
    (hr_lt : r < 1)
    (e : ℕ → ℕ)
    (h_bin : ∀ j, e j ≤ 1)
    (T : ℕ) :
    (Finset.range T).sum (fun j => (1 - g_bak) ^ j * r ^ (partialSumNat e j) * (e j : ℝ)) =
      (1 - g_bak) ^ T * twoRateF r (partialSumNat e T : ℝ) +
        g_bak * (Finset.range T).sum (fun k => (1 - g_bak) ^ k * twoRateF r (partialSumNat e (k + 1) : ℝ)) := by
  induction T with
  | zero =>
    simp [partialSumNat, twoRateF_zero r]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hps : partialSumNat e (n + 1) = partialSumNat e n + e n := by
      unfold partialSumNat; rw [Finset.sum_range_succ]
    have hstep := twoRateF_nat_step hr_lt (partialSumNat e n) (e n) (h_bin n)
    rw [← hps] at hstep
    have h_diff : twoRateF r (partialSumNat e (n + 1) : ℝ) =
        twoRateF r (partialSumNat e n : ℝ) + r ^ (partialSumNat e n) * (e n : ℝ) := by linarith
    rw [h_diff]
    ring

/--
Unrolled nonnegative barrier deficit recurrence `d_t^+ = max(0, m_buf - h t)` under
asymmetric two-rate recharge (`0 <= g_bak < g_act < 1`), allowing arbitrary initial deficit `d_0^+`.
-/
theorem two_rate_deficit_unroll
    (g_act g_bak m_buf B_max : ℝ)
    (hg_lt : g_bak < g_act)
    (hg_act_lt : g_act < 1)
    (hB_nn : 0 ≤ B_max)
    (h : ℕ → ℝ)
    (err : ℕ → ℕ)
    (h_bin : ∀ t, err t ≤ 1)
    (h_act : ∀ t, err t = 1 → h (t + 1) ≥ (1 - g_act) * h t + g_act * m_buf - B_max)
    (h_non : ∀ t, err t = 0 → h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_buf) :
    let r := twoRateRatio g_act g_bak
    let d : ℕ → ℝ := fun t => max 0 (m_buf - h t)
    ∀ T : ℕ,
      let eRev : ℕ → ℕ := fun j => if j < T then err (T - 1 - j) else 0
      d T ≤ (1 - g_bak) ^ T * r ^ (partialSumNat eRev T) * d 0 +
        B_max * (Finset.range T).sum (fun j => (1 - g_bak) ^ j * r ^ (partialSumNat eRev j) * (eRev j : ℝ)) := by
  intro r d
  have h1gb_pos : 0 < 1 - g_bak := by linarith
  have h1ga_pos : 0 < 1 - g_act := by linarith
  have hr_pos : 0 < r := div_pos h1ga_pos h1gb_pos
  have hr_mul : (1 - g_bak) * r = 1 - g_act := mul_div_cancel₀ (1 - g_act) (ne_of_gt h1gb_pos)
  have hd_step : ∀ t, d (t + 1) ≤ (1 - g_bak) * r ^ (err t) * d t + B_max * (err t : ℝ) := by
    intro t
    have hcases : err t = 0 ∨ err t = 1 := by have := h_bin t; omega
    have hd_nn : 0 ≤ d t := le_max_left _ _
    have hmh_le : m_buf - h t ≤ d t := le_max_right _ _
    rcases hcases with he0 | he1
    · rw [he0]; simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, add_zero]
      have hs := h_non t he0
      refine max_le (mul_nonneg (le_of_lt h1gb_pos) hd_nn) ?_
      nlinarith
    · rw [he1]; simp only [pow_one, Nat.cast_one, mul_one, hr_mul]
      have hs := h_act t he1
      refine max_le (add_nonneg (mul_nonneg (le_of_lt h1ga_pos) hd_nn) hB_nn) ?_
      nlinarith
  intro T
  induction T with
  | zero =>
    simp [partialSumNat]
  | succ n ih =>
    intro eRev
    let ePrev : ℕ → ℕ := fun j => if j < n then err (n - 1 - j) else 0
    have h_ih := ih
    dsimp only at h_ih
    have h_st := hd_step n
    have h_scale_nn : 0 ≤ (1 - g_bak) * r ^ (err n) :=
      mul_nonneg (le_of_lt h1gb_pos) (pow_nonneg (le_of_lt hr_pos) _)
    have h_mul_ih :
        (1 - g_bak) * r ^ (err n) * d n ≤
          (1 - g_bak) * r ^ (err n) *
            ((1 - g_bak) ^ n * r ^ (partialSumNat ePrev n) * d 0 +
              B_max * (Finset.range n).sum (fun j => (1 - g_bak) ^ j * r ^ (partialSumNat ePrev j) * (ePrev j : ℝ))) :=
      mul_le_mul_of_nonneg_left h_ih h_scale_nn
    have h_e0 : eRev 0 = err n := by simp [eRev]
    have h_e_shift : ∀ j < n, eRev (j + 1) = ePrev j := by
      intro j hj
      have hsub : n - (j + 1) = n - 1 - j := by omega
      simp [eRev, ePrev, hj, hsub]
    have h_ps_shift : ∀ j ≤ n, partialSumNat eRev (j + 1) = err n + partialSumNat ePrev j := by
      intro j hj
      unfold partialSumNat
      rw [Finset.sum_range_succ']
      change (Finset.range j).sum (fun k => eRev (k + 1)) + eRev 0 = err n + (Finset.range j).sum ePrev
      rw [h_e0, add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi_lt : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) hj
      exact h_e_shift i hi_lt
    have h_sum_eq :
        (Finset.range (n + 1)).sum (fun j => (1 - g_bak) ^ j * r ^ (partialSumNat eRev j) * (eRev j : ℝ)) =
          (err n : ℝ) + (1 - g_bak) * r ^ (err n) *
            (Finset.range n).sum (fun j => (1 - g_bak) ^ j * r ^ (partialSumNat ePrev j) * (ePrev j : ℝ)) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, one_mul, partialSumNat, Finset.range_zero, Finset.sum_empty, h_e0]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hps_j : (Finset.range (j + 1)).sum eRev = err n + (Finset.range j).sum ePrev := h_ps_shift j (le_of_lt hj_lt)
      rw [hps_j, h_e_shift j hj_lt, pow_succ', pow_add]
      ring
    have h_ps_top : partialSumNat eRev (n + 1) = err n + partialSumNat ePrev n := h_ps_shift n (le_refl n)
    rw [h_sum_eq, h_ps_top]
    have h_alg :
        (1 - g_bak) * r ^ (err n) *
          ((1 - g_bak) ^ n * r ^ (partialSumNat ePrev n) * d 0 +
            B_max * (Finset.range n).sum (fun j => (1 - g_bak) ^ j * r ^ (partialSumNat ePrev j) * (ePrev j : ℝ))) +
          B_max * (err n : ℝ) =
        (1 - g_bak) ^ (n + 1) * r ^ (err n + partialSumNat ePrev n) * d 0 +
          B_max * ((err n : ℝ) + (1 - g_bak) * r ^ (err n) *
            (Finset.range n).sum (fun j => (1 - g_bak) ^ j * r ^ (partialSumNat ePrev j) * (ePrev j : ℝ))) := by
      rw [pow_succ', pow_add]
      ring
    linarith [h_st, h_mul_ih, h_alg]

/-- Algebraic head identity relating `(1 - (1 - g_act)^M)/g_act` to the two-rate ratio `r`. -/
private lemma twoRate_head_id (g_act g_bak : ℝ) (M : ℕ)
    (hg_bak_pos : 0 < g_bak) (hg_lt : g_bak < g_act) (hg_act_lt : g_act < 1) :
    let r := twoRateRatio g_act g_bak
    (1 - (1 - g_act) ^ M) / g_act =
      (1 - g_bak * (r * (1 - (1 - g_act) ^ M) / g_act) - (1 - g_act) ^ M) / (1 - r) := by
  intro r
  have h1gb_pos : 0 < 1 - g_bak := by linarith
  have hga_pos : 0 < g_act := by linarith
  have h1r_pos : 0 < 1 - r := by
    have : r < 1 := (div_lt_one h1gb_pos).mpr (by linarith); linarith
  have h_gbr : 1 - r + g_bak * r = g_act := by
    dsimp only [r, twoRateRatio]; field_simp [ne_of_gt h1gb_pos]; ring
  field_simp [ne_of_gt h1r_pos, ne_of_gt hga_pos]
  calc
    (1 - (1 - g_act) ^ M) * (1 - r)
        = (1 - (1 - g_act) ^ M) * (g_act - g_bak * r) := by rw [← h_gbr]; ring
    _ = g_act - (1 - (1 - g_act) ^ M) * g_bak * r - g_act * (1 - g_act) ^ M := by ring

/--
Purely algebraic proof (zero `Filter.Tendsto`) that the finite-horizon two-rate Abel sum
of `pwMajorant` is bounded by `phiTwoRateClosed` for all `T : ℕ` via exact nonnegative residuals.
-/
lemma pwMajorant_two_rate_abel_le_closed
    (g_act g_bak a_tgt beta : ℝ)
    (M : ℕ)
    (hg_bak_pos : 0 < g_bak)
    (hg_lt : g_bak < g_act)
    (hg_act_lt : g_act < 1)
    (ha_tgt_nn : 0 ≤ a_tgt)
    (hM_beta : (M : ℝ) * (1 - a_tgt) ≤ beta) :
    let r := twoRateRatio g_act g_bak
    ∀ T : ℕ,
      (1 - g_bak) ^ T * twoRateF r (pwMajorant a_tgt beta M T) +
        g_bak * (Finset.range T).sum (fun k => (1 - g_bak) ^ k * twoRateF r (pwMajorant a_tgt beta M (k + 1))) ≤
        phiTwoRateClosed g_act g_bak a_tgt beta M := by
  intro r
  set q := 1 - g_bak
  have hq_pos : 0 < q := by linarith
  have hq_lt1 : q < 1 := by linarith
  have h1ga_pos : 0 < 1 - g_act := by linarith
  have hga_pos : 0 < g_act := by linarith
  have hr_pos : 0 < r := div_pos h1ga_pos hq_pos
  have hr_lt1 : r < 1 := (div_lt_one hq_pos).mpr (by linarith)
  have h1r_pos : 0 < 1 - r := by linarith
  have hqr : q * r = 1 - g_act := mul_div_cancel₀ (1 - g_act) (ne_of_gt hq_pos)
  have hr_at_le1 : r ^ a_tgt ≤ 1 := Real.rpow_le_one (le_of_lt hr_pos) (le_of_lt hr_lt1) ha_tgt_nn
  have hr_at_pos : 0 < r ^ a_tgt := Real.rpow_pos_of_pos hr_pos a_tgt
  have hden_pos : 0 < 1 - q * r ^ a_tgt := by nlinarith [hq_pos, hq_lt1, hr_at_le1, hr_at_pos]
  let G : ℕ → ℝ := fun T =>
    q ^ T * twoRateF r (pwMajorant a_tgt beta M T) +
      g_bak * (Finset.range T).sum (fun k => q ^ k * twoRateF r (pwMajorant a_tgt beta M (k + 1)))
  have hG_step : ∀ T, G (T + 1) - G T =
      q ^ T * (twoRateF r (pwMajorant a_tgt beta M (T + 1)) - twoRateF r (pwMajorant a_tgt beta M T)) := by
    intro T; dsimp only [G]; rw [Finset.sum_range_succ]; ring
  -- Closed formula for `T <= M`: `G T = (1 - (1 - g_act)^T) / g_act`
  have hG_le_M_eq : ∀ m ≤ M, G m = (1 - (1 - g_act) ^ m) / g_act := by
    intro m hm
    induction m with
    | zero => simp [G, pwMajorant, twoRateF_zero r]
    | succ k ih =>
      have hkM : k ≤ M := Nat.le_of_succ_le hm
      have hst := hG_step k
      have hpw1 : pwMajorant a_tgt beta M (k + 1) = ((k + 1 : ℕ) : ℝ) := by unfold pwMajorant; simp [hm]
      have hpw0 : pwMajorant a_tgt beta M k = (k : ℝ) := by unfold pwMajorant; simp [hkM]
      rw [hpw1, hpw0] at hst
      have hfstep := twoRateF_nat_step hr_lt1 k 1 (le_refl 1)
      simp only [Nat.cast_one, mul_one] at hfstep
      rw [hfstep] at hst
      have hqr_pow : q ^ k * r ^ k = (1 - g_act) ^ k := by rw [← mul_pow, hqr]
      rw [hqr_pow] at hst
      have hG1 : G (k + 1) = G k + (1 - g_act) ^ k := by linarith
      rw [hG1, ih hkM, pow_succ]
      field_simp [ne_of_gt hga_pos]
      ring
  have hG_at_M : G M = (1 - (1 - g_act) ^ M) / g_act := hG_le_M_eq M (le_refl M)
  -- Exact closed residual for `T = M + s` (`s >= 1`)
  have hG_ge_M_succ : ∀ s : ℕ,
      phiTwoRateClosed g_act g_bak a_tgt beta M - G (M + (s + 1)) =
        q ^ (M + (s + 1)) * r ^ (((M + (s + 1) : ℕ) : ℝ) * a_tgt + beta) * (1 - r ^ a_tgt) /
          ((1 - r) * (1 - q * r ^ a_tgt)) := by
    intro s
    induction s with
    | zero =>
      have hst := hG_step M
      have hpw1 : pwMajorant a_tgt beta M (M + 1) = ((M + 1 : ℕ) : ℝ) * a_tgt + beta := by
        have hnot : ¬ (M + 1 ≤ M) := by omega
        unfold pwMajorant; simp [hnot]
      have hpw0 : pwMajorant a_tgt beta M M = (M : ℝ) := by unfold pwMajorant; simp
      rw [hpw1, hpw0] at hst
      have hG_M1 : G (M + 1) = G M + q ^ M * (twoRateF r (((M + 1 : ℕ) : ℝ) * a_tgt + beta) - twoRateF r (M : ℝ)) := by
        linarith
      have h_head_id :
          (1 - (1 - g_act) ^ M) / g_act =
            (1 - g_bak * (r * (1 - (1 - g_act) ^ M) / g_act) - q ^ M * r ^ M) / (1 - r) := by
        rw [show q ^ M * r ^ M = (1 - g_act) ^ M by rw [← mul_pow, hqr]]
        exact twoRate_head_id g_act g_bak M hg_bak_pos hg_lt hg_act_lt
      simp only [zero_add]
      rw [hG_M1, hG_at_M, h_head_id]
      unfold phiTwoRateClosed twoRateF
      dsimp only
      change (1 - g_bak * (r * (1 - (1 - g_act) ^ M) / g_act +
          q ^ M * r ^ (((M + 1 : ℕ) : ℝ) * a_tgt + beta) / (1 - q * r ^ a_tgt))) / (1 - r) -
        ((1 - g_bak * (r * (1 - (1 - g_act) ^ M) / g_act) - q ^ M * r ^ M) / (1 - r) +
          q ^ M * ((1 - r ^ (((M + 1 : ℕ) : ℝ) * a_tgt + beta)) / (1 - r) - (1 - r ^ (M : ℝ)) / (1 - r))) =
        q ^ (M + 1) * r ^ (((M + 1 : ℕ) : ℝ) * a_tgt + beta) * (1 - r ^ a_tgt) /
          ((1 - r) * (1 - q * r ^ a_tgt))
      rw [Real.rpow_natCast, pow_succ]
      have h1r_ne : 1 - r ≠ 0 := ne_of_gt h1r_pos
      have hden_ne : 1 - q * r ^ a_tgt ≠ 0 := ne_of_gt hden_pos
      have hq_def : q = 1 - g_bak := rfl
      field_simp [h1r_ne, hden_ne]
      rw [hq_def]
      ring
    | succ s' ih =>
      have hst := hG_step (M + (s' + 1))
      have hidx : M + (s' + 1) + 1 = M + (s' + 2) := by omega
      have hpw1 : pwMajorant a_tgt beta M (M + (s' + 2)) = ((M + (s' + 2) : ℕ) : ℝ) * a_tgt + beta := by
        have hnot : ¬ (M + (s' + 2) ≤ M) := by omega
        unfold pwMajorant; simp [hnot]
      have hpw0 : pwMajorant a_tgt beta M (M + (s' + 1)) = ((M + (s' + 1) : ℕ) : ℝ) * a_tgt + beta := by
        have hnot : ¬ (M + (s' + 1) ≤ M) := by omega
        unfold pwMajorant; simp [hnot]
      rw [hidx, hpw1, hpw0] at hst
      have hG_next : G (M + (s' + 2)) = G (M + (s' + 1)) +
          q ^ (M + (s' + 1)) * (twoRateF r (((M + (s' + 2) : ℕ) : ℝ) * a_tgt + beta) -
            twoRateF r (((M + (s' + 1) : ℕ) : ℝ) * a_tgt + beta)) := by linarith
      have hexp : ((M + (s' + 2) : ℕ) : ℝ) * a_tgt + beta =
          (((M + (s' + 1) : ℕ) : ℝ) * a_tgt + beta) + a_tgt := by push_cast; ring
      have hr_split : r ^ (((M + (s' + 2) : ℕ) : ℝ) * a_tgt + beta) =
          r ^ (((M + (s' + 1) : ℕ) : ℝ) * a_tgt + beta) * r ^ a_tgt := by
        rw [hexp, Real.rpow_add hr_pos]
      have hq_pow : q ^ (M + (s' + 2)) = q ^ (M + (s' + 1)) * q := by rw [← hidx, pow_succ]
      have h_sub : phiTwoRateClosed g_act g_bak a_tgt beta M - G (M + (s' + 2)) =
          (phiTwoRateClosed g_act g_bak a_tgt beta M - G (M + (s' + 1))) -
            q ^ (M + (s' + 1)) * (twoRateF r (((M + (s' + 2) : ℕ) : ℝ) * a_tgt + beta) -
              twoRateF r (((M + (s' + 1) : ℕ) : ℝ) * a_tgt + beta)) := by linarith
      rw [h_sub, ih]
      unfold twoRateF
      rw [hr_split, hq_pow]
      have h1r_ne : 1 - r ≠ 0 := ne_of_gt h1r_pos
      have hden_ne : 1 - q * r ^ a_tgt ≠ 0 := ne_of_gt hden_pos
      have hden_ne' : 1 - r ^ a_tgt * q ≠ 0 := by rw [mul_comm]; exact hden_ne
      field_simp [h1r_ne, hden_ne, hden_ne']
      ring
  -- Also `G M <= G (M + 1) <= phiTwoRateClosed`, and `G T <= G M` for `T <= M`
  have hG_M_le_M1 : G M ≤ G (M + 1) := by
    have hst := hG_step M
    have hpw1 : pwMajorant a_tgt beta M (M + 1) = ((M + 1 : ℕ) : ℝ) * a_tgt + beta := by
      have hnot : ¬ (M + 1 ≤ M) := by omega
      unfold pwMajorant; simp [hnot]
    have hpw0 : pwMajorant a_tgt beta M M = (M : ℝ) := by unfold pwMajorant; simp
    rw [hpw1, hpw0] at hst
    have hle : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * a_tgt + beta := by push_cast; linarith
    have hf_le := twoRateF_mono hr_pos hr_lt1 hle
    have hqM_nn : 0 ≤ q ^ M := pow_nonneg (le_of_lt hq_pos) M
    nlinarith
  have h_res_nn : ∀ s : ℕ, G (M + (s + 1)) ≤ phiTwoRateClosed g_act g_bak a_tgt beta M := by
    intro s
    have hres := hG_ge_M_succ s
    have hnum_nn : 0 ≤ q ^ (M + (s + 1)) * r ^ (((M + (s + 1) : ℕ) : ℝ) * a_tgt + beta) * (1 - r ^ a_tgt) :=
      mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hq_pos) _) (Real.rpow_nonneg (le_of_lt hr_pos) _)) (by linarith)
    have hdiv_nn : 0 ≤ q ^ (M + (s + 1)) * r ^ (((M + (s + 1) : ℕ) : ℝ) * a_tgt + beta) * (1 - r ^ a_tgt) /
        ((1 - r) * (1 - q * r ^ a_tgt)) :=
      div_nonneg hnum_nn (mul_nonneg (le_of_lt h1r_pos) (le_of_lt hden_pos))
    linarith
  intro T
  change G T ≤ phiTwoRateClosed g_act g_bak a_tgt beta M
  by_cases hTM : T ≤ M
  · have hGT := hG_le_M_eq T hTM
    have hGM := hG_at_M
    have hpow_le : (1 - g_act) ^ M ≤ (1 - g_act) ^ T :=
      pow_le_pow_of_le_one (le_of_lt h1ga_pos) (by linarith) hTM
    have hT_le_M : G T ≤ G M := by
      rw [hGT, hGM]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hga_pos)
    have hM1 := h_res_nn 0
    simp only [zero_add] at hM1
    linarith
  · push Not at hTM
    obtain ⟨s, hs⟩ : ∃ s, T = M + (s + 1) := ⟨T - M - 1, by omega⟩
    rw [hs]
    exact h_res_nn s

/--
Finite-Horizon Two-Rate Abel Majorant Bound:
Every finite-horizon two-rate envelope `phiTwoRateFinite` is bounded above by the
closed-form infinite-horizon ceiling `phiTwoRateClosed` whenever `M * (1 - a_tgt) <= beta`.
-/
lemma phiTwoRateFinite_le_phiTwoRateClosed
    (g_act g_bak a_tgt beta : ℝ) (M T : ℕ)
    (hbeta_nn : 0 ≤ beta)
    (ha_tgt_nn : 0 ≤ a_tgt)
    (hg_bak_pos : 0 < g_bak)
    (hg_lt : g_bak < g_act)
    (hg_act_lt : g_act < 1)
    (hM_beta : (M : ℝ) * (1 - a_tgt) ≤ beta) :
    phiTwoRateFinite g_act g_bak a_tgt beta T ≤
      phiTwoRateClosed g_act g_bak a_tgt beta M := by
  set r := twoRateRatio g_act g_bak
  have hq_pos : 0 < 1 - g_bak := by linarith
  have h1ga_pos : 0 < 1 - g_act := by linarith
  have hr_pos : 0 < r := div_pos h1ga_pos hq_pos
  have hr_lt1 : r < 1 := (div_lt_one hq_pos).mpr (by linarith)
  unfold phiTwoRateFinite
  dsimp only
  have h_le_pw :
      (1 - g_bak) ^ T * twoRateF r (suffixCap a_tgt beta T : ℝ) +
        g_bak * (Finset.range T).sum (fun k => (1 - g_bak) ^ k * twoRateF r (suffixCap a_tgt beta (k + 1) : ℝ)) ≤
      (1 - g_bak) ^ T * twoRateF r (pwMajorant a_tgt beta M T) +
        g_bak * (Finset.range T).sum (fun k => (1 - g_bak) ^ k * twoRateF r (pwMajorant a_tgt beta M (k + 1))) := by
    refine add_le_add ?_ ?_
    · refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_of_lt hq_pos) T)
      exact twoRateF_mono hr_pos hr_lt1 (suffixCap_le_pwMajorant a_tgt beta M hbeta_nn T)
    · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hg_bak_pos)
      refine Finset.sum_le_sum (fun k _ => ?_)
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_of_lt hq_pos) k)
      exact twoRateF_mono hr_pos hr_lt1 (suffixCap_le_pwMajorant a_tgt beta M hbeta_nn (k + 1))
  have h_pw_le := pwMajorant_two_rate_abel_le_closed g_act g_bak a_tgt beta M
    hg_bak_pos hg_lt hg_act_lt ha_tgt_nn hM_beta T
  linarith

/--
Theorem 8a (Asymmetric Two-Rate Infinite-Horizon ISSf-CBF Safety):
Generalizes Theorem 3 to any slower verified backup recharge rate `0 < g_bak < g_act < 1`,
and relaxes initialization from `h 0 >= m_buf` to `h 0 >= B_max * phiTwoRateClosed`.
-/
theorem thm8a_two_rate_infinite_horizon_safety
    (a_tgt beta g_act g_bak m_buf B_max : ℝ)
    (M : ℕ)
    (hbeta_nn : 0 ≤ beta)
    (ha_tgt_pos : 0 < a_tgt)
    (hg_bak_pos : 0 < g_bak)
    (hg_lt : g_bak < g_act)
    (hg_act_lt : g_act < 1)
    (hB_nn : 0 ≤ B_max)
    (hM_beta : (M : ℝ) * (1 - a_tgt) ≤ beta)
    (h : ℕ → ℝ)
    (err : ℕ → ℕ)
    (h_bin : ∀ t, err t ≤ 1)
    (h_suf : ∀ s k : ℕ,
      (((Finset.range k).sum (fun j => err (s + j)) : ℕ) : ℤ) ≤ suffixCap a_tgt beta k)
    (h_act : ∀ t, err t = 1 → h (t + 1) ≥ (1 - g_act) * h t + g_act * m_buf - B_max)
    (h_non : ∀ t, err t = 0 → h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_buf)
    (hh0 : h 0 ≥ B_max * phiTwoRateClosed g_act g_bak a_tgt beta M)
    (hbuf : m_buf ≥ B_max * phiTwoRateClosed g_act g_bak a_tgt beta M) :
    ∀ T : ℕ, h T ≥ 0 := by
  set r := twoRateRatio g_act g_bak
  have hq_pos : 0 < 1 - g_bak := by linarith
  have h1ga_pos : 0 < 1 - g_act := by linarith
  have hr_pos : 0 < r := div_pos h1ga_pos hq_pos
  have hr_lt1 : r < 1 := (div_lt_one hq_pos).mpr (by linarith)
  intro T
  have hunroll := two_rate_deficit_unroll g_act g_bak m_buf B_max
    hg_lt hg_act_lt hB_nn h err h_bin h_act h_non T
  dsimp only at hunroll
  let eRev : ℕ → ℕ := fun j => if j < T then err (T - 1 - j) else 0
  have heRev_bin : ∀ j, eRev j ≤ 1 := by
    intro j; dsimp only [eRev]; split_ifs; exact h_bin _; omega
  let capNat : ℕ → ℕ := fun k => (suffixCap a_tgt beta k).toNat
  have hps_le : ∀ k ≤ T, (partialSumNat eRev k : ℝ) ≤ (suffixCap a_tgt beta k : ℝ) := by
    intro k hk
    exact reversed_prefix_sum_le_suffixCap a_tgt beta err h_suf T k hk
  have hcap_nonneg : ∀ k ≤ T, (0 : ℤ) ≤ suffixCap a_tgt beta k := by
    intro k hk
    have hr := hps_le k hk
    have hnn : (0 : ℝ) ≤ (suffixCap a_tgt beta k : ℝ) := le_trans (Nat.cast_nonneg _) hr
    exact_mod_cast hnn
  have hcap_cast : ∀ k ≤ T, (capNat k : ℝ) = (suffixCap a_tgt beta k : ℝ) := by
    intro k hk
    have hto : ((capNat k : ℕ) : ℤ) = suffixCap a_tgt beta k := Int.toNat_of_nonneg (hcap_nonneg k hk)
    exact_mod_cast hto
  have hps_le_nat : ∀ k ≤ T, partialSumNat eRev k ≤ capNat k := by
    intro k hk
    have hr : (partialSumNat eRev k : ℝ) ≤ (capNat k : ℝ) := by
      rw [hcap_cast k hk]; exact hps_le k hk
    exact_mod_cast hr
  have h_conc := (abel_summation_concave
    (fun s => twoRateF r (s : ℝ))
    (fun k => (1 - g_bak) ^ k)
    eRev capNat T
    (by simp [twoRateF_zero r])
    (fun s => by
      dsimp only
      have hst := twoRateF_nat_step hr_lt1 s 1 (le_refl 1)
      simp only [Nat.cast_one, mul_one] at hst
      rw [hst]
      exact pow_nonneg (le_of_lt hr_pos) s)
    (fun s => by
      dsimp only
      have hst1 := twoRateF_nat_step hr_lt1 (s + 1) 1 (le_refl 1)
      have hst0 := twoRateF_nat_step hr_lt1 s 1 (le_refl 1)
      simp only [Nat.cast_one, mul_one] at hst1 hst0
      have hs2 : s + 1 + 1 = s + 2 := by omega
      rw [← hs2, hst1, hst0, pow_succ]
      nlinarith [pow_nonneg (le_of_lt hr_pos) s, hr_lt1])
    (fun k => by dsimp only; exact pow_nonneg (le_of_lt hq_pos) k)
    (fun k => by dsimp only; rw [pow_succ]; nlinarith [pow_nonneg (le_of_lt hq_pos) k, hg_bak_pos])
    heRev_bin hps_le_nat).2.1
  have h_lhs_eq :
      (Finset.range T).sum (fun j => (1 - g_bak) ^ j * r ^ (partialSumNat eRev j) * (eRev j : ℝ)) =
        (Finset.range T).sum (fun j =>
          (1 - g_bak) ^ j *
            (twoRateF r ((partialSumNat eRev j + 1 : ℕ) : ℝ) - twoRateF r (partialSumNat eRev j : ℝ)) *
            (eRev j : ℝ)) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hst := twoRateF_nat_step hr_lt1 (partialSumNat eRev j) 1 (le_refl 1)
    simp only [Nat.cast_one, mul_one] at hst
    rw [hst]
  have h_rhs_eq :
      (1 - g_bak) ^ T * twoRateF r (capNat T : ℝ) +
        (Finset.range T).sum (fun k =>
          ((1 - g_bak) ^ k - (1 - g_bak) ^ (k + 1)) * twoRateF r (capNat (k + 1) : ℝ)) =
      phiTwoRateFinite g_act g_bak a_tgt beta T := by
    unfold phiTwoRateFinite
    dsimp only
    rw [hcap_cast T (le_refl T), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 : k + 1 ≤ T := Finset.mem_range.mp hk
    rw [hcap_cast (k + 1) hk1, pow_succ]
    ring
  have h_fin_le_closed := phiTwoRateFinite_le_phiTwoRateClosed g_act g_bak a_tgt beta M T
    hbeta_nn (le_of_lt ha_tgt_pos) hg_bak_pos hg_lt hg_act_lt hM_beta
  have h_abel_le_closed :
      (Finset.range T).sum (fun j => (1 - g_bak) ^ j * r ^ (partialSumNat eRev j) * (eRev j : ℝ)) ≤
        phiTwoRateClosed g_act g_bak a_tgt beta M := by
    rw [h_lhs_eq]
    have h_le_fin :
        (Finset.range T).sum (fun j =>
          (1 - g_bak) ^ j *
            (twoRateF r ((partialSumNat eRev j + 1 : ℕ) : ℝ) - twoRateF r (partialSumNat eRev j : ℝ)) *
            (eRev j : ℝ)) ≤ phiTwoRateFinite g_act g_bak a_tgt beta T := by
      rw [← h_rhs_eq]; exact h_conc
    linarith
  have h_coeff_le1 : (1 - g_bak) ^ T * r ^ (partialSumNat eRev T) ≤ 1 := by
    have hq_le1 : (1 - g_bak) ^ T ≤ 1 := pow_le_one₀ (le_of_lt hq_pos) (by linarith)
    have hr_le1 : r ^ (partialSumNat eRev T) ≤ 1 := pow_le_one₀ (le_of_lt hr_pos) (le_of_lt hr_lt1)
    nlinarith [pow_nonneg (le_of_lt hq_pos) T, pow_nonneg (le_of_lt hr_pos) (partialSumNat eRev T)]
  have hd0_le : max 0 (m_buf - h 0) ≤ m_buf - B_max * phiTwoRateClosed g_act g_bak a_tgt beta M := by
    exact max_le (by linarith) (by linarith)
  have hd0_nn : 0 ≤ max 0 (m_buf - h 0) := le_max_left _ _
  have hterm1 : (1 - g_bak) ^ T * r ^ (partialSumNat eRev T) * max 0 (m_buf - h 0) ≤
      m_buf - B_max * phiTwoRateClosed g_act g_bak a_tgt beta M := by
    nlinarith [h_coeff_le1, hd0_le, hd0_nn]
  have hterm2 :
      B_max * (Finset.range T).sum (fun j => (1 - g_bak) ^ j * r ^ (partialSumNat eRev j) * (eRev j : ℝ)) ≤
        B_max * phiTwoRateClosed g_act g_bak a_tgt beta M :=
    mul_le_mul_of_nonneg_left h_abel_le_closed hB_nn
  have hm_sub : m_buf - h T ≤ max 0 (m_buf - h T) := le_max_right _ _
  linarith

/--
Theorem 8a Corollary (Strict Dominance over Static ISSf-CBF `1 / g_act`):
Under the tight knee cutoff `M * (1 - a_tgt) <= beta < (M + 1) * (1 - a_tgt)`
(preventing the `M = 0` loose-majorant counterexample), `phiTwoRateClosed < 1 / g_act`
holds strictly for EVERY `0 < g_bak < g_act < 1` and `a_tgt in (0, 1)`.
-/
theorem thm8a_two_rate_strictly_tighter_than_static
    (g_act g_bak a_tgt beta : ℝ)
    (M : ℕ)
    (hg_bak_pos : 0 < g_bak)
    (hg_lt : g_bak < g_act)
    (hg_act_lt : g_act < 1)
    (ha_tgt_pos : 0 < a_tgt)
    (ha_tgt_lt : a_tgt < 1)
    (hM_hi : beta < ((M + 1 : ℕ) : ℝ) * (1 - a_tgt)) :
    phiTwoRateClosed g_act g_bak a_tgt beta M < 1 / g_act := by
  set r := twoRateRatio g_act g_bak
  set q := 1 - g_bak
  have hq_pos : 0 < q := by linarith
  have h1ga_pos : 0 < 1 - g_act := by linarith
  have hga_pos : 0 < g_act := by linarith
  have hr_pos : 0 < r := div_pos h1ga_pos hq_pos
  have hr_lt1 : r < 1 := (div_lt_one hq_pos).mpr (by linarith)
  have h1r_pos : 0 < 1 - r := by linarith
  have hqr : q * r = 1 - g_act := mul_div_cancel₀ (1 - g_act) (ne_of_gt hq_pos)
  have hr_at_lt1 : r ^ a_tgt < 1 := Real.rpow_lt_one (le_of_lt hr_pos) hr_lt1 ha_tgt_pos
  have hr_at_gt_r : r < r ^ a_tgt := by
    have h1 := Real.rpow_lt_rpow_of_exponent_gt hr_pos hr_lt1 ha_tgt_lt
    simpa [Real.rpow_one] using h1
  have hden_pos : 0 < 1 - q * r ^ a_tgt := by nlinarith [hq_pos, hr_at_lt1]
  have hden_lt_ga : 1 - q * r ^ a_tgt < g_act := by
    have : q * r < q * r ^ a_tgt := mul_lt_mul_of_pos_left hr_at_gt_r hq_pos
    linarith
  have hexp_lt : ((M + 1 : ℕ) : ℝ) * a_tgt + beta < ((M + 1 : ℕ) : ℝ) := by linarith
  have hr_tail_gt : r ^ (M + 1) < r ^ (((M + 1 : ℕ) : ℝ) * a_tgt + beta) := by
    have h := Real.rpow_lt_rpow_of_exponent_gt hr_pos hr_lt1 hexp_lt
    rw [Real.rpow_natCast] at h
    exact h
  have h_frac_gt : r ^ (M + 1) / g_act < r ^ (((M + 1 : ℕ) : ℝ) * a_tgt + beta) / (1 - q * r ^ a_tgt) := by
    calc
      r ^ (M + 1) / g_act
          < r ^ (((M + 1 : ℕ) : ℝ) * a_tgt + beta) / g_act :=
            div_lt_div_of_pos_right hr_tail_gt hga_pos
      _ < r ^ (((M + 1 : ℕ) : ℝ) * a_tgt + beta) / (1 - q * r ^ a_tgt) :=
            div_lt_div_of_pos_left (Real.rpow_pos_of_pos hr_pos _) hden_pos hden_lt_ga
  -- Exact identity `1/g_act - phiTwoRateClosed = (g_bak * q^M / (1-r)) * (tail_frac - r^(M+1)/g_act)`
  have h_diff_eq :
      1 / g_act - phiTwoRateClosed g_act g_bak a_tgt beta M =
        (g_bak * q ^ M / (1 - r)) *
          (r ^ (((M + 1 : ℕ) : ℝ) * a_tgt + beta) / (1 - q * r ^ a_tgt) - r ^ (M + 1) / g_act) := by
    unfold phiTwoRateClosed; dsimp only
    have h1r_ne : 1 - r ≠ 0 := ne_of_gt h1r_pos
    have hga_ne : g_act ≠ 0 := ne_of_gt hga_pos
    have hqr_pow : q ^ M * r ^ M = (1 - g_act) ^ M := by rw [← mul_pow, hqr]
    have h_gbr : 1 - r + g_bak * r = g_act := by
      dsimp only [r, twoRateRatio]; field_simp [show 1 - g_bak ≠ 0 by linarith]; ring
    change 1 / g_act - (1 - g_bak * (r * (1 - (1 - g_act) ^ M) / g_act +
        q ^ M * r ^ (((M + 1 : ℕ) : ℝ) * a_tgt + beta) / (1 - q * r ^ a_tgt))) / (1 - r) =
      (g_bak * q ^ M / (1 - r)) *
        (r ^ (((M + 1 : ℕ) : ℝ) * a_tgt + beta) / (1 - q * r ^ a_tgt) - r ^ (M + 1) / g_act)
    rw [pow_succ]
    field_simp [h1r_ne, hga_ne]
    rw [← hqr_pow, ← h_gbr]; ring
  have h_fac_pos : 0 < g_bak * q ^ M / (1 - r) :=
    div_pos (mul_pos hg_bak_pos (pow_pos hq_pos M)) h1r_pos
  have h_pos : 0 < 1 / g_act - phiTwoRateClosed g_act g_bak a_tgt beta M := by
    rw [h_diff_eq]
    exact mul_pos h_fac_pos (by linarith)
  linarith

/--
Theorem 8b (Part 1 -- Unconditional Zero-Drift Safety-Liveness Impossibility Dichotomy):
At `g_bak = 0` (`h(t+1) <= h(t)` when locked) and `g_act * m_buf < B_max`, NO controller
whose cumulative active-tick count `K(T)` grows unboundedly can preserve `h T >= 0` for all `T`.
-/
theorem thm8b_zero_drift_impossibility_dichotomy
    (g_act m_buf B_max : ℝ)
    (hg_pos : 0 < g_act)
    (hg_lt : g_act < 1)
    (h_nontriv : g_act * m_buf < B_max)
    (active : ℕ → Bool)
    (h : ℕ → ℝ)
    (h_act : ∀ t, active t = true → h (t + 1) ≤ (1 - g_act) * h t + g_act * m_buf - B_max)
    (h_bak : ∀ t, active t = false → h (t + 1) ≤ h t)
    (h_live : ∀ N : ℕ, ∃ T : ℕ, N ≤ (Finset.range T).sum (fun t => if active t then (1 : ℕ) else 0)) :
    ∃ T : ℕ, h T < 0 := by
  set L := m_buf - B_max / g_act
  have hL_neg : L < 0 := by
    dsimp only [L]
    have : m_buf < B_max / g_act := (lt_div_iff₀ hg_pos).mpr (by linarith)
    linarith
  let K : ℕ → ℕ := fun T => (Finset.range T).sum (fun t => if active t then (1 : ℕ) else 0)
  have h_ub : ∀ T : ℕ, h T ≤ L + (1 - g_act) ^ (K T) * (h 0 - L) := by
    intro T
    induction T with
    | zero => simp [K]
    | succ n ih =>
      have hK_step : K (n + 1) = K n + (if active n then 1 else 0) := Finset.sum_range_succ _ _
      cases ha : active n with
      | false =>
        simp only [ha, Bool.false_eq_true, ↓reduceIte, add_zero] at hK_step
        rw [hK_step]
        linarith [h_bak n ha]
      | true =>
        simp only [ha, ↓reduceIte] at hK_step
        rw [hK_step, pow_succ']
        have hst := h_act n ha
        have h1g_nn : 0 ≤ 1 - g_act := by linarith
        have hscaled : (1 - g_act) * h n ≤ (1 - g_act) * (L + (1 - g_act) ^ (K n) * (h 0 - L)) :=
          mul_le_mul_of_nonneg_left ih h1g_nn
        have hL_id : (1 - g_act) * L + g_act * m_buf - B_max = L := by
          dsimp only [L]; field_simp [ne_of_gt hg_pos]; ring
        linarith
  by_cases hdiff : h 0 - L ≤ 0
  · refine ⟨0, ?_⟩
    have h0 := h_ub 0; simp [K] at h0; linarith
  · push Not at hdiff
    have heps : 0 < (-L) / (h 0 - L) := div_pos (by linarith) hdiff
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one heps (show 1 - g_act < 1 by linarith)
    obtain ⟨T, hTN⟩ := h_live N
    refine ⟨T, ?_⟩
    have hpow_le : (1 - g_act) ^ (K T) ≤ (1 - g_act) ^ N :=
      pow_le_pow_of_le_one (by linarith) (by linarith) hTN
    have hpow_lt : (1 - g_act) ^ (K T) < (-L) / (h 0 - L) := lt_of_le_of_lt hpow_le hN
    have hmul : (1 - g_act) ^ (K T) * (h 0 - L) < -L := (lt_div_iff₀ hdiff).mp hpow_lt
    linarith [h_ub T]

/--
Theorem 8b Corollary: Pure Self-Bounding ACI always has unbounded active ticks (by Theorem 5a),
so it unconditionally violates infinite-horizon safety at `g_bak = 0` whenever `g_act * m_buf < B_max`.
-/
theorem thm8b_pure_aci_fails_zero_drift
    (a_max g_aci a_tgt g_act m_buf B_max : ℝ)
    (D : ℕ)
    (ha_max : 0 < a_max)
    (hg_aci : 0 < g_aci)
    (ha_tgt_pos : 0 < a_tgt)
    (hD : 1 - a_tgt ≤ (D : ℝ) * a_tgt)
    (hg_pos : 0 < g_act)
    (hg_lt : g_act < 1)
    (h_nontriv : g_act * m_buf < B_max)
    (a err h : ℕ → ℝ)
    (h0_lo : -g_aci * (1 - a_tgt) < a 0)
    (h0_hi : a 0 ≤ a_max)
    (h_err_le : ∀ t, err t ≤ 1)
    (h_lock : ∀ t, a t ≤ 0 → err t = 0)
    (h_aci : ∀ t, a (t + 1) = sbAciStep a_max g_aci a_tgt (a t) (err t))
    (h_act : ∀ t, 0 < a t → h (t + 1) ≤ (1 - g_act) * h t + g_act * m_buf - B_max)
    (h_bak : ∀ t, a t ≤ 0 → h (t + 1) ≤ h t) :
    ∃ T : ℕ, h T < 0 := by
  have hinv := thm1_self_bounding_lower_invariant a_max g_aci a_tgt hg_aci ha_tgt_pos
    a err h0_lo h0_hi h_err_le h_lock h_aci
  let active : ℕ → Bool := fun t => decide (0 < a t)
  have h_live : ∀ N : ℕ, ∃ T : ℕ, N ≤ (Finset.range T).sum (fun t => if active t then (1 : ℕ) else 0) := by
    intro N
    induction N with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      rcases ih with ⟨T, hT⟩
      obtain ⟨k, hkD, hk_pos⟩ := thm5_liveness_dwell_bound a_max g_aci a_tgt D ha_max hg_aci hD
        a err h_lock h_aci T (hinv T).1
      refine ⟨T + k + 1, ?_⟩
      have h_split : (Finset.range (T + k + 1)).sum (fun t => if active t then (1 : ℕ) else 0) =
          (Finset.range (T + k)).sum (fun t => if active t then (1 : ℕ) else 0) +
            (if active (T + k) then (1 : ℕ) else 0) := Finset.sum_range_succ _ _
      have h_mono : (Finset.range T).sum (fun t => if active t then (1 : ℕ) else 0) ≤
          (Finset.range (T + k)).sum (fun t => if active t then (1 : ℕ) else 0) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have h_at : active (T + k) = true := by simp [active, hk_pos]
      rw [h_split, h_at]
      simp only [↓reduceIte]
      omega
  exact thm8b_zero_drift_impossibility_dichotomy g_act m_buf B_max hg_pos hg_lt h_nontriv
    active h
    (fun t ht => h_act t (by simpa [active] using ht))
    (fun t ht => h_bak t (by have hnot : ¬ (0 < a t) := (by simpa [active] using ht); linarith))
    h_live

/--
Theorem 8b (Part 2 -- Exact Zero-Drift Finite-Horizon Mission Cap):
Over any finite horizon `T : ℕ` even at `g_bak = 0` (`h(t+1) >= h(t)` during lockout),
`m_buf >= B_max * (1 - (1 - g_act)^c_T) / g_act` guarantees `h t' >= 0` for ALL `t' <= T`.
-/
theorem thm8b_zero_drift_finite_horizon_cap
    (a_tgt beta g_act m_buf B_max : ℝ)
    (T : ℕ)
    (hg_pos : 0 < g_act)
    (hg_lt : g_act < 1)
    (hB_nn : 0 ≤ B_max)
    (h : ℕ → ℝ)
    (err : ℕ → ℕ)
    (h_bin : ∀ t, err t ≤ 1)
    (h_suf : (((Finset.range T).sum (fun j => err j) : ℕ) : ℤ) ≤ suffixCap a_tgt beta T)
    (h_act : ∀ t, err t = 1 → h (t + 1) ≥ (1 - g_act) * h t + g_act * m_buf - B_max)
    (h_bak : ∀ t, err t = 0 → h (t + 1) ≥ h t)
    (hh0 : h 0 ≥ m_buf)
    (hbuf : m_buf ≥ B_max * (1 - (1 - g_act) ^ (suffixCap a_tgt beta T).toNat) / g_act) :
    ∀ t' ≤ T, h t' ≥ 0 := by
  let d : ℕ → ℝ := fun t => max 0 (m_buf - h t)
  have h1ga_nn : 0 ≤ 1 - g_act := by linarith
  have h_ind : ∀ t : ℕ, d t ≤ B_max * (1 - (1 - g_act) ^ ((Finset.range t).sum err)) / g_act := by
    intro t
    induction t with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, sub_self, mul_zero, zero_div]
      exact max_le (le_refl 0) (by linarith)
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hcases : err k = 0 ∨ err k = 1 := by have := h_bin k; omega
      have hd_nn : 0 ≤ d k := le_max_left _ _
      have hmh : m_buf - h k ≤ d k := le_max_right _ _
      rcases hcases with he0 | he1
      · rw [he0, add_zero]
        have hs := h_bak k he0
        have hd_le : d (k + 1) ≤ d k := max_le hd_nn (by linarith)
        linarith
      · rw [he1]
        have hs := h_act k he1
        have hd_step : d (k + 1) ≤ (1 - g_act) * d k + B_max :=
          max_le (add_nonneg (mul_nonneg h1ga_nn hd_nn) hB_nn) (by nlinarith)
        have hscaled : (1 - g_act) * d k ≤
            (1 - g_act) * (B_max * (1 - (1 - g_act) ^ ((Finset.range k).sum err)) / g_act) :=
          mul_le_mul_of_nonneg_left ih h1ga_nn
        have h_alg :
            (1 - g_act) * (B_max * (1 - (1 - g_act) ^ ((Finset.range k).sum err)) / g_act) + B_max =
              B_max * (1 - (1 - g_act) ^ ((Finset.range k).sum err + 1)) / g_act := by
          rw [pow_succ']
          field_simp [ne_of_gt hg_pos]
          ring
        linarith
  intro t' ht'
  have hsum_le_T : (Finset.range t').sum err ≤ (Finset.range T).sum err :=
    Finset.sum_le_sum_of_subset (Finset.range_mono ht')
  have hsum_le_cap : (Finset.range t').sum err ≤ (suffixCap a_tgt beta T).toNat := by
    have h_suf' : (((Finset.range T).sum err : ℕ) : ℤ) ≤ suffixCap a_tgt beta T := h_suf
    have h1 : (((Finset.range t').sum err : ℕ) : ℤ) ≤ suffixCap a_tgt beta T := by
      have : (((Finset.range t').sum err : ℕ) : ℤ) ≤ (((Finset.range T).sum err : ℕ) : ℤ) := by
        exact_mod_cast hsum_le_T
      omega
    omega
  have hpow_le : (1 - g_act) ^ (suffixCap a_tgt beta T).toNat ≤ (1 - g_act) ^ ((Finset.range t').sum err) :=
    pow_le_pow_of_le_one h1ga_nn (by linarith) hsum_le_cap
  have hd_ub : d t' ≤ B_max * (1 - (1 - g_act) ^ (suffixCap a_tgt beta T).toNat) / g_act := by
    have h1 := h_ind t'
    have h2 : B_max * (1 - (1 - g_act) ^ ((Finset.range t').sum err)) / g_act ≤
        B_max * (1 - (1 - g_act) ^ (suffixCap a_tgt beta T).toNat) / g_act :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hB_nn) (le_of_lt hg_pos)
    linarith
  have hm_sub : m_buf - h t' ≤ d t' := le_max_right _ _
  linarith

/-- Shared Geometric Recharge Unrolling Lemma (reused by Proposition 4.1 and `thm10b`). -/
lemma geom_recharge_unroll
    (gamma m_buf : ℝ) (h1g_nn : 0 ≤ 1 - gamma)
    (h : ℕ → ℝ) (hstep : ∀ t, h (t + 1) ≥ (1 - gamma) * h t + gamma * m_buf) :
    ∀ k : ℕ, h k ≥ m_buf - (1 - gamma) ^ k * (m_buf - h 0) := by
  intro k
  induction k with
  | zero => simp
  | succ n ih =>
    have hs := hstep n
    have hsc : (1 - gamma) * h n ≥ (1 - gamma) * (m_buf - (1 - gamma) ^ n * (m_buf - h 0)) :=
      mul_le_mul_of_nonneg_left ih h1g_nn
    rw [pow_succ']
    linarith

/--
Proposition 4.1 (Reserve-Floor Closed-Loop Safe Latch & Damped Recovery at `g_bak = 0`):
Extends Proposition 8c to an arbitrary reserve margin `h_floor >= 0` (`B_max + h_floor < m_buf`,
`g_act * (m_buf - h_floor) < B_max`), proving:
1. Strict ordering `h_floor < h_gate(h_floor) < m_buf` and strictly positive authority floor
   `0 < rho_min(h_floor) < 1`.
2. Infinite-horizon closed-loop trajectory invariance `forall T, h_floor <= h T` across any
   arbitrary interleaving of covered active ticks, neutral (`g_bak = 0`) backup ticks, and
   input-coupled damped shock ticks `rho t <= min 1 (((1 - g_act)*h t + g_act*m_buf - h_floor)/B_max)`.
3. Exact `K_rec`-tick recovery from ANY `h 0 >= h_floor` back to `h K_rec >= h_gate(h_floor)`.
Setting `h_floor = 0` recovers the baseline Proposition 8c formulas identically, while `h_floor > 0`
provides explicit reserve headroom against `B_max` model mismatch and inter-sample ZOH droop.
-/
theorem prop8c_zero_drift_reserve_floor_closed_loop
    (g_act m_buf B_max h_floor : ℝ) (K_rec : ℕ)
    (hg_pos : 0 < g_act) (hg_lt : g_act < 1)
    (hB_pos : 0 < B_max) (hfl_nn : 0 ≤ h_floor)
    (hB_fl_lt_m : B_max + h_floor < m_buf)
    (h_nontriv : g_act * (m_buf - h_floor) < B_max)
    (hK : (1 - g_act) ^ K_rec * (m_buf - h_floor) ≤ (m_buf - B_max - h_floor) / (1 - g_act)) :
    let h_gate := (B_max + h_floor - g_act * m_buf) / (1 - g_act)
    let rho_min := g_act * (m_buf - h_floor) / B_max
    (0 ≤ h_floor ∧ h_floor < h_gate ∧ h_gate < m_buf) ∧
    (0 < rho_min ∧ rho_min < 1) ∧
    (∀ h : ℝ, h_floor ≤ h →
      rho_min ≤ min 1 (((1 - g_act) * h + g_act * m_buf - h_floor) / B_max)) ∧
    (∀ h : ℝ, h_gate ≤ h →
      1 ≤ ((1 - g_act) * h + g_act * m_buf - h_floor) / B_max) ∧
    (∀ h : ℕ → ℝ, ∀ rho : ℕ → ℝ, h_floor ≤ h 0 →
      (∀ t, h (t + 1) ≥ (1 - g_act) * h t + g_act * m_buf ∨
            h (t + 1) ≥ h t ∨
            (0 ≤ rho t ∧ rho t ≤ min 1 (((1 - g_act) * h t + g_act * m_buf - h_floor) / B_max) ∧
              h (t + 1) ≥ (1 - g_act) * h t + g_act * m_buf - rho t * B_max)) →
      ∀ T : ℕ, h_floor ≤ h T) ∧
    (∀ h : ℕ → ℝ, h_floor ≤ h 0 →
      (∀ t, h (t + 1) ≥ (1 - g_act) * h t + g_act * m_buf) → h K_rec ≥ h_gate) := by
  intro h_gate rho_min
  have h1g_pos : 0 < 1 - g_act := by linarith
  have h_m_gt_fl : h_floor < m_buf := by linarith
  have hrho_lt1 : rho_min < 1 := (div_lt_one hB_pos).mpr h_nontriv
  refine ⟨⟨hfl_nn, ?_, ?_⟩, ⟨?_, hrho_lt1⟩, ?_, ?_, ?_, ?_⟩
  · exact (lt_div_iff₀ h1g_pos).mpr (by nlinarith)
  · exact (div_lt_iff₀ h1g_pos).mpr (by nlinarith)
  · exact div_pos (mul_pos hg_pos (by linarith)) hB_pos
  · intro h hh_ge
    refine le_min (le_of_lt hrho_lt1) ?_
    exact div_le_div_of_nonneg_right (by nlinarith [h1g_pos, hh_ge]) (le_of_lt hB_pos)
  · intro h hh_gate
    have hmul : (1 - g_act) * h_gate = B_max + h_floor - g_act * m_buf := by
      dsimp only [h_gate]; exact mul_div_cancel₀ _ (ne_of_gt h1g_pos)
    exact (one_le_div hB_pos).mpr (by nlinarith [h1g_pos, hh_gate, hmul])
  · intro h rho hh0 hstep T
    induction T with
    | zero => exact hh0
    | succ k ih =>
      rcases hstep k with hcov | hbak | ⟨_, hrho_le, hdamp⟩
      · nlinarith [hg_pos, h1g_pos, h_m_gt_fl, ih]
      · linarith
      · have hrho_cap : rho k ≤ ((1 - g_act) * h k + g_act * m_buf - h_floor) / B_max :=
          le_trans hrho_le (min_le_right _ _)
        have hmul : rho k * B_max ≤ (1 - g_act) * h k + g_act * m_buf - h_floor :=
          (le_div_iff₀ hB_pos).mp hrho_cap
        linarith
  · intro h hh0 hstep
    have hK_unroll := geom_recharge_unroll g_act m_buf (le_of_lt h1g_pos) h hstep K_rec
    have hpow_nn : 0 ≤ (1 - g_act) ^ K_rec := pow_nonneg (le_of_lt h1g_pos) K_rec
    have h_m_minus_gate : m_buf - h_gate = (m_buf - B_max - h_floor) / (1 - g_act) := by
      dsimp only [h_gate]; field_simp [ne_of_gt h1g_pos]; ring
    nlinarith [hK_unroll, hK, hpow_nn, hh0, h_m_minus_gate]

/--
Proposition 8c (Baseline `h_floor = 0` Specialization of Reserve-Floor Closed-Loop Latch & Recovery):
Directly recovered from `prop8c_zero_drift_reserve_floor_closed_loop` at `h_floor = 0`.
-/
theorem prop8c_zero_drift_safe_latch_and_damped_recovery
    (g_act m_buf B_max : ℝ)
    (K_rec : ℕ)
    (hg_pos : 0 < g_act)
    (hg_lt : g_act < 1)
    (hB_pos : 0 < B_max)
    (hB_lt_m : B_max < m_buf)
    (h_nontriv : g_act * m_buf < B_max)
    (hK : (1 - g_act) ^ K_rec * m_buf ≤ (m_buf - B_max) / (1 - g_act)) :
    let h_gate := (B_max - g_act * m_buf) / (1 - g_act)
    let rho_min := g_act * m_buf / B_max
    (0 < h_gate ∧ h_gate < m_buf) ∧
    (0 < rho_min ∧ rho_min < 1) ∧
    (∀ h rho : ℝ, 0 ≤ h → rho ≤ ((1 - g_act) * h + g_act * m_buf) / B_max →
      (1 - g_act) * h + g_act * m_buf - rho * B_max ≥ 0) ∧
    (∀ h : ℕ → ℝ, 0 ≤ h 0 → (∀ t, h (t + 1) ≥ (1 - g_act) * h t + g_act * m_buf) →
      h K_rec ≥ h_gate) := by
  have hv1 := prop8c_zero_drift_reserve_floor_closed_loop g_act m_buf B_max 0 K_rec
    hg_pos hg_lt hB_pos (le_refl 0) (by linarith) (by linarith) (by simpa using hK)
  dsimp only at hv1 ⊢
  simp only [add_zero, sub_zero] at hv1
  refine ⟨⟨hv1.1.2.1, hv1.1.2.2⟩, hv1.2.1, ?_, hv1.2.2.2.2.2⟩
  intro h rho _ hrho
  have hmul : rho * B_max ≤ (1 - g_act) * h + g_act * m_buf := (le_div_iff₀ hB_pos).mp hrho
  linarith

/--
Theorem 8d (Two-Rate Barrier Rounding Amplification Bridge):
Under asymmetric two-rate dynamics (`0 < g_bak < g_act < 1`) with per-tick barrier rounding
error `d_h >= 0` satisfying `d_h < g_bak * m_buf`, reducing the nominal target margin to
`m_eff := m_buf - d_h / g_bak > 0` restores the exact unperturbed two-rate ISSf-CBF recurrence
on BOTH active breach ticks (since `g_act * d_h / g_bak >= d_h`) and non-breach backup ticks,
without double-counting into `B_max`.
-/
theorem thm8d_two_rate_barrier_rounding
    (g_act g_bak m_buf B_max d_h : ℝ)
    (hg_bak_pos : 0 < g_bak)
    (hg_lt : g_bak < g_act)
    (hd_nn : 0 ≤ d_h)
    (hd_lt : d_h < g_bak * m_buf)
    (h : ℕ → ℝ)
    (err : ℕ → ℕ)
    (h_act : ∀ t, err t = 1 → h (t + 1) ≥ (1 - g_act) * h t + g_act * m_buf - B_max - d_h)
    (h_non : ∀ t, err t = 0 → h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_buf - d_h) :
    let m_eff := m_buf - d_h / g_bak
    0 < m_eff ∧
    (∀ t, err t = 1 → h (t + 1) ≥ (1 - g_act) * h t + g_act * m_eff - B_max) ∧
    (∀ t, err t = 0 → h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_eff) := by
  have hm_pos : 0 < m_buf - d_h / g_bak := by
    have : d_h / g_bak < m_buf := (div_lt_iff₀ hg_bak_pos).mpr (by linarith)
    linarith
  have hmul_bak : g_bak * (d_h / g_bak) = d_h := mul_div_cancel₀ d_h (ne_of_gt hg_bak_pos)
  have hmul_act : d_h ≤ g_act * (d_h / g_bak) := by
    have hnn : 0 ≤ d_h / g_bak := div_nonneg hd_nn (le_of_lt hg_bak_pos)
    nlinarith [hg_lt, hmul_bak, hnn]
  refine ⟨hm_pos, ?_, ?_⟩
  · intro t he
    have ha := h_act t he
    linarith [ha, hmul_act]
  · intro t he
    have hn := h_non t he
    linarith [hn, hmul_bak]

/--
Pointwise Additive-to-Multiplicative Backup Recharge Domination Lemma:
On any interval `[h_floor, m_bak]`, a constant additive backup recharge
`h_{t+1} ≥ min m_bak (h_t + Delta_bak)` with `0 < Delta_bak ≤ m_bak - h_floor`
dominates the multiplicative two-rate backup recurrence with effective rate
`g_bak := Delta_bak / (m_bak - h_floor) ∈ (0, 1]`.
-/
lemma additive_backup_dominates_two_rate
    (m_bak h_floor Delta_bak : ℝ)
    (hfl_lt : h_floor < m_bak)
    (hD_pos : 0 < Delta_bak)
    (hD_le : Delta_bak ≤ m_bak - h_floor) :
    let g_bak := Delta_bak / (m_bak - h_floor)
    0 < g_bak ∧ g_bak ≤ 1 ∧
    ∀ x : ℝ, h_floor ≤ x → x ≤ m_bak →
      (1 - g_bak) * x + g_bak * m_bak ≤ min m_bak (x + Delta_bak) := by
  intro g_bak
  have hspan_pos : 0 < m_bak - h_floor := by linarith
  have hgb_pos : 0 < g_bak := div_pos hD_pos hspan_pos
  have hgb_le1 : g_bak ≤ 1 := (div_le_one hspan_pos).mpr hD_le
  have hgb_mul : g_bak * (m_bak - h_floor) = Delta_bak :=
    div_mul_cancel₀ Delta_bak (ne_of_gt hspan_pos)
  refine ⟨hgb_pos, hgb_le1, ?_⟩
  intro x hx_lo hx_hi
  refine le_min ?_ ?_
  · nlinarith [hgb_le1, hx_hi]
  · nlinarith [hgb_pos, hgb_mul, hx_lo]

/--
Proposition 8d (Distinct Backup Target Equilibrium `m_bak` and Constant Additive Backup Rate):
Generalizes Theorem 8a in two physically essential directions:
1. **Distinct Backup Target Equilibrium `m_bak ∈ (h_floor, m_buf]`**: When the backup controller
   recharges toward a lower safe equilibrium `m_bak ≤ m_buf` at rate `0 < g_bak < g_act < 1`
   while active breach ticks target `m_buf`, replacing `m_buf` with `m_bak` in the two-rate
   certificate preserves infinite-horizon affine barrier safety `∀ T, h T ≥ h_floor`.
2. **Constant Additive Backup Rate `Delta_bak > 0`**: Whenever `0 < Delta_bak < g_act * (m_bak - h_floor)`,
   setting `g_bak := Delta_bak / (m_bak - h_floor)` yields `0 < g_bak < g_act < 1`, proves pointwise
   domination `min m_bak (x + Delta_bak) ≥ (1 - g_bak) * x + g_bak * m_bak` on `[h_floor, m_bak]`,
   and certifies `∀ T, h T ≥ h_floor` for ANY closed-loop trajectory obeying the additive backup
   update whenever `h t ≥ h_floor` (including trajectories that overshoot `h t > m_bak`).
-/
theorem prop8d_distinct_backup_target_and_additive_rate
    (a_tgt beta g_act m_buf m_bak B_max h_floor : ℝ)
    (M : ℕ)
    (hbeta_nn : 0 ≤ beta)
    (ha_tgt_pos : 0 < a_tgt)
    (hg_act_pos : 0 < g_act)
    (hg_act_lt : g_act < 1)
    (hB_nn : 0 ≤ B_max)
    (hfl_lt_bak : h_floor < m_bak)
    (hbak_le_buf : m_bak ≤ m_buf)
    (hM_beta : (M : ℝ) * (1 - a_tgt) ≤ beta) :
    (∀ (g_bak : ℝ), 0 < g_bak → g_bak < g_act →
      ∀ (h : ℕ → ℝ) (err : ℕ → ℕ),
        (∀ t, err t ≤ 1) →
        (∀ s k : ℕ, (((Finset.range k).sum (fun j => err (s + j)) : ℕ) : ℤ) ≤ suffixCap a_tgt beta k) →
        (∀ t, err t = 1 → h (t + 1) ≥ (1 - g_act) * h t + g_act * m_buf - B_max) →
        (∀ t, err t = 0 → h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_bak) →
        h 0 ≥ h_floor + B_max * phiTwoRateClosed g_act g_bak a_tgt beta M →
        m_bak - h_floor ≥ B_max * phiTwoRateClosed g_act g_bak a_tgt beta M →
        ∀ T : ℕ, h T ≥ h_floor) ∧
    (∀ (Delta_bak : ℝ), 0 < Delta_bak → Delta_bak < g_act * (m_bak - h_floor) →
      let g_bak := Delta_bak / (m_bak - h_floor)
      (0 < g_bak ∧ g_bak < g_act) ∧
      (∀ x : ℝ, h_floor ≤ x → x ≤ m_bak →
        (1 - g_bak) * x + g_bak * m_bak ≤ min m_bak (x + Delta_bak)) ∧
      (∀ (h : ℕ → ℝ) (err : ℕ → ℕ),
        (∀ t, err t ≤ 1) →
        (∀ s k : ℕ, (((Finset.range k).sum (fun j => err (s + j)) : ℕ) : ℤ) ≤ suffixCap a_tgt beta k) →
        (∀ t, err t = 1 → h (t + 1) ≥ (1 - g_act) * h t + g_act * m_buf - B_max) →
        (∀ t, err t = 0 → h_floor ≤ h t → h (t + 1) ≥ min m_bak (h t + Delta_bak)) →
        h 0 ≥ h_floor + B_max * phiTwoRateClosed g_act g_bak a_tgt beta M →
        m_bak - h_floor ≥ B_max * phiTwoRateClosed g_act g_bak a_tgt beta M →
        ∀ T : ℕ, h T ≥ h_floor)) := by
  have h_part1 :
      ∀ (g_bak : ℝ), 0 < g_bak → g_bak < g_act →
        ∀ (h : ℕ → ℝ) (err : ℕ → ℕ),
          (∀ t, err t ≤ 1) →
          (∀ s k : ℕ, (((Finset.range k).sum (fun j => err (s + j)) : ℕ) : ℤ) ≤ suffixCap a_tgt beta k) →
          (∀ t, err t = 1 → h (t + 1) ≥ (1 - g_act) * h t + g_act * m_buf - B_max) →
          (∀ t, err t = 0 → h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_bak) →
          h 0 ≥ h_floor + B_max * phiTwoRateClosed g_act g_bak a_tgt beta M →
          m_bak - h_floor ≥ B_max * phiTwoRateClosed g_act g_bak a_tgt beta M →
          ∀ T : ℕ, h T ≥ h_floor := by
    intro g_bak hg_bak_pos hg_lt h err hbin hsuf hact hnon hh0 hbak_cert
    let h' : ℕ → ℝ := fun t => h t - h_floor
    let m' : ℝ := m_bak - h_floor
    have hact' : ∀ t, err t = 1 → h' (t + 1) ≥ (1 - g_act) * h' t + g_act * m' - B_max := by
      intro t he1
      dsimp only [h', m']
      nlinarith [hact t he1, hbak_le_buf, hg_act_pos]
    have hnon' : ∀ t, err t = 0 → h' (t + 1) ≥ (1 - g_bak) * h' t + g_bak * m' := by
      intro t he0
      dsimp only [h', m']
      linarith [hnon t he0]
    have hsafe := thm8a_two_rate_infinite_horizon_safety a_tgt beta g_act g_bak m' B_max M
      hbeta_nn ha_tgt_pos hg_bak_pos hg_lt hg_act_lt hB_nn hM_beta h' err hbin hsuf
      hact' hnon' (by dsimp only [h']; linarith) (by dsimp only [m']; linarith)
    intro T
    have hT := hsafe T
    dsimp only [h'] at hT
    linarith
  refine ⟨h_part1, ?_⟩
  intro Delta_bak hD_pos hD_lt
  set g_bak := Delta_bak / (m_bak - h_floor)
  have hspan_pos : 0 < m_bak - h_floor := by linarith
  have hgb_pos : 0 < g_bak := div_pos hD_pos hspan_pos
  have hgb_lt_act : g_bak < g_act := (div_lt_iff₀ hspan_pos).mpr hD_lt
  have hD_le_span : Delta_bak ≤ m_bak - h_floor := by nlinarith [hg_act_lt, hspan_pos, hD_lt]
  have hdom := additive_backup_dominates_two_rate m_bak h_floor Delta_bak hfl_lt_bak hD_pos hD_le_span
  refine ⟨⟨hgb_pos, hgb_lt_act⟩, hdom.2.2, ?_⟩
  intro h err hbin hsuf hact hnon_add hh0 hbak_cert
  -- Nonnegativity of `phiTwoRateClosed` from `T = 0` evaluation
  have hphi_nn : 0 ≤ phiTwoRateClosed g_act g_bak a_tgt beta M := by
    have h0 := pwMajorant_two_rate_abel_le_closed g_act g_bak a_tgt beta M
      hgb_pos hgb_lt_act hg_act_lt (le_of_lt ha_tgt_pos) hM_beta 0
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero,
      pwMajorant, Nat.zero_le, ↓reduceIte, Nat.cast_zero, twoRateF_zero _] at h0
    linarith
  -- Strong induction on `T`: at step `k + 1`, cap `h` at `m_bak` on `0..k+1` and extend synthetically
  have h_all : ∀ T : ℕ, ∀ t ≤ T, h_floor ≤ h t := by
    intro T
    induction T with
    | zero =>
      intro t ht
      have ht0 : t = 0 := by omega
      rw [ht0]
      nlinarith [hh0, hB_nn, hphi_nn]
    | succ n ih =>
      intro t ht
      by_cases htn : t ≤ n
      · exact ih t htn
      · have hteq : t = n + 1 := by omega
        rw [hteq]
        let h_cap : ℕ → ℝ := Nat.rec (min m_bak (h 0)) (fun j prev =>
          if j ≤ n then min m_bak (h (j + 1))
          else if err j = 1 then (1 - g_act) * prev + g_act * m_bak - B_max
          else (1 - g_bak) * prev + g_bak * m_bak)
        have hcap_eq : ∀ j ≤ n + 1, h_cap j = min m_bak (h j) := by
          intro j hj
          cases j with
          | zero => rfl
          | succ m =>
            change (if m ≤ n then min m_bak (h (m + 1)) else _) = min m_bak (h (m + 1))
            have hmn : m ≤ n := by omega
            simp [hmn]
        have hcap_act : ∀ j, err j = 1 → h_cap (j + 1) ≥ (1 - g_act) * h_cap j + g_act * m_bak - B_max := by
          intro j he1
          by_cases hjn : j ≤ n
          · rw [hcap_eq (j + 1) (by omega), hcap_eq j (by omega)]
            have hle_m : min m_bak (h j) ≤ m_bak := min_le_left _ _
            have hle_h : min m_bak (h j) ≤ h j := min_le_right _ _
            have h1g_pos : 0 < 1 - g_act := by linarith
            have hstep := hact j he1
            refine le_min ?_ ?_
            · nlinarith [hle_m, h1g_pos, hB_nn]
            · nlinarith [hstep, hle_h, h1g_pos, hbak_le_buf, hg_act_pos]
          · change (if j ≤ n then min m_bak (h (j + 1))
              else if err j = 1 then (1 - g_act) * h_cap j + g_act * m_bak - B_max
              else (1 - g_bak) * h_cap j + g_bak * m_bak) ≥ _
            simp [hjn, he1]
        have hcap_non : ∀ j, err j = 0 → h_cap (j + 1) ≥ (1 - g_bak) * h_cap j + g_bak * m_bak := by
          intro j he0
          by_cases hjn : j ≤ n
          · rw [hcap_eq (j + 1) (by omega), hcap_eq j (by omega)]
            have hfl_j : h_floor ≤ h j := ih j hjn
            have hfl_cap : h_floor ≤ min m_bak (h j) := le_min (le_of_lt hfl_lt_bak) hfl_j
            have hdom_j := hdom.2.2 (min m_bak (h j)) hfl_cap (min_le_left _ _)
            have hadd_j := hnon_add j he0 hfl_j
            have hmin_mono : min m_bak (min m_bak (h j) + Delta_bak) ≤ min m_bak (h j + Delta_bak) :=
              min_le_min (le_refl _) (by linarith [min_le_right m_bak (h j)])
            have hcap_lb : min m_bak (min m_bak (h j) + Delta_bak) ≤ min m_bak (h (j + 1)) :=
              le_min (min_le_left _ _) (le_trans hmin_mono hadd_j)
            linarith
          · change (if j ≤ n then min m_bak (h (j + 1))
              else if err j = 1 then (1 - g_act) * h_cap j + g_act * m_bak - B_max
              else (1 - g_bak) * h_cap j + g_bak * m_bak) ≥ _
            simp [hjn, he0]
        have hhcap0 : h_cap 0 ≥ h_floor + B_max * phiTwoRateClosed g_act g_bak a_tgt beta M := by
          change min m_bak (h 0) ≥ _
          exact le_min (by linarith) hh0
        let h_shift : ℕ → ℝ := fun j => h_cap j - h_floor
        have hsafe_cap := thm8a_two_rate_infinite_horizon_safety a_tgt beta g_act g_bak
          (m_bak - h_floor) B_max M hbeta_nn ha_tgt_pos hgb_pos hgb_lt_act hg_act_lt hB_nn hM_beta
          h_shift err hbin hsuf
          (fun j he1 => by dsimp only [h_shift]; linarith [hcap_act j he1])
          (fun j he0 => by dsimp only [h_shift]; linarith [hcap_non j he0])
          (by dsimp only [h_shift]; linarith) hbak_cert (n + 1)
        dsimp only [h_shift] at hsafe_cap
        rw [hcap_eq (n + 1) (le_refl _)] at hsafe_cap
        have hmin_ge : h_floor ≤ min m_bak (h (n + 1)) := by linarith
        exact le_trans hmin_ge (min_le_right _ _)
  intro T
  exact h_all T T (le_refl T)

end SelfBoundingACICBF
