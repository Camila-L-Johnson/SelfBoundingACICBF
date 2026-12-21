/-
SelfBoundingACICBF/FosterLyapunov.lean
======================================
Module 4 of 7: Pathwise Token Conservation (Theorem 9a), Finite-Horizon &
Stationary Foster-Lyapunov Exponential Lockout Bounds (Theorem 9b), and
Constructive Cramer-Lundberg Exponent Existence via IVT (Theorem 9c).
-/

import SelfBoundingACICBF.TokenBucket

namespace SelfBoundingACICBF

open Finset

/-! ## Section 2: Token Conservation & Foster-Lyapunov Exponential Lockout Bound (Theorems 9a, 9b, 9c) -/

/-- Per-tick top-cap token overflow `capLoss = max(0, b + r - err - B)`. -/
def capLoss (B r b err : ℝ) : ℝ :=
  max 0 (b + r - err - B)

/--
Theorem 9a (Part 1 -- Unconditional Pathwise Token-Conservation Identity):
At every tick `min(B, x) + max(0, x - B) = x`, so telescoping yields
`sum_{t<T} err_t + sum_{t<T} capLoss_t = T * r - (b_T - b_0)` unconditionally.
-/
theorem thm9a_pathwise_token_conservation
    (B r : ℝ)
    (b err : ℕ → ℝ)
    (h_step : ∀ t, b (t + 1) = tokenBucketStep B r (b t) (err t)) :
    ∀ T : ℕ,
      (Finset.range T).sum err +
        (Finset.range T).sum (fun t => capLoss B r (b t) (err t)) =
      (T : ℝ) * r - (b T - b 0) := by
  intro T
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h_id : b (k + 1) + capLoss B r (b k) (err k) = b k + r - err k := by
      rw [h_step k]
      unfold tokenBucketStep capLoss
      rcases le_total B (b k + r - err k) with hle | hge
      · rw [min_eq_left hle, max_eq_right (by linarith)]; ring
      · rw [min_eq_right hge, max_eq_left (by linarith)]; ring
    push_cast
    linarith

/--
Theorem 9a (Part 2 -- Finite-Support Stationary Conservation & Uptime Ceiling):
Under any stationary distribution `w` on states `s in S` with active miss rate `p > 0`,
`p * U_act + L_cap = r`, hence `U_act <= r / p` always and `1 - U_act = L_cap / r` at `p = r`.
-/
theorem thm9a_stationary_uptime_conservation
    {ι : Type*}
    (S : Finset ι)
    (B r p : ℝ)
    (hp_pos : 0 < p)
    (hp_le1 : p ≤ 1)
    (w state : ι → ℝ)
    (hw_nn : ∀ i ∈ S, 0 ≤ w i)
    (h_stat :
      S.sum (fun i => w i *
        (if 0 < state i then
          (1 - p) * tokenBucketStep B r (state i) 0 + p * tokenBucketStep B r (state i) 1
        else
          tokenBucketStep B r (state i) 0)) =
      S.sum (fun i => w i * state i)) :
    let U_act := S.sum (fun i => if 0 < state i then w i else 0)
    let L_cap := S.sum (fun i => w i *
      (if 0 < state i then
        (1 - p) * capLoss B r (state i) 0 + p * capLoss B r (state i) 1
      else
        capLoss B r (state i) 0))
    p * U_act + L_cap = r * S.sum w ∧
    (S.sum w = 1 → U_act ≤ r / p) := by
  intro U_act L_cap
  have h_pt : ∀ i ∈ S,
      w i * (if 0 < state i then
          (1 - p) * tokenBucketStep B r (state i) 0 + p * tokenBucketStep B r (state i) 1
        else
          tokenBucketStep B r (state i) 0) +
      w i * (if 0 < state i then
          (1 - p) * capLoss B r (state i) 0 + p * capLoss B r (state i) 1
        else
          capLoss B r (state i) 0) =
      w i * state i + r * w i - p * (if 0 < state i then w i else 0) := by
    intro i _
    have h_step_id : ∀ x : ℝ, tokenBucketStep B r (state i) x + capLoss B r (state i) x = state i + r - x := by
      intro x; unfold tokenBucketStep capLoss
      rcases le_total B (state i + r - x) with hle | hge
      · rw [min_eq_left hle, max_eq_right (by linarith)]; ring
      · rw [min_eq_right hge, max_eq_left (by linarith)]; ring
    split_ifs with hpos
    · have h0 := h_step_id 0
      have h1 := h_step_id 1
      have h_alg :
          w i * ((1 - p) * tokenBucketStep B r (state i) 0 + p * tokenBucketStep B r (state i) 1) +
            w i * ((1 - p) * capLoss B r (state i) 0 + p * capLoss B r (state i) 1) =
          w i * ((1 - p) * (tokenBucketStep B r (state i) 0 + capLoss B r (state i) 0) +
            p * (tokenBucketStep B r (state i) 1 + capLoss B r (state i) 1)) := by ring
      rw [h_alg, h0, h1]
      ring
    · have h0 := h_step_id 0
      have h_alg : w i * tokenBucketStep B r (state i) 0 + w i * capLoss B r (state i) 0 =
          w i * (tokenBucketStep B r (state i) 0 + capLoss B r (state i) 0) := by ring
      rw [h_alg, h0]
      ring
  have h_sum_add := Finset.sum_congr rfl h_pt
  rw [Finset.sum_add_distrib, h_stat] at h_sum_add
  have h_rhs :
      S.sum (fun i => w i * state i + r * w i - p * (if 0 < state i then w i else 0)) =
        S.sum (fun i => w i * state i) + r * S.sum w - p * U_act := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h_cons : p * U_act + L_cap = r * S.sum w := by linarith
  refine ⟨h_cons, ?_⟩
  intro hsum1
  have hL_nn : 0 ≤ L_cap := by
    refine Finset.sum_nonneg (fun i hi => mul_nonneg (hw_nn i hi) ?_)
    split_ifs
    · have h1 : 0 ≤ capLoss B r (state i) 0 := le_max_left _ _
      have h2 : 0 ≤ capLoss B r (state i) 1 := le_max_left _ _
      exact add_nonneg (mul_nonneg (by linarith) h1) (mul_nonneg (le_of_lt hp_pos) h2)
    · exact le_max_left _ _
  rw [hsum1, mul_one] at h_cons
  exact (le_div_iff₀' hp_pos).mpr (by linarith)

/-- Exponential Foster-Lyapunov function `V_theta(b) = exp(theta * (B - b))`. -/
noncomputable def lyapV (B theta b : ℝ) : ℝ :=
  Real.exp (theta * (B - b))

/-- Moment-generating function `M(theta) = (1 - p) * exp(-theta * r) + p * exp(theta * (1 - r))`. -/
noncomputable def bernMGF (p r theta : ℝ) : ℝ :=
  (1 - p) * Real.exp (-theta * r) + p * Real.exp (theta * (1 - r))

/--
Theorem 9b (Part 1 -- Sharp 1-Step Foster-Lyapunov Drift with State-Dependent Miss Rate `p_t <= p`):
Proves both the sharp active boundary constant `C_act = p * (exp(theta*(1-r)) - 1)` (tighter than
`(1-p)*(1 - exp(-theta*r))` whenever `M(theta) < 1`) and the locked contraction `exp(theta*B)*(1 - exp(-theta*r))`,
monotone in arbitrary state-dependent `0 <= p_t <= p < r`.
-/
theorem thm9b_one_step_foster_lyapunov_drift
    (B r p theta : ℝ)
    (hp_pos : 0 < p)
    (hp_lt_r : p < r)
    (hr_lt1 : r < 1)
    (hB_ge : r ≤ B)
    (htheta_pos : 0 < theta)
    (hM_le1 : bernMGF p r theta ≤ 1) :
    let C_act := p * (Real.exp (theta * (1 - r)) - 1)
    let C_lock := Real.exp (theta * B) * (1 - Real.exp (-theta * r))
    C_act ≤ (1 - p) * (1 - Real.exp (-theta * r)) ∧
    (∀ b p_t : ℝ, 0 < b → b ≤ B → 0 ≤ p_t → p_t ≤ p →
      (1 - p_t) * lyapV B theta (tokenBucketStep B r b 0) +
        p_t * lyapV B theta (tokenBucketStep B r b 1) ≤ lyapV B theta b + C_act) ∧
    (∀ b : ℝ, b ≤ 0 →
      lyapV B theta (tokenBucketStep B r b 0) ≤ lyapV B theta b - C_lock) := by
  intro C_act C_lock
  have h1r_pos : 0 < 1 - r := by linarith
  have h_e1_gt1 : 1 < Real.exp (theta * (1 - r)) := Real.one_lt_exp_iff.mpr (mul_pos htheta_pos h1r_pos)
  have h_em_lt1 : Real.exp (-theta * r) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hC_act_le : C_act ≤ (1 - p) * (1 - Real.exp (-theta * r)) := by
    unfold bernMGF at hM_le1
    dsimp only [C_act]
    linarith
  refine ⟨hC_act_le, ?_, ?_⟩
  · intro b p_t _ hb_le hp_t_nn hp_t_le
    unfold lyapV tokenBucketStep
    -- Monotonicity in `p_t <= p`: `min B (b + r - 1) <= min B (b + r)` so `V(step 0) <= V(step 1)`
    have hV0_le_V1 : Real.exp (theta * (B - min B (b + r - 0))) ≤ Real.exp (theta * (B - min B (b + r - 1))) := by
      apply Real.exp_le_exp.mpr
      have hmin_le : min B (b + r - 1) ≤ min B (b + r - 0) := min_le_min (le_refl B) (by linarith)
      nlinarith
    have h_mono_p :
        (1 - p_t) * Real.exp (theta * (B - min B (b + r - 0))) +
          p_t * Real.exp (theta * (B - min B (b + r - 1))) ≤
        (1 - p) * Real.exp (theta * (B - min B (b + r - 0))) +
          p * Real.exp (theta * (B - min B (b + r - 1))) := by
      nlinarith [hV0_le_V1, hp_t_le]
    have h_min1 : min B (b + r - 1) = b + r - 1 := min_eq_right (by linarith)
    have hV1_eq : Real.exp (theta * (B - min B (b + r - 1))) =
        Real.exp (theta * (B - b)) * Real.exp (theta * (1 - r)) := by
      rw [h_min1, ← Real.exp_add]; congr 1; ring
    have hVb_ge1 : 1 ≤ Real.exp (theta * (B - b)) := Real.one_le_exp (mul_nonneg (le_of_lt htheta_pos) (by linarith))
    have h_bound_p :
        (1 - p) * Real.exp (theta * (B - min B (b + r - 0))) +
          p * Real.exp (theta * (B - min B (b + r - 1))) ≤
        Real.exp (theta * (B - b)) + C_act := by
      rw [hV1_eq]
      by_cases hcap : b + r ≤ B
      · have h_min0 : min B (b + r - 0) = b + r := by simp [min_eq_right hcap]
        rw [h_min0]
        have hV0_eq : Real.exp (theta * (B - (b + r))) =
            Real.exp (theta * (B - b)) * Real.exp (-theta * r) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hV0_eq]
        have h_eq : (1 - p) * (Real.exp (theta * (B - b)) * Real.exp (-theta * r)) +
            p * (Real.exp (theta * (B - b)) * Real.exp (theta * (1 - r))) =
            Real.exp (theta * (B - b)) * bernMGF p r theta := by
          unfold bernMGF; ring
        rw [h_eq]
        have hC_nn : 0 ≤ C_act := mul_nonneg (le_of_lt hp_pos) (by linarith)
        nlinarith [hVb_ge1, hM_le1, hC_nn]
      · push Not at hcap
        have h_min0 : min B (b + r - 0) = B := by simp [min_eq_left (le_of_lt hcap)]
        rw [h_min0, sub_self, mul_zero, Real.exp_zero, mul_one]
        -- Since `p * exp(theta*(1-r)) <= M(theta) <= 1` and `V(b) >= 1`:
        have h_pe_le1 : p * Real.exp (theta * (1 - r)) ≤ 1 := by
          unfold bernMGF at hM_le1
          have hnn : 0 ≤ (1 - p) * Real.exp (-theta * r) :=
            mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
          linarith
        dsimp only [C_act]
        nlinarith [hVb_ge1, h_pe_le1]
    linarith
  · intro b hb_le0
    unfold lyapV tokenBucketStep
    have h_min0 : min B (b + r - 0) = b + r := by simp [min_eq_right (by linarith : b + r ≤ B)]
    rw [h_min0]
    have hV_step : Real.exp (theta * (B - (b + r))) =
        Real.exp (theta * (B - b)) * Real.exp (-theta * r) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hV_step]
    have hVb_ge : Real.exp (theta * B) ≤ Real.exp (theta * (B - b)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    dsimp only [C_lock]
    nlinarith [hVb_ge, h_em_lt1]

/-- Exact finite-horizon expected lockout count over binary outcome history trees `List Bool`
    under an arbitrary history-dependent adapted miss-probability policy `p_fn : List Bool → ℝ`
    (zero `MeasureTheory` dependency). -/
noncomputable def expectedLockoutCountHist (p_fn : List Bool → ℝ) (B r : ℝ) :
    ℕ → List Bool → ℝ → ℝ
  | 0, _, _ => 0
  | T + 1, hist, b =>
    if 0 < b then
      (1 - p_fn hist) * expectedLockoutCountHist p_fn B r T (false :: hist) (tokenBucketStep B r b 0) +
        p_fn hist * expectedLockoutCountHist p_fn B r T (true :: hist) (tokenBucketStep B r b 1)
    else
      1 + expectedLockoutCountHist p_fn B r T (false :: hist) (tokenBucketStep B r b 0)

/-- Exact finite-horizon terminal expectation `E[V_theta(b_T)]` over binary outcome history trees
    under an arbitrary history-dependent adapted miss-probability policy `p_fn : List Bool → ℝ`. -/
noncomputable def expectedLyapHist (p_fn : List Bool → ℝ) (B r theta : ℝ) :
    ℕ → List Bool → ℝ → ℝ
  | 0, _, b => lyapV B theta b
  | T + 1, hist, b =>
    if 0 < b then
      (1 - p_fn hist) * expectedLyapHist p_fn B r theta T (false :: hist) (tokenBucketStep B r b 0) +
        p_fn hist * expectedLyapHist p_fn B r theta T (true :: hist) (tokenBucketStep B r b 1)
    else
      expectedLyapHist p_fn B r theta T (false :: hist) (tokenBucketStep B r b 0)

/-- Deterministic bucket state replay along a reversed outcome history `hist : List Bool`. -/
noncomputable def replayBucketHist (B r b0 : ℝ) : List Bool → ℝ
  | [] => b0
  | e :: prev =>
    let b := replayBucketHist B r b0 prev
    if 0 < b then tokenBucketStep B r b (if e then 1 else 0)
    else tokenBucketStep B r b 0

/--
Theorem 9b (Generalized Adapted History-Dependent Finite-Horizon Expected Lockout Bound):
For ANY arbitrary history-dependent adapted miss-probability policy `p_fn : List Bool → ℝ`
satisfying `0 ≤ p_fn hist ≤ p < r` uniformly across all past outcome histories `hist`
(non-Markovian, regime-switching, or adversarial adaptive shifts; zero `MeasureTheory`),
and ANY initial bucket `b0 ≤ B` and prefix history `hist0`:
`(C_lock + C_act) * E[N_lock(T)] <= T * C_act + (V_theta(b0) - 1)`.
At full-bucket initialization `b0 = B`, `V_theta(B) - 1 = 0`, eliminating the transient identically.
-/
theorem thm9b_adapted_history_expected_lockout_bound
    (B r p theta : ℝ)
    (hp_pos : 0 < p)
    (hp_lt_r : p < r)
    (hr_lt1 : r < 1)
    (hB_ge : r ≤ B)
    (htheta_pos : 0 < theta)
    (hM_le1 : bernMGF p r theta ≤ 1)
    (p_fn : List Bool → ℝ)
    (hp_fn : ∀ hist, 0 ≤ p_fn hist ∧ p_fn hist ≤ p) :
    let C_act := p * (Real.exp (theta * (1 - r)) - 1)
    let C_lock := Real.exp (theta * B) * (1 - Real.exp (-theta * r))
    ∀ T : ℕ, ∀ hist0 : List Bool, ∀ b0 : ℝ, b0 ≤ B →
      (C_lock + C_act) * expectedLockoutCountHist p_fn B r T hist0 b0 ≤
        (T : ℝ) * C_act + (lyapV B theta b0 - 1) ∧
      (0 < T →
        expectedLockoutCountHist p_fn B r T hist0 b0 / (T : ℝ) ≤
          C_act / (C_lock + C_act) + (lyapV B theta b0 - 1) / ((T : ℝ) * (C_lock + C_act))) := by
  intro C_act C_lock
  have hdrift := thm9b_one_step_foster_lyapunov_drift B r p theta hp_pos hp_lt_r hr_lt1 hB_ge htheta_pos hM_le1
  have h1r_pos : 0 < 1 - r := by linarith
  have hC_act_pos : 0 < C_act := mul_pos hp_pos (by linarith [Real.one_lt_exp_iff.mpr (mul_pos htheta_pos h1r_pos)])
  have hC_lock_pos : 0 < C_lock :=
    mul_pos (Real.exp_pos _) (by linarith [Real.exp_lt_one_iff.mpr (show -theta * r < 0 by nlinarith)])
  have hC_sum_pos : 0 < C_lock + C_act := add_pos hC_lock_pos hC_act_pos
  have h_tree : ∀ T : ℕ, ∀ hist0 : List Bool, ∀ b0 : ℝ, b0 ≤ B →
      1 ≤ expectedLyapHist p_fn B r theta T hist0 b0 ∧
      expectedLyapHist p_fn B r theta T hist0 b0 +
        (C_lock + C_act) * expectedLockoutCountHist p_fn B r T hist0 b0 ≤
        lyapV B theta b0 + (T : ℝ) * C_act := by
    intro T
    induction T with
    | zero =>
      intro hist0 b0 hb0
      simp only [expectedLyapHist, expectedLockoutCountHist, mul_zero, add_zero, Nat.cast_zero, zero_mul]
      refine ⟨Real.one_le_exp (mul_nonneg (le_of_lt htheta_pos) (by linarith)), le_refl _⟩
    | succ k ih =>
      intro hist0 b0 hb0
      have hb_next0 : tokenBucketStep B r b0 0 ≤ B := min_le_left _ _
      have hb_next1 : tokenBucketStep B r b0 1 ≤ B := min_le_left _ _
      have ih0 := ih (false :: hist0) (tokenBucketStep B r b0 0) hb_next0
      have ih1 := ih (true :: hist0) (tokenBucketStep B r b0 1) hb_next1
      simp only [expectedLyapHist, expectedLockoutCountHist]
      split_ifs with hpos
      · have hpk := hp_fn hist0
        have hp_le1 : p_fn hist0 ≤ 1 := by linarith
        have h1mp_nn : 0 ≤ 1 - p_fn hist0 := by linarith
        have h_ge1 : 1 ≤ (1 - p_fn hist0) * expectedLyapHist p_fn B r theta k (false :: hist0) (tokenBucketStep B r b0 0) +
            p_fn hist0 * expectedLyapHist p_fn B r theta k (true :: hist0) (tokenBucketStep B r b0 1) := by
          nlinarith [ih0.1, ih1.1, h1mp_nn, hpk.1]
        have h_comb :
            (1 - p_fn hist0) * expectedLyapHist p_fn B r theta k (false :: hist0) (tokenBucketStep B r b0 0) +
              p_fn hist0 * expectedLyapHist p_fn B r theta k (true :: hist0) (tokenBucketStep B r b0 1) +
            (C_lock + C_act) *
              ((1 - p_fn hist0) * expectedLockoutCountHist p_fn B r k (false :: hist0) (tokenBucketStep B r b0 0) +
                p_fn hist0 * expectedLockoutCountHist p_fn B r k (true :: hist0) (tokenBucketStep B r b0 1)) ≤
            ((1 - p_fn hist0) * lyapV B theta (tokenBucketStep B r b0 0) +
              p_fn hist0 * lyapV B theta (tokenBucketStep B r b0 1)) + (k : ℝ) * C_act := by
          nlinarith [ih0.2, ih1.2, h1mp_nn, hpk.1]
        have h_step_act := hdrift.2.1 b0 (p_fn hist0) hpos hb0 hpk.1 hpk.2
        refine ⟨h_ge1, ?_⟩
        push_cast
        linarith
      · push Not at hpos
        have h_step_lock := hdrift.2.2 b0 hpos
        refine ⟨ih0.1, ?_⟩
        push_cast
        linarith [ih0.2, h_step_lock]
  intro T hist0 b0 hb0
  have ht := h_tree T hist0 b0 hb0
  have h_sum : (C_lock + C_act) * expectedLockoutCountHist p_fn B r T hist0 b0 ≤
      (T : ℝ) * C_act + (lyapV B theta b0 - 1) := by linarith [ht.1, ht.2]
  refine ⟨h_sum, ?_⟩
  intro hT_pos
  have hT_real : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hden : 0 < (T : ℝ) * (C_lock + C_act) := mul_pos hT_real hC_sum_pos
  have h1 : expectedLockoutCountHist p_fn B r T hist0 b0 / (T : ℝ) =
      ((C_lock + C_act) * expectedLockoutCountHist p_fn B r T hist0 b0) / ((T : ℝ) * (C_lock + C_act)) := by
    field_simp [ne_of_gt hT_real, ne_of_gt hC_sum_pos]
  rw [h1]
  have h2 : ((C_lock + C_act) * expectedLockoutCountHist p_fn B r T hist0 b0) / ((T : ℝ) * (C_lock + C_act)) ≤
      ((T : ℝ) * C_act + (lyapV B theta b0 - 1)) / ((T : ℝ) * (C_lock + C_act)) :=
    div_le_div_of_nonneg_right h_sum (le_of_lt hden)
  have h3 : ((T : ℝ) * C_act + (lyapV B theta b0 - 1)) / ((T : ℝ) * (C_lock + C_act)) =
      C_act / (C_lock + C_act) + (lyapV B theta b0 - 1) / ((T : ℝ) * (C_lock + C_act)) := by
    field_simp [ne_of_gt hT_real, ne_of_gt hC_sum_pos]
  linarith

/-- Exact finite-horizon expected lockout count on the binary branching tree with state-dependent `p_fn`. -/
noncomputable def expectedLockoutCount (p_fn : ℕ → ℝ → ℝ) (B r : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | T + 1, b =>
    if 0 < b then
      (1 - p_fn T b) * expectedLockoutCount p_fn B r T (tokenBucketStep B r b 0) +
        p_fn T b * expectedLockoutCount p_fn B r T (tokenBucketStep B r b 1)
    else
      1 + expectedLockoutCount p_fn B r T (tokenBucketStep B r b 0)

/-- Exact finite-horizon terminal expectation `E[V_theta(b_T)]` on the binary branching tree. -/
noncomputable def expectedLyap (p_fn : ℕ → ℝ → ℝ) (B r theta : ℝ) : ℕ → ℝ → ℝ
  | 0, b => lyapV B theta b
  | T + 1, b =>
    if 0 < b then
      (1 - p_fn T b) * expectedLyap p_fn B r theta T (tokenBucketStep B r b 0) +
        p_fn T b * expectedLyap p_fn B r theta T (tokenBucketStep B r b 1)
    else
      expectedLyap p_fn B r theta T (tokenBucketStep B r b 0)

private lemma expectedLockoutCount_eq_hist
    (p_fn : ℕ → ℝ → ℝ) (B r b_init : ℝ) (T0 : ℕ) :
    let p_hist : List Bool → ℝ := fun hist => p_fn (T0 - 1 - hist.length) (replayBucketHist B r b_init hist)
    ∀ T : ℕ, ∀ hist : List Bool, T + hist.length = T0 →
      expectedLockoutCount p_fn B r T (replayBucketHist B r b_init hist) =
        expectedLockoutCountHist p_hist B r T hist (replayBucketHist B r b_init hist) := by
  intro p_hist T
  induction T with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hist hlen
    have hidx : T0 - 1 - hist.length = k := by omega
    simp only [expectedLockoutCount, expectedLockoutCountHist]
    split_ifs with hpos
    · have hp_eq : p_hist hist = p_fn k (replayBucketHist B r b_init hist) := by
        dsimp only [p_hist]; rw [hidx]
      have h0 : replayBucketHist B r b_init (false :: hist) =
          tokenBucketStep B r (replayBucketHist B r b_init hist) 0 := by
        simp [replayBucketHist, hpos]
      have h1 : replayBucketHist B r b_init (true :: hist) =
          tokenBucketStep B r (replayBucketHist B r b_init hist) 1 := by
        simp [replayBucketHist, hpos]
      rw [hp_eq, ← h0, ← h1, ih (false :: hist) (by simp; omega), ih (true :: hist) (by simp; omega)]
    · have h0 : replayBucketHist B r b_init (false :: hist) =
          tokenBucketStep B r (replayBucketHist B r b_init hist) 0 := by
        simp [replayBucketHist, hpos]
      rw [← h0, ih (false :: hist) (by simp; omega)]

/--
Theorem 9b (Part 2 -- Constructive Finite-Horizon Expected Lockout Bound):
Direct specialization of `thm9b_adapted_history_expected_lockout_bound` to time-varying
bucket-Markov miss probabilities `0 <= p_fn t b <= p < r`.
Notice that at full-bucket initialization `b_0 = B`, `V_theta(B) - 1 = 0`, so the transient
vanishes identically for every `T >= 1`!
-/
theorem thm9b_finite_horizon_expected_lockout_bound
    (B r p theta : ℝ)
    (hp_pos : 0 < p)
    (hp_lt_r : p < r)
    (hr_lt1 : r < 1)
    (hB_ge : r ≤ B)
    (htheta_pos : 0 < theta)
    (hM_le1 : bernMGF p r theta ≤ 1)
    (p_fn : ℕ → ℝ → ℝ)
    (hp_fn : ∀ t b, 0 ≤ p_fn t b ∧ p_fn t b ≤ p) :
    let C_act := p * (Real.exp (theta * (1 - r)) - 1)
    let C_lock := Real.exp (theta * B) * (1 - Real.exp (-theta * r))
    ∀ T : ℕ, ∀ b0 : ℝ, b0 ≤ B →
      (C_lock + C_act) * expectedLockoutCount p_fn B r T b0 ≤
        (T : ℝ) * C_act + (lyapV B theta b0 - 1) ∧
      (0 < T →
        expectedLockoutCount p_fn B r T b0 / (T : ℝ) ≤
          C_act / (C_lock + C_act) + (lyapV B theta b0 - 1) / ((T : ℝ) * (C_lock + C_act))) := by
  intro C_act C_lock T b0 hb0
  let p_hist : List Bool → ℝ := fun hist => p_fn (T - 1 - hist.length) (replayBucketHist B r b0 hist)
  have hgen := thm9b_adapted_history_expected_lockout_bound B r p theta hp_pos hp_lt_r hr_lt1
    hB_ge htheta_pos hM_le1 p_hist (fun hist => hp_fn _ _) T [] b0 hb0
  have heq := expectedLockoutCount_eq_hist p_fn B r b0 T T [] (by simp)
  dsimp only [replayBucketHist] at heq
  rw [heq]
  exact hgen

/--
Theorem 9b (Part 3 -- Stationary Exponential Lockout Cap):
For any finite-support stationary distribution on `state i <= B` with active miss rate `p < r`,
`pi_lock <= C_act / (C_lock + C_act) <= (1 - p) / (exp(theta * B) + (1 - p))`.
-/
theorem thm9b_stationary_exponential_lockout_bound
    {ι : Type*}
    (S : Finset ι)
    (B r p theta : ℝ)
    (hp_pos : 0 < p)
    (hp_lt_r : p < r)
    (hr_lt1 : r < 1)
    (hB_ge : r ≤ B)
    (htheta_pos : 0 < theta)
    (hM_le1 : bernMGF p r theta ≤ 1)
    (w state : ι → ℝ)
    (hw_nn : ∀ i ∈ S, 0 ≤ w i)
    (hw_sum : S.sum w = 1)
    (hstate_le : ∀ i ∈ S, state i ≤ B)
    (h_stat_V :
      S.sum (fun i => w i *
        (if 0 < state i then
          (1 - p) * lyapV B theta (tokenBucketStep B r (state i) 0) +
            p * lyapV B theta (tokenBucketStep B r (state i) 1)
        else
          lyapV B theta (tokenBucketStep B r (state i) 0))) =
      S.sum (fun i => w i * lyapV B theta (state i))) :
    let C_act := p * (Real.exp (theta * (1 - r)) - 1)
    let C_lock := Real.exp (theta * B) * (1 - Real.exp (-theta * r))
    let pi_lock := S.sum (fun i => if state i ≤ 0 then w i else 0)
    pi_lock ≤ C_act / (C_lock + C_act) ∧
    pi_lock ≤ (1 - p) / (Real.exp (theta * B) + (1 - p)) := by
  intro C_act C_lock pi_lock
  have hdrift := thm9b_one_step_foster_lyapunov_drift B r p theta hp_pos hp_lt_r hr_lt1 hB_ge htheta_pos hM_le1
  have h1r_pos : 0 < 1 - r := by linarith
  have hC_act_pos : 0 < C_act := mul_pos hp_pos (by linarith [Real.one_lt_exp_iff.mpr (mul_pos htheta_pos h1r_pos)])
  have h_1mem_pos : 0 < 1 - Real.exp (-theta * r) := by
    linarith [Real.exp_lt_one_iff.mpr (show -theta * r < 0 by nlinarith)]
  have hC_lock_pos : 0 < C_lock := mul_pos (Real.exp_pos _) h_1mem_pos
  have hC_sum_pos : 0 < C_lock + C_act := add_pos hC_lock_pos hC_act_pos
  have h_pt : ∀ i ∈ S,
      w i * (if 0 < state i then
          (1 - p) * lyapV B theta (tokenBucketStep B r (state i) 0) +
            p * lyapV B theta (tokenBucketStep B r (state i) 1)
        else
          lyapV B theta (tokenBucketStep B r (state i) 0)) ≤
      w i * lyapV B theta (state i) +
        C_act * (if 0 < state i then w i else 0) -
        C_lock * (if state i ≤ 0 then w i else 0) := by
    intro i hi
    have hwi := hw_nn i hi
    by_cases hpos : 0 < state i
    · have hnotle : ¬ (state i ≤ 0) := not_le.mpr hpos
      simp only [hpos, hnotle, ↓reduceIte, mul_zero, sub_zero]
      have hd := hdrift.2.1 (state i) p hpos (hstate_le i hi) (le_of_lt hp_pos) (le_refl p)
      nlinarith
    · have hle : state i ≤ 0 := not_lt.mp hpos
      simp only [hpos, hle, ↓reduceIte, mul_zero, add_zero]
      have hd := hdrift.2.2 (state i) hle
      nlinarith
  have h_sum_le := Finset.sum_le_sum h_pt
  rw [h_stat_V, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h_sum_le
  have h_part : S.sum (fun i => if 0 < state i then w i else 0) + pi_lock = 1 := by
    dsimp only [pi_lock]
    rw [← Finset.sum_add_distrib, ← hw_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hpos : 0 < state i
    · have hnotle : ¬ (state i ≤ 0) := not_le.mpr hpos
      simp [hpos, hnotle]
    · have hle : state i ≤ 0 := not_lt.mp hpos
      simp [hpos, hle]
  have h_ineq : (C_lock + C_act) * pi_lock ≤ C_act := by
    change S.sum (fun i => w i * lyapV B theta (state i)) ≤
      (S.sum (fun x => w x * lyapV B theta (state x)) +
        C_act * S.sum (fun i => if 0 < state i then w i else 0)) - C_lock * pi_lock at h_sum_le
    have hU : S.sum (fun i => if 0 < state i then w i else 0) = 1 - pi_lock := by linarith
    rw [hU] at h_sum_le
    linarith
  have h1 : pi_lock ≤ C_act / (C_lock + C_act) := (le_div_iff₀' hC_sum_pos).mpr h_ineq
  refine ⟨h1, ?_⟩
  -- Monotonicity of `x / (C_lock + x)` for `C_act <= (1 - p) * (1 - exp(-theta * r))`
  have h_den2_pos : 0 < Real.exp (theta * B) + (1 - p) := add_pos (Real.exp_pos _) (by linarith)
  have h_cmp : C_act / (C_lock + C_act) ≤ (1 - p) / (Real.exp (theta * B) + (1 - p)) := by
    rw [div_le_div_iff₀ hC_sum_pos h_den2_pos]
    dsimp only [C_lock]
    have hle := hdrift.1
    nlinarith [Real.exp_pos (theta * B), h_1mem_pos]
  linarith

/--
Theorem 9c (Constructive KL Exponent `theta_min` and Sharp Cramer-Lundberg Root `theta*`):
For every `0 < p < r < 1`:
1. The closed-form minimizer `theta_min = log((r*(1-p))/(p*(1-r))) > 0` satisfies strict
   `bernMGF p r theta_min < 1` (exact KL divergence `exp(-D_KL(r || p))`).
2. By the Intermediate Value Theorem on `[theta_min, log(1/p)/(1-r)]`, there exists a strictly
   larger Cramer-Lundberg root `theta* > theta_min` satisfying `bernMGF p r theta* = 1`.
-/
theorem thm9c_constructive_exponent_and_lundberg_root
    (p r : ℝ)
    (hp_pos : 0 < p)
    (hp_lt_r : p < r)
    (hr_lt1 : r < 1) :
    let theta_min := Real.log ((r * (1 - p)) / (p * (1 - r)))
    0 < theta_min ∧
    bernMGF p r theta_min < 1 ∧
    ∃ theta_star : ℝ, theta_min < theta_star ∧ bernMGF p r theta_star = 1 := by
  intro theta_min
  have hr_pos : 0 < r := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have h1r_pos : 0 < 1 - r := by linarith
  set u := (r * (1 - p)) / (p * (1 - r))
  have hu_gt1 : 1 < u := by
    dsimp only [u]
    rw [one_lt_div (mul_pos hp_pos h1r_pos)]
    nlinarith
  have hu_pos : 0 < u := by linarith
  have hth_pos : 0 < theta_min := Real.log_pos hu_gt1
  -- Exact closed form `bernMGF p r theta_min = (p/r)^r * ((1-p)/(1-r))^(1-r) < 1`
  have h_exp_neg : Real.exp (-theta_min * r) = u ^ (-r) := by
    rw [show -theta_min * r = Real.log u * (-r) by dsimp only [theta_min]; ring]
    rw [← Real.rpow_def_of_pos hu_pos]
  have h_exp_pos : Real.exp (theta_min * (1 - r)) = u ^ (1 - r) := by
    rw [show theta_min * (1 - r) = Real.log u * (1 - r) by rfl]
    rw [← Real.rpow_def_of_pos hu_pos]
  have hM_eq : bernMGF p r theta_min = (p / r) ^ r * ((1 - p) / (1 - r)) ^ (1 - r) := by
    unfold bernMGF
    rw [h_exp_neg, h_exp_pos]
    have h_split : u ^ (1 - r) = u * u ^ (-r) := by
      rw [show (1 : ℝ) - r = 1 + (-r) by ring, Real.rpow_add hu_pos, Real.rpow_one]
    rw [h_split]
    have h_comb : (1 - p) * u ^ (-r) + p * (u * u ^ (-r)) = ((1 - p) + p * u) * u ^ (-r) := by ring
    have h_u_coeff : (1 - p) + p * u = (1 - p) / (1 - r) := by
      dsimp only [u]; field_simp [ne_of_gt hp_pos, ne_of_gt h1r_pos]; ring
    rw [h_comb, h_u_coeff]
    have h_uinv : u ^ (-r) = ((p / r) / ((1 - p) / (1 - r))) ^ r := by
      rw [Real.rpow_neg (le_of_lt hu_pos), ← Real.inv_rpow (le_of_lt hu_pos)]
      congr 1
      dsimp only [u]
      field_simp [ne_of_gt hp_pos, ne_of_gt hr_pos, ne_of_gt h1p_pos, ne_of_gt h1r_pos]
    rw [h_uinv, Real.div_rpow (le_of_lt (div_pos hp_pos hr_pos)) (le_of_lt (div_pos h1p_pos h1r_pos))]
    have h_base_pos : 0 < (1 - p) / (1 - r) := div_pos h1p_pos h1r_pos
    have h_rpow_split : ((1 - p) / (1 - r)) ^ (1 - r) = ((1 - p) / (1 - r)) / ((1 - p) / (1 - r)) ^ r := by
      rw [Real.rpow_sub h_base_pos, Real.rpow_one]
    rw [h_rpow_split]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos h_base_pos r)]
  have hM_lt1 : bernMGF p r theta_min < 1 := by
    rw [hM_eq]
    have hpr_pos : 0 < p / r := div_pos hp_pos hr_pos
    have hpr_ne1 : p / r ≠ 1 := ne_of_lt ((div_lt_one hr_pos).mpr hp_lt_r)
    have h1pr_pos : 0 < (1 - p) / (1 - r) := div_pos h1p_pos h1r_pos
    have h1pr_ne1 : (1 - p) / (1 - r) ≠ 1 := ne_of_gt ((one_lt_div h1r_pos).mpr (by linarith))
    have hlog1 : Real.log (p / r) < p / r - 1 := Real.log_lt_sub_one_of_pos hpr_pos hpr_ne1
    have hlog2 : Real.log ((1 - p) / (1 - r)) < (1 - p) / (1 - r) - 1 :=
      Real.log_lt_sub_one_of_pos h1pr_pos h1pr_ne1
    have hlog_prod_neg : Real.log ((p / r) ^ r * ((1 - p) / (1 - r)) ^ (1 - r)) < 0 := by
      rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hpr_pos r))
          (ne_of_gt (Real.rpow_pos_of_pos h1pr_pos (1 - r))),
          Real.log_rpow hpr_pos, Real.log_rpow h1pr_pos]
      have h_lin : r * (p / r - 1) + (1 - r) * ((1 - p) / (1 - r) - 1) = 0 := by
        field_simp [ne_of_gt hr_pos, ne_of_gt h1r_pos]; ring
      nlinarith
    have hprod_pos : 0 < (p / r) ^ r * ((1 - p) / (1 - r)) ^ (1 - r) :=
      mul_pos (Real.rpow_pos_of_pos hpr_pos r) (Real.rpow_pos_of_pos h1pr_pos (1 - r))
    have hexp_lt := Real.exp_lt_one_iff.mpr hlog_prod_neg
    rwa [Real.exp_log hprod_pos] at hexp_lt
  refine ⟨hth_pos, hM_lt1, ?_⟩
  -- IVT existence of sharp Cramer-Lundberg root `theta* in (theta_min, log(1/p)/(1-r))`
  set theta_u := Real.log (1 / p) / (1 - r)
  have h_pe_u : p * Real.exp (theta_u * (1 - r)) = 1 := by
    have hcancel : theta_u * (1 - r) = Real.log (1 / p) := div_mul_cancel₀ _ (ne_of_gt h1r_pos)
    rw [hcancel, Real.exp_log (div_pos one_pos hp_pos)]
    field_simp [ne_of_gt hp_pos]
  have h_pe_min_lt1 : p * Real.exp (theta_min * (1 - r)) < 1 := by
    have h_term_lt : p * Real.exp (theta_min * (1 - r)) < bernMGF p r theta_min := by
      unfold bernMGF
      linarith [mul_pos h1p_pos (Real.exp_pos (-theta_min * r))]
    linarith
  have hth_lt_u : theta_min < theta_u := by
    by_contra hge
    push Not at hge
    have hexp_le : Real.exp (theta_u * (1 - r)) ≤ Real.exp (theta_min * (1 - r)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hge (le_of_lt h1r_pos))
    nlinarith [h_pe_u, h_pe_min_lt1, hp_pos]
  have hM_u_gt1 : 1 < bernMGF p r theta_u := by
    unfold bernMGF
    rw [h_pe_u]
    linarith [mul_pos h1p_pos (Real.exp_pos (-theta_u * r))]
  have hcont : ContinuousOn (bernMGF p r) (Set.Icc theta_min theta_u) := by
    unfold bernMGF
    fun_prop
  have h1_mem : (1 : ℝ) ∈ Set.Icc (bernMGF p r theta_min) (bernMGF p r theta_u) :=
    ⟨le_of_lt hM_lt1, le_of_lt hM_u_gt1⟩
  obtain ⟨theta_star, hts_mem, hts_eq⟩ := intermediate_value_Icc (le_of_lt hth_lt_u) hcont h1_mem
  have hts_gt : theta_min < theta_star := by
    rcases lt_or_eq_of_le hts_mem.1 with hlt | heq
    · exact hlt
    · rw [← heq] at hts_eq; linarith
  exact ⟨theta_star, hts_gt, hts_eq⟩

/--
Theorem 9d (Dependence-Free Multi-CBF Bonferroni Headroom Bridge):
When one scalar token bucket guards any finite family `I` of simultaneous barriers with arbitrary
inter-barrier dependence, enforcing the heterogeneous Bonferroni budget sum
`sum_{i in I} p_i(t, b) <= p < r` ensures the joint union miss probability
`0 <= p_union(t, b) <= sum_{i in I} p_i(t, b)` stays inside `[0, p]`, preserving the exact
Theorem 9b finite-horizon exponential lockout bound without assuming statistical independence
across constraints (covering equal-split `p_i <= p / |I|` as a special case).
-/
theorem thm9d_multi_cbf_bonferroni_bridge
    {ι : Type*} (I : Finset ι)
    (B r p theta : ℝ)
    (hp_pos : 0 < p)
    (hp_lt_r : p < r)
    (hr_lt1 : r < 1)
    (hB_ge : r ≤ B)
    (htheta_pos : 0 < theta)
    (hM_le1 : bernMGF p r theta ≤ 1)
    (p_union : ℕ → ℝ → ℝ)
    (p_bar : ι → ℕ → ℝ → ℝ)
    (hp_u_nn : ∀ t b, 0 ≤ p_union t b)
    (hp_union_le : ∀ t b, p_union t b ≤ I.sum (fun i => p_bar i t b))
    (hp_sum_le : ∀ t b, I.sum (fun i => p_bar i t b) ≤ p) :
    let C_act := p * (Real.exp (theta * (1 - r)) - 1)
    let C_lock := Real.exp (theta * B) * (1 - Real.exp (-theta * r))
    (∀ t b, 0 ≤ p_union t b ∧ p_union t b ≤ p) ∧
    (∀ T : ℕ, ∀ b0 : ℝ, b0 ≤ B →
      (C_lock + C_act) * expectedLockoutCount p_union B r T b0 ≤
        (T : ℝ) * C_act + (lyapV B theta b0 - 1) ∧
      (0 < T →
        expectedLockoutCount p_union B r T b0 / (T : ℝ) ≤
          C_act / (C_lock + C_act) + (lyapV B theta b0 - 1) / ((T : ℝ) * (C_lock + C_act)))) := by
  have hp_fn : ∀ t b, 0 ≤ p_union t b ∧ p_union t b ≤ p :=
    fun t b => ⟨hp_u_nn t b, le_trans (hp_union_le t b) (hp_sum_le t b)⟩
  exact ⟨hp_fn, thm9b_finite_horizon_expected_lockout_bound B r p theta hp_pos hp_lt_r hr_lt1
    hB_ge htheta_pos hM_le1 p_union hp_fn⟩

end SelfBoundingACICBF
