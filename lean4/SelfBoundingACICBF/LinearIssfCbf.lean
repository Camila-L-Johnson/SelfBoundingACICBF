/-
SelfBoundingACICBF/LinearIssfCbf.lean
=====================================
Module 2 of 8: Uniform Margin-Shifted ISSf-CBF Safety via Subtraction-Free
Abel Summation (Theorem 3 + reusable suffix-envelope bridge), Discrete
Sturmian Forward Realizability & Sharpness (Theorem 4), and Formal Failure
Counterexamples for Bottom-Clamped ACI and Zero-Drift Backup (Theorem 6).
-/

import SelfBoundingACICBF.TokenBucket

namespace SelfBoundingACICBF

open Finset

/-! ## Uniform ISSf-CBF Envelope & Sturmian Definitions -/

/-- Finite-horizon Abel-summation envelope `Phi_T` (subtraction-free form valid for all `T : ℕ`). -/
noncomputable def phiFinite (gamma a_tgt beta : ℝ) (T : ℕ) : ℝ :=
  (1 - gamma) ^ T * (suffixCap a_tgt beta T : ℝ) +
    gamma * (Finset.range T).sum (fun k => (1 - gamma) ^ k * (suffixCap a_tgt beta (k + 1) : ℝ))

/-- Piecewise-linear majorant `g_M(k)` agreeing with `k` for `k <= M` and `k * a_tgt + beta` for `k > M`. -/
def pwMajorant (a_tgt beta : ℝ) (M k : ℕ) : ℝ :=
  if k ≤ M then (k : ℝ) else (k : ℝ) * a_tgt + beta

/-- Closed-form infinite-horizon upper envelope `Phi_inf^closed(gamma, a_tgt, beta, M)`. -/
noncomputable def phiInfClosed (gamma a_tgt beta : ℝ) (M : ℕ) : ℝ :=
  (1 - (1 - gamma) ^ M) / gamma - (M : ℝ) * (1 - gamma) ^ M +
    (1 - gamma) ^ M * (a_tgt * ((M : ℝ) + 1 / gamma) + beta)


/-- Natural-number partial sum `S_k = sum_{j=0}^{k-1} e(j)`. -/
def partialSumNat (e : ℕ → ℕ) (k : ℕ) : ℕ :=
  (Finset.range k).sum e

/-- Helper: reversed discrete Sturmian binary schedule `e*_t = c_{T - t} - c_{T - t - 1}` for `t < T`. -/
noncomputable def sturmianRev (a_tgt beta : ℝ) (T t : ℕ) : ℝ :=
  if t < T then ((suffixCap a_tgt beta (T - t) - suffixCap a_tgt beta (T - t - 1) : ℤ) : ℝ) else 0

/-- Telescoping potential `L(k) = g_aci * (c_k - (k - 1) * a_tgt - 1)` for `k >= 1`, `L(0) = -g_aci * (1 - a_tgt)`. -/
noncomputable def sturmianPotential (g_aci a_tgt beta : ℝ) (k : ℕ) : ℝ :=
  g_aci * ((suffixCap a_tgt beta k : ℝ) - (k : ℝ) * a_tgt - (1 - a_tgt))


/-! ## Theorem 3: Infinite-Horizon Margin-Shifted ISSf-CBF Safety via Abel Summation -/

/-- Exact subtraction-free Abel summation identity for geometrically weighted sums. -/
theorem abel_summation_geom (gamma : ℝ) (e : ℕ → ℝ) (T : ℕ) :
    (Finset.range T).sum (fun j => (1 - gamma) ^ j * e j) =
      (1 - gamma) ^ T * partialSum e T +
        gamma * (Finset.range T).sum (fun k => (1 - gamma) ^ k * partialSum e (k + 1)) := by
  induction T with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hps : partialSum e (n + 1) = partialSum e n + e n := by
      unfold partialSum
      rw [Finset.sum_range_succ]
    rw [hps]
    ring

/--
Abstract Monotone-Concave Abel Summation Combinator:
For ANY function `F : ℕ → ℝ` with `F 0 = 0`, nonnegative non-increasing discrete increments
`0 ≤ ΔF (s + 1) ≤ ΔF s` (where `ΔF s := F (s + 1) - F s`), ANY nonnegative non-increasing
weight schedule `w : ℕ → ℝ` (`0 ≤ w k`, `w (k + 1) ≤ w k`), and ANY binary sequence
`e : ℕ → ℕ` (`e j ≤ 1`):
1. Exact subtraction-free Abel identity transforming the `ΔF(S_j)`-weighted sum into a
   nonnegative-weight sum over `F(S_k)` (specializing to uniform linear Abel at `F s = s`,
   `w j = (1 - g)^j`, and nonlinear two-rate Abel at `F s = (1 - κ^s)/(1 - κ)`, `w j = (1 - g_bak)^j`).
2. Monotone envelope upper bound against ANY integer prefix cap `cap : ℕ → ℕ` (`S_k ≤ cap k`).
3. Concavity diminishing-returns consequences: tangent linearization `F s ≤ F M + (s - M) * ΔF M`
   for `M ≤ s`, and subadditivity `F (a + b) ≤ F a + F b`.
-/
theorem abel_summation_concave
    (F : ℕ → ℝ)
    (w : ℕ → ℝ)
    (e : ℕ → ℕ)
    (cap : ℕ → ℕ)
    (T : ℕ)
    (hF0 : F 0 = 0)
    (hF_mono : ∀ s : ℕ, 0 ≤ F (s + 1) - F s)
    (hF_conc : ∀ s : ℕ, F (s + 2) - F (s + 1) ≤ F (s + 1) - F s)
    (hw_nn : ∀ k : ℕ, 0 ≤ w k)
    (hw_anti : ∀ k : ℕ, w (k + 1) ≤ w k)
    (h_bin : ∀ j : ℕ, e j ≤ 1)
    (h_cap : ∀ k ≤ T, partialSumNat e k ≤ cap k) :
    ((Finset.range T).sum (fun j => w j * (F (partialSumNat e j + 1) - F (partialSumNat e j)) * (e j : ℝ)) =
      w T * F (partialSumNat e T) +
        (Finset.range T).sum (fun k => (w k - w (k + 1)) * F (partialSumNat e (k + 1)))) ∧
    ((Finset.range T).sum (fun j => w j * (F (partialSumNat e j + 1) - F (partialSumNat e j)) * (e j : ℝ)) ≤
      w T * F (cap T) +
        (Finset.range T).sum (fun k => (w k - w (k + 1)) * F (cap (k + 1)))) ∧
    (∀ s M : ℕ, M ≤ s → F s ≤ F M + ((s - M : ℕ) : ℝ) * (F (M + 1) - F M)) ∧
    (∀ a b : ℕ, F (a + b) ≤ F a + F b) := by
  have hF_step_eq : ∀ j : ℕ,
      F (partialSumNat e (j + 1)) - F (partialSumNat e j) =
        (F (partialSumNat e j + 1) - F (partialSumNat e j)) * (e j : ℝ) := by
    intro j
    have hps : partialSumNat e (j + 1) = partialSumNat e j + e j := by
      unfold partialSumNat; rw [Finset.sum_range_succ]
    rw [hps]
    have hcases : e j = 0 ∨ e j = 1 := by have := h_bin j; omega
    rcases hcases with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  have h_id : ∀ n : ℕ,
      (Finset.range n).sum (fun j => w j * (F (partialSumNat e j + 1) - F (partialSumNat e j)) * (e j : ℝ)) =
        w n * F (partialSumNat e n) +
          (Finset.range n).sum (fun k => (w k - w (k + 1)) * F (partialSumNat e (k + 1))) := by
    intro n
    induction n with
    | zero => simp [partialSumNat, hF0]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hst := hF_step_eq m
      have hrew : w m * (F (partialSumNat e m + 1) - F (partialSumNat e m)) * (e m : ℝ) =
          w m * (F (partialSumNat e (m + 1)) - F (partialSumNat e m)) := by
        rw [mul_assoc, hst]
      rw [hrew]
      ring
  have hF_le_mono : ∀ a b : ℕ, a ≤ b → F a ≤ F b := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ k ih =>
      have hstep := hF_mono (a + k)
      have hidx : a + (k + 1) = (a + k) + 1 := by omega
      rw [hidx]
      linarith [ih (by omega)]
  have h_delta_anti : ∀ a b : ℕ, a ≤ b → F (b + 1) - F b ≤ F (a + 1) - F a := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ k ih =>
      have hstep := hF_conc (a + k)
      have hidx : a + (k + 1) = (a + k) + 1 := by omega
      rw [hidx]
      linarith [ih (by omega)]
  have h_bound :
      (Finset.range T).sum (fun j => w j * (F (partialSumNat e j + 1) - F (partialSumNat e j)) * (e j : ℝ)) ≤
        w T * F (cap T) +
          (Finset.range T).sum (fun k => (w k - w (k + 1)) * F (cap (k + 1))) := by
    rw [h_id T]
    refine add_le_add ?_ ?_
    · exact mul_le_mul_of_nonneg_left (hF_le_mono _ _ (h_cap T (le_refl T))) (hw_nn T)
    · refine Finset.sum_le_sum (fun k hk => ?_)
      have hk1 : k + 1 ≤ T := Finset.mem_range.mp hk
      exact mul_le_mul_of_nonneg_left (hF_le_mono _ _ (h_cap (k + 1) hk1)) (by linarith [hw_anti k])
  have h_tangent : ∀ s M : ℕ, M ≤ s → F s ≤ F M + ((s - M : ℕ) : ℝ) * (F (M + 1) - F M) := by
    intro s M hMs
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMs
    have hsub : M + d - M = d := by omega
    rw [hsub]
    induction d with
    | zero => simp
    | succ k ih =>
      have hidx : M + (k + 1) = (M + k) + 1 := by omega
      have hda := h_delta_anti M (M + k) (by omega)
      have hih := ih (by omega) (by omega)
      rw [hidx]
      push_cast
      linarith
  have h_subadd : ∀ a b : ℕ, F (a + b) ≤ F a + F b := by
    intro a b
    induction b with
    | zero => simp [hF0]
    | succ k ih =>
      have hidx : a + (k + 1) = (a + k) + 1 := by omega
      have hda := h_delta_anti k (a + k) (by omega)
      rw [hidx]
      linarith
  exact ⟨h_id T, h_bound, h_tangent, h_subadd⟩

/-- Unrolled discrete Gronwall recurrence for Margin-Shifted ISSf-CBF with interior recharge. -/
theorem issf_cbf_unrolled_gronwall
    (gamma m_buf B_max : ℝ)
    (hgamma_le : gamma ≤ 1)
    (h err : ℕ → ℝ)
    (h_step : ∀ t, h (t + 1) ≥ (1 - gamma) * h t + gamma * m_buf - B_max * err t) :
    ∀ T : ℕ,
      h T ≥ m_buf + (1 - gamma) ^ T * (h 0 - m_buf) -
        B_max * (Finset.range T).sum (fun j => (1 - gamma) ^ j * err (T - 1 - j)) := by
  intro T
  induction T with
  | zero => simp
  | succ n ih =>
    have h1g : 0 ≤ 1 - gamma := by linarith
    have hs := h_step n
    have hsum_shift :
        (Finset.range (n + 1)).sum (fun j => (1 - gamma) ^ j * err (n - j)) =
          err n + (1 - gamma) * (Finset.range n).sum (fun j => (1 - gamma) ^ j * err (n - 1 - j)) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, one_mul, Nat.sub_zero, pow_succ']
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hsub : n - (j + 1) = n - 1 - j := by omega
      rw [hsub]
      ring
    have h_step_scaled :
        (1 - gamma) * h n ≥
          (1 - gamma) * (m_buf + (1 - gamma) ^ n * (h 0 - m_buf) -
            B_max * (Finset.range n).sum (fun j => (1 - gamma) ^ j * err (n - 1 - j))) := by
      nlinarith [ih, h1g]
    have hgoal_eq :
        (Finset.range (n + 1)).sum (fun j => (1 - gamma) ^ j * err (n + 1 - 1 - j)) =
          (Finset.range (n + 1)).sum (fun j => (1 - gamma) ^ j * err (n - j)) := by
      simp
    rw [hgoal_eq, hsum_shift]
    have h_alg :
        (1 - gamma) * (m_buf + (1 - gamma) ^ n * (h 0 - m_buf) -
          B_max * (Finset.range n).sum (fun j => (1 - gamma) ^ j * err (n - 1 - j))) +
          gamma * m_buf - B_max * err n =
        m_buf + (1 - gamma) ^ (n + 1) * (h 0 - m_buf) -
          B_max * (err n + (1 - gamma) * (Finset.range n).sum (fun j => (1 - gamma) ^ j * err (n - 1 - j))) := by
      rw [pow_succ']
      ring
    linarith [hs, h_step_scaled, h_alg]

/-- Exact finite-horizon Abel sum of the piecewise-linear majorant `pwMajorant` is bounded by `phiInfClosed`. -/
lemma pwMajorant_abel_le_phiInfClosed
    (gamma a_tgt beta : ℝ)
    (M : ℕ)
    (hg_pos : 0 < gamma)
    (hg_lt : gamma < 1)
    (ha_tgt_pos : 0 ≤ a_tgt)
    (hM_beta : (M : ℝ) * (1 - a_tgt) ≤ beta) :
    ∀ T : ℕ,
      (1 - gamma) ^ T * pwMajorant a_tgt beta M T +
        gamma * (Finset.range T).sum (fun k => (1 - gamma) ^ k * pwMajorant a_tgt beta M (k + 1)) ≤
        phiInfClosed gamma a_tgt beta M := by
  have h1g_pos : 0 < 1 - gamma := by linarith
  have h1g_nn : 0 ≤ 1 - gamma := le_of_lt h1g_pos
  -- Compute exact difference `phiInfClosed - G_M(T)` explicitly.
  let G : ℕ → ℝ := fun T =>
    (1 - gamma) ^ T * pwMajorant a_tgt beta M T +
      gamma * (Finset.range T).sum (fun k => (1 - gamma) ^ k * pwMajorant a_tgt beta M (k + 1))
  have hG_step : ∀ T, G (T + 1) - G T =
      (1 - gamma) ^ T * (pwMajorant a_tgt beta M (T + 1) - pwMajorant a_tgt beta M T) := by
    intro T
    dsimp only [G]
    rw [Finset.sum_range_succ]
    ring
  have hG_le_M : ∀ m ≤ M, G m = (1 - (1 - gamma) ^ m) / gamma := by
    intro m hm
    induction m with
    | zero => simp [G, pwMajorant]
    | succ k ih =>
      have hkM : k ≤ M := Nat.le_of_succ_le hm
      have hstep := hG_step k
      have hpw1 : pwMajorant a_tgt beta M (k + 1) = ((k + 1 : ℕ) : ℝ) := by unfold pwMajorant; simp [hm]
      have hpw0 : pwMajorant a_tgt beta M k = (k : ℝ) := by unfold pwMajorant; simp [hkM]
      rw [hpw1, hpw0] at hstep
      have hdiff : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      rw [hdiff, mul_one] at hstep
      have hg_ne : gamma ≠ 0 := ne_of_gt hg_pos
      have hG1 : G (k + 1) = G k + (1 - gamma) ^ k := by linarith
      rw [hG1, ih hkM, pow_succ]; field_simp [hg_ne]; ring
  have hG_at_M : G M = (1 - (1 - gamma) ^ M) / gamma := hG_le_M M (le_refl M)
  have hG_ge_M : ∀ r : ℕ,
      G (M + r) =
        phiInfClosed gamma a_tgt beta M -
          (1 - gamma) ^ (M + r) * (if r = 0 then
            (a_tgt * ((M : ℝ) + 1 / gamma) + beta - (M : ℝ))
          else
            a_tgt / gamma) := by
    intro r
    induction r with
    | zero =>
      simp only [Nat.add_zero, ↓reduceIte]
      rw [hG_at_M]; unfold phiInfClosed; ring
    | succ s ih =>
      have hstep := hG_step (M + s)
      have hg_ne : gamma ≠ 0 := ne_of_gt hg_pos
      cases s with
      | zero =>
        simp only [Nat.add_zero, zero_add, ↓reduceIte, Nat.succ_ne_zero] at ih hstep ⊢
        have hpw1 : pwMajorant a_tgt beta M (M + 1) = ((M + 1 : ℕ) : ℝ) * a_tgt + beta := by
          unfold pwMajorant; simp [show ¬ (M + 1 ≤ M) by omega]
        have hpw0 : pwMajorant a_tgt beta M M = (M : ℝ) := by unfold pwMajorant; simp
        rw [hpw1, hpw0, show ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 by push_cast; ring] at hstep
        rw [pow_succ]
        have h_alg :
            (1 - gamma) ^ M * (a_tgt * ((M : ℝ) + 1 / gamma) + beta - (M : ℝ)) -
              (1 - gamma) ^ M * (((M : ℝ) + 1) * a_tgt + beta - (M : ℝ)) =
            (1 - gamma) ^ M * (1 - gamma) * (a_tgt / gamma) := by
          field_simp [hg_ne]; ring
        linarith
      | succ s' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte] at ih ⊢
        have hidx : M + (s' + 1) + 1 = M + (s' + 2) := by omega
        have hpw1 : pwMajorant a_tgt beta M (M + (s' + 2)) = ((M + (s' + 2) : ℕ) : ℝ) * a_tgt + beta := by
          unfold pwMajorant; simp [show ¬ (M + (s' + 2) ≤ M) by omega]
        have hpw0 : pwMajorant a_tgt beta M (M + (s' + 1)) = ((M + (s' + 1) : ℕ) : ℝ) * a_tgt + beta := by
          unfold pwMajorant; simp [show ¬ (M + (s' + 1) ≤ M) by omega]
        rw [hidx, hpw1, hpw0] at hstep
        have hdiff : ((M + (s' + 2) : ℕ) : ℝ) * a_tgt + beta -
            (((M + (s' + 1) : ℕ) : ℝ) * a_tgt + beta) = a_tgt := by push_cast; ring
        rw [hdiff] at hstep
        rw [show (1 - gamma) ^ (M + (s' + 2)) = (1 - gamma) ^ (M + (s' + 1)) * (1 - gamma) by rw [← hidx, pow_succ]]
        have h_alg :
            (1 - gamma) ^ (M + (s' + 1)) * (a_tgt / gamma) - (1 - gamma) ^ (M + (s' + 1)) * a_tgt =
            (1 - gamma) ^ (M + (s' + 1)) * (1 - gamma) * (a_tgt / gamma) := by field_simp [hg_ne]
        linarith
  intro T
  change G T ≤ phiInfClosed gamma a_tgt beta M
  by_cases hTM : T ≤ M
  · have hpow_le : (1 - gamma) ^ M ≤ (1 - gamma) ^ T :=
      pow_le_pow_of_le_one h1g_nn (by linarith) hTM
    have h1 : G T ≤ G M := by
      rw [hG_le_M T hTM, hG_at_M]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hg_pos)
    have h0 := hG_ge_M 0
    simp only [Nat.add_zero, ↓reduceIte] at h0
    have hterm_nn : 0 ≤ (1 - gamma) ^ M * (a_tgt * ((M : ℝ) + 1 / gamma) + beta - (M : ℝ)) := by
      refine mul_nonneg (pow_nonneg h1g_nn M) ?_
      have hdiv_nn : 0 ≤ a_tgt / gamma := div_nonneg ha_tgt_pos (le_of_lt hg_pos)
      have hrew : a_tgt * ((M : ℝ) + 1 / gamma) + beta - (M : ℝ) =
          (beta - (M : ℝ) * (1 - a_tgt)) + a_tgt / gamma := by ring
      rw [hrew]; linarith
    linarith
  · push Not at hTM
    obtain ⟨r, hr⟩ : ∃ r, T = M + r := ⟨T - M, (Nat.add_sub_of_le (le_of_lt hTM)).symm⟩
    rw [hr, hG_ge_M r]
    have hr_ne : r ≠ 0 := by omega
    simp only [hr_ne, ↓reduceIte]
    have hterm_nn : 0 ≤ (1 - gamma) ^ (M + r) * (a_tgt / gamma) :=
      mul_nonneg (pow_nonneg h1g_nn _) (div_nonneg ha_tgt_pos (le_of_lt hg_pos))
    linarith

lemma suffixCap_le_pwMajorant (a_tgt beta : ℝ) (M : ℕ) (hbeta_nn : 0 ≤ beta) :
    ∀ k : ℕ, (suffixCap a_tgt beta k : ℝ) ≤ pwMajorant a_tgt beta M k := by
  intro k
  cases k with
  | zero =>
    unfold suffixCap pwMajorant
    by_cases h0 : 0 ≤ M <;> simp [h0, hbeta_nn]
  | succ m =>
    unfold suffixCap pwMajorant
    by_cases hle : m + 1 ≤ M
    · simp only [hle, ↓reduceIte]
      have hmin : min ((m + 1 : ℕ) : ℤ) (⌈((m + 1 : ℕ) : ℝ) * a_tgt + beta⌉ - 1) ≤ ((m + 1 : ℕ) : ℤ) :=
        min_le_left _ _
      exact_mod_cast hmin
    · simp only [hle, ↓reduceIte]
      have hmin : min ((m + 1 : ℕ) : ℤ) (⌈((m + 1 : ℕ) : ℝ) * a_tgt + beta⌉ - 1) ≤
          ⌈((m + 1 : ℕ) : ℝ) * a_tgt + beta⌉ - 1 := min_le_right _ _
      have hcast : ((min ((m + 1 : ℕ) : ℤ) (⌈((m + 1 : ℕ) : ℝ) * a_tgt + beta⌉ - 1) : ℤ) : ℝ) ≤
          ((⌈((m + 1 : ℕ) : ℝ) * a_tgt + beta⌉ - 1 : ℤ) : ℝ) := by exact_mod_cast hmin
      have hceil_lt : ((⌈((m + 1 : ℕ) : ℝ) * a_tgt + beta⌉ - 1 : ℤ) : ℝ) <
          ((m + 1 : ℕ) : ℝ) * a_tgt + beta := by
        rw [Int.cast_sub, Int.cast_one]
        have hlt := Int.ceil_lt_add_one (((m + 1 : ℕ) : ℝ) * a_tgt + beta)
        linarith
      linarith

/-- Shared Reversed-Prefix Suffix-Cap Reflection Helper (reused by `LinearIssfCbf` and `TwoRateIssfCbf`). -/
lemma reversed_prefix_sum_le_suffixCap
    (a_tgt beta : ℝ)
    (err : ℕ → ℕ)
    (h_suf : ∀ s k : ℕ,
      (((Finset.range k).sum (fun j => err (s + j)) : ℕ) : ℤ) ≤ suffixCap a_tgt beta k)
    (T k : ℕ) (hk : k ≤ T) :
    (((Finset.range k).sum (fun j => if j < T then err (T - 1 - j) else 0) : ℕ) : ℝ) ≤
      (suffixCap a_tgt beta k : ℝ) := by
  have h_rev_eq :
      (Finset.range k).sum (fun j => if j < T then err (T - 1 - j) else 0) =
        (Finset.range k).sum (fun j => err ((T - k) + j)) := by
    have h1 : (Finset.range k).sum (fun j => if j < T then err (T - 1 - j) else 0) =
        (Finset.range k).sum (fun j => err (T - 1 - j)) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hlt : j < T := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
      simp [hlt]
    rw [h1, ← Finset.sum_range_reflect (fun j => err ((T - k) + j)) k]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjk : j < k := Finset.mem_range.mp hj
    have hidx : T - k + (k - 1 - j) = T - 1 - j := by omega
    rw [hidx]
  rw [h_rev_eq]
  exact_mod_cast h_suf (T - k) k


/-! ## Shared Reusable Bridge & Theorem 3: Uniform Infinite-Horizon ISSf-CBF Safety -/

/--
Reusable infinite-horizon ISSf-CBF safety bridge: any binary breach sequence satisfying
an all-suffix weakly-hard envelope `suffixCap a_tgt beta k` yields `h T >= 0` for all `T : ℕ`
whenever `h 0 >= B_max * phiInfClosed` and `m_buf >= B_max * phiInfClosed`.
-/
theorem issf_cbf_safety_of_suffixCap
    (a_tgt beta gamma m_buf B_max : ℝ)
    (M : ℕ)
    (hbeta_nn : 0 ≤ beta)
    (ha_tgt_pos : 0 < a_tgt)
    (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < 1)
    (hB_nn : 0 ≤ B_max)
    (hM_beta : (M : ℝ) * (1 - a_tgt) ≤ beta)
    (h : ℕ → ℝ)
    (err : ℕ → ℕ)
    (h_suf : ∀ s k : ℕ,
      (((Finset.range k).sum (fun j => err (s + j)) : ℕ) : ℤ) ≤ suffixCap a_tgt beta k)
    (h_cbf : ∀ t, h (t + 1) ≥ (1 - gamma) * h t + gamma * m_buf - B_max * (err t : ℝ))
    (hh0 : h 0 ≥ B_max * phiInfClosed gamma a_tgt beta M)
    (hbuf : m_buf ≥ B_max * phiInfClosed gamma a_tgt beta M) :
    ∀ T : ℕ, h T ≥ 0 := by
  intro T
  have hgron := issf_cbf_unrolled_gronwall gamma m_buf B_max (le_of_lt hgamma_lt)
    h (fun t => (err t : ℝ)) h_cbf T
  have herr_bin : ∀ t, err t ≤ 1 := by
    intro t
    have h1 := h_suf t 1
    simp only [Finset.range_one, Finset.sum_singleton, Nat.add_zero] at h1
    have hcap1 : suffixCap a_tgt beta 1 ≤ 1 := by
      unfold suffixCap; exact min_le_left _ _
    omega
  let eRevNat : ℕ → ℕ := fun j => if j < T then err (T - 1 - j) else 0
  have heRev_bin : ∀ j, eRevNat j ≤ 1 := by
    intro j; dsimp only [eRevNat]; split_ifs; exact herr_bin _; omega
  let capNat : ℕ → ℕ := fun k => (suffixCap a_tgt beta k).toNat
  have hps_le_real : ∀ k ≤ T, (partialSumNat eRevNat k : ℝ) ≤ (suffixCap a_tgt beta k : ℝ) := by
    intro k hk
    exact reversed_prefix_sum_le_suffixCap a_tgt beta err h_suf T k hk
  have hcap_nonneg : ∀ k ≤ T, (0 : ℤ) ≤ suffixCap a_tgt beta k := by
    intro k hk
    have hr := hps_le_real k hk
    have hnn : (0 : ℝ) ≤ (suffixCap a_tgt beta k : ℝ) := le_trans (Nat.cast_nonneg _) hr
    exact_mod_cast hnn
  have hcap_cast : ∀ k ≤ T, (capNat k : ℝ) = (suffixCap a_tgt beta k : ℝ) := by
    intro k hk
    have hto : ((capNat k : ℕ) : ℤ) = suffixCap a_tgt beta k := Int.toNat_of_nonneg (hcap_nonneg k hk)
    exact_mod_cast hto
  have hps_le_nat : ∀ k ≤ T, partialSumNat eRevNat k ≤ capNat k := by
    intro k hk
    have hr : (partialSumNat eRevNat k : ℝ) ≤ (capNat k : ℝ) := by
      rw [hcap_cast k hk]; exact hps_le_real k hk
    exact_mod_cast hr
  have h1g_nn : 0 ≤ 1 - gamma := by linarith
  have h_conc := (abel_summation_concave
    (fun s => (s : ℝ))
    (fun k => (1 - gamma) ^ k)
    eRevNat capNat T
    (by simp)
    (fun s => by push_cast; linarith)
    (fun s => by push_cast; linarith)
    (fun k => by dsimp only; exact pow_nonneg h1g_nn k)
    (fun k => by dsimp only; rw [pow_succ]; nlinarith [pow_nonneg h1g_nn k, hgamma_pos])
    heRev_bin hps_le_nat).2.1
  have h_lhs_eq :
      (Finset.range T).sum (fun j => (1 - gamma) ^ j * (err (T - 1 - j) : ℝ)) =
        (Finset.range T).sum (fun j =>
          (1 - gamma) ^ j * (((partialSumNat eRevNat j + 1 : ℕ) : ℝ) - (partialSumNat eRevNat j : ℝ)) *
            (eRevNat j : ℝ)) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hlt : j < T := Finset.mem_range.mp hj
    have hdiff1 : ((partialSumNat eRevNat j + 1 : ℕ) : ℝ) - (partialSumNat eRevNat j : ℝ) = 1 := by
      push_cast; ring
    simp only [eRevNat, hlt, ↓reduceIte, hdiff1, mul_one]
  have h_rhs_eq :
      (1 - gamma) ^ T * (capNat T : ℝ) +
        (Finset.range T).sum (fun k => ((1 - gamma) ^ k - (1 - gamma) ^ (k + 1)) * (capNat (k + 1) : ℝ)) =
      phiFinite gamma a_tgt beta T := by
    unfold phiFinite
    rw [hcap_cast T (le_refl T), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 : k + 1 ≤ T := Finset.mem_range.mp hk
    rw [hcap_cast (k + 1) hk1, pow_succ]
    ring
  have h_abel_le :
      (Finset.range T).sum (fun j => (1 - gamma) ^ j * (err (T - 1 - j) : ℝ)) ≤
        phiFinite gamma a_tgt beta T := by
    rw [h_lhs_eq, ← h_rhs_eq]
    exact h_conc
  have h_phi_le_pw :
      phiFinite gamma a_tgt beta T ≤
        (1 - gamma) ^ T * pwMajorant a_tgt beta M T +
          gamma * (Finset.range T).sum (fun k => (1 - gamma) ^ k * pwMajorant a_tgt beta M (k + 1)) := by
    unfold phiFinite
    refine add_le_add ?_ ?_
    · exact mul_le_mul_of_nonneg_left
        (suffixCap_le_pwMajorant a_tgt beta M hbeta_nn T) (pow_nonneg h1g_nn T)
    · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hgamma_pos)
      refine Finset.sum_le_sum (fun k _ => ?_)
      exact mul_le_mul_of_nonneg_left
        (suffixCap_le_pwMajorant a_tgt beta M hbeta_nn (k + 1)) (pow_nonneg h1g_nn k)
  have h_pw_le_inf := pwMajorant_abel_le_phiInfClosed gamma a_tgt beta M
    hgamma_pos hgamma_lt (le_of_lt ha_tgt_pos) hM_beta T
  have h_sum_le_inf :
      (Finset.range T).sum (fun j => (1 - gamma) ^ j * (err (T - 1 - j) : ℝ)) ≤
        phiInfClosed gamma a_tgt beta M := by
    linarith
  have h_b_bound :
      B_max * (Finset.range T).sum (fun j => (1 - gamma) ^ j * (err (T - 1 - j) : ℝ)) ≤
        B_max * phiInfClosed gamma a_tgt beta M :=
    mul_le_mul_of_nonneg_left h_sum_le_inf hB_nn
  have hpow_le1 : (1 - gamma) ^ T ≤ 1 := pow_le_one₀ h1g_nn (by linarith)
  have hpow_nn : 0 ≤ (1 - gamma) ^ T := pow_nonneg h1g_nn T
  have h_convex :
      m_buf + (1 - gamma) ^ T * (h 0 - m_buf) ≥ B_max * phiInfClosed gamma a_tgt beta M := by
    nlinarith [hpow_le1, hpow_nn, hh0, hbuf]
  linarith

/--
Theorem 3 (Infinite-Horizon Margin-Shifted ISSf-CBF Safety via Multi-Scale Abel Summation):
Requires explicit interior-recharge backup invariance (`h(t+1) >= (1-gamma)*h(t) + gamma*m_buf`
on BOTH covered active ticks and backup ticks; see Theorem 6b for why zero-drift backup fails).
Whenever `h 0 >= m_buf` and `m_buf >= B_max * phiInfClosed gamma a_tgt beta M`,
safety `h T >= 0` holds for ALL `T : ℕ` (infinite horizon) under arbitrary non-exchangeable shifts.
-/
theorem thm3_infinite_horizon_issf_cbf_safety
    (a_max g_aci a_tgt gamma m_buf B_max : ℝ)
    (M : ℕ)
    (ha_max : 0 < a_max)
    (hg_aci : 0 < g_aci)
    (ha_tgt_pos : 0 < a_tgt)
    (ha_tgt_lt : a_tgt < 1)
    (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < 1)
    (hB_nn : 0 ≤ B_max)
    (hM_beta : (M : ℝ) * (1 - a_tgt) ≤ a_max / g_aci + 1 - a_tgt)
    (a h : ℕ → ℝ)
    (err : ℕ → ℕ)
    (ha0_lo : -g_aci * (1 - a_tgt) < a 0)
    (ha0_hi : a 0 ≤ a_max)
    (h_bin : ∀ t, err t ≤ 1)
    (h_lock : ∀ t, a t ≤ 0 → err t = 0)
    (h_aci : ∀ t, a (t + 1) = sbAciStep a_max g_aci a_tgt (a t) (err t : ℝ))
    (h_cbf : ∀ t, h (t + 1) ≥ (1 - gamma) * h t + gamma * m_buf - B_max * (err t : ℝ))
    (hh0 : h 0 ≥ m_buf)
    (hbuf : m_buf ≥ B_max * phiInfClosed gamma a_tgt (a_max / g_aci + 1 - a_tgt) M) :
    ∀ T : ℕ, h T ≥ 0 := by
  have hbeta_nn : 0 ≤ a_max / g_aci + 1 - a_tgt := by
    have : 0 < a_max / g_aci := div_pos ha_max hg_aci; linarith
  have hsuf := thm2_all_suffix_breach_envelope a_max g_aci a_tgt hg_aci ha_tgt_pos
    a err ha0_lo ha0_hi h_bin h_lock h_aci
  exact issf_cbf_safety_of_suffixCap a_tgt (a_max / g_aci + 1 - a_tgt) gamma m_buf B_max M
    hbeta_nn ha_tgt_pos hgamma_pos hgamma_lt hB_nn hM_beta h err hsuf h_cbf
    (le_trans hbuf hh0) hbuf


/-! ## Theorem 4: Discrete Sturmian Forward Realizability & Exact Sharpness -/

lemma suffixCap_step_01 (a_tgt beta : ℝ) (ha_pos : 0 < a_tgt) (ha_lt : a_tgt < 1)
    (h_beta_gt : 1 - a_tgt < beta) (k : ℕ) :
    suffixCap a_tgt beta (k + 1) - suffixCap a_tgt beta k = 0 ∨
    suffixCap a_tgt beta (k + 1) - suffixCap a_tgt beta k = 1 := by
  cases k with
  | zero =>
    simp only [suffixCap, sub_zero]
    have h1 : (1 : ℝ) < ((0 + 1 : ℕ) : ℝ) * a_tgt + beta := by push_cast; linarith
    have hceil : (2 : ℤ) ≤ ⌈((0 + 1 : ℕ) : ℝ) * a_tgt + beta⌉ := by
      have : (1 : ℤ) < ⌈((0 + 1 : ℕ) : ℝ) * a_tgt + beta⌉ := Int.lt_ceil.mpr (by exact_mod_cast h1)
      omega
    right; omega
  | succ m =>
    simp only [suffixCap]
    set x := ((m + 1 : ℕ) : ℝ) * a_tgt + beta
    set y := ((m + 1 + 1 : ℕ) : ℝ) * a_tgt + beta
    have hxy_le : x ≤ y := by
      dsimp only [x, y]; push_cast; linarith
    have hxy_lt : y < x + 1 := by
      dsimp only [x, y]; push_cast; linarith
    have hc_le : ⌈x⌉ ≤ ⌈y⌉ := Int.ceil_mono hxy_le
    have hc_ub : ⌈y⌉ ≤ ⌈x⌉ + 1 := by
      have h1 : y ≤ (⌈x⌉ : ℝ) + 1 := by linarith [Int.le_ceil x]
      exact Int.ceil_le.mpr (by exact_mod_cast h1)
    omega

/--
Theorem 4a (Sufficient Condition for Forward Realizability & Exact Sharpness of Sturmian Schedule):
Whenever `a_max >= g_aci * a_tgt` (sufficient condition; see `thm4_unit_fraction_not_necessary_witness`
for why `iff` fails on unit fractions), starting from `a 0 = a_max`, the reversed discrete Sturmian
schedule `e*_t = c_{T - t} - c_{T - t - 1} in {0, 1}` is strictly forward-realizable by
Self-Bounding ACI (`e*_t = 1 -> a t > 0`) and achieves exact equality in Theorem 3's Abel bound.
-/
theorem thm4_sturmian_forward_realizability_and_sharpness
    (a_max g_aci a_tgt gamma : ℝ)
    (T : ℕ)
    (ha_max : 0 < a_max)
    (hg : 0 < g_aci)
    (ha_tgt_pos : 0 < a_tgt)
    (ha_tgt_lt : a_tgt < 1)
    (h_suff : g_aci * a_tgt ≤ a_max)
    (a : ℕ → ℝ)
    (ha0 : a 0 = a_max)
    (h_step : ∀ t, a (t + 1) =
      sbAciStep a_max g_aci a_tgt (a t) (sturmianRev a_tgt (a_max / g_aci + 1 - a_tgt) T t)) :
    let beta := a_max / g_aci + 1 - a_tgt
    (∀ t < T, sturmianRev a_tgt beta T t = 0 ∨ sturmianRev a_tgt beta T t = 1) ∧
    (∀ t < T, sturmianRev a_tgt beta T t = 1 → 0 < a t) ∧
    ((Finset.range T).sum (fun j => (1 - gamma) ^ j * sturmianRev a_tgt beta T (T - 1 - j)) =
      phiFinite gamma a_tgt beta T) := by
  set beta := a_max / g_aci + 1 - a_tgt
  have h_beta_gt : 1 - a_tgt < beta := by
    have : 0 < a_max / g_aci := div_pos ha_max hg
    linarith
  have h_beta_ge1 : 1 ≤ beta := by
    have hdiv : a_tgt ≤ a_max / g_aci := (le_div_iff₀ hg).mpr (by linarith)
    linarith
  -- Step 1: Potential strictly below `a_max` for all `k`
  have hL_lt : ∀ k : ℕ, sturmianPotential g_aci a_tgt beta k < a_max := by
    intro k
    unfold sturmianPotential
    cases k with
    | zero =>
      simp only [suffixCap, Int.cast_zero, Nat.cast_zero, zero_mul, sub_zero]
      nlinarith
    | succ m =>
      have hmin : suffixCap a_tgt beta (m + 1) ≤ ⌈((m + 1 : ℕ) : ℝ) * a_tgt + beta⌉ - 1 := by
        unfold suffixCap; exact min_le_right _ _
      have hcast : (suffixCap a_tgt beta (m + 1) : ℝ) ≤
          ((⌈((m + 1 : ℕ) : ℝ) * a_tgt + beta⌉ - 1 : ℤ) : ℝ) := by exact_mod_cast hmin
      have hlt : ((⌈((m + 1 : ℕ) : ℝ) * a_tgt + beta⌉ - 1 : ℤ) : ℝ) <
          ((m + 1 : ℕ) : ℝ) * a_tgt + beta := by
        rw [Int.cast_sub, Int.cast_one]
        linarith [Int.ceil_lt_add_one (((m + 1 : ℕ) : ℝ) * a_tgt + beta)]
      have hmul : g_aci * (a_max / g_aci) = a_max := mul_div_cancel₀ a_max (ne_of_gt hg)
      nlinarith
  -- Step 2: Telescoping lower invariant `sturmianPotential g_aci a_tgt beta (T - t) < a t` for all `t <= T`
  have h_pot_inv : ∀ t ≤ T, sturmianPotential g_aci a_tgt beta (T - t) < a t := by
    intro t ht
    induction t with
    | zero =>
      simp only [Nat.sub_zero, ha0]
      exact hL_lt T
    | succ n ih =>
      have hnT : n < T := Nat.lt_of_succ_le ht
      have h_prev := ih (le_of_lt hnT)
      rw [h_step n]
      unfold sbAciStep
      refine lt_min (hL_lt (T - (n + 1))) ?_
      have he_eq : sturmianRev a_tgt beta T n =
          ((suffixCap a_tgt beta (T - n) : ℝ) - (suffixCap a_tgt beta (T - (n + 1)) : ℝ)) := by
        unfold sturmianRev
        have hsub : T - n - 1 = T - (n + 1) := by omega
        simp [hnT, hsub]
      rw [he_eq]
      have hnat : ((T - n : ℕ) : ℝ) = ((T - (n + 1) : ℕ) : ℝ) + 1 := by
        have : T - n = T - (n + 1) + 1 := by omega
        rw [this]; push_cast; ring
      unfold sturmianPotential at h_prev ⊢
      rw [hnat] at h_prev
      nlinarith
  refine ⟨?_, ?_, ?_⟩
  · -- Binary `{0, 1}` property
    intro t ht
    unfold sturmianRev
    simp only [ht, ↓reduceIte]
    have hk : T - t = (T - t - 1) + 1 := by omega
    rw [hk]
    rcases suffixCap_step_01 a_tgt beta ha_tgt_pos ha_tgt_lt h_beta_gt (T - t - 1) with h0 | h1
    · left; exact_mod_cast h0
    · right; exact_mod_cast h1
  · -- Strict admissibility `e*_t = 1 -> a t > 0`
    intro t ht he1
    have h_inv := h_pot_inv t (le_of_lt ht)
    have hL_nn : 0 ≤ sturmianPotential g_aci a_tgt beta (T - t) := by
      unfold sturmianPotential
      refine mul_nonneg (le_of_lt hg) ?_
      set k := T - t - 1
      have hk_eq : T - t = k + 1 := by omega
      have hstep1 : suffixCap a_tgt beta (k + 1) = suffixCap a_tgt beta k + 1 := by
        unfold sturmianRev at he1
        simp only [ht, ↓reduceIte] at he1
        have h1_int : suffixCap a_tgt beta (T - t) - suffixCap a_tgt beta (T - t - 1) = 1 := by
          exact_mod_cast he1
        rw [hk_eq] at h1_int
        change suffixCap a_tgt beta (k + 1) - suffixCap a_tgt beta k = 1 at h1_int
        omega
      rw [hk_eq, hstep1]
      have hcast_k : ((k + 1 : ℕ) : ℝ) * a_tgt + (1 - a_tgt) = (k : ℝ) * a_tgt + 1 := by
        push_cast; ring
      have h_ck_lb : (k : ℝ) * a_tgt ≤ (suffixCap a_tgt beta k : ℝ) := by
        cases k with
        | zero => simp [suffixCap]
        | succ m =>
          simp only [suffixCap]
          rcases min_cases ((m + 1 : ℕ) : ℤ) (⌈((m + 1 : ℕ) : ℝ) * a_tgt + beta⌉ - 1) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · rw [hmin]; push_cast; nlinarith
          · rw [hmin]
            have hceil : ((m + 1 : ℕ) : ℝ) * a_tgt + beta ≤ (⌈((m + 1 : ℕ) : ℝ) * a_tgt + beta⌉ : ℝ) :=
              Int.le_ceil _
            rw [Int.cast_sub, Int.cast_one]
            linarith
      push_cast
      linarith
    linarith
  · -- Exact equality in Abel summation bound `= phiFinite`
    let eR : ℕ → ℝ := fun j => sturmianRev a_tgt beta T (T - 1 - j)
    have hps_exact : ∀ k ≤ T, partialSum eR k = (suffixCap a_tgt beta k : ℝ) := by
      intro k hk
      induction k with
      | zero => simp [partialSum, suffixCap]
      | succ m ih =>
        unfold partialSum
        rw [Finset.sum_range_succ]
        have hmT : m < T := Nat.lt_of_succ_le hk
        have hih := ih (le_of_lt hmT)
        change partialSum eR m + eR m = (suffixCap a_tgt beta (m + 1) : ℝ)
        rw [hih]
        dsimp only [eR]
        unfold sturmianRev
        have hidx_lt : T - 1 - m < T := by omega
        have hsub1 : T - (T - 1 - m) = m + 1 := by omega
        have hsub2 : T - (T - 1 - m) - 1 = m := by omega
        simp only [hidx_lt, ↓reduceIte]
        rw [hsub2, hsub1, Int.cast_sub]
        ring
    rw [abel_summation_geom gamma eR T]
    unfold phiFinite
    rw [hps_exact T (le_refl T)]
    congr 1
    congr 1
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 : k + 1 ≤ T := Finset.mem_range.mp hk
    rw [hps_exact (k + 1) hk1]

/--
Theorem 4b (All-Horizon Non-Necessity Witness for `a_max >= g_aci * a_tgt`):
Demonstrates that `g_aci * a_tgt <= a_max` is sufficient (`if`), not necessary (`iff`),
across EVERY finite horizon `T : ℕ`: for unit fraction `a_tgt = 1/20, g_aci = 1, a_max = 1/100 < 1/20`
(`beta = 96/100`), the reversed discrete Sturmian schedule `sturmianRev (1/20) (96/100) T`
is causally forward-realizable (`sturmianRev ... t = 1 -> 0 < a t`) for ALL `T : ℕ` and `t < T`.
-/
theorem thm4_unit_fraction_not_necessary_witness :
    let a_tgt : ℝ := 1 / 20
    let g_aci : ℝ := 1
    let a_max : ℝ := 1 / 100
    let beta : ℝ := a_max / g_aci + 1 - a_tgt
    a_max < g_aci * a_tgt ∧
    ∀ T : ℕ, ∀ a : ℕ → ℝ,
      a 0 = a_max →
      (∀ t, a (t + 1) = sbAciStep a_max g_aci a_tgt (a t) (sturmianRev a_tgt beta T t)) →
      ∀ t < T, sturmianRev a_tgt beta T t = 1 → 0 < a t := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  have hbeta_eq : (1 / 100 : ℝ) / 1 + 1 - 1 / 20 = 96 / 100 := by norm_num
  rw [hbeta_eq]
  have hcap_formula : ∀ k : ℕ, 1 ≤ k →
      suffixCap (1 / 20 : ℝ) (96 / 100 : ℝ) k = (((k - 1) / 20 + 1 : ℕ) : ℤ) := by
    intro k hk
    cases k with
    | zero => omega
    | succ m =>
      dsimp only [suffixCap]
      have hceil : ⌈((m + 1 : ℕ) : ℝ) * (1 / 20 : ℝ) + (96 / 100 : ℝ)⌉ =
          (((m / 20 + 2 : ℕ) : ℤ)) := by
        rw [Int.ceil_eq_iff]
        have hdiv : m = 20 * (m / 20) + m % 20 := (Nat.div_add_mod m 20).symm
        have hmod : m % 20 < 20 := Nat.mod_lt m (by norm_num)
        have hdiv_r : (m : ℝ) = 20 * ((m / 20 : ℕ) : ℝ) + ((m % 20 : ℕ) : ℝ) := by exact_mod_cast hdiv
        have hmod_lo : (0 : ℝ) ≤ ((m % 20 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hmod_hi : ((m % 20 : ℕ) : ℝ) ≤ 19 := by exact_mod_cast Nat.le_of_lt_succ hmod
        have hcast_lhs : ((((m / 20 + 2 : ℕ) : ℤ)) : ℝ) = ((m / 20 : ℕ) : ℝ) + 2 := by
          push_cast; rfl
        have hcast_m1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
        rw [hcast_lhs, hcast_m1]
        constructor <;> linarith
      rw [hceil]
      have hmin : ((m / 20 + 1 : ℕ) : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by omega
      have hsub : (((m / 20 + 2 : ℕ) : ℤ)) - 1 = ((m / 20 + 1 : ℕ) : ℤ) := by omega
      rw [hsub, min_eq_right hmin]
      simp
  have hsturm_iff : ∀ T t : ℕ, t < T →
      sturmianRev (1 / 20 : ℝ) (96 / 100 : ℝ) T t =
        if (T - t) % 20 = 1 then (1 : ℝ) else 0 := by
    intro T t ht
    unfold sturmianRev
    rw [if_pos ht]
    have h1 := hcap_formula (T - t) (by omega)
    by_cases hlast : T - t = 1
    · have h0 : T - t - 1 = 0 := by omega
      rw [h1, h0, hlast]; simp [suffixCap]
    · have h2 := hcap_formula (T - t - 1) (by omega)
      rw [h1, h2]
      have hdiff_z :
          (((T - t - 1) / 20 + 1 : ℕ) : ℤ) - (((T - t - 1 - 1) / 20 + 1 : ℕ) : ℤ) =
            if (T - t) % 20 = 1 then (1 : ℤ) else 0 := by
        have hge2 : 2 ≤ T - t := by omega
        split_ifs <;> omega
      rw [hdiff_z]
      split_ifs <;> norm_num
  intro T a ha0 hstep
  have hinv : ∀ t ≤ T, (1 / 100 : ℝ) - ((((T - t + 19) % 20 : ℕ) : ℝ)) * (1 / 20 : ℝ) ≤ a t := by
    intro t ht
    induction t with
    | zero =>
      rw [ha0]
      have hnn : (0 : ℝ) ≤ ((((T - 0 + 19) % 20 : ℕ) : ℝ)) * (1 / 20 : ℝ) := by positivity
      linarith
    | succ k ih =>
      have hk_lt : k < T := by omega
      have ihk := ih (by omega)
      rw [hstep k, hsturm_iff T k hk_lt]
      unfold sbAciStep
      split_ifs with hmod
      · have hm0 : (T - k + 19) % 20 = 0 := by omega
        have hm1 : (T - (k + 1) + 19) % 20 = 19 := by omega
        rw [hm0] at ihk; rw [hm1]
        simp only [Nat.cast_zero, zero_mul, sub_zero] at ihk
        refine le_min (by norm_num) ?_
        push_cast; linarith
      · have hm_pos : 1 ≤ (T - k + 19) % 20 := by omega
        have hm_next : (T - (k + 1) + 19) % 20 + 1 = (T - k + 19) % 20 := by omega
        have hm_next_r : (((T - (k + 1) + 19) % 20 : ℕ) : ℝ) + 1 =
            (((T - k + 19) % 20 : ℕ) : ℝ) := by exact_mod_cast hm_next
        refine le_min ?_ ?_
        · have hnn : (0 : ℝ) ≤ ((((T - (k + 1) + 19) % 20 : ℕ) : ℝ)) * (1 / 20 : ℝ) := by positivity
          linarith
        · linarith
  intro t ht he1
  rw [hsturm_iff T t ht] at he1
  have hmod : (T - t) % 20 = 1 := by
    by_contra hne; rw [if_neg hne] at he1; norm_num at he1
  have hm0 : (T - t + 19) % 20 = 0 := by omega
  have hge := hinv t (le_of_lt ht)
  rw [hm0] at hge
  simp only [Nat.cast_zero, zero_mul, sub_zero] at hge
  linarith

/--
Theorem 4c (Non-Unit-Fraction Sturmian Failure Witness):
Shows why Theorem 4b's all-horizon witness is genuinely non-trivial: non-unit `a_tgt = 2/5,
g_aci = 1, a_max = 1/10 < g_aci * a_tgt` (`beta = 7/10`) passes the trivial `T = 1` check
(`suffixCap = 1`) yet violates causal lockout admissibility at horizon `T = 6, t = 2`
(`a 2 = -1/10 <= 0` while `sturmianRev (2/5) (7/10) 6 2 = 1`).
-/
theorem thm4_non_unit_fraction_fails_sturmian_witness :
    let a_tgt : ℝ := 2 / 5
    let g_aci : ℝ := 1
    let a_max : ℝ := 1 / 10
    let beta : ℝ := a_max / g_aci + 1 - a_tgt
    let a0 : ℝ := a_max
    let a1 : ℝ := sbAciStep a_max g_aci a_tgt a0 (sturmianRev a_tgt beta 6 0)
    let a2 : ℝ := sbAciStep a_max g_aci a_tgt a1 (sturmianRev a_tgt beta 6 1)
    a_max < g_aci * a_tgt ∧
    suffixCap a_tgt beta 1 = 1 ∧
    sturmianRev a_tgt beta 6 2 = 1 ∧
    a2 = -1 / 10 ∧ a2 ≤ 0 := by
  dsimp only
  have hbeta : (1 / 10 : ℝ) / 1 + 1 - 2 / 5 = 7 / 10 := by norm_num
  rw [hbeta]
  have hc1 : suffixCap (2 / 5 : ℝ) (7 / 10 : ℝ) 1 = 1 := by
    dsimp only [suffixCap]
    have hval : ((0 + 1 : ℕ) : ℝ) * (2 / 5 : ℝ) + (7 / 10 : ℝ) = 11 / 10 := by norm_num
    rw [hval, show ⌈(11 / 10 : ℝ)⌉ = 2 by rw [Int.ceil_eq_iff]; norm_num]; norm_num
  have hc3 : suffixCap (2 / 5 : ℝ) (7 / 10 : ℝ) 3 = 1 := by
    dsimp only [suffixCap]
    have hval : ((2 + 1 : ℕ) : ℝ) * (2 / 5 : ℝ) + (7 / 10 : ℝ) = 19 / 10 := by norm_num
    rw [hval, show ⌈(19 / 10 : ℝ)⌉ = 2 by rw [Int.ceil_eq_iff]; norm_num]; norm_num
  have hc4 : suffixCap (2 / 5 : ℝ) (7 / 10 : ℝ) 4 = 2 := by
    dsimp only [suffixCap]
    have hval : ((3 + 1 : ℕ) : ℝ) * (2 / 5 : ℝ) + (7 / 10 : ℝ) = 23 / 10 := by norm_num
    rw [hval, show ⌈(23 / 10 : ℝ)⌉ = 3 by rw [Int.ceil_eq_iff]; norm_num]; norm_num
  have hc5 : suffixCap (2 / 5 : ℝ) (7 / 10 : ℝ) 5 = 2 := by
    dsimp only [suffixCap]
    have hval : ((4 + 1 : ℕ) : ℝ) * (2 / 5 : ℝ) + (7 / 10 : ℝ) = 27 / 10 := by norm_num
    rw [hval, show ⌈(27 / 10 : ℝ)⌉ = 3 by rw [Int.ceil_eq_iff]; norm_num]; norm_num
  have hc6 : suffixCap (2 / 5 : ℝ) (7 / 10 : ℝ) 6 = 3 := by
    dsimp only [suffixCap]
    have hval : ((5 + 1 : ℕ) : ℝ) * (2 / 5 : ℝ) + (7 / 10 : ℝ) = 31 / 10 := by norm_num
    rw [hval, show ⌈(31 / 10 : ℝ)⌉ = 4 by rw [Int.ceil_eq_iff]; norm_num]; norm_num
  have hs0 : sturmianRev (2 / 5 : ℝ) (7 / 10 : ℝ) 6 0 = 1 := by
    unfold sturmianRev; simp [hc6, hc5]
  have hs1 : sturmianRev (2 / 5 : ℝ) (7 / 10 : ℝ) 6 1 = 0 := by
    unfold sturmianRev; simp [hc5, hc4]
  have hs2 : sturmianRev (2 / 5 : ℝ) (7 / 10 : ℝ) 6 2 = 1 := by
    unfold sturmianRev; simp [hc4, hc3]
  rw [hs0, hs1, hs2]
  refine ⟨by norm_num, hc1, rfl, ?_, ?_⟩ <;> (unfold sbAciStep; norm_num)


/-! ## Theorem 6: Formal Failure Counterexamples (Clamped ACI & Zero-Drift Backup) -/

/--
Shared Barrier Crash Lemma:
In any non-trivial barrier regime `gamma * m_buf < B_max` (`0 < gamma < 1`), persistent active
shocks `h (t+1) = (1 - gamma) * h t + gamma * m_buf - B_max` drive `h T < 0` in finite time
from EVERY initial barrier value `h 0 = h0`.
-/
theorem persistent_shock_breaks_horizon_safety
    (gamma m_buf B_max h0 : ℝ)
    (hgamma_pos : 0 < gamma)
    (h_nontriv : gamma * m_buf < B_max)
    (h : ℕ → ℝ)
    (hh0 : h 0 = h0)
    (h_step : ∀ t, h (t + 1) = (1 - gamma) * h t + gamma * m_buf - B_max) :
    ∃ T : ℕ, h T < 0 := by
  have h1g_lt1 : 1 - gamma < 1 := by linarith
  have h_closed : ∀ T : ℕ, h T = (m_buf - B_max / gamma) + (1 - gamma) ^ T * (h0 - (m_buf - B_max / gamma)) := by
    intro T
    induction T with
    | zero => simp [hh0]
    | succ k ih =>
      rw [h_step k, ih, pow_succ']
      have hg_ne : gamma ≠ 0 := ne_of_gt hgamma_pos
      field_simp [hg_ne]
      ring
  set L := m_buf - B_max / gamma
  have hL_neg : L < 0 := by
    dsimp only [L]
    have hlt : m_buf < B_max / gamma := (lt_div_iff₀ hgamma_pos).mpr (by linarith)
    linarith
  by_cases hdiff : h0 - L ≤ 0
  · refine ⟨0, ?_⟩
    rw [h_closed 0]; simp; linarith
  · push Not at hdiff
    have heps : 0 < (-L) / (h0 - L) := div_pos (by linarith) hdiff
    obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one heps h1g_lt1
    refine ⟨T, ?_⟩
    rw [h_closed T]
    have hmul : (1 - gamma) ^ T * (h0 - L) < -L := (lt_div_iff₀ hdiff).mp hT
    linarith

/--
Theorem 6a (Bottom-Clamped ACI Breaks Infinite-Horizon ISSf-CBF Safety):
For any bottom clamp `a_min > 0` (`a_min <= a_max`) and any non-trivial barrier regime
`gamma * m_buf < B_max` (`0 < gamma < 1`), standard two-sided clamped ACI
`a (t+1) = min a_max (max a_min (a t + g_aci * (a_tgt - err t)))` satisfies `a t >= a_min > 0`
for all `t : ℕ`, so it can never enter lockout (`a t <= 0`); an adversary firing `err t = 1`
whenever `a t > 0` therefore sustains persistent active shocks and drives `h T < 0` in finite time.
-/
theorem thm6_clamped_aci_breaks_horizon_safety
    (a_min a_max g_aci a_tgt gamma m_buf B_max h0 : ℝ)
    (ha_min_pos : 0 < a_min)
    (ha_min_le : a_min ≤ a_max)
    (hgamma_pos : 0 < gamma)
    (h_nontriv : gamma * m_buf < B_max)
    (a h : ℕ → ℝ)
    (err : ℕ → ℕ)
    (ha0 : a_min ≤ a 0)
    (h_aci : ∀ t, a (t + 1) = min a_max (max a_min (a t + g_aci * (a_tgt - (err t : ℝ)))))
    (h_adv : ∀ t, err t = if 0 < a t then 1 else 0)
    (hh0 : h 0 = h0)
    (h_step : ∀ t, h (t + 1) = (1 - gamma) * h t + gamma * m_buf - B_max * (err t : ℝ)) :
    (∀ t : ℕ, a_min ≤ a t ∧ 0 < a t ∧ err t = 1) ∧ (∃ T : ℕ, h T < 0) := by
  have ha_ge : ∀ t : ℕ, a_min ≤ a t := by
    intro t
    induction t with
    | zero => exact ha0
    | succ k _ =>
      rw [h_aci k]
      exact le_min ha_min_le (le_max_left _ _)
  have hall : ∀ t : ℕ, a_min ≤ a t ∧ 0 < a t ∧ err t = 1 := by
    intro t
    have hge := ha_ge t
    have hpos : 0 < a t := lt_of_lt_of_le ha_min_pos hge
    have he1 : err t = 1 := by rw [h_adv t, if_pos hpos]
    exact ⟨hge, hpos, he1⟩
  have h_step1 : ∀ t, h (t + 1) = (1 - gamma) * h t + gamma * m_buf - B_max := by
    intro t
    have he1 := (hall t).2.2
    rw [h_step t, he1]
    push_cast; ring
  exact ⟨hall, persistent_shock_breaks_horizon_safety gamma m_buf B_max h0 hgamma_pos h_nontriv h hh0 h_step1⟩

section
open scoped Classical

/--
Theorem 6b (Zero-Drift Physical Backup Counterexample, Paired with Certified Full-Recharge Margin):
On the baseline quadrotor parameters (`gamma = 1/5, a_tgt = 1/20, a_max = g_aci = 1/25,
B_max = 1, m_buf = 2`), Theorem 3 certifies `phiInfClosed = 249/125 = 1.992 <= 2 = m_buf`
(so full interior recharge is infinite-horizon safe for ALL `T : ℕ`). Yet under a zero-drift
physical backup (`h_{t+1} = h_t` on locked ticks), a causally realized 22-tick `sbAciStep`
schedule (2 active shocks, 19 locked ticks with `a_t <= 0`, and 1 active shock at `t = 21`
where `a_21 = 1/500 > 0`) stays positive after 2 shocks (`h_2 = 1/5 > 0`) and crashes strictly
negative at tick 22 (`h_22 = -11/25 < 0`).
-/
theorem thm6_zero_drift_backup_breaks_safety :
    let gamma : ℝ := 1 / 5
    let a_tgt : ℝ := 1 / 20
    let a_max : ℝ := 1 / 25
    let g_aci : ℝ := 1 / 25
    let m_buf : ℝ := 2
    let beta : ℝ := a_max / g_aci + 1 - a_tgt
    let err : ℕ → ℕ := fun t => if t = 0 ∨ t = 1 ∨ t = 21 then 1 else 0
    let a : ℕ → ℝ := Nat.rec a_max (fun t prev => sbAciStep a_max g_aci a_tgt prev (err t : ℝ))
    let h : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) m_buf (fun t prev =>
      @ite ℝ (a t ≤ (0 : ℝ)) (Classical.propDecidable _) prev
        ((1 - gamma) * prev + gamma * m_buf - (err t : ℝ)))
    phiInfClosed gamma a_tgt beta 2 ≤ m_buf ∧
    (∀ t < 22, a t ≤ 0 → err t = 0) ∧
    (∀ t, 2 ≤ t → t ≤ 20 → a t ≤ 0) ∧
    a 21 = 1 / 500 ∧
    (h 2 = 1 / 5 ∧ 0 < h 2) ∧
    (h 21 = 1 / 5 ∧ h 22 = -11 / 25 ∧ h 22 < 0) := by
  dsimp only
  have hphi : phiInfClosed (1 / 5 : ℝ) (1 / 20 : ℝ) ((1 / 25 : ℝ) / (1 / 25) + 1 - 1 / 20) 2 ≤ 2 := by
    unfold phiInfClosed; norm_num
  set err : ℕ → ℕ := fun t => if t = 0 ∨ t = 1 ∨ t = 21 then 1 else 0
  set a : ℕ → ℝ := Nat.rec (1 / 25 : ℝ)
    (fun t prev => sbAciStep (1 / 25 : ℝ) (1 / 25 : ℝ) (1 / 20 : ℝ) prev (err t : ℝ))
  set h : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) (2 : ℝ) (fun t prev =>
    @ite ℝ (a t ≤ (0 : ℝ)) (Classical.propDecidable _) prev
      ((1 - (1 / 5 : ℝ)) * prev + (1 / 5 : ℝ) * 2 - (err t : ℝ)))
  have ha_step : ∀ t, a (t + 1) = sbAciStep (1 / 25 : ℝ) (1 / 25 : ℝ) (1 / 20 : ℝ) (a t) (err t : ℝ) :=
    fun _ => rfl
  have hh_step : ∀ t, h (t + 1) =
      @ite ℝ (a t ≤ (0 : ℝ)) (Classical.propDecidable _) (h t)
        ((1 - (1 / 5 : ℝ)) * h t + (1 / 5 : ℝ) * 2 - (err t : ℝ)) :=
    fun _ => rfl
  have ha0 : a 0 = 1 / 25 := rfl
  have ha1 : a 1 = 1 / 500 := by
    show a (0 + 1) = 1 / 500
    rw [ha_step 0, ha0]; dsimp only [err]; unfold sbAciStep; norm_num
  have ha2 : a 2 = -18 / 500 := by
    show a (1 + 1) = -18 / 500
    rw [ha_step 1, ha1]; dsimp only [err]; unfold sbAciStep; norm_num
  have ha_lock_run : ∀ k ≤ 19, a (2 + k) = (-18 + (k : ℝ)) / 500 := by
    intro k hk
    induction k with
    | zero => simpa using ha2
    | succ j ih =>
      have hj : j ≤ 18 := by omega
      have he0 : err (2 + j) = 0 := by dsimp only [err]; split_ifs <;> omega
      have hstep_j := ha_step (2 + j)
      rw [show 2 + (j + 1) = (2 + j) + 1 by omega, hstep_j, ih (by omega), he0]
      unfold sbAciStep
      have hle_max : (-18 + (j : ℝ)) / 500 + 1 / 25 * (1 / 20 - ((0 : ℕ) : ℝ)) ≤ 1 / 25 := by
        have hjr : (j : ℝ) ≤ 18 := by exact_mod_cast hj
        push_cast; linarith
      rw [min_eq_right hle_max]; push_cast; ring
  have ha_locked : ∀ t, 2 ≤ t → t ≤ 20 → a t ≤ 0 := by
    intro t ht2 ht20
    have hrun := ha_lock_run (t - 2) (by omega)
    rw [show 2 + (t - 2) = t by omega] at hrun
    rw [hrun]
    have hle18 : ((t - 2 : ℕ) : ℝ) ≤ 18 := by exact_mod_cast (show t - 2 ≤ 18 by omega)
    linarith
  have ha21 : a 21 = 1 / 500 := by
    have := ha_lock_run 19 (le_refl 19)
    norm_num at this; exact this
  have hh0 : h 0 = 2 := rfl
  have hh1 : h 1 = 1 := by
    show h (0 + 1) = 1
    rw [hh_step 0, ha0, hh0]; dsimp only [err]
    rw [if_neg (by norm_num : ¬ ((1 / 25 : ℝ) ≤ 0))]; norm_num
  have hh2 : h 2 = 1 / 5 := by
    show h (1 + 1) = 1 / 5
    rw [hh_step 1, ha1, hh1]; dsimp only [err]
    rw [if_neg (by norm_num : ¬ ((1 / 500 : ℝ) ≤ 0))]; norm_num
  have hh_lock_const : ∀ k ≤ 19, h (2 + k) = 1 / 5 := by
    intro k hk
    induction k with
    | zero => simpa using hh2
    | succ j ih =>
      rw [show 2 + (j + 1) = (2 + j) + 1 by omega, hh_step (2 + j)]
      rw [if_pos (ha_locked (2 + j) (by omega) (by omega))]
      exact ih (by omega)
  have hh21 : h 21 = 1 / 5 := by
    simpa using hh_lock_const 19 (le_refl 19)
  have hh22 : h 22 = -11 / 25 := by
    show h (21 + 1) = -11 / 25
    rw [hh_step 21, ha21, hh21]; dsimp only [err]
    rw [if_neg (by norm_num : ¬ ((1 / 500 : ℝ) ≤ 0))]; norm_num
  have hcausal : ∀ t < 22, a t ≤ 0 → err t = 0 := by
    intro t ht hat
    by_cases h0 : t = 0
    · rw [h0, ha0] at hat; norm_num at hat
    · by_cases h1 : t = 1
      · rw [h1, ha1] at hat; norm_num at hat
      · by_cases h21 : t = 21
        · rw [h21, ha21] at hat; norm_num at hat
        · dsimp only [err]; simp [h0, h1, h21]
  exact ⟨hphi, hcausal, ha_locked, ha21, ⟨hh2, by linarith⟩, ⟨hh21, hh22, by linarith⟩⟩

end

end SelfBoundingACICBF
