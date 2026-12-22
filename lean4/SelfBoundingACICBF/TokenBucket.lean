/-
SelfBoundingACICBF/TokenBucket.lean
===================================
Module 1 of 8: Self-Bounding ACI Token-Bucket Isomorphism (Theorem 1),
All-Suffix Weakly-Hard Breach Envelope (Theorem 2), Deterministic Lockout
Dwell & Right-Limit Pareto Window (Theorem 5), and Pre- and Post-Clamp Bounded
Rounding Perturbation Bridges (Theorems 7a, 7b, 7c; Abstract Bounded Additive Rounding Model).
-/

import Mathlib.Tactic

namespace SelfBoundingACICBF

open Finset

/-! ## Core Token-Bucket & Suffix-Envelope Definitions -/

/-- Top-only-clamped Self-Bounding ACI update rule. -/
def sbAciStep (a_max g_aci a_tgt a err : ℝ) : ℝ :=
  min a_max (a + g_aci * (a_tgt - err))

/-- Shifted/deficit-preserving discrete-time token-bucket update with refill rate `r` and cap `B`
    (adapting Cruz 1991's `(sigma, rho)` leaky-bucket dynamics without a zero-floor clamp). -/
def tokenBucketStep (B r b err : ℝ) : ℝ :=
  min B (b + r - err)

/-- All-suffix weakly-hard integer envelope `c_k = min(k, ceil(k * a_tgt + beta) - 1)` for `k >= 1`, `c_0 = 0`. -/
noncomputable def suffixCap (a_tgt beta : ℝ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => min ((k + 1 : ℕ) : ℤ) (⌈((k + 1 : ℕ) : ℝ) * a_tgt + beta⌉ - 1)

/-- Right-hand limit suffix envelope `c_k^+ = min(k, floor(k * a_tgt + beta))` at boundary `beta`. -/
noncomputable def suffixCapRight (a_tgt beta : ℝ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => min ((k + 1 : ℕ) : ℤ) (⌊((k + 1 : ℕ) : ℝ) * a_tgt + beta⌋)


/-- Helper: suffix partial sum `S_k = sum_{j=0}^{k-1} e(j)`. -/
def partialSum (e : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Finset.range k).sum e


/-! ## Theorem 1: Self-Bounding Lower Invariant & Cruz (1991) Token-Bucket Isomorphism -/

/--
Theorem 1a (Sharp Self-Bounding Lower Invariant):
Under top-only-clamped Self-Bounding ACI (`a <= 0 -> err = 0`), starting from
`a 0 > -g_aci * (1 - a_tgt)` and `a 0 <= a_max` preserves
`-g_aci * (1 - a_tgt) < a t <= a_max` for every `t : ℕ`.
-/
theorem thm1_self_bounding_lower_invariant
    (a_max g_aci a_tgt : ℝ)
    (hg : 0 < g_aci)
    (ha_tgt_pos : 0 < a_tgt)
    (a err : ℕ → ℝ)
    (h0_lo : -g_aci * (1 - a_tgt) < a 0)
    (h0_hi : a 0 ≤ a_max)
    (h_err_le : ∀ t, err t ≤ 1)
    (h_lock : ∀ t, a t ≤ 0 → err t = 0)
    (h_step : ∀ t, a (t + 1) = sbAciStep a_max g_aci a_tgt (a t) (err t)) :
    ∀ t, -g_aci * (1 - a_tgt) < a t ∧ a t ≤ a_max := by
  intro t
  induction t with
  | zero => exact ⟨h0_lo, h0_hi⟩
  | succ k ih =>
    rw [h_step k]
    unfold sbAciStep
    refine ⟨lt_min (by linarith) ?_, min_le_left _ _⟩
    by_cases hpos : a k ≤ 0
    · have herr0 : err k = 0 := h_lock k hpos
      rw [herr0]
      nlinarith [ih.1]
    · push Not at hpos
      have herr1 : err k ≤ 1 := h_err_le k
      nlinarith

/--
Theorem 1b (Exact Cruz 1991 Token-Bucket Isomorphism):
Under affine normalization `b t = a t / g_aci`, top-only-clamped Self-Bounding ACI
is algebraically identical at every tick to a discrete token bucket with refill rate
`r = a_tgt`, cap `B = a_max / g_aci`, and identical admission predicate `b t > 0 <-> a t > 0`.
-/
theorem thm1_token_bucket_isomorphism
    (a_max g_aci a_tgt : ℝ)
    (hg : 0 < g_aci)
    (a err : ℕ → ℝ)
    (h_step : ∀ t, a (t + 1) = sbAciStep a_max g_aci a_tgt (a t) (err t)) :
    let b : ℕ → ℝ := fun t => a t / g_aci
    (∀ t, b t > 0 ↔ a t > 0) ∧
    (∀ t, b (t + 1) = tokenBucketStep (a_max / g_aci) a_tgt (b t) (err t)) := by
  intro b
  constructor
  · intro t
    show a t / g_aci > 0 ↔ a t > 0
    exact div_pos_iff_of_pos_right hg
  · intro t
    show a (t + 1) / g_aci = tokenBucketStep (a_max / g_aci) a_tgt (a t / g_aci) (err t)
    rw [h_step t]
    unfold sbAciStep tokenBucketStep
    rw [← min_div_div_right (le_of_lt hg)]
    congr 1
    field_simp [ne_of_gt hg]
    ring

/-! ## Theorem 2: All-Suffix Weakly-Hard Breach Envelope & Delayed-Feedback Extension -/

lemma sum_range_telescope (f : ℕ → ℝ) (n : ℕ) :
    (Finset.range n).sum (fun t => f (t + 1) - f t) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

lemma int_le_ceil_sub_one_of_lt {z : ℤ} {x : ℝ} (h : (z : ℝ) < x) : z ≤ ⌈x⌉ - 1 := by
  have hlt : z < ⌈x⌉ := Int.lt_ceil.mpr h
  omega

/--
Shared Telescoping Weakly-Hard Envelope Helper:
Unifies the identical telescoping proof used across Theorems 2a, 2b, 11a, and 11b.
-/
lemma suffixCap_of_telescoping_bounds
    (g_aci a_tgt beta a_lo a_hi lag_extra : ℝ)
    (hg : 0 < g_aci)
    (a : ℕ → ℝ)
    (err_true err_obs : ℕ → ℕ)
    (h_bin : ∀ t, err_true t ≤ 1)
    (h_lo : ∀ t, a_lo < a t)
    (h_hi : ∀ t, a t ≤ a_hi)
    (h_step_le : ∀ t, a (t + 1) ≤ a t + g_aci * (a_tgt - (err_obs t : ℝ)))
    (h_lag_diff : ∀ s k : ℕ,
      (((Finset.range k).sum (fun j => err_true (s + j)) : ℕ) : ℝ) ≤
        (((Finset.range k).sum (fun j => err_obs (s + j)) : ℕ) : ℝ) + lag_extra)
    (h_beta : a_hi - a_lo + g_aci * lag_extra ≤ g_aci * beta) :
    ∀ s k : ℕ,
      (((Finset.range k).sum (fun j => err_true (s + j)) : ℕ) : ℤ) ≤
        suffixCap a_tgt beta k := by
  intro s k
  cases k with
  | zero => simp [suffixCap]
  | succ m =>
    unfold suffixCap
    refine le_min ?_ ?_
    · have hle : (Finset.range (m + 1)).sum (fun j => err_true (s + j)) ≤ m + 1 := by
        calc
          (Finset.range (m + 1)).sum (fun j => err_true (s + j))
              ≤ (Finset.range (m + 1)).sum (fun _ => (1 : ℕ)) :=
                Finset.sum_le_sum (fun j _ => h_bin (s + j))
          _ = m + 1 := by simp
      exact_mod_cast hle
    · apply int_le_ceil_sub_one_of_lt
      have h_tele :
          (Finset.range (m + 1)).sum (fun j => a (s + j + 1) - a (s + j)) =
            a (s + (m + 1)) - a s := by
        simpa [Nat.add_assoc] using sum_range_telescope (fun j => a (s + j)) (m + 1)
      have h_sum_le :
          a (s + (m + 1)) - a s ≤
            (Finset.range (m + 1)).sum (fun j => g_aci * (a_tgt - (err_obs (s + j) : ℝ))) := by
        rw [← h_tele]
        exact Finset.sum_le_sum (fun j _ => by linarith [h_step_le (s + j)])
      have h_rhs_eq :
          (Finset.range (m + 1)).sum (fun j => g_aci * (a_tgt - (err_obs (s + j) : ℝ))) =
            g_aci * (((m + 1 : ℕ) : ℝ) * a_tgt -
              (((Finset.range (m + 1)).sum (fun j => err_obs (s + j)) : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        congr 2; push_cast; rfl
      have h_strict :
          g_aci * ((((Finset.range (m + 1)).sum (fun j => err_true (s + j)) : ℕ) : ℝ)) <
            g_aci * (((m + 1 : ℕ) : ℝ) * a_tgt + beta) := by
        nlinarith [h_sum_le, h_rhs_eq, h_lo (s + (m + 1)), h_hi s, h_lag_diff s (m + 1), h_beta]
      have h_cast :
          ((((Finset.range (m + 1)).sum (fun j => err_true (s + j)) : ℕ) : ℤ) : ℝ) =
            (((Finset.range (m + 1)).sum (fun j => err_true (s + j)) : ℕ) : ℝ) := by
        push_cast; rfl
      rw [h_cast]
      exact (mul_lt_mul_iff_right₀ hg).mp h_strict

/--
Theorem 2a (All-Suffix Deterministic Non-Exchangeable Weakly-Hard Envelope):
For every starting index `s` and window length `k`, the integer breach count over `[s, s + k)`
is bounded by `suffixCap a_tgt beta k` with `beta = a_max / g_aci + 1 - a_tgt`.
-/
theorem thm2_all_suffix_breach_envelope
    (a_max g_aci a_tgt : ℝ)
    (hg : 0 < g_aci)
    (ha_tgt_pos : 0 < a_tgt)
    (a : ℕ → ℝ)
    (err : ℕ → ℕ)
    (h0_lo : -g_aci * (1 - a_tgt) < a 0)
    (h0_hi : a 0 ≤ a_max)
    (h_bin : ∀ t, err t ≤ 1)
    (h_lock : ∀ t, a t ≤ 0 → err t = 0)
    (h_step : ∀ t, a (t + 1) = sbAciStep a_max g_aci a_tgt (a t) (err t : ℝ)) :
    ∀ s k : ℕ,
      (((Finset.range k).sum (fun j => err (s + j)) : ℕ) : ℤ) ≤
        suffixCap a_tgt (a_max / g_aci + 1 - a_tgt) k := by
  have hinv := thm1_self_bounding_lower_invariant a_max g_aci a_tgt hg ha_tgt_pos
    a (fun t => (err t : ℝ)) h0_lo h0_hi
    (fun t => by dsimp only; exact_mod_cast h_bin t)
    (fun t ht => by simp [h_lock t ht])
    h_step
  have hmul : g_aci * (a_max / g_aci) = a_max := mul_div_cancel₀ a_max (ne_of_gt hg)
  exact suffixCap_of_telescoping_bounds g_aci a_tgt (a_max / g_aci + 1 - a_tgt)
    (-g_aci * (1 - a_tgt)) a_max 0 hg a err err h_bin
    (fun t => (hinv t).1) (fun t => (hinv t).2)
    (fun t => by rw [h_step t]; unfold sbAciStep; exact min_le_right _ _)
    (fun _ _ => by linarith) (by nlinarith)

/--
Theorem 2b (Delayed-Feedback Weakly-Hard Envelope):
Under bounded sensing/observation delay `tau_d : ℕ`, if the delayed state obeys
`-g_aci * (1 + tau_d) * (1 - a_tgt) < a t <= a_max` and the top-only-clamped step
`a (t + 1) <= a t + g_aci * (a_tgt - err_obs t)` with `sum err_true - sum err_obs <= tau_d`,
then true breaches obey the identical weakly-hard envelope with inflated burst
`beta_delay = a_max / g_aci + (1 + tau_d) * (1 - a_tgt) + tau_d`.
-/
theorem thm2_delayed_feedback_envelope
    (a_max g_aci a_tgt : ℝ)
    (tau_d : ℕ)
    (hg : 0 < g_aci)
    (a : ℕ → ℝ)
    (err_true err_obs : ℕ → ℕ)
    (h_bin : ∀ t, err_true t ≤ 1)
    (h_bounds : ∀ t, -g_aci * ((1 + tau_d : ℕ) : ℝ) * (1 - a_tgt) < a t ∧ a t ≤ a_max)
    (h_step_le : ∀ t, a (t + 1) ≤ a t + g_aci * (a_tgt - (err_obs t : ℝ)))
    (h_lag_diff : ∀ s k : ℕ,
      (((Finset.range k).sum (fun j => err_true (s + j)) : ℕ) : ℝ) ≤
        (((Finset.range k).sum (fun j => err_obs (s + j)) : ℕ) : ℝ) + (tau_d : ℝ)) :
    ∀ s k : ℕ,
      (((Finset.range k).sum (fun j => err_true (s + j)) : ℕ) : ℤ) ≤
        suffixCap a_tgt (a_max / g_aci + ((1 + tau_d : ℕ) : ℝ) * (1 - a_tgt) + (tau_d : ℝ)) k := by
  have hmul : g_aci * (a_max / g_aci) = a_max := mul_div_cancel₀ a_max (ne_of_gt hg)
  exact suffixCap_of_telescoping_bounds g_aci a_tgt
    (a_max / g_aci + ((1 + tau_d : ℕ) : ℝ) * (1 - a_tgt) + (tau_d : ℝ))
    (-g_aci * ((1 + tau_d : ℕ) : ℝ) * (1 - a_tgt)) a_max (tau_d : ℝ) hg a err_true err_obs
    h_bin (fun t => (h_bounds t).1) (fun t => (h_bounds t).2) h_step_le h_lag_diff (by nlinarith)


/-! ## Theorem 5: Liveness Dwell Bound, Total Lockout Cap & Repaired Right-Limit Pareto Window -/

/-- Shared Linear-Recovery Dwell Lemma (reused by Theorems 5a and 7b). -/
lemma dwell_of_linear_recovery (step_lb : ℝ) (D s : ℕ) (a : ℕ → ℝ)
    (h_reach : 0 < a s + (D : ℝ) * step_lb)
    (h_step_lb : ∀ m < D, a (s + m) ≤ 0 → a (s + m + 1) ≤ 0 → a (s + m) + step_lb ≤ a (s + m + 1)) :
    ∃ k ≤ D, 0 < a (s + k) := by
  by_contra h_all_le
  push Not at h_all_le
  have h_lb : ∀ k ≤ D, a s + (k : ℝ) * step_lb ≤ a (s + k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : m < D := by omega
      have hst := h_step_lb m hm (h_all_le m (by omega)) (by rw [Nat.add_assoc]; exact h_all_le (m + 1) hk)
      rw [← Nat.add_assoc]; push_cast; linarith [ih (by omega), hst]
  linarith [h_all_le D (le_refl D), h_lb D (le_refl D)]

/--
Theorem 5a (Deterministic Lockout Dwell Bound -- Zero Permanent Deadlock):
From any lockout entry `a s > -g_aci * (1 - a_tgt)`, if `D : ℕ` satisfies
`(D : ℝ) * a_tgt >= 1 - a_tgt` (e.g., `D = ceil(1/a_tgt - 1)`), the controller
cannot remain in lockout (`a <= 0`) for `D + 1` consecutive ticks (it escapes
strictly positive within `<= D` ticks) -- completely independent of `g_aci > 0`
and the adversary.
-/
theorem thm5_liveness_dwell_bound
    (a_max g_aci a_tgt : ℝ)
    (D : ℕ)
    (ha_max : 0 < a_max)
    (hg : 0 < g_aci)
    (hD : 1 - a_tgt ≤ (D : ℝ) * a_tgt)
    (a err : ℕ → ℝ)
    (h_lock : ∀ t, a t ≤ 0 → err t = 0)
    (h_step : ∀ t, a (t + 1) = sbAciStep a_max g_aci a_tgt (a t) (err t))
    (s : ℕ)
    (hs_lo : -g_aci * (1 - a_tgt) < a s) :
    ∃ k ≤ D, 0 < a (s + k) := by
  refine dwell_of_linear_recovery (g_aci * a_tgt) D s a (by nlinarith) (fun m _ hprev hnext => ?_)
  rw [h_step (s + m), h_lock (s + m) hprev] at hnext ⊢
  unfold sbAciStep at hnext ⊢
  rcases min_cases a_max (a (s + m) + g_aci * (a_tgt - 0)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin] at hnext; linarith
  · rw [hmin]; linarith

/--
Theorem 5b (Total Lockout Upper Bound):
Starting from `a 0 > 0`, every contiguous lockout episode starts right after a breach `err = 1`
and lasts at most `D` ticks (`(D : ℝ) * a_tgt >= 1 - a_tgt`). Therefore total locked ticks over
`[0, T)` satisfy `N_lock(T) <= D * sum_{t=0}^{T-1} err t` deterministically.
-/
theorem thm5_total_lockout_cap
    (a_max g_aci a_tgt : ℝ)
    (D : ℕ)
    (ha_max : 0 < a_max)
    (hg : 0 < g_aci)
    (ha_tgt_pos : 0 < a_tgt)
    (ha_tgt_lt : a_tgt < 1)
    (hD : 1 - a_tgt ≤ (D : ℝ) * a_tgt)
    (a : ℕ → ℝ)
    (err : ℕ → ℕ)
    (h0_pos : 0 < a 0)
    (h0_hi : a 0 ≤ a_max)
    (h_bin : ∀ t, err t ≤ 1)
    (h_lock : ∀ t, a t ≤ 0 → err t = 0)
    (h_step : ∀ t, a (t + 1) = sbAciStep a_max g_aci a_tgt (a t) (err t : ℝ)) :
    ∀ T : ℕ,
      (Finset.range T).sum (fun t => if a t ≤ 0 then (1 : ℕ) else 0) ≤
        D * (Finset.range T).sum err := by
  have hinv := thm1_self_bounding_lower_invariant a_max g_aci a_tgt hg ha_tgt_pos
    a (fun t => (err t : ℝ)) (by nlinarith) h0_hi
    (fun t => by dsimp only; exact_mod_cast h_bin t)
    (fun t ht => by simp [h_lock t ht])
    h_step
  -- Integer remaining-lockout potential `rem(x) = 0` when `x > 0`, and
  -- `floor((-x) / (g_aci * a_tgt)) + 1` when `x <= 0`.
  -- Every locked tick decrements `rem` by at least 1, and every breach from `a > 0`
  -- injects at most `D` units of `rem` via Theorem 1's strict lower invariant.
  let rem : ℝ → ℤ := fun x => if 0 < x then 0 else ⌊(-x) / (g_aci * a_tgt)⌋ + 1
  have hga_pos : 0 < g_aci * a_tgt := mul_pos hg ha_tgt_pos
  have hrem_nn : ∀ x, 0 ≤ rem x := by
    intro x
    dsimp only [rem]
    split_ifs with hx
    · exact le_refl 0
    · push Not at hx
      have hdiv : 0 ≤ (-x) / (g_aci * a_tgt) := div_nonneg (by linarith) (le_of_lt hga_pos)
      have hfl : 0 ≤ ⌊(-x) / (g_aci * a_tgt)⌋ := Int.floor_nonneg.mpr hdiv
      omega
  have h_pot : ∀ T : ℕ,
      (((Finset.range T).sum (fun t => if a t ≤ 0 then (1 : ℕ) else 0) : ℕ) : ℤ) + rem (a T) ≤
        (D : ℤ) * (((Finset.range T).sum err : ℕ) : ℤ) := by
    intro T
    induction T with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_add, rem, h0_pos, ↓reduceIte]
      exact le_refl 0
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add]
      by_cases hpos : 0 < a k
      · have hnotle : ¬ (a k ≤ 0) := not_le.mpr hpos
        simp only [hnotle, ↓reduceIte, Nat.cast_zero, add_zero]
        have hrem_k : rem (a k) = 0 := by simp [rem, hpos]
        rw [hrem_k, add_zero] at ih
        have hbk := h_bin k
        have herr_cases : err k = 0 ∨ err k = 1 := by omega
        rcases herr_cases with he0 | he1
        · rw [he0]; simp only [Nat.cast_zero, add_zero]
          have hnext_pos : 0 < a (k + 1) := by
            rw [h_step k, he0]; unfold sbAciStep; exact lt_min ha_max (by push_cast; nlinarith)
          have hrem_next : rem (a (k + 1)) = 0 := by simp [rem, hnext_pos]
          rw [hrem_next, add_zero]; exact ih
        · rw [he1]; simp only [Nat.cast_one]
          have hrem_le_D : rem (a (k + 1)) ≤ (D : ℤ) := by
            dsimp only [rem]
            split_ifs with hnp
            · omega
            · have hlo : -g_aci * (1 - a_tgt) < a (k + 1) := (hinv (k + 1)).1
              have hlt_D : (-a (k + 1)) / (g_aci * a_tgt) < (D : ℝ) := by
                rw [div_lt_iff₀ hga_pos]
                nlinarith [hD]
              have hfl_lt : ⌊(-a (k + 1)) / (g_aci * a_tgt)⌋ < (D : ℤ) :=
                Int.floor_lt.mpr (by exact_mod_cast hlt_D)
              omega
          linarith
      · have hle0 : a k ≤ 0 := not_lt.mp hpos
        have herr0 : err k = 0 := h_lock k hle0
        simp only [hle0, ↓reduceIte, Nat.cast_one, herr0, Nat.cast_zero, add_zero]
        have hrem_dec : rem (a (k + 1)) + 1 ≤ rem (a k) := by
          have hst : a (k + 1) = min a_max (a k + g_aci * a_tgt) := by
            rw [h_step k, herr0]; unfold sbAciStep; simp
          dsimp only [rem]
          simp only [hpos, ↓reduceIte]
          split_ifs with hnp
          · have hdiv : 0 ≤ (-a k) / (g_aci * a_tgt) := div_nonneg (by linarith) (le_of_lt hga_pos)
            have hfl : 0 ≤ ⌊(-a k) / (g_aci * a_tgt)⌋ := Int.floor_nonneg.mpr hdiv
            omega
          · push Not at hnp
            have hnext_eq : a (k + 1) = a k + g_aci * a_tgt := by
              rw [hst]
              have hlt : a k + g_aci * a_tgt < a_max := by
                by_contra hge; push Not at hge
                rw [min_eq_left hge] at hst; linarith
              exact min_eq_right (le_of_lt hlt)
            have hshift : (-a (k + 1)) / (g_aci * a_tgt) = (-a k) / (g_aci * a_tgt) - 1 := by
              rw [hnext_eq]; field_simp [ne_of_gt hga_pos]; ring
            rw [hshift, Int.floor_sub_one]
            omega
        linarith
  intro T
  have hp := h_pot T
  have hr := hrem_nn (a T)
  have h_int : (((Finset.range T).sum (fun t => if a t ≤ 0 then (1 : ℕ) else 0) : ℕ) : ℤ) ≤
      (D : ℤ) * (((Finset.range T).sum err : ℕ) : ℤ) := by linarith
  exact_mod_cast h_int

/--
Theorem 5c (Consecutive Anti-Chatter & Right-Limit Pareto Boundary):
1. Absorbing `k_tol >= 1` consecutive breaches from `a_max` without lockout holds strictly under
   the half-open ceiling `g_aci < a_max / (k_tol * (1 - a_tgt))`.
2. That strict ceiling forces `beta > beta_crit := (k_tol + 1) * (1 - a_tgt)`, which in turn forces
   `suffixCap a_tgt beta k >= suffixCapRight a_tgt beta_crit k` (the `floor` right-limit) for
   every `k >= 1`, accounting for the right-hand discontinuity jump at `beta_crit`.
-/
theorem thm5_anti_chatter_and_right_limit_pareto
    (a_max g_aci a_tgt : ℝ)
    (k_tol : ℕ)
    (hk_pos : 0 < k_tol)
    (hg : 0 < g_aci)
    (ha_tgt_lt : a_tgt < 1) :
    let beta := a_max / g_aci + 1 - a_tgt
    let beta_crit := ((k_tol + 1 : ℕ) : ℝ) * (1 - a_tgt)
    ((0 < a_max - (k_tol : ℝ) * g_aci * (1 - a_tgt)) ↔
      g_aci < a_max / ((k_tol : ℝ) * (1 - a_tgt))) ∧
    (suffixCapRight a_tgt beta_crit (k_tol + 1) = ((k_tol + 1 : ℕ) : ℤ) ∧
      suffixCap a_tgt beta_crit (k_tol + 1) = (k_tol : ℤ)) ∧
    (g_aci < a_max / ((k_tol : ℝ) * (1 - a_tgt)) →
      (0 < a_max - (k_tol : ℝ) * g_aci * (1 - a_tgt)) ∧
      (beta_crit < beta) ∧
      (∀ k : ℕ, suffixCapRight a_tgt beta_crit k ≤ suffixCap a_tgt beta k)) := by
  have hk_real : (0 : ℝ) < (k_tol : ℝ) := Nat.cast_pos.mpr hk_pos
  have hden : 0 < (k_tol : ℝ) * (1 - a_tgt) := mul_pos hk_real (by linarith)
  have h_iff : (0 < a_max - (k_tol : ℝ) * g_aci * (1 - a_tgt)) ↔
      g_aci < a_max / ((k_tol : ℝ) * (1 - a_tgt)) := by
    rw [lt_div_iff₀ hden]
    constructor <;> intro h <;> linarith
  have h_arg_eq : ((k_tol + 1 : ℕ) : ℝ) * a_tgt + ((k_tol + 1 : ℕ) : ℝ) * (1 - a_tgt) =
      (((k_tol + 1 : ℕ) : ℤ) : ℝ) := by
    push_cast; ring
  have h_jump : suffixCapRight a_tgt (((k_tol + 1 : ℕ) : ℝ) * (1 - a_tgt)) (k_tol + 1) =
        ((k_tol + 1 : ℕ) : ℤ) ∧
      suffixCap a_tgt (((k_tol + 1 : ℕ) : ℝ) * (1 - a_tgt)) (k_tol + 1) = (k_tol : ℤ) := by
    dsimp only [suffixCapRight, suffixCap]
    rw [h_arg_eq, Int.floor_intCast, Int.ceil_intCast]
    constructor
    · exact min_self _
    · push_cast; omega
  refine ⟨h_iff, h_jump, ?_⟩
  intro h_strict
  have hmul : g_aci * ((k_tol : ℝ) * (1 - a_tgt)) < a_max := (lt_div_iff₀ hden).mp h_strict
  have h_bc_lt : ((k_tol + 1 : ℕ) : ℝ) * (1 - a_tgt) < a_max / g_aci + 1 - a_tgt := by
    have hdiv : (k_tol : ℝ) * (1 - a_tgt) < a_max / g_aci := (lt_div_iff₀ hg).mpr (by linarith)
    push_cast
    linarith
  refine ⟨by nlinarith, h_bc_lt, ?_⟩
  intro k
  cases k with
  | zero => simp [suffixCapRight, suffixCap]
  | succ m =>
    unfold suffixCapRight suffixCap
    refine min_le_min (le_refl _) ?_
    have hlt_real : (⌊((m + 1 : ℕ) : ℝ) * a_tgt + ((k_tol + 1 : ℕ) : ℝ) * (1 - a_tgt)⌋ : ℝ) <
        ((m + 1 : ℕ) : ℝ) * a_tgt + (a_max / g_aci + 1 - a_tgt) := by
      have hfl := Int.floor_le (((m + 1 : ℕ) : ℝ) * a_tgt + ((k_tol + 1 : ℕ) : ℝ) * (1 - a_tgt))
      linarith
    exact int_le_ceil_sub_one_of_lt hlt_real


/-! ## Theorem 7: Pre- and Post-Clamp Bounded Rounding Perturbations & Perturbed Dwell -/

/--
Shared Rounding Suffix-Cap Helper:
Unifies the trailing-zero induction shared by Pre-Clamp (Theorem 7a, `a_hi = a_max`) and
Post-Clamp (Theorem 7b, `a_hi = a_max + d_a`) bounded rounding perturbation bridges.
-/
lemma rounding_suffixCap_of_bounds
    (g_aci a_tgt d_a a_hi beta_r : ℝ)
    (hg : 0 < g_aci)
    (ha_eff_pos : 0 < a_tgt + d_a / g_aci)
    (h_ab_pos : 0 < (a_tgt + d_a / g_aci) + beta_r)
    (h_hi_eq : a_hi + g_aci = g_aci * ((a_tgt + d_a / g_aci) + beta_r))
    (a : ℕ → ℝ)
    (err : ℕ → ℕ)
    (h_hi : ∀ t, a t ≤ a_hi)
    (h_bin : ∀ t, err t ≤ 1)
    (h_lock : ∀ t, a t ≤ 0 → err t = 0)
    (h_step_le : ∀ t, a (t + 1) ≤ a t + g_aci * (a_tgt - (err t : ℝ)) + d_a) :
    ∀ s k : ℕ,
      (((Finset.range k).sum (fun j => err (s + j)) : ℕ) : ℤ) ≤
        suffixCap (a_tgt + d_a / g_aci) beta_r k := by
  intro s k
  induction k with
  | zero => simp [suffixCap]
  | succ m ih =>
    unfold suffixCap
    refine le_min ?_ ?_
    · have hle : (Finset.range (m + 1)).sum (fun j => err (s + j)) ≤ m + 1 := by
        calc
          (Finset.range (m + 1)).sum (fun j => err (s + j))
              ≤ (Finset.range (m + 1)).sum (fun _ => (1 : ℕ)) :=
                Finset.sum_le_sum (fun j _ => h_bin (s + j))
          _ = m + 1 := by simp
      exact_mod_cast hle
    · by_cases hlast : err (s + m) = 0
      · rw [Finset.sum_range_succ, hlast, add_zero]
        cases m with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
          have hgt : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ) * (a_tgt + d_a / g_aci) + beta_r := by
            push_cast; linarith
          exact int_le_ceil_sub_one_of_lt (by exact_mod_cast hgt)
        | succ m' =>
          have hcm : suffixCap (a_tgt + d_a / g_aci) beta_r (m' + 1) ≤
              ⌈((m' + 1 : ℕ) : ℝ) * (a_tgt + d_a / g_aci) + beta_r⌉ - 1 := by
            unfold suffixCap; exact min_le_right _ _
          have hmono :
              ⌈((m' + 1 : ℕ) : ℝ) * (a_tgt + d_a / g_aci) + beta_r⌉ ≤
              ⌈((m' + 1 + 1 : ℕ) : ℝ) * (a_tgt + d_a / g_aci) + beta_r⌉ := by
            apply Int.ceil_mono
            push_cast; nlinarith [ha_eff_pos]
          omega
      · have herr1 : err (s + m) = 1 := by have := h_bin (s + m); omega
        have ha_pos : 0 < a (s + m) := by
          by_contra hle; push Not at hle
          have := h_lock (s + m) hle; omega
        apply int_le_ceil_sub_one_of_lt
        have h_tele :
            (Finset.range m).sum (fun j => a (s + j + 1) - a (s + j)) = a (s + m) - a s := by
          simpa [Nat.add_assoc] using sum_range_telescope (fun j => a (s + j)) m
        have h_sum_le :
            a (s + m) - a s ≤
              (Finset.range m).sum (fun j => g_aci * (a_tgt - (err (s + j) : ℝ)) + d_a) := by
          rw [← h_tele]
          exact Finset.sum_le_sum (fun j _ => by linarith [h_step_le (s + j)])
        have h_rhs_eq :
            (Finset.range m).sum (fun j => g_aci * (a_tgt - (err (s + j) : ℝ)) + d_a) =
              g_aci * ((m : ℝ) * a_tgt - (((Finset.range m).sum (fun j => err (s + j)) : ℕ) : ℝ)) +
                (m : ℝ) * d_a := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
              Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
          congr 2; push_cast; rfl
        have hmul_d : g_aci * (d_a / g_aci) = d_a := mul_div_cancel₀ d_a (ne_of_gt hg)
        rw [Finset.sum_range_succ, herr1]
        have h_rhs_simp :
            g_aci * (((m + 1 : ℕ) : ℝ) * (a_tgt + d_a / g_aci) + beta_r) =
              a_hi + g_aci + g_aci * ((m : ℝ) * a_tgt) + (m : ℝ) * d_a := by
          have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          rw [hm1]
          nlinarith [h_hi_eq, hmul_d]
        have h_strict :
            g_aci * (((((Finset.range m).sum (fun j => err (s + j)) + 1 : ℕ) : ℤ) : ℝ)) <
              g_aci * (((m + 1 : ℕ) : ℝ) * (a_tgt + d_a / g_aci) + beta_r) := by
          rw [h_rhs_simp]
          have h_cast_lhs :
              (((((Finset.range m).sum (fun j => err (s + j)) + 1 : ℕ) : ℤ) : ℝ)) =
                (((Finset.range m).sum (fun j => err (s + j)) : ℕ) : ℝ) + 1 := by
            push_cast; ring
          rw [h_cast_lhs]
          linarith [h_sum_le, h_rhs_eq, ha_pos, h_hi s]
        exact (mul_lt_mul_iff_right₀ hg).mp h_strict

/--
Theorem 7a (Pre-Clamp Bounded Rounding Bridge -- Abstract Bounded Additive Rounding Model):
Under the explicit two-sided guard `d_a < g_aci * min a_tgt (1 - a_tgt)` and pre-clamp
rounding `a (t+1) = min a_max (a t + g_aci * (a_tgt - err t) + eta t)` with `|eta t| <= d_a`,
the final-step rounding error `eta_{s+k-1}` cancels identically on breach ticks, preserving
Theorem 2 with `a_tgt_eff = a_tgt + d_a / g_aci` (strictly inside `(0, 1)`).
-/
theorem thm7_preclamp_rounding_bridge
    (a_max g_aci a_tgt d_a : ℝ)
    (ha_max : 0 < a_max)
    (hg : 0 < g_aci)
    (ha_tgt_pos : 0 < a_tgt)
    (ha_tgt_lt : a_tgt < 1)
    (hd_nn : 0 ≤ d_a)
    (hd_lo : d_a < g_aci * a_tgt)
    (hd_hi : d_a < g_aci * (1 - a_tgt))
    (a eta : ℕ → ℝ)
    (err : ℕ → ℕ)
    (ha0_lo : -g_aci * (1 - a_tgt) - d_a < a 0)
    (ha0_hi : a 0 ≤ a_max)
    (h_eta : ∀ t, |eta t| ≤ d_a)
    (h_bin : ∀ t, err t ≤ 1)
    (h_lock : ∀ t, a t ≤ 0 → err t = 0)
    (h_step : ∀ t, a (t + 1) = min a_max (a t + g_aci * (a_tgt - (err t : ℝ)) + eta t)) :
    let a_eff := a_tgt + d_a / g_aci
    (0 < a_eff ∧ a_eff < 1) ∧
    (∀ t, -g_aci * (1 - a_tgt) - d_a < a t ∧ a t ≤ a_max) ∧
    (∀ s k : ℕ,
      (((Finset.range k).sum (fun j => err (s + j)) : ℕ) : ℤ) ≤
        suffixCap a_eff (a_max / g_aci + 1 - a_eff) k) := by
  have ha_eff_pos : 0 < a_tgt + d_a / g_aci := by
    have : 0 ≤ d_a / g_aci := div_nonneg hd_nn (le_of_lt hg); linarith
  have ha_eff_lt : a_tgt + d_a / g_aci < 1 := by
    have : d_a / g_aci < 1 - a_tgt := (div_lt_iff₀ hg).mpr (by linarith); linarith
  have hinv : ∀ t, -g_aci * (1 - a_tgt) - d_a < a t ∧ a t ≤ a_max := by
    intro t
    induction t with
    | zero => exact ⟨ha0_lo, ha0_hi⟩
    | succ k ih =>
      rw [h_step k]
      refine ⟨lt_min (by nlinarith) ?_, min_le_left _ _⟩
      have heta_lo : -d_a ≤ eta k := (abs_le.mp (h_eta k)).1
      by_cases hle : a k ≤ 0
      · have herr0 : err k = 0 := h_lock k hle
        rw [herr0]; push_cast; nlinarith [ih.1, hd_lo, heta_lo]
      · push Not at hle
        have hbk : (err k : ℝ) ≤ 1 := by exact_mod_cast h_bin k
        nlinarith [heta_lo]
  have hmul_a : g_aci * (a_max / g_aci) = a_max := mul_div_cancel₀ a_max (ne_of_gt hg)
  refine ⟨⟨ha_eff_pos, ha_eff_lt⟩, hinv, ?_⟩
  exact rounding_suffixCap_of_bounds g_aci a_tgt d_a a_max (a_max / g_aci + 1 - (a_tgt + d_a / g_aci))
    hg ha_eff_pos (by have : 0 < a_max / g_aci := div_pos ha_max hg; linarith) (by nlinarith)
    a err (fun t => (hinv t).2) h_bin h_lock (fun t => by
      have hmin : a (t + 1) ≤ a t + g_aci * (a_tgt - (err t : ℝ)) + eta t := by
        rw [h_step t]; exact min_le_right _ _
      linarith [(abs_le.mp (h_eta t)).2])


/--
Theorem 7b (Post-Clamp Bounded Rounding Bridge, Suffix Envelope & Perturbed Dwell):
Under post-clamp rounding `a (t+1) = min a_max (a t + g_aci * (a_tgt - err t)) + eta t` with
`|eta t| <= d_a` and the explicit two-sided + top-cap guards `d_a < g_aci * a_tgt`,
`d_a < g_aci * (1 - a_tgt)`, and `d_a < a_max`:
1. `a_eff = a_tgt + d_a / g_aci` lies strictly inside `(0, 1)`.
2. Two-sided invariant `-g_aci * (1 - a_tgt) - d_a < a t <= a_max + d_a` holds for all `t : ℕ`.
3. All-suffix breach envelope `sum_{j<k} err (s+j) <= suffixCap a_eff (a_max/g_aci + 1 - a_tgt) k`
   holds for all `s k : ℕ` (the `+d_a` post-clamp overshoot cancels `-d_a/g_aci` in `beta_post`).
4. Any `D_pert` satisfying `g_aci*(1-a_tgt) + d_a <= D_pert*(g_aci*a_tgt - d_a)` guarantees escape
   from lockout within `D_pert` ticks for all `s : ℕ`.
-/
theorem thm7_postclamp_and_perturbed_dwell
    (a_max g_aci a_tgt d_a : ℝ)
    (D_pert : ℕ)
    (ha_max : 0 < a_max)
    (hg : 0 < g_aci)
    (ha_tgt_pos : 0 < a_tgt)
    (ha_tgt_lt : a_tgt < 1)
    (hd_nn : 0 ≤ d_a)
    (hd_lo : d_a < g_aci * a_tgt)
    (hd_hi : d_a < g_aci * (1 - a_tgt))
    (hd_max : d_a < a_max)
    (hD_pert : g_aci * (1 - a_tgt) + d_a ≤ (D_pert : ℝ) * (g_aci * a_tgt - d_a))
    (a eta : ℕ → ℝ)
    (err : ℕ → ℕ)
    (ha0_lo : -g_aci * (1 - a_tgt) - d_a < a 0)
    (ha0_hi : a 0 ≤ a_max + d_a)
    (h_eta : ∀ t, |eta t| ≤ d_a)
    (h_bin : ∀ t, err t ≤ 1)
    (h_lock : ∀ t, a t ≤ 0 → err t = 0)
    (h_step : ∀ t, a (t + 1) = min a_max (a t + g_aci * (a_tgt - (err t : ℝ))) + eta t) :
    let a_eff := a_tgt + d_a / g_aci
    (0 < a_eff ∧ a_eff < 1) ∧
    (∀ t, -g_aci * (1 - a_tgt) - d_a < a t ∧ a t ≤ a_max + d_a) ∧
    (∀ s k : ℕ,
      (((Finset.range k).sum (fun j => err (s + j)) : ℕ) : ℤ) ≤
        suffixCap a_eff (a_max / g_aci + 1 - a_tgt) k) ∧
    (∀ s : ℕ, ∃ k ≤ D_pert, 0 < a (s + k)) := by
  have ha_eff_pos : 0 < a_tgt + d_a / g_aci := by
    have : 0 ≤ d_a / g_aci := div_nonneg hd_nn (le_of_lt hg); linarith
  have ha_eff_lt : a_tgt + d_a / g_aci < 1 := by
    have : d_a / g_aci < 1 - a_tgt := (div_lt_iff₀ hg).mpr (by linarith); linarith
  have hinv : ∀ t, -g_aci * (1 - a_tgt) - d_a < a t ∧ a t ≤ a_max + d_a := by
    intro t
    induction t with
    | zero => exact ⟨ha0_lo, ha0_hi⟩
    | succ k ih =>
      rw [h_step k]
      have heta_lo : -d_a ≤ eta k := (abs_le.mp (h_eta k)).1
      have heta_hi : eta k ≤ d_a := (abs_le.mp (h_eta k)).2
      refine ⟨?_, ?_⟩
      · rcases min_cases a_max (a k + g_aci * (a_tgt - (err k : ℝ))) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin]; nlinarith [hd_max, heta_lo, hg, ha_tgt_lt]
        · rw [hmin]
          by_cases hle : a k ≤ 0
          · have herr0 : err k = 0 := h_lock k hle
            rw [herr0]; push_cast; nlinarith [ih.1, hd_lo, heta_lo]
          · push Not at hle
            have hbk : (err k : ℝ) ≤ 1 := by exact_mod_cast h_bin k
            nlinarith [heta_lo]
      · have hml : min a_max (a k + g_aci * (a_tgt - (err k : ℝ))) ≤ a_max := min_le_left _ _
        linarith
  have hmul_a : g_aci * (a_max / g_aci) = a_max := mul_div_cancel₀ a_max (ne_of_gt hg)
  have hmul_d : g_aci * (d_a / g_aci) = d_a := mul_div_cancel₀ d_a (ne_of_gt hg)
  have h_suf := rounding_suffixCap_of_bounds g_aci a_tgt d_a (a_max + d_a) (a_max / g_aci + 1 - a_tgt)
    hg ha_eff_pos
    (by have : 0 < a_max / g_aci := div_pos ha_max hg; have : 0 ≤ d_a / g_aci := div_nonneg hd_nn (le_of_lt hg); linarith)
    (by nlinarith)
    a err (fun t => (hinv t).2) h_bin h_lock (fun t => by
      have hmin : min a_max (a t + g_aci * (a_tgt - (err t : ℝ))) ≤
          a t + g_aci * (a_tgt - (err t : ℝ)) := min_le_right _ _
      linarith [h_step t, (abs_le.mp (h_eta t)).2])
  have h_dwell : ∀ s : ℕ, ∃ k ≤ D_pert, 0 < a (s + k) := by
    intro s
    refine dwell_of_linear_recovery (g_aci * a_tgt - d_a) D_pert s a (by linarith [(hinv s).1])
      (fun m _ hprev hnext => ?_)
    have heta_lo : -d_a ≤ eta (s + m) := (abs_le.mp (h_eta (s + m))).1
    rw [h_step (s + m), h_lock (s + m) hprev] at hnext ⊢
    rcases min_cases a_max (a (s + m) + g_aci * (a_tgt - ((0 : ℕ) : ℝ))) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin] at hnext; linarith
    · rw [hmin]; push_cast; linarith
  exact ⟨⟨ha_eff_pos, ha_eff_lt⟩, hinv, h_suf, h_dwell⟩

/--
Theorem 7c (Non-Double-Counted Barrier Rounding Absorption):
If each barrier step incurs numerical rounding error `d_h >= 0` (`h(t+1) >= (1-gamma)*h(t) +
gamma*m_buf - B_max*err(t) - d_h`) with `d_h < gamma * m_buf`, absorbing `d_h` strictly into
`m_buf_eff = m_buf - d_h / gamma` (without double-counting `d_h` into `B_max`) recovers the
exact unperturbed Margin-Shifted ISSf-CBF recurrence.
-/
theorem thm7_barrier_rounding_no_double_count
    (gamma m_buf B_max d_h : ℝ)
    (hgamma_pos : 0 < gamma)
    (hdh_lt : d_h < gamma * m_buf)
    (h err : ℕ → ℝ)
    (h_pert : ∀ t, h (t + 1) ≥ (1 - gamma) * h t + gamma * m_buf - B_max * err t - d_h) :
    let m_eff := m_buf - d_h / gamma
    0 < m_eff ∧
    (∀ t, h (t + 1) ≥ (1 - gamma) * h t + gamma * m_eff - B_max * err t) := by
  have hg_ne : gamma ≠ 0 := ne_of_gt hgamma_pos
  refine ⟨?_, ?_⟩
  · have : d_h / gamma < m_buf := (div_lt_iff₀ hgamma_pos).mpr (by linarith)
    linarith
  · intro t
    have hp := h_pert t
    have hmul : gamma * (m_buf - d_h / gamma) = gamma * m_buf - d_h := by
      field_simp [hg_ne]
    linarith


end SelfBoundingACICBF
