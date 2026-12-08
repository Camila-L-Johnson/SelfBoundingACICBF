/-
SelfBoundingACICBF/CreditEscrowDelay.lean
=========================================
Module 6 of 7: First-Principles Raw Delayed Feedback (Theorem 11a),
Kung (1994) ACK-Tracked Variable-Delay Credit-Escrow Compensation
(Theorem 11b), FIFO Specialization, and BDP Throughput Dichotomy.
-/

import SelfBoundingACICBF.TokenBucket

namespace SelfBoundingACICBF

open Finset

/-! ## Section 4 (Issue 4): First-Principles Raw Delay & Credit-Escrow Delay Compensation (Theorems 11a, 11b) -/

/-- Causal delayed observation stream `obsDelayed tau_d f t = f (t - tau_d)` if `tau_d <= t` else `0`. -/
def obsDelayed (tau_d : ℕ) (f : ℕ → ℕ) (t : ℕ) : ℕ :=
  if tau_d ≤ t then f (t - tau_d) else 0

/-- Exact in-flight pipeline sum `inFlightCount tau_d f t = sum_{j in [t - tau_d, t)} f j`. -/
def inFlightCount (tau_d : ℕ) (f : ℕ → ℕ) (t : ℕ) : ℕ :=
  (Finset.Ico (t - tau_d) t).sum f

lemma inFlightCount_zero (tau_d : ℕ) (f : ℕ → ℕ) : inFlightCount tau_d f 0 = 0 := by
  simp [inFlightCount]

lemma inFlightCount_succ (tau_d : ℕ) (f : ℕ → ℕ) (t : ℕ) :
    inFlightCount tau_d f (t + 1) + obsDelayed tau_d f t = inFlightCount tau_d f t + f t := by
  unfold inFlightCount obsDelayed
  by_cases htau0 : tau_d = 0
  · subst htau0; simp
  · by_cases hlt : t < tau_d
    · have hnotle : ¬ (tau_d ≤ t) := not_le.mpr hlt
      have h1 : t + 1 - tau_d = 0 := by omega
      have h2 : t - tau_d = 0 := by omega
      simp only [hnotle, ↓reduceIte, add_zero, h1, h2]
      rw [Finset.sum_Ico_succ_top (Nat.zero_le t)]
    · push Not at hlt
      simp only [hlt, ↓reduceIte]
      have hsub1 : t + 1 - tau_d = (t - tau_d) + 1 := by omega
      have hle_top : t - tau_d ≤ t := Nat.sub_le t tau_d
      have hlt_top : t - tau_d < t := by omega
      have h_add_top : (Finset.Ico (t - tau_d) (t + 1)).sum f = (Finset.Ico (t - tau_d) t).sum f + f t :=
        Finset.sum_Ico_succ_top hle_top f
      have h_split_bot : (Finset.Ico (t - tau_d) (t + 1)).sum f =
          f (t - tau_d) + (Finset.Ico ((t - tau_d) + 1) (t + 1)).sum f := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : t - tau_d < t + 1)]
      rw [hsub1]
      omega

lemma inFlightCount_le (tau_d : ℕ) (f : ℕ → ℕ) (h_bin : ∀ t, f t ≤ 1) (t : ℕ) :
    inFlightCount tau_d f t ≤ tau_d := by
  unfold inFlightCount
  calc
    (Finset.Ico (t - tau_d) t).sum f ≤ (Finset.Ico (t - tau_d) t).sum (fun _ => (1 : ℕ)) :=
      Finset.sum_le_sum (fun j _ => h_bin j)
    _ = t - (t - tau_d) := by simp [Nat.card_Ico]
    _ ≤ tau_d := by omega

lemma inFlightCount_mono (tau_d : ℕ) (f g : ℕ → ℕ) (h_le : ∀ t, f t ≤ g t) (t : ℕ) :
    inFlightCount tau_d f t ≤ inFlightCount tau_d g t :=
  Finset.sum_le_sum (fun j _ => h_le j)

/--
Theorem 11a (First-Principles Raw Delayed-Feedback Lower Invariant, Tightened Envelope & Sharp Dwell):
Eliminates ALL assumed pipeline bounds (`h_bounds`, `h_lag_diff`) from Theorem 2b, proving directly
from the raw causal delayed update `a(t+1) = min(a_max, a(t) + g_aci*(a_tgt - err_obs(t)))`:
1. Exact Lyapunov-pipeline invariant `-g_aci*(1 + tau_d)*(1 - a_tgt) < Psi(t) <= a(t) <= a_max`.
2. Tightened all-suffix cap with `beta_raw = a_max/g_aci + 1 - a_tgt + tau_d` (saving `tau_d*(1-a_tgt)`).
3. Sharp raw delayed dwell bound `exists k <= D_raw, 0 < a (s + k)` under `1 - a_tgt + tau_d <= D_raw * a_tgt`.
-/
theorem thm11a_raw_delayed_feedback_first_principles
    (a_max g_aci a_tgt : ℝ)
    (tau_d D_raw : ℕ)
    (ha_max : 0 < a_max)
    (hg : 0 < g_aci)
    (ha_tgt_pos : 0 < a_tgt)
    (ha_tgt_lt : a_tgt < 1)
    (hD_raw : 1 - a_tgt + (tau_d : ℝ) ≤ (D_raw : ℝ) * a_tgt)
    (a : ℕ → ℝ)
    (err_true : ℕ → ℕ)
    (h0_lo : -g_aci * (1 - a_tgt) < a 0)
    (h0_hi : a 0 ≤ a_max)
    (h_bin : ∀ t, err_true t ≤ 1)
    (h_lock : ∀ t, a t ≤ 0 → err_true t = 0)
    (h_step : ∀ t, a (t + 1) = sbAciStep a_max g_aci a_tgt (a t) (obsDelayed tau_d err_true t : ℝ)) :
    let P : ℕ → ℕ := inFlightCount tau_d err_true
    let Psi : ℕ → ℝ := fun t => a t - g_aci * (1 - a_tgt) * (P t : ℝ)
    (∀ t, -g_aci * ((1 + tau_d : ℕ) : ℝ) * (1 - a_tgt) < Psi t ∧ Psi t ≤ a t ∧ a t ≤ a_max) ∧
    (∀ s k : ℕ,
      (((Finset.range k).sum (fun j => err_true (s + j)) : ℕ) : ℤ) ≤
        suffixCap a_tgt (a_max / g_aci + 1 - a_tgt + (tau_d : ℝ)) k) ∧
    (∀ s : ℕ, ∃ k ≤ D_raw, 0 < a (s + k)) := by
  intro P Psi
  have hP_le : ∀ t, P t ≤ tau_d := inFlightCount_le tau_d err_true h_bin
  have hobs_le1 : ∀ t, obsDelayed tau_d err_true t ≤ 1 := by
    intro t; unfold obsDelayed; split_ifs; exact h_bin _; omega
  -- Part 1: Lyapunov-pipeline invariant `-g_aci*(1+tau_d)*(1-a_tgt) < Psi t <= a t <= a_max`
  have htau_nn : (0 : ℝ) ≤ (tau_d : ℝ) := Nat.cast_nonneg tau_d
  have hg1a_pos : 0 < g_aci * (1 - a_tgt) := mul_pos hg (by linarith)
  have hgat_pos : 0 < g_aci * a_tgt := mul_pos hg ha_tgt_pos
  have hPsi_core : ∀ t, -g_aci * ((1 + tau_d : ℕ) : ℝ) * (1 - a_tgt) < Psi t ∧ a t ≤ a_max := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, h0_hi⟩
      dsimp only [Psi, P]
      rw [inFlightCount_zero]; push_cast
      nlinarith [h0_lo, hg1a_pos, htau_nn]
    | succ k ih =>
      have hst := h_step k
      unfold sbAciStep at hst
      have ha_le : a (k + 1) ≤ a_max := by rw [hst]; exact min_le_left _ _
      refine ⟨?_, ha_le⟩
      dsimp only [Psi]
      rw [hst]
      have hP_step : (P (k + 1) : ℝ) + (obsDelayed tau_d err_true k : ℝ) = (P k : ℝ) + (err_true k : ℝ) := by
        exact_mod_cast inFlightCount_succ tau_d err_true k
      have hPk1_le : (P (k + 1) : ℝ) ≤ (tau_d : ℝ) := by exact_mod_cast hP_le (k + 1)
      rcases min_cases a_max (a k + g_aci * (a_tgt - (obsDelayed tau_d err_true k : ℝ))) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin]; push_cast
        nlinarith [ha_max, hg1a_pos, hPk1_le]
      · rw [hmin]
        have hobs1 : (obsDelayed tau_d err_true k : ℝ) ≤ 1 := by exact_mod_cast hobs_le1 k
        have hPsi_diff :
            (a k + g_aci * (a_tgt - (obsDelayed tau_d err_true k : ℝ))) - g_aci * (1 - a_tgt) * (P (k + 1) : ℝ) =
              Psi k + g_aci * a_tgt * (1 - (obsDelayed tau_d err_true k : ℝ)) -
                g_aci * (1 - a_tgt) * (err_true k : ℝ) := by
          dsimp only [Psi]
          nlinarith [hP_step]
        rw [hPsi_diff]
        by_cases hle : a k ≤ 0
        · have he0 : err_true k = 0 := h_lock k hle
          rw [he0]; simp only [Nat.cast_zero, mul_zero, sub_zero]
          have hnn : 0 ≤ g_aci * a_tgt * (1 - (obsDelayed tau_d err_true k : ℝ)) :=
            mul_nonneg (le_of_lt hgat_pos) (by linarith)
          linarith [ih.1]
        · push Not at hle
          have he1 : (err_true k : ℝ) ≤ 1 := by exact_mod_cast h_bin k
          have hPk_le : (P k : ℝ) ≤ (tau_d : ℝ) := by exact_mod_cast hP_le k
          have h_direct :
              Psi k + g_aci * a_tgt * (1 - (obsDelayed tau_d err_true k : ℝ)) - g_aci * (1 - a_tgt) * (err_true k : ℝ) =
                a k + g_aci * a_tgt * (1 - (obsDelayed tau_d err_true k : ℝ)) -
                  g_aci * (1 - a_tgt) * ((P k : ℝ) + (err_true k : ℝ)) := by
            dsimp only [Psi]; ring
          rw [h_direct]; push_cast
          have hnn : 0 ≤ g_aci * a_tgt * (1 - (obsDelayed tau_d err_true k : ℝ)) :=
            mul_nonneg (le_of_lt hgat_pos) (by linarith)
          nlinarith [hle, hnn, hPk_le, he1, hg1a_pos]
  have hPsi_inv : ∀ t, -g_aci * ((1 + tau_d : ℕ) : ℝ) * (1 - a_tgt) < Psi t ∧ Psi t ≤ a t ∧ a t ≤ a_max := by
    intro t
    have hPsi_le_a : Psi t ≤ a t := by
      dsimp only [Psi]
      have hnn : 0 ≤ g_aci * (1 - a_tgt) * (P t : ℝ) :=
        mul_nonneg (le_of_lt hg1a_pos) (Nat.cast_nonneg _)
      linarith
    exact ⟨(hPsi_core t).1, hPsi_le_a, (hPsi_core t).2⟩
  -- Part 2: Tightened all-suffix cap via virtual state `V t = a t - g_aci * P t`
  have h_tight_suf : ∀ s k : ℕ,
      (((Finset.range k).sum (fun j => err_true (s + j)) : ℕ) : ℤ) ≤
        suffixCap a_tgt (a_max / g_aci + 1 - a_tgt + (tau_d : ℝ)) k := by
    let V : ℕ → ℝ := fun t => a t - g_aci * (P t : ℝ)
    have hV_step : ∀ t, V (t + 1) ≤ V t + g_aci * (a_tgt - (err_true t : ℝ)) := by
      intro t
      dsimp only [V]
      have hmin : a (t + 1) ≤ a t + g_aci * (a_tgt - (obsDelayed tau_d err_true t : ℝ)) := by
        rw [h_step t]; unfold sbAciStep; exact min_le_right _ _
      have hP_step : (P (t + 1) : ℝ) + (obsDelayed tau_d err_true t : ℝ) = (P t : ℝ) + (err_true t : ℝ) := by
        exact_mod_cast inFlightCount_succ tau_d err_true t
      nlinarith [hmin, hP_step, hg]
    have hV_lo : ∀ t, -g_aci * (1 - a_tgt + (tau_d : ℝ)) < V t := by
      intro t
      have h1 := (hPsi_inv t).1
      have hP_ub : (P t : ℝ) ≤ (tau_d : ℝ) := by exact_mod_cast hP_le t
      have hV_eq : V t = Psi t - g_aci * a_tgt * (P t : ℝ) := by dsimp only [V, Psi]; ring
      have h_prod_ub : g_aci * a_tgt * (P t : ℝ) ≤ g_aci * a_tgt * (tau_d : ℝ) :=
        mul_le_mul_of_nonneg_left hP_ub (le_of_lt hgat_pos)
      have h_cancel_alg :
          -g_aci * (1 + (tau_d : ℝ)) * (1 - a_tgt) - g_aci * a_tgt * (tau_d : ℝ) =
            -g_aci * (1 - a_tgt + (tau_d : ℝ)) := by ring
      rw [hV_eq]; push_cast at h1; linarith
    have hV_hi : ∀ t, V t ≤ a_max := by
      intro t; dsimp only [V]
      have hnn : 0 ≤ g_aci * (P t : ℝ) := mul_nonneg (le_of_lt hg) (Nat.cast_nonneg _)
      linarith [(hPsi_inv t).2.2]
    have hmul_a : g_aci * (a_max / g_aci) = a_max := mul_div_cancel₀ a_max (ne_of_gt hg)
    exact suffixCap_of_telescoping_bounds g_aci a_tgt (a_max / g_aci + 1 - a_tgt + (tau_d : ℝ))
      (-g_aci * (1 - a_tgt + (tau_d : ℝ))) a_max 0 hg V err_true err_true
      h_bin hV_lo hV_hi hV_step (fun _ _ => by linarith) (by nlinarith)
  -- Part 3: Sharp raw delayed dwell bound
  have h_dwell : ∀ s : ℕ, ∃ k ≤ D_raw, 0 < a (s + k) := by
    intro s
    have htau_le_D : tau_d ≤ D_raw := by
      have : (tau_d : ℝ) < (D_raw : ℝ) := by nlinarith [hD_raw, ha_tgt_pos, ha_tgt_lt]
      exact_mod_cast le_of_lt this
    by_contra h_all_le
    push Not at h_all_le
    -- For all `m <= D_raw - tau_d`, `obsDelayed tau_d err_true (s + tau_d + m) = err_true (s + m) = 0`!
    have h_lin : ∀ m ≤ D_raw - tau_d, a (s + tau_d + m) = a (s + tau_d) + (m : ℝ) * (g_aci * a_tgt) := by
      intro m hm
      induction m with
      | zero => simp
      | succ j ih =>
        have hj : j ≤ D_raw - tau_d := by omega
        have h_prev_err0 : err_true (s + j) = 0 := h_lock (s + j) (h_all_le j (by omega))
        have h_obs0 : obsDelayed tau_d err_true (s + tau_d + j) = 0 := by
          unfold obsDelayed
          have hge : tau_d ≤ s + tau_d + j := by omega
          have hsub : s + tau_d + j - tau_d = s + j := by omega
          simp [hge, hsub, h_prev_err0]
        have h_next_le : a (s + tau_d + j + 1) ≤ 0 := by
          have : s + tau_d + j + 1 = s + (tau_d + j + 1) := by omega
          rw [this]; exact h_all_le (tau_d + j + 1) (by omega)
        have hst := h_step (s + tau_d + j)
        rw [h_obs0] at hst
        unfold sbAciStep at hst
        have hlt_max : a (s + tau_d + j) + g_aci * (a_tgt - (0 : ℕ)) < a_max := by
          by_contra hge; push Not at hge
          rw [min_eq_left hge] at hst; linarith
        have hidx : s + tau_d + (j + 1) = s + tau_d + j + 1 := by omega
        rw [hidx, hst, min_eq_right (le_of_lt hlt_max), ih hj]
        push_cast; ring
    have h_at_end := h_lin (D_raw - tau_d) (le_refl _)
    have h_end_idx : s + tau_d + (D_raw - tau_d) = s + D_raw := by omega
    rw [h_end_idx] at h_at_end
    have h_end_le : a (s + D_raw) ≤ 0 := h_all_le D_raw (le_refl D_raw)
    have h_lo_mid : -g_aci * ((1 + tau_d : ℕ) : ℝ) * (1 - a_tgt) < a (s + tau_d) :=
      lt_of_lt_of_le (hPsi_inv (s + tau_d)).1 (hPsi_inv (s + tau_d)).2.1
    have h_cast_sub : ((D_raw - tau_d : ℕ) : ℝ) = (D_raw : ℝ) - (tau_d : ℝ) := Nat.cast_sub htau_le_D
    rw [h_cast_sub] at h_at_end
    push_cast at h_lo_mid
    nlinarith [h_at_end, h_end_le, h_lo_mid, hD_raw, hg]
  exact ⟨hPsi_inv, h_tight_suf, h_dwell⟩


/--
Theorem 11b (Kung-1994 ACK-Tracked Variable-Delay Credit-Escrow Compensation):
Generalizes Credit-Escrow from constant FIFO delay to arbitrary bounded variable delay
`0 <= lag(t) <= tau_d`, including early same-tick ACKs (`lag = 0`), variable jitter,
out-of-order arrivals, and batched catch-up ACKs (`ack t > 1`):
- In-flight active counter: `p_in (t + 1) + ack t = p_in t + act t`, `p_in 0 = 0`,
  with bounded-lag invariant `p_in t <= inFlightCount tau_d act t`.
- In-flight breach counter: `P_in (t + 1) + err_obs t = P_in t + err_true t`, `P_in 0 = 0`,
  with physical subset conservation `err_obs t <= ack t` and `P_in t <= p_in t`.
- Causal escrow gate: `act t = if 0 < a_conf t - g_aci * (p_in t : ℝ) then 1 else 0`.
Under `0 < a_max` and cap guard `(tau_d : ℝ) * g_aci <= a_max`:
1. Both observable escrow state `e_obs t := a_conf t - g_aci * p_in t` and true settled state
   `a_true t := a_conf t - g_aci * P_in t` satisfy `-g_aci * (1 - a_tgt) < e_obs t <= a_true t <= a_max`.
2. `err_true` obeys the exact zero-delay suffix envelope `suffixCap a_tgt (a_max/g_aci + 1 - a_tgt) k`
   (even under batched `err_obs t > 1`, because `err_obs t` cancels identically in `a_true`).
3. **Delay-free sharp dwell bound**: every lockout terminates within `D_0` ticks for ALL `tau_d : ℕ`
   whenever `1 - a_tgt <= D_0 * a_tgt`.
-/
theorem thm11b_ack_tracked_variable_delay_credit_escrow
    (a_max g_aci a_tgt : ℝ)
    (tau_d D_0 : ℕ)
    (ha_max : 0 < a_max)
    (hg : 0 < g_aci)
    (ha_tgt_pos : 0 < a_tgt)
    (ha_tgt_lt : a_tgt < 1)
    (h_cap_guard : (tau_d : ℝ) * g_aci ≤ a_max)
    (hD0 : 1 - a_tgt ≤ (D_0 : ℝ) * a_tgt)
    (a_conf : ℕ → ℝ)
    (act err_true ack err_obs p_in P_in : ℕ → ℕ)
    (h0_lo : -g_aci * (1 - a_tgt) < a_conf 0)
    (h0_hi : a_conf 0 ≤ a_max)
    (hp0 : p_in 0 = 0)
    (h_p_step : ∀ t, p_in (t + 1) + ack t = p_in t + act t)
    (h_P_step : ∀ t, P_in (t + 1) + err_obs t = P_in t + err_true t)
    (h_obs_le_ack : ∀ t, err_obs t ≤ ack t)
    (h_P_le_p : ∀ t, P_in t ≤ p_in t)
    (h_lag_bound : ∀ t, p_in t ≤ inFlightCount tau_d act t)
    (h_act_rule : ∀ t, act t = if 0 < a_conf t - g_aci * (p_in t : ℝ) then 1 else 0)
    (h_err_le_act : ∀ t, err_true t ≤ act t)
    (h_step : ∀ t, a_conf (t + 1) = sbAciStep a_max g_aci a_tgt (a_conf t) (err_obs t : ℝ)) :
    let e_obs : ℕ → ℝ := fun t => a_conf t - g_aci * (p_in t : ℝ)
    let a_true : ℕ → ℝ := fun t => a_conf t - g_aci * (P_in t : ℝ)
    (∀ t, -g_aci * (1 - a_tgt) < e_obs t ∧ e_obs t ≤ a_true t ∧ a_true t ≤ a_max) ∧
    (∀ s k : ℕ,
      (((Finset.range k).sum (fun j => err_true (s + j)) : ℕ) : ℤ) ≤
        suffixCap a_tgt (a_max / g_aci + 1 - a_tgt) k) ∧
    (∀ s : ℕ, ∃ k ≤ D_0, act (s + k) = 1) := by
  intro e_obs a_true
  have hact_bin : ∀ t, act t ≤ 1 := by
    intro t; rw [h_act_rule t]; split_ifs <;> omega
  have herr_bin : ∀ t, err_true t ≤ 1 := fun t => le_trans (h_err_le_act t) (hact_bin t)
  have hp_le_tau : ∀ t, p_in t ≤ tau_d := fun t =>
    le_trans (h_lag_bound t) (inFlightCount_le tau_d act hact_bin t)
  have h_core : ∀ t, -g_aci * (1 - a_tgt) < e_obs t ∧ a_conf t ≤ a_max := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, h0_hi⟩
      dsimp only [e_obs]
      rw [hp0]; simp only [Nat.cast_zero, mul_zero, sub_zero]
      exact h0_lo
    | succ k ih =>
      have hst := h_step k
      unfold sbAciStep at hst
      have hac_le : a_conf (k + 1) ≤ a_max := by rw [hst]; exact min_le_left _ _
      refine ⟨?_, hac_le⟩
      dsimp only [e_obs]
      rw [hst]
      have hp_step : (p_in (k + 1) : ℝ) + (ack k : ℝ) = (p_in k : ℝ) + (act k : ℝ) := by
        exact_mod_cast h_p_step k
      have hpk1_le : (p_in (k + 1) : ℝ) ≤ (tau_d : ℝ) := by exact_mod_cast hp_le_tau (k + 1)
      rcases min_cases a_max (a_conf k + g_aci * (a_tgt - (err_obs k : ℝ))) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin]
        have : 0 ≤ a_max - g_aci * (p_in (k + 1) : ℝ) := by nlinarith [h_cap_guard, hpk1_le, hg]
        nlinarith [hg, ha_tgt_lt]
      · rw [hmin]
        have hrefund_nn : 0 ≤ (ack k : ℝ) - (err_obs k : ℝ) := by
          have : (err_obs k : ℝ) ≤ (ack k : ℝ) := by exact_mod_cast h_obs_le_ack k
          linarith
        have h_rew :
            a_conf k + g_aci * (a_tgt - (err_obs k : ℝ)) - g_aci * (p_in (k + 1) : ℝ) =
              e_obs k + g_aci * (a_tgt - (act k : ℝ)) + g_aci * ((ack k : ℝ) - (err_obs k : ℝ)) := by
          dsimp only [e_obs]; nlinarith [hp_step]
        rw [h_rew]
        by_cases hpos : 0 < e_obs k
        · have ha1 : (act k : ℝ) ≤ 1 := by exact_mod_cast hact_bin k
          nlinarith [hpos, ha1, hrefund_nn, hg]
        · have ha0 : act k = 0 := by rw [h_act_rule k]; dsimp only [e_obs] at hpos; simp [hpos]
          rw [ha0]; simp only [Nat.cast_zero, sub_zero]
          nlinarith [ih.1, hrefund_nn, hg, ha_tgt_pos]
  have h_inv : ∀ t, -g_aci * (1 - a_tgt) < e_obs t ∧ e_obs t ≤ a_true t ∧ a_true t ≤ a_max := by
    intro t
    have he_le_at : e_obs t ≤ a_true t := by
      dsimp only [e_obs, a_true]
      have hcast : (P_in t : ℝ) ≤ (p_in t : ℝ) := by exact_mod_cast h_P_le_p t
      nlinarith [hg, hcast]
    have hat_le : a_true t ≤ a_max := by
      dsimp only [a_true]
      have hnn : 0 ≤ g_aci * (P_in t : ℝ) := mul_nonneg (le_of_lt hg) (Nat.cast_nonneg _)
      linarith [(h_core t).2]
    exact ⟨(h_core t).1, he_le_at, hat_le⟩
  have h_suf : ∀ s k : ℕ,
      (((Finset.range k).sum (fun j => err_true (s + j)) : ℕ) : ℤ) ≤
        suffixCap a_tgt (a_max / g_aci + 1 - a_tgt) k := by
    have hat_step : ∀ t, a_true (t + 1) ≤ a_true t + g_aci * (a_tgt - (err_true t : ℝ)) := by
      intro t; dsimp only [a_true]
      have hmin : a_conf (t + 1) ≤ a_conf t + g_aci * (a_tgt - (err_obs t : ℝ)) := by
        rw [h_step t]; unfold sbAciStep; exact min_le_right _ _
      have hP_step_r : (P_in (t + 1) : ℝ) + (err_obs t : ℝ) = (P_in t : ℝ) + (err_true t : ℝ) := by
        exact_mod_cast h_P_step t
      nlinarith [hmin, hP_step_r, hg]
    have hmul_a : g_aci * (a_max / g_aci) = a_max := mul_div_cancel₀ a_max (ne_of_gt hg)
    exact suffixCap_of_telescoping_bounds g_aci a_tgt (a_max / g_aci + 1 - a_tgt)
      (-g_aci * (1 - a_tgt)) a_max 0 hg a_true err_true err_true herr_bin
      (fun t => lt_of_lt_of_le (h_inv t).1 (h_inv t).2.1) (fun t => (h_inv t).2.2)
      hat_step (fun _ _ => by linarith) (by nlinarith)
  have h_dwell : ∀ s : ℕ, ∃ k ≤ D_0, act (s + k) = 1 := by
    intro s
    by_contra h_none
    push Not at h_none
    have h_all_e_le : ∀ k ≤ D_0, e_obs (s + k) ≤ 0 ∧ act (s + k) = 0 := by
      intro k hk
      have hne1 : act (s + k) ≠ 1 := h_none k hk
      have ha_eq : act (s + k) = if 0 < e_obs (s + k) then 1 else 0 := h_act_rule (s + k)
      by_cases hpos : 0 < e_obs (s + k)
      · rw [if_pos hpos] at ha_eq; exact absurd ha_eq hne1
      · push Not at hpos
        rw [if_neg (not_lt.mpr hpos)] at ha_eq
        exact ⟨hpos, ha_eq⟩
    have h_lb : ∀ k ≤ D_0, e_obs s + (k : ℝ) * (g_aci * a_tgt) ≤ e_obs (s + k) := by
      intro k hk
      induction k with
      | zero => simp
      | succ m ih =>
        have hm : m ≤ D_0 := Nat.le_of_succ_le hk
        have hact_m0 : act (s + m) = 0 := (h_all_e_le m hm).2
        have he_next_le : e_obs (s + m + 1) ≤ 0 := by
          rw [Nat.add_assoc]; exact (h_all_e_le (m + 1) hk).1
        have hst := h_step (s + m)
        unfold sbAciStep at hst
        have h_no_clamp : a_conf (s + m) + g_aci * (a_tgt - (err_obs (s + m) : ℝ)) < a_max := by
          by_contra hge; push Not at hge
          have h_eq_max : a_conf (s + m + 1) = a_max := by rw [hst, min_eq_left hge]
          have h_contra : 0 < e_obs (s + m + 1) := by
            dsimp only [e_obs]
            rw [h_eq_max]
            cases tau_d with
            | zero =>
              have hpz : p_in (s + m + 1) = 0 := by
                have := h_lag_bound (s + m + 1); simp [inFlightCount] at this; omega
              rw [hpz]; simp [ha_max]
            | succ td' =>
              have h_pin_lt : p_in (s + m + 1) ≤ td' := by
                have h_le_win := h_lag_bound (s + m + 1)
                have h_win_le : inFlightCount (td' + 1) act (s + m + 1) ≤ td' := by
                  unfold inFlightCount
                  have h_mem : s + m ∈ Finset.Ico (s + m + 1 - (td' + 1)) (s + m + 1) := by
                    simp only [Finset.mem_Ico]; omega
                  have h_erase := Finset.add_sum_erase (Finset.Ico (s + m + 1 - (td' + 1)) (s + m + 1)) act h_mem
                  rw [hact_m0, zero_add] at h_erase
                  rw [← h_erase]
                  calc
                    ((Finset.Ico (s + m + 1 - (td' + 1)) (s + m + 1)).erase (s + m)).sum act
                        ≤ ((Finset.Ico (s + m + 1 - (td' + 1)) (s + m + 1)).erase (s + m)).sum (fun _ => (1 : ℕ)) :=
                          Finset.sum_le_sum (fun j _ => hact_bin j)
                    _ = ((Finset.Ico (s + m + 1 - (td' + 1)) (s + m + 1)).erase (s + m)).card := by simp
                    _ = (Finset.Ico (s + m + 1 - (td' + 1)) (s + m + 1)).card - 1 := Finset.card_erase_of_mem h_mem
                    _ ≤ td' := by simp [Nat.card_Ico]; omega
                omega
              have hcast_p : (p_in (s + m + 1) : ℝ) ≤ (td' : ℝ) := by exact_mod_cast h_pin_lt
              have hcast_g : ((td' + 1 : ℕ) : ℝ) * g_aci ≤ a_max := h_cap_guard
              push_cast at hcast_g
              nlinarith [hcast_p, hcast_g, hg]
          linarith
        have hac_next : a_conf (s + m + 1) = a_conf (s + m) + g_aci * (a_tgt - (err_obs (s + m) : ℝ)) := by
          rw [hst, min_eq_right (le_of_lt h_no_clamp)]
        have hp_step : (p_in (s + m + 1) : ℝ) + (ack (s + m) : ℝ) = (p_in (s + m) : ℝ) + (act (s + m) : ℝ) := by
          exact_mod_cast h_p_step (s + m)
        have hrefund_nn : 0 ≤ (ack (s + m) : ℝ) - (err_obs (s + m) : ℝ) := by
          have : (err_obs (s + m) : ℝ) ≤ (ack (s + m) : ℝ) := by exact_mod_cast h_obs_le_ack (s + m)
          linarith
        have h_e_step : e_obs (s + (m + 1)) = e_obs (s + m) + g_aci * a_tgt +
            g_aci * ((ack (s + m) : ℝ) - (err_obs (s + m) : ℝ)) := by
          rw [← Nat.add_assoc]
          dsimp only [e_obs]
          rw [hac_next, hact_m0] at *
          simp only [Nat.cast_zero, add_zero] at hp_step
          nlinarith [hp_step]
        have him := ih hm
        push_cast
        nlinarith [h_e_step, hrefund_nn, hg, him]
    have hD_le := (h_all_e_le D_0 (le_refl D_0)).1
    have hD_lb := h_lb D_0 (le_refl D_0)
    have hlo_s := (h_inv s).1
    nlinarith [hD_le, hD_lb, hlo_s, hD0, hg]
  exact ⟨h_inv, h_suf, h_dwell⟩

/--
Theorem 11b FIFO Specialization (Constant Lossless Delay Corollary):
Specializes `thm11b_ack_tracked_variable_delay_credit_escrow` directly to constant FIFO
delay (`p_in = inFlightCount tau_d act`, `ack = obsDelayed tau_d act`).
-/
theorem thm11b_credit_escrow_delay_compensation
    (a_max g_aci a_tgt : ℝ)
    (tau_d D_0 : ℕ)
    (ha_max : 0 < a_max)
    (hg : 0 < g_aci)
    (ha_tgt_pos : 0 < a_tgt)
    (ha_tgt_lt : a_tgt < 1)
    (h_cap_guard : (tau_d : ℝ) * g_aci ≤ a_max)
    (hD0 : 1 - a_tgt ≤ (D_0 : ℝ) * a_tgt)
    (a_conf : ℕ → ℝ)
    (act err_true : ℕ → ℕ)
    (h0_lo : -g_aci * (1 - a_tgt) < a_conf 0)
    (h0_hi : a_conf 0 ≤ a_max)
    (h_act_rule : ∀ t, act t = if 0 < a_conf t - g_aci * (inFlightCount tau_d act t : ℝ) then 1 else 0)
    (h_err_le_act : ∀ t, err_true t ≤ act t)
    (h_step : ∀ t, a_conf (t + 1) = sbAciStep a_max g_aci a_tgt (a_conf t) (obsDelayed tau_d err_true t : ℝ)) :
    let p_in : ℕ → ℕ := inFlightCount tau_d act
    let P_in : ℕ → ℕ := inFlightCount tau_d err_true
    let e_obs : ℕ → ℝ := fun t => a_conf t - g_aci * (p_in t : ℝ)
    let a_true : ℕ → ℝ := fun t => a_conf t - g_aci * (P_in t : ℝ)
    (∀ t, -g_aci * (1 - a_tgt) < e_obs t ∧ e_obs t ≤ a_true t ∧ a_true t ≤ a_max) ∧
    (∀ s k : ℕ,
      (((Finset.range k).sum (fun j => err_true (s + j)) : ℕ) : ℤ) ≤
        suffixCap a_tgt (a_max / g_aci + 1 - a_tgt) k) ∧
    (∀ s : ℕ, ∃ k ≤ D_0, act (s + k) = 1) := by
  exact thm11b_ack_tracked_variable_delay_credit_escrow a_max g_aci a_tgt tau_d D_0
    ha_max hg ha_tgt_pos ha_tgt_lt h_cap_guard hD0 a_conf act err_true
    (obsDelayed tau_d act) (obsDelayed tau_d err_true)
    (inFlightCount tau_d act) (inFlightCount tau_d err_true)
    h0_lo h0_hi (inFlightCount_zero tau_d act)
    (inFlightCount_succ tau_d act) (inFlightCount_succ tau_d err_true)
    (fun t => by unfold obsDelayed; split_ifs; exact h_err_le_act _; exact le_refl 0)
    (inFlightCount_mono tau_d err_true act h_err_le_act)
    (fun _ => le_refl _)
    h_act_rule h_err_le_act h_step

/--
Theorem 11b Variable-Delay BDP Throughput Dichotomy:
Under zero-miss operation (`err_obs == 0`) starting from `a_conf 0 = a_max` and arbitrary
bounded variable delay (`p_in t <= inFlightCount tau_d act t`):
1. Strict BDP headroom (`tau_d * g_aci < a_max`) sustains 100% continuous active throughput
   (`forall t, act t = 1`) for EVERY variable-delay arrival pattern `0 <= lag(t) <= tau_d`.
2. Worst-case maximum-lag realizations (`p_in = inFlightCount tau_d act`) with insufficient BDP
   (`1 <= tau_d /\ a_max <= tau_d * g_aci`) force mandatory escrow throttling within every
   `tau_d + 1` ticks (`forall s, exists k <= tau_d, act (s + k) = 0`).
-/
theorem thm11b_ack_tracked_bdp_throughput_dichotomy
    (a_max g_aci a_tgt : ℝ)
    (tau_d : ℕ)
    (hg : 0 < g_aci)
    (ha_tgt_pos : 0 < a_tgt)
    (a_conf : ℕ → ℝ)
    (act p_in : ℕ → ℕ)
    (h0_max : a_conf 0 = a_max)
    (h_lag_bound : ∀ t, p_in t ≤ inFlightCount tau_d act t)
    (h_act_rule : ∀ t, act t = if 0 < a_conf t - g_aci * (p_in t : ℝ) then 1 else 0)
    (h_step0 : ∀ t, a_conf (t + 1) = sbAciStep a_max g_aci a_tgt (a_conf t) 0) :
    ((tau_d : ℝ) * g_aci < a_max → ∀ t : ℕ, act t = 1) ∧
    ((∀ t, p_in t = inFlightCount tau_d act t) → 1 ≤ tau_d → a_max ≤ (tau_d : ℝ) * g_aci →
      ∀ s : ℕ, ∃ k ≤ tau_d, act (s + k) = 0) := by
  have ha_const : ∀ t, a_conf t = a_max := by
    intro t
    induction t with
    | zero => exact h0_max
    | succ k ih =>
      rw [h_step0 k, ih]; unfold sbAciStep
      exact min_eq_left (by nlinarith [hg, ha_tgt_pos])
  have hact_bin : ∀ t, act t ≤ 1 := by
    intro t; rw [h_act_rule t]; split_ifs <;> omega
  constructor
  · intro h_strict t
    rw [h_act_rule t, ha_const t]
    have hp_le : (p_in t : ℝ) ≤ (tau_d : ℝ) := by
      exact_mod_cast le_trans (h_lag_bound t) (inFlightCount_le tau_d act hact_bin t)
    have hpos : 0 < a_max - g_aci * (p_in t : ℝ) := by nlinarith
    simp [hpos]
  · intro h_fifo htau_ge1 h_le s
    by_contra h_all1
    push Not at h_all1
    have h_eq1 : ∀ k ≤ tau_d, act (s + k) = 1 := by
      intro k hk
      have hne0 : act (s + k) ≠ 0 := h_all1 k hk
      have hb := hact_bin (s + k)
      omega
    have h_pin_eq : p_in (s + tau_d) = tau_d := by
      rw [h_fifo (s + tau_d)]
      unfold inFlightCount
      have hsub : s + tau_d - tau_d = s := by omega
      rw [hsub]
      calc
        (Finset.Ico s (s + tau_d)).sum act
            = (Finset.Ico s (s + tau_d)).sum (fun _ => (1 : ℕ)) := by
              refine Finset.sum_congr rfl (fun j hj => ?_)
              have hmem := Finset.mem_Ico.mp hj
              have : j = s + (j - s) := by omega
              rw [this]; exact h_eq1 (j - s) (by omega)
        _ = tau_d := by simp [Nat.card_Ico]
    have h_at_end := h_act_rule (s + tau_d)
    rw [ha_const (s + tau_d), h_pin_eq] at h_at_end
    have h_not_pos : ¬ (0 < a_max - g_aci * (tau_d : ℝ)) := by linarith
    rw [if_neg h_not_pos] at h_at_end
    have h1 := h_eq1 tau_d (le_refl tau_d)
    omega

/--
Theorem 11b Corollary (Two-Sided Bandwidth-Delay Product Throughput Dichotomy):
Under zero-miss operation (`err_true == 0`) starting from `a_conf 0 = a_max`:
1. Strict BDP headroom (`tau_d * g_aci < a_max`) sustains 100% continuous active throughput (`forall t, act t = 1`).
2. Insufficient BDP (`1 <= tau_d /\ a_max <= tau_d * g_aci`) forces mandatory escrow throttling
   (`forall s, exists k <= tau_d, act (s + k) = 0`), capping zero-miss throughput at `<= tau_d / (tau_d + 1)`.
-/
theorem thm11b_escrow_bdp_throughput_dichotomy
    (a_max g_aci a_tgt : ℝ)
    (tau_d : ℕ)
    (hg : 0 < g_aci)
    (ha_tgt_pos : 0 < a_tgt)
    (a_conf : ℕ → ℝ)
    (act : ℕ → ℕ)
    (h0_max : a_conf 0 = a_max)
    (h_act_rule : ∀ t, act t = if 0 < a_conf t - g_aci * (inFlightCount tau_d act t : ℝ) then 1 else 0)
    (h_step0 : ∀ t, a_conf (t + 1) = sbAciStep a_max g_aci a_tgt (a_conf t) 0) :
    ((tau_d : ℝ) * g_aci < a_max → ∀ t : ℕ, act t = 1) ∧
    (1 ≤ tau_d → a_max ≤ (tau_d : ℝ) * g_aci → ∀ s : ℕ, ∃ k ≤ tau_d, act (s + k) = 0) := by
  have h := thm11b_ack_tracked_bdp_throughput_dichotomy a_max g_aci a_tgt tau_d hg ha_tgt_pos
    a_conf act (inFlightCount tau_d act) h0_max (fun _ => le_refl _) h_act_rule h_step0
  exact ⟨h.1, h.2 (fun _ => rfl)⟩


end SelfBoundingACICBF
