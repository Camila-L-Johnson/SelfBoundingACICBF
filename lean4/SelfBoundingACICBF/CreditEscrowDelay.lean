/-
SelfBoundingACICBF/CreditEscrowDelay.lean
=========================================
Module 6 of 7: First-Principles Raw Delayed Feedback (Theorem 11a),
Kung (1994) ACK-Tracked Variable-Delay Credit-Escrow (Theorem 11b),
Coupled Delay-Rounding Escrow (Theorem 11c), and Outbound Actuation Lag (Theorem 11d).
-/

import SelfBoundingACICBF.TokenBucket
import SelfBoundingACICBF.FosterLyapunov

namespace SelfBoundingACICBF

open Finset

/-! ## Section 4: First-Principles Raw Delay & Credit-Escrow Delay Compensation (Theorems 11a, 11b) -/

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


/-! ## Section 4.1: Coupled Variable-Delay & Post-Clamp Rounding Credit-Escrow, and Outbound Actuation Lag -/

private lemma exists_last_breach_in_window (e : ℕ → ℕ) (s k : ℕ)
    (h_pos : 0 < (Finset.range k).sum (fun j => e (s + j))) :
    ∃ m < k, e (s + m) ≠ 0 ∧ ∀ j, m < j → j < k → e (s + j) = 0 := by
  induction k with
  | zero => simp at h_pos
  | succ n ih =>
    rw [Finset.sum_range_succ] at h_pos
    by_cases hn : e (s + n) ≠ 0
    · exact ⟨n, Nat.lt_succ_self n, hn, fun j h1 h2 => by omega⟩
    · push Not at hn
      have h_prev : 0 < (Finset.range n).sum (fun j => e (s + j)) := by omega
      obtain ⟨m, hm_lt, hm_ne, hm_zero⟩ := ih h_prev
      refine ⟨m, Nat.lt_succ_of_lt hm_lt, hm_ne, fun j h1 h2 => ?_⟩
      by_cases hjn : j < n
      · exact hm_zero j h1 hjn
      · have hjeq : j = n := by omega
        rw [hjeq]; exact hn

private lemma sum_eq_prefix_of_tail_zero (f : ℕ → ℕ) (k m : ℕ) (hm : m < k)
    (h_tail : ∀ j, m < j → j < k → f j = 0) :
    (Finset.range k).sum f = (Finset.range (m + 1)).sum f := by
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases hmn : m = n
    · subst hmn; rfl
    · have hm_lt : m < n := by omega
      rw [Finset.sum_range_succ]
      have hfn : f n = 0 := h_tail n hm_lt (Nat.lt_succ_self n)
      rw [hfn, add_zero]
      exact ih hm_lt (fun j h1 h2 => h_tail j h1 (Nat.lt_succ_of_lt h2))

private lemma coupled_true_telescoping_le
    (g_aci a_tgt d_a : ℝ)
    (a_true : ℕ → ℝ)
    (err_true : ℕ → ℕ)
    (h_step_le : ∀ t, a_true (t + 1) ≤ a_true t + g_aci * (a_tgt - (err_true t : ℝ)) + d_a)
    (s m : ℕ) :
    a_true (s + m) ≤ a_true s + (m : ℝ) * (g_aci * a_tgt + d_a) -
      g_aci * (((Finset.range m).sum (fun j => err_true (s + j)) : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hstep := h_step_le (s + n)
    have hidx : s + (n + 1) = (s + n) + 1 := by omega
    rw [hidx, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    nlinarith [hstep, ih]

private lemma coupled_suffixCap_of_last_breach
    (g_aci a_tgt d_a a_max : ℝ)
    (hg : 0 < g_aci)
    (ha_max : 0 < a_max)
    (ha_tgt_pos : 0 < a_tgt)
    (ha_tgt_lt : a_tgt < 1)
    (hd_nn : 0 ≤ d_a)
    (a_true : ℕ → ℝ)
    (err_true : ℕ → ℕ)
    (h_bin : ∀ t, err_true t ≤ 1)
    (h_upper : ∀ t, a_true t ≤ a_max + d_a)
    (h_pos_on_err : ∀ t, err_true t = 1 → 0 < a_true t)
    (h_step_le : ∀ t, a_true (t + 1) ≤ a_true t + g_aci * (a_tgt - (err_true t : ℝ)) + d_a) :
    ∀ s k : ℕ,
      (((Finset.range k).sum (fun j => err_true (s + j)) : ℕ) : ℤ) ≤
        suffixCap (a_tgt + d_a / g_aci) (a_max / g_aci + 1 - a_tgt) k := by
  intro s k
  cases k with
  | zero => simp [suffixCap]
  | succ n =>
    unfold suffixCap
    set a_eff : ℝ := a_tgt + d_a / g_aci
    set beta_post : ℝ := a_max / g_aci + 1 - a_tgt
    have h_le_len : (Finset.range (n + 1)).sum (fun j => err_true (s + j)) ≤ n + 1 := by
      calc
        (Finset.range (n + 1)).sum (fun j => err_true (s + j))
            ≤ (Finset.range (n + 1)).sum (fun _ => 1) :=
          Finset.sum_le_sum (fun j _ => h_bin (s + j))
        _ = n + 1 := by simp
    have h_strict_bound :
        (((Finset.range (n + 1)).sum (fun j => err_true (s + j)) : ℕ) : ℝ) <
          ((n + 1 : ℕ) : ℝ) * a_eff + beta_post := by
      have ha_eff_pos : 0 < a_eff := by
        dsimp only [a_eff]
        have hdiv : 0 ≤ d_a / g_aci := div_nonneg hd_nn (le_of_lt hg)
        linarith
      have hbeta_pos : 0 < beta_post := by
        dsimp only [beta_post]
        have hdiv : 0 < a_max / g_aci := div_pos ha_max hg
        linarith
      by_cases hzero : (Finset.range (n + 1)).sum (fun j => err_true (s + j)) = 0
      · rw [hzero, Nat.cast_zero]
        have hka_nn : 0 ≤ ((n + 1 : ℕ) : ℝ) * a_eff := mul_nonneg (Nat.cast_nonneg _) (le_of_lt ha_eff_pos)
        linarith
      · have hpos_sum : 0 < (Finset.range (n + 1)).sum (fun j => err_true (s + j)) :=
          Nat.pos_of_ne_zero hzero
        obtain ⟨m, hm_lt, hm_ne, hm_tail⟩ := exists_last_breach_in_window err_true s (n + 1) hpos_sum
        have hm_eq1 : err_true (s + m) = 1 := by
          have hle := h_bin (s + m); omega
        have hsum_eq :
            (Finset.range (n + 1)).sum (fun j => err_true (s + j)) =
              (Finset.range (m + 1)).sum (fun j => err_true (s + j)) :=
          sum_eq_prefix_of_tail_zero (fun j => err_true (s + j)) (n + 1) m hm_lt hm_tail
        rw [hsum_eq, Finset.sum_range_succ, hm_eq1, Nat.cast_add, Nat.cast_one]
        have htele := coupled_true_telescoping_le g_aci a_tgt d_a a_true err_true h_step_le s m
        have hpos_m : 0 < a_true (s + m) := h_pos_on_err (s + m) hm_eq1
        have hup_s : a_true s ≤ a_max + d_a := h_upper s
        have h_mul_bound :
            g_aci * ((((Finset.range m).sum (fun j => err_true (s + j)) : ℕ) : ℝ) + 1) <
              a_max + d_a + (m : ℝ) * (g_aci * a_tgt + d_a) + g_aci := by
          linarith
        have hm1_le_k : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hm_lt)
        have h_ga_mul_eff : g_aci * a_eff = g_aci * a_tgt + d_a := by
          dsimp only [a_eff]
          rw [mul_add, mul_div_cancel₀ d_a (ne_of_gt hg)]
        have h_ga_mul_beta : g_aci * beta_post = a_max + g_aci * (1 - a_tgt) := by
          dsimp only [beta_post]
          have hdiv : g_aci * (a_max / g_aci) = a_max := mul_div_cancel₀ a_max (ne_of_gt hg)
          linarith
        have h_rhs_scaled :
            a_max + d_a + (m : ℝ) * (g_aci * a_tgt + d_a) + g_aci ≤
              g_aci * (((n + 1 : ℕ) : ℝ) * a_eff + beta_post) := by
          have hm_le_k1 : (m : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by
            calc
              (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; rfl
              _ ≤ ((n + 1 : ℕ) : ℝ) := hm1_le_k
          have h1 : ((m : ℝ) + 1) * (g_aci * a_eff) ≤ ((n + 1 : ℕ) : ℝ) * (g_aci * a_eff) :=
            mul_le_mul_of_nonneg_right hm_le_k1 (mul_nonneg (le_of_lt hg) (le_of_lt ha_eff_pos))
          have h_expand_l : a_max + d_a + (m : ℝ) * (g_aci * a_tgt + d_a) + g_aci =
              ((m : ℝ) + 1) * (g_aci * a_eff) + g_aci * beta_post := by
            rw [h_ga_mul_eff, h_ga_mul_beta]; ring
          have h_expand_r : g_aci * (((n + 1 : ℕ) : ℝ) * a_eff + beta_post) =
              ((n + 1 : ℕ) : ℝ) * (g_aci * a_eff) + g_aci * beta_post := by ring
          linarith
        have h_combined :
            g_aci * ((((Finset.range m).sum (fun j => err_true (s + j)) : ℕ) : ℝ) + 1) <
              g_aci * (((n + 1 : ℕ) : ℝ) * a_eff + beta_post) := lt_of_lt_of_le h_mul_bound h_rhs_scaled
        exact (mul_lt_mul_iff_right₀ hg).mp h_combined
    refine le_min (by exact_mod_cast h_le_len) ?_
    have hlt_ceil : (((Finset.range (n + 1)).sum (fun j => err_true (s + j)) : ℕ) : ℤ) <
        ⌈((n + 1 : ℕ) : ℝ) * a_eff + beta_post⌉ := by
      exact Int.lt_ceil.mpr (by exact_mod_cast h_strict_bound)
    omega

private lemma coupled_lag_window_descent
    (h : ℕ → ℝ) (err_true : ℕ → ℕ) (B_max d_h : ℝ) (cutoff : ℕ)
    (hB_nn : 0 ≤ B_max) (hdh_nn : 0 ≤ d_h)
    (h_dyn_hit : ∀ t, err_true t = 1 → h (t + 1) ≥ h t - B_max - d_h)
    (h_dyn_ok : ∀ t, err_true t = 0 → h (t + 1) ≥ h t)
    (h_err_bit : ∀ t, err_true t = 0 ∨ err_true t = 1)
    (h_zero_after : ∀ t, cutoff ≤ t → err_true t = 0)
    (t : ℕ) :
    h t ≥ h 0 - ((min t cutoff : ℕ) : ℝ) * (B_max + d_h) := by
  induction t with
  | zero => simp
  | succ n ih =>
    by_cases hlt : n < cutoff
    · have hmin_n : min n cutoff = n := Nat.min_eq_left (le_of_lt hlt)
      have hmin_s : min (n + 1) cutoff = n + 1 := Nat.min_eq_left hlt
      rw [hmin_n] at ih
      rw [hmin_s]
      rcases h_err_bit n with h0 | h1
      · have hs := h_dyn_ok n h0; push_cast; linarith
      · have hs := h_dyn_hit n h1; push_cast; linarith
    · have hge : cutoff ≤ n := Nat.le_of_not_lt hlt
      have hmin_n : min n cutoff = cutoff := Nat.min_eq_right hge
      have hmin_s : min (n + 1) cutoff = cutoff := Nat.min_eq_right (Nat.le_succ_of_le hge)
      rw [hmin_n] at ih
      rw [hmin_s]
      have hs := h_dyn_ok n (h_zero_after n hge)
      linarith

private lemma coupled_dwell_escape
    (a_max g_aci a_tgt d_a : ℝ)
    (tau_d D_pert : ℕ)
    (hg : 0 < g_aci)
    (hd_lt_amax : d_a < a_max)
    (h_cap_coupled : (tau_d : ℝ) * g_aci + d_a ≤ a_max)
    (hD_pert : g_aci * (1 - a_tgt) + d_a ≤ (D_pert : ℝ) * (g_aci * a_tgt - d_a))
    (a_conf eta : ℕ → ℝ)
    (act ack err_obs p_in : ℕ → ℕ)
    (hact_bin : ∀ t, act t ≤ 1)
    (hp_le_tau : ∀ t, p_in t ≤ tau_d)
    (h_p_step : ∀ t, p_in (t + 1) + ack t = p_in t + act t)
    (h_obs_le_ack : ∀ t, err_obs t ≤ ack t)
    (h_lag_bound : ∀ t, p_in t ≤ inFlightCount tau_d act t)
    (h_act_rule : ∀ t, act t = if 0 < a_conf t - g_aci * (p_in t : ℝ) then 1 else 0)
    (h_eta : ∀ t, |eta t| ≤ d_a)
    (h_step : ∀ t, a_conf (t + 1) = sbAciStep a_max g_aci a_tgt (a_conf t) (err_obs t : ℝ) + eta t)
    (h_lo : ∀ t, -g_aci * (1 - a_tgt) - d_a < a_conf t - g_aci * (p_in t : ℝ)) :
    ∀ s : ℕ, ∃ k ≤ D_pert, act (s + k) = 1 := by
  intro s
  let e_obs : ℕ → ℝ := fun t => a_conf t - g_aci * (p_in t : ℝ)
  by_contra h_none
  push Not at h_none
  have h_all_zero : ∀ j ≤ D_pert, act (s + j) = 0 := by
    intro j hj
    have hne := h_none j hj
    have hle := hact_bin (s + j)
    omega
  have h_all_nonpos : ∀ j ≤ D_pert, e_obs (s + j) ≤ 0 := by
    intro j hj
    by_contra hgt
    push Not at hgt
    have h1 : act (s + j) = 1 := by
      rw [h_act_rule (s + j)]; dsimp only [e_obs] at hgt; simp [hgt]
    have h0 := h_all_zero j hj
    omega
  have h_step_rise : ∀ j < D_pert, e_obs (s + j + 1) ≥ e_obs (s + j) + (g_aci * a_tgt - d_a) := by
    intro j hj
    set t := s + j
    have ht_act0 : act t = 0 := h_all_zero j (le_of_lt hj)
    have ht1_nonpos : e_obs (t + 1) ≤ 0 := by
      have := h_all_nonpos (j + 1) (Nat.succ_le_of_lt hj)
      simpa [t, Nat.add_assoc] using this
    have hst := h_step t
    unfold sbAciStep at hst
    have heta_lo : -d_a ≤ eta t := (abs_le.mp (h_eta t)).1
    rcases min_cases a_max (a_conf t + g_aci * (a_tgt - (err_obs t : ℝ))) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · exfalso
      have he_pos : 0 < e_obs (t + 1) := by
        dsimp only [e_obs]
        rw [hst, hmin]
        by_cases htau0 : tau_d = 0
        · have hp0' : p_in (t + 1) = 0 := by
            have hle := hp_le_tau (t + 1); omega
          rw [hp0']; simp only [Nat.cast_zero, mul_zero, sub_zero]
          linarith
        · have htau1 : 1 ≤ tau_d := by omega
          have h_in_win : t ∈ Finset.Ico (t + 1 - tau_d) (t + 1) := by
            rw [Finset.mem_Ico]; omega
          have h_sum_lt : inFlightCount tau_d act (t + 1) ≤ tau_d - 1 := by
            unfold inFlightCount
            have hsplit := Finset.add_sum_erase (Finset.Ico (t + 1 - tau_d) (t + 1)) act h_in_win
            rw [ht_act0, zero_add] at hsplit
            rw [← hsplit]
            calc
              ((Finset.Ico (t + 1 - tau_d) (t + 1)).erase t).sum act
                  ≤ ((Finset.Ico (t + 1 - tau_d) (t + 1)).erase t).sum (fun _ => 1) :=
                Finset.sum_le_sum (fun i _ => hact_bin i)
              _ = ((Finset.Ico (t + 1 - tau_d) (t + 1)).erase t).card := by simp
              _ = (Finset.Ico (t + 1 - tau_d) (t + 1)).card - 1 := Finset.card_erase_of_mem h_in_win
              _ ≤ tau_d - 1 := by simp; omega
          have hp_le' : p_in (t + 1) ≤ tau_d - 1 := le_trans (h_lag_bound (t + 1)) h_sum_lt
          have hp_cast : (p_in (t + 1) : ℝ) ≤ (tau_d : ℝ) - 1 := by
            have h1 : (p_in (t + 1) : ℝ) ≤ ((tau_d - 1 : ℕ) : ℝ) := by exact_mod_cast hp_le'
            have h2 : ((tau_d - 1 : ℕ) : ℝ) = (tau_d : ℝ) - 1 := by
              simpa using Nat.cast_sub (R := ℝ) htau1
            linarith
          have hmul : g_aci * (p_in (t + 1) : ℝ) ≤ g_aci * ((tau_d : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hp_cast (le_of_lt hg)
          have hmul_eq : g_aci * ((tau_d : ℝ) - 1) = (tau_d : ℝ) * g_aci - g_aci := by ring
          linarith [h_cap_coupled, hmul, hmul_eq, hg, heta_lo]
      linarith
    · have hp_step : (p_in (t + 1) : ℝ) + (ack t : ℝ) = (p_in t : ℝ) + (act t : ℝ) := by
        exact_mod_cast h_p_step t
      have hrefund_nn : 0 ≤ (ack t : ℝ) - (err_obs t : ℝ) := by
        have : (err_obs t : ℝ) ≤ (ack t : ℝ) := by exact_mod_cast h_obs_le_ack t
        linarith
      have hgr_nn : 0 ≤ g_aci * ((ack t : ℝ) - (err_obs t : ℝ)) :=
        mul_nonneg (le_of_lt hg) hrefund_nn
      have hp_step0 : (p_in (t + 1) : ℝ) + (ack t : ℝ) = (p_in t : ℝ) := by
        rw [ht_act0, Nat.cast_zero, add_zero] at hp_step; exact hp_step
      have hsub : (p_in (t + 1) : ℝ) = (p_in t : ℝ) - (ack t : ℝ) := eq_sub_of_add_eq hp_step0
      have he_eq : e_obs (t + 1) =
          e_obs t + g_aci * a_tgt + g_aci * ((ack t : ℝ) - (err_obs t : ℝ)) + eta t := by
        dsimp only [e_obs]
        rw [hst, hmin, hsub]
        ring
      linarith [he_eq, hgr_nn, heta_lo]
  have h_lin : ∀ m ≤ D_pert, e_obs (s + m) ≥ e_obs s + (m : ℝ) * (g_aci * a_tgt - d_a) := by
    intro m hm
    induction m with
    | zero => simp
    | succ n ih =>
      have hprev := ih (Nat.le_of_succ_le hm)
      have hst := h_step_rise n (Nat.lt_of_succ_le hm)
      have hidx : s + (n + 1) = s + n + 1 := by omega
      rw [hidx, Nat.cast_add, Nat.cast_one]
      linarith
  have h_at_D := h_lin D_pert (le_refl D_pert)
  have h_s_lo : -g_aci * (1 - a_tgt) - d_a < e_obs s := h_lo s
  have h_D_le := h_all_nonpos D_pert (le_refl D_pert)
  linarith

/--
Theorem 11c (Coupled Variable-Delay Credit-Escrow & Post-Clamp IEEE-754 Rounding):
Simultaneously combines variable delay `tau_d >= 0` (`thm11b`) and post-clamp rounding
perturbation `|eta t| <= d_a` (`thm7`) under the coupled cap `(tau_d : ℝ) * g_aci + d_a ≤ a_max`,
strict clamp headroom `d_a < a_max`, and two-sided rounding guard `d_a < g_aci * min(a_tgt, 1 - a_tgt)`:
1. `0 < a_eff < 1` for `a_eff = a_tgt + d_a / g_aci`.
2. Two-sided inductive safety invariant:
   `-g_aci * (1 - a_tgt) - d_a < e_obs t ≤ a_true t ≤ a_max + d_a` for all `t`.
3. Clamped-tick headroom: every clamped tick satisfies `0 ≤ e_obs (t + 1)`, and under strict
   headroom `tau_d * g_aci + d_a < a_max` satisfies `act (t + 1) = 1`.
4. Zero-penalty coupled all-suffix breach cap:
   `sum_{j<k} err_true (s + j) ≤ suffixCap a_eff (a_max / g_aci + 1 - a_tgt) k`.
5. Delay-free perturbed lockout dwell: for every `D_pert : ℕ` satisfying
   `g_aci * (1 - a_tgt) + d_a ≤ D_pert * (g_aci * a_tgt - d_a)`,
   every window `s` satisfies `∃ k ≤ D_pert, act (s + k) = 1`, independent of `tau_d`.
-/
theorem thm11c_coupled_delay_rounding_escrow
    (a_max g_aci a_tgt d_a : ℝ)
    (tau_d D_pert : ℕ)
    (ha_max : 0 < a_max)
    (hg : 0 < g_aci)
    (ha_tgt_pos : 0 < a_tgt)
    (ha_tgt_lt : a_tgt < 1)
    (hd_nn : 0 ≤ d_a)
    (hd_lt_amax : d_a < a_max)
    (hd_lo : d_a < g_aci * a_tgt)
    (hd_hi : d_a < g_aci * (1 - a_tgt))
    (h_cap_coupled : (tau_d : ℝ) * g_aci + d_a ≤ a_max)
    (hD_pert : g_aci * (1 - a_tgt) + d_a ≤ (D_pert : ℝ) * (g_aci * a_tgt - d_a))
    (a_conf eta : ℕ → ℝ)
    (act err_true ack err_obs p_in P_in : ℕ → ℕ)
    (h0_lo : -g_aci * (1 - a_tgt) - d_a < a_conf 0)
    (h0_hi : a_conf 0 ≤ a_max + d_a)
    (hp0 : p_in 0 = 0)
    (h_p_step : ∀ t, p_in (t + 1) + ack t = p_in t + act t)
    (h_P_step : ∀ t, P_in (t + 1) + err_obs t = P_in t + err_true t)
    (h_obs_le_ack : ∀ t, err_obs t ≤ ack t)
    (h_P_le_p : ∀ t, P_in t ≤ p_in t)
    (h_lag_bound : ∀ t, p_in t ≤ inFlightCount tau_d act t)
    (h_act_rule : ∀ t, act t = if 0 < a_conf t - g_aci * (p_in t : ℝ) then 1 else 0)
    (h_err_le_act : ∀ t, err_true t ≤ act t)
    (h_eta : ∀ t, |eta t| ≤ d_a)
    (h_step : ∀ t, a_conf (t + 1) = sbAciStep a_max g_aci a_tgt (a_conf t) (err_obs t : ℝ) + eta t) :
    let e_obs : ℕ → ℝ := fun t => a_conf t - g_aci * (p_in t : ℝ)
    let a_true : ℕ → ℝ := fun t => a_conf t - g_aci * (P_in t : ℝ)
    let a_eff : ℝ := a_tgt + d_a / g_aci
    (0 < a_eff ∧ a_eff < 1) ∧
    (∀ t, -g_aci * (1 - a_tgt) - d_a < e_obs t ∧ e_obs t ≤ a_true t ∧ a_true t ≤ a_max + d_a) ∧
    (∀ t, a_max ≤ a_conf t + g_aci * (a_tgt - (err_obs t : ℝ)) → 0 ≤ e_obs (t + 1)) ∧
    ((tau_d : ℝ) * g_aci + d_a < a_max →
      ∀ t, a_max ≤ a_conf t + g_aci * (a_tgt - (err_obs t : ℝ)) → act (t + 1) = 1) ∧
    (∀ s k : ℕ,
      (((Finset.range k).sum (fun j => err_true (s + j)) : ℕ) : ℤ) ≤
        suffixCap a_eff (a_max / g_aci + 1 - a_tgt) k) ∧
    (∀ s : ℕ, ∃ k ≤ D_pert, act (s + k) = 1) := by
  intro e_obs a_true a_eff
  have hact_bin : ∀ t, act t ≤ 1 := by
    intro t; rw [h_act_rule t]; split_ifs <;> omega
  have herr_bin : ∀ t, err_true t ≤ 1 := fun t => le_trans (h_err_le_act t) (hact_bin t)
  have hp_le_tau : ∀ t, p_in t ≤ tau_d := fun t =>
    le_trans (h_lag_bound t) (inFlightCount_le tau_d act hact_bin t)
  have ha_eff_bounds : 0 < a_eff ∧ a_eff < 1 := by
    dsimp only [a_eff]
    have hdiv_nn : 0 ≤ d_a / g_aci := div_nonneg hd_nn (le_of_lt hg)
    have hdiv_lt : d_a / g_aci < 1 - a_tgt := (div_lt_iff₀ hg).mpr (by linarith)
    exact ⟨by linarith, by linarith⟩
  have h_clamped_nn : ∀ t, a_max ≤ a_conf t + g_aci * (a_tgt - (err_obs t : ℝ)) → 0 ≤ e_obs (t + 1) := by
    intro t hraw
    dsimp only [e_obs]
    have hst := h_step t
    unfold sbAciStep at hst
    rw [hst, min_eq_left hraw]
    have heta_lo : -d_a ≤ eta t := (abs_le.mp (h_eta t)).1
    have hpt1_le : (p_in (t + 1) : ℝ) ≤ (tau_d : ℝ) := by exact_mod_cast hp_le_tau (t + 1)
    nlinarith [h_cap_coupled, hpt1_le, hg, heta_lo]
  have h_clamped_strict_act :
      (tau_d : ℝ) * g_aci + d_a < a_max →
        ∀ t, a_max ≤ a_conf t + g_aci * (a_tgt - (err_obs t : ℝ)) → act (t + 1) = 1 := by
    intro hstrict t hraw
    have he_pos : 0 < a_conf (t + 1) - g_aci * (p_in (t + 1) : ℝ) := by
      have hst := h_step t
      unfold sbAciStep at hst
      rw [hst, min_eq_left hraw]
      have heta_lo : -d_a ≤ eta t := (abs_le.mp (h_eta t)).1
      have hpt1_le : (p_in (t + 1) : ℝ) ≤ (tau_d : ℝ) := by exact_mod_cast hp_le_tau (t + 1)
      nlinarith [hstrict, hpt1_le, hg, heta_lo]
    rw [h_act_rule (t + 1)]
    simp [he_pos]
  have h_core : ∀ t, -g_aci * (1 - a_tgt) - d_a < e_obs t ∧ a_conf t ≤ a_max + d_a := by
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
      have heta_lo : -d_a ≤ eta k := (abs_le.mp (h_eta k)).1
      have heta_hi : eta k ≤ d_a := (abs_le.mp (h_eta k)).2
      have hac_le : a_conf (k + 1) ≤ a_max + d_a := by
        rw [hst]
        have hmin_le : min a_max (a_conf k + g_aci * (a_tgt - (err_obs k : ℝ))) ≤ a_max := min_le_left _ _
        linarith
      refine ⟨?_, hac_le⟩
      dsimp only [e_obs]
      rw [hst]
      have hp_step : (p_in (k + 1) : ℝ) + (ack k : ℝ) = (p_in k : ℝ) + (act k : ℝ) := by
        exact_mod_cast h_p_step k
      rcases min_cases a_max (a_conf k + g_aci * (a_tgt - (err_obs k : ℝ))) with ⟨hmin, hraw⟩ | ⟨hmin, _⟩
      · have hnn := h_clamped_nn k hraw
        dsimp only [e_obs] at hnn
        rw [hst, hmin] at hnn
        rw [hmin]
        nlinarith [hnn, hg, ha_tgt_lt, hd_nn]
      · rw [hmin]
        have hrefund_nn : 0 ≤ (ack k : ℝ) - (err_obs k : ℝ) := by
          have : (err_obs k : ℝ) ≤ (ack k : ℝ) := by exact_mod_cast h_obs_le_ack k
          linarith
        have h_rew :
            a_conf k + g_aci * (a_tgt - (err_obs k : ℝ)) + eta k - g_aci * (p_in (k + 1) : ℝ) =
              e_obs k + g_aci * (a_tgt - (act k : ℝ)) + g_aci * ((ack k : ℝ) - (err_obs k : ℝ)) + eta k := by
          dsimp only [e_obs]
          nlinarith [hp_step]
        rw [h_rew]
        by_cases hpos : 0 < e_obs k
        · have ha1 : (act k : ℝ) ≤ 1 := by exact_mod_cast hact_bin k
          nlinarith [hpos, ha1, hrefund_nn, hg, heta_lo]
        · have ha0 : act k = 0 := by
            rw [h_act_rule k]; dsimp only [e_obs] at hpos; simp [hpos]
          rw [ha0]; simp only [Nat.cast_zero, sub_zero]
          nlinarith [ih.1, hrefund_nn, hg, hd_lo, heta_lo]
  have h_inv : ∀ t, -g_aci * (1 - a_tgt) - d_a < e_obs t ∧ e_obs t ≤ a_true t ∧ a_true t ≤ a_max + d_a := by
    intro t
    have he_le_at : e_obs t ≤ a_true t := by
      dsimp only [e_obs, a_true]
      have hcast : (P_in t : ℝ) ≤ (p_in t : ℝ) := by exact_mod_cast h_P_le_p t
      nlinarith [hg, hcast]
    have hat_le : a_true t ≤ a_max + d_a := by
      dsimp only [a_true]
      have hnn : 0 ≤ g_aci * (P_in t : ℝ) := mul_nonneg (le_of_lt hg) (Nat.cast_nonneg _)
      linarith [(h_core t).2]
    exact ⟨(h_core t).1, he_le_at, hat_le⟩
  have h_pos_on_err : ∀ t, err_true t = 1 → 0 < a_true t := by
    intro t herr1
    have hact1 : act t = 1 := by
      have h1 := h_err_le_act t
      have h2 := hact_bin t
      omega
    have he_pos : 0 < e_obs t := by
      by_contra hle
      have h0 : act t = 0 := by
        rw [h_act_rule t]; dsimp only [e_obs] at hle; simp [hle]
      omega
    exact lt_of_lt_of_le he_pos (h_inv t).2.1
  have h_true_step_le : ∀ t, a_true (t + 1) ≤ a_true t + g_aci * (a_tgt - (err_true t : ℝ)) + d_a := by
    intro t
    dsimp only [a_true]
    have hst := h_step t
    unfold sbAciStep at hst
    have hmin : min a_max (a_conf t + g_aci * (a_tgt - (err_obs t : ℝ))) ≤
        a_conf t + g_aci * (a_tgt - (err_obs t : ℝ)) := min_le_right _ _
    have heta_hi : eta t ≤ d_a := (abs_le.mp (h_eta t)).2
    have hP_step : (P_in (t + 1) : ℝ) + (err_obs t : ℝ) = (P_in t : ℝ) + (err_true t : ℝ) := by
      exact_mod_cast h_P_step t
    nlinarith [hst, hmin, heta_hi, hP_step, hg]
  have h_suf := coupled_suffixCap_of_last_breach g_aci a_tgt d_a a_max
    hg ha_max ha_tgt_pos ha_tgt_lt hd_nn a_true err_true herr_bin
    (fun t => (h_inv t).2.2) h_pos_on_err h_true_step_le
  have h_dwell := coupled_dwell_escape a_max g_aci a_tgt d_a tau_d D_pert
    hg hd_lt_amax h_cap_coupled hD_pert a_conf eta act ack err_obs p_in
    hact_bin hp_le_tau h_p_step h_obs_le_ack h_lag_bound h_act_rule h_eta h_step
    (fun t => (h_inv t).1)
  exact ⟨ha_eff_bounds, h_inv, h_clamped_nn, h_clamped_strict_act, h_suf, h_dwell⟩

/--
Theorem 11c-CEX (Sharpness of Coupled Delay-Rounding Cap `tau_d * g_aci + d_a < a_max`):
Constructs an explicit multi-step zero-breach trajectory satisfying all Credit-Escrow and
post-clamp rounding axioms where `a_max ≤ tau_d * g_aci + d_a` (covering BOTH exact equality
and strict violation) triggers an unprovoked active-dispatch lockout `act tau_d = 0`.
-/
theorem thm11c_coupled_cap_violation_cex
    (a_max g_aci a_tgt d_a : ℝ) (tau_d : ℕ)
    (htau : 1 ≤ tau_d)
    (hg : 0 < g_aci)
    (hd_pos : 0 < d_a)
    (hd_lo : d_a < g_aci * a_tgt)
    (hd_hi : d_a < g_aci * (1 - a_tgt))
    (h_prev_pos : ((tau_d - 1 : ℕ) : ℝ) * g_aci < a_max)
    (h_knife_or_viol : a_max ≤ (tau_d : ℝ) * g_aci + d_a) :
    (0 < a_tgt + d_a / g_aci ∧ a_tgt + d_a / g_aci < 1) ∧
    ∃ a_conf eta : ℕ → ℝ, ∃ act err_true ack err_obs p_in P_in : ℕ → ℕ,
      a_conf 0 = a_max ∧
      (∀ t, err_true t = 0) ∧
      (∀ t, |eta t| ≤ d_a) ∧
      p_in 0 = 0 ∧
      (∀ t, p_in (t + 1) + ack t = p_in t + act t) ∧
      (∀ t, P_in (t + 1) + err_obs t = P_in t + err_true t) ∧
      (∀ t, err_obs t ≤ ack t) ∧
      (∀ t, P_in t ≤ p_in t) ∧
      (∀ t, p_in t ≤ inFlightCount tau_d act t) ∧
      (∀ t, act t = if 0 < a_conf t - g_aci * (p_in t : ℝ) then 1 else 0) ∧
      (∀ t, err_true t ≤ act t) ∧
      (∀ t, a_conf (t + 1) = sbAciStep a_max g_aci a_tgt (a_conf t) (err_obs t : ℝ) + eta t) ∧
      (∀ t < tau_d, act t = 1) ∧
      a_conf tau_d - g_aci * (p_in tau_d : ℝ) ≤ 0 ∧
      act tau_d = 0 ∧
      (a_max < (tau_d : ℝ) * g_aci + d_a → a_conf tau_d - g_aci * (p_in tau_d : ℝ) < 0) := by
  let eta : ℕ → ℝ := fun t => if t + 1 = tau_d then -d_a else 0
  let err_true : ℕ → ℕ := fun _ => 0
  let err_obs : ℕ → ℕ := fun _ => 0
  let P_in : ℕ → ℕ := fun _ => 0
  let a_conf : ℕ → ℝ := fun t =>
    Nat.rec a_max (fun k prev => min a_max (prev + g_aci * a_tgt) + eta k) t
  let act : ℕ → ℕ :=
    Nat.strongRec (motive := fun _ => ℕ) (fun t rec =>
      let p_t := (Finset.Ico (t - tau_d) t).sum (fun i => if hi : i < t then rec i hi else 0)
      if 0 < a_conf t - g_aci * (p_t : ℝ) then 1 else 0)
  have h_act_eq : ∀ t, act t = if 0 < a_conf t - g_aci * (inFlightCount tau_d act t : ℝ) then 1 else 0 := by
    intro t
    have hrec : act t =
        (let p_t := (Finset.Ico (t - tau_d) t).sum (fun i => if hi : i < t then act i else 0)
         if 0 < a_conf t - g_aci * (p_t : ℝ) then 1 else 0) :=
      Nat.strongRec_eq (motive := fun _ => ℕ) (fun t rec =>
        let p_t := (Finset.Ico (t - tau_d) t).sum (fun i => if hi : i < t then rec i hi else 0)
        if 0 < a_conf t - g_aci * (p_t : ℝ) then 1 else 0) t
    rw [hrec]
    dsimp only [inFlightCount]
    have hsum :
        (Finset.Ico (t - tau_d) t).sum (fun i => if hi : i < t then act i else 0) =
          (Finset.Ico (t - tau_d) t).sum act := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hilt : i < t := (Finset.mem_Ico.mp hi).2
      simp [hilt]
    rw [hsum]
    rfl
  let p_in : ℕ → ℕ := fun t => inFlightCount tau_d act t
  let ack : ℕ → ℕ := fun t => obsDelayed tau_d act t
  have h_ac_pre : ∀ t < tau_d, a_conf t = a_max := by
    intro t ht
    induction t with
    | zero => rfl
    | succ k ih =>
      have hk_lt : k < tau_d := by omega
      have hne : k + 1 ≠ tau_d := by omega
      have hprev : a_conf k = a_max := ih hk_lt
      change min a_max (a_conf k + g_aci * a_tgt) + eta k = a_max
      rw [hprev]
      have he0 : eta k = 0 := by dsimp only [eta]; simp [hne]
      have hmin : min a_max (a_max + g_aci * a_tgt) = a_max :=
        min_eq_left (by nlinarith [hd_pos, hd_lo])
      rw [hmin, he0, add_zero]
  have h_ac_tau : a_conf tau_d = a_max - d_a := by
    have hidx : tau_d = (tau_d - 1) + 1 := by omega
    rw [hidx]
    change min a_max (a_conf (tau_d - 1) + g_aci * a_tgt) + eta (tau_d - 1) = a_max - d_a
    have hprev : a_conf (tau_d - 1) = a_max := h_ac_pre (tau_d - 1) (by omega)
    rw [hprev]
    have he_neg : eta (tau_d - 1) = -d_a := by dsimp only [eta]; simp [← hidx]
    have hmin : min a_max (a_max + g_aci * a_tgt) = a_max :=
      min_eq_left (by nlinarith [hd_pos, hd_lo])
    rw [hmin, he_neg]; ring
  have h_act_pre : ∀ t < tau_d, act t = 1 := by
    intro t ht
    induction t using Nat.strong_induction_on with
    | h k ih =>
      rw [h_act_eq k, h_ac_pre k ht]
      have hpk : inFlightCount tau_d act k = k := by
        unfold inFlightCount
        have hsub : k - tau_d = 0 := by omega
        rw [hsub]
        calc
          (Finset.Ico 0 k).sum act = (Finset.Ico 0 k).sum (fun _ => 1) :=
            Finset.sum_congr rfl (fun i hi => ih i (Finset.mem_Ico.mp hi).2 (by have := (Finset.mem_Ico.mp hi).2; omega))
          _ = k := by simp
      rw [hpk]
      have hk_le : (k : ℝ) ≤ ((tau_d - 1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ tau_d - 1 by omega)
      have hpos : 0 < a_max - g_aci * (k : ℝ) := by nlinarith [h_prev_pos, hk_le, hg]
      simp [hpos]
  have h_p_tau : p_in tau_d = tau_d := by
    dsimp only [p_in, inFlightCount]
    simp only [Nat.sub_self]
    calc
      (Finset.Ico 0 tau_d).sum act = (Finset.Ico 0 tau_d).sum (fun i => 1) :=
        Finset.sum_congr rfl (fun i hi => h_act_pre i (Finset.mem_Ico.mp hi).2)
      _ = tau_d := by simp
  have h_e_tau_le : a_conf tau_d - g_aci * (p_in tau_d : ℝ) ≤ 0 := by
    rw [h_ac_tau, h_p_tau]
    nlinarith [h_knife_or_viol]
  have h_act_tau : act tau_d = 0 := by
    rw [h_act_eq tau_d]
    have hnot : ¬ (0 < a_conf tau_d - g_aci * (p_in tau_d : ℝ)) := not_lt.mpr h_e_tau_le
    dsimp only [p_in] at hnot
    simp [hnot]
  have ha_eff_valid : 0 < a_tgt + d_a / g_aci ∧ a_tgt + d_a / g_aci < 1 := by
    have hdiv_pos : 0 < d_a / g_aci := div_pos hd_pos hg
    have hat_pos : 0 < a_tgt := by nlinarith [hd_pos, hd_lo, hg]
    have hdiv_lt : d_a / g_aci < 1 - a_tgt := (div_lt_iff₀ hg).mpr (by linarith)
    exact ⟨by linarith, by linarith⟩
  refine ⟨ha_eff_valid, ⟨a_conf, eta, act, err_true, ack, err_obs, p_in, P_in,
    rfl, (fun _ => rfl), ?_, inFlightCount_zero tau_d act,
    (fun t => inFlightCount_succ tau_d act t),
    (fun _ => rfl), (fun _ => Nat.zero_le _), (fun _ => Nat.zero_le _),
    (fun _ => le_refl _), h_act_eq, (fun _ => Nat.zero_le _), ?_,
    h_act_pre, h_e_tau_le, h_act_tau, ?_⟩⟩
  · intro t
    dsimp only [eta]
    split_ifs
    · rw [abs_neg, abs_of_pos hd_pos]
    · rw [abs_zero]; exact le_of_lt hd_pos
  · intro t
    unfold sbAciStep
    dsimp only [err_obs]
    simp only [Nat.cast_zero, sub_zero]
    rfl
  · intro hstrict
    rw [h_ac_tau, h_p_tau]
    nlinarith [hstrict]

/--
Theorem 11d (Outbound Actuation Lag Falsification & Exact Reserve-Floor Shift):
1. For any nonzero outbound actuation lag `tau_act >= 1`, constructs an explicit lagged
   command/error sequence where `cmd tau_act = 0` yet `err_true tau_act = 1`, falsifying
   the zero-lag fail-closed assumption `err_true t ≤ cmd t`.
2. Under coupled dynamics where `err_true t = 1` drops `h` by at most `B_max + d_h`,
   `err_true t = 0` preserves `h (t + 1) ≥ h t`, and fallback commands `cmd t = 0` hold
   from `t_cmd` onward, initializing at the shifted reserve floor
   `h 0 ≥ h_floor + (t_cmd + tau_act) * (B_max + d_h)` guarantees `h t ≥ h_floor` for all `t`.
3. Omitting `d_h > 0` from the reserve shift (`h 0 = h_floor + tau_act * B_max`) yields
   a reachable breach `h_bad tau_act < h_floor`.
-/
theorem thm11d_outbound_actuation_lag_reserve_shift
    (h_floor B_max d_h : ℝ) (t_cmd tau_act : ℕ)
    (hB_pos : 0 < B_max)
    (hdh_nn : 0 ≤ d_h)
    (htau_pos : 1 ≤ tau_act) :
    (∃ cmd err_true : ℕ → ℕ,
      (∀ t, err_true t = if t < tau_act then 0 else cmd (t - tau_act)) ∧
      cmd tau_act = 0 ∧
      err_true tau_act = 1 ∧
      ¬(err_true tau_act ≤ cmd tau_act)) ∧
    (∀ (h : ℕ → ℝ) (cmd err_true : ℕ → ℕ),
      (∀ t, err_true t = 0 ∨ err_true t = 1) →
      (∀ t, t_cmd ≤ t → cmd t = 0) →
      (∀ t, tau_act ≤ t → err_true t ≤ cmd (t - tau_act)) →
      (∀ t, err_true t = 1 → h (t + 1) ≥ h t - B_max - d_h) →
      (∀ t, err_true t = 0 → h (t + 1) ≥ h t) →
      h 0 ≥ h_floor + ((t_cmd + tau_act : ℕ) : ℝ) * (B_max + d_h) →
      ∀ t, h t ≥ h_floor) ∧
    (0 < d_h →
      ∃ h_bad : ℕ → ℝ,
        h_bad 0 = h_floor + (tau_act : ℝ) * B_max ∧
        (∀ t, h_bad (t + 1) = h_bad t - B_max - d_h) ∧
        h_bad tau_act < h_floor) := by
  refine ⟨?_, ?_, ?_⟩
  · let cmd : ℕ → ℕ := fun t => if t = 0 then 1 else 0
    let err_true : ℕ → ℕ := fun t => if t < tau_act then 0 else cmd (t - tau_act)
    have htau_ne : tau_act ≠ 0 := by omega
    refine ⟨cmd, err_true, fun _ => rfl, ?_, ?_, ?_⟩
    · simp [cmd, htau_ne]
    · simp [err_true, cmd]
    · simp [err_true, cmd, htau_ne]
  · intro h cmd err_true h_bit h_cmd0 h_lag h_hit h_ok hh0 t
    have h_zero_after : ∀ u, t_cmd + tau_act ≤ u → err_true u = 0 := by
      intro u hu
      have hu_ge_tau : tau_act ≤ u := by omega
      have hu_sub_ge : t_cmd ≤ u - tau_act := by omega
      have hle := h_lag u hu_ge_tau
      rw [h_cmd0 (u - tau_act) hu_sub_ge] at hle
      omega
    have hd := coupled_lag_window_descent h err_true B_max d_h (t_cmd + tau_act)
      (le_of_lt hB_pos) hdh_nn h_hit h_ok h_bit h_zero_after t
    have hmin_le : ((min t (t_cmd + tau_act) : ℕ) : ℝ) ≤ ((t_cmd + tau_act : ℕ) : ℝ) := by
      exact_mod_cast Nat.min_le_right t (t_cmd + tau_act)
    have hsum_pos : 0 ≤ B_max + d_h := by linarith
    have hprod_le : ((min t (t_cmd + tau_act) : ℕ) : ℝ) * (B_max + d_h)
        ≤ ((t_cmd + tau_act : ℕ) : ℝ) * (B_max + d_h) :=
      mul_le_mul_of_nonneg_right hmin_le hsum_pos
    linarith
  · intro hdh_pos
    let h_bad : ℕ → ℝ := fun k => h_floor + (tau_act : ℝ) * B_max - (k : ℝ) * (B_max + d_h)
    refine ⟨h_bad, by simp [h_bad], ?_, ?_⟩
    · intro t
      dsimp [h_bad]
      push_cast
      ring
    · dsimp [h_bad]
      have htau_r : (1 : ℝ) ≤ (tau_act : ℝ) := by exact_mod_cast htau_pos
      nlinarith


/-! ## Section 4.2: Delayed Constant-FIFO Foster-Lyapunov Exponential Uptime in `B_eff = B - tau_d` -/

/-- Exact in-flight active dispatch count stored in a FIFO pipeline queue `q : List (Bool × Bool)`. -/
def qActCount (q : List (Bool × Bool)) : ℕ :=
  (q.filter (fun p => p.1)).length

/-- Exact in-flight breach count stored in a FIFO pipeline queue `q : List (Bool × Bool)`. -/
def qBreachCount (q : List (Bool × Bool)) : ℕ :=
  (q.filter (fun p => p.2)).length

/-- Single-tick lossless constant-FIFO pipeline transition (handles both `tau_d = 0` and `tau_d ≥ 1`). -/
def fifoStep (q : List (Bool × Bool)) (a_new e_new : Bool) : Bool × List (Bool × Bool) :=
  match q with
  | [] => (e_new, [])
  | (_, e_old) :: rest => (e_old, rest ++ [(a_new, e_new)])

/--
Exact deterministic lookahead settled bucket `settledBucket B r b_conf q`:
evolves `b_conf` forward through the already-committed FIFO breach queue `q` (corresponding
to `b_conf(t + tau_d)`), capturing the exact settled state `b_true + tau_d * r` minus any
future top-cap clamping over the in-flight horizon.
-/
def settledBucket (B r : ℝ) : ℝ → List (Bool × Bool) → ℝ
  | b_conf, [] => b_conf
  | b_conf, (_, e_old) :: rest =>
      settledBucket B r (tokenBucketStep B r b_conf (if e_old then 1 else 0)) rest

private lemma qActCount_le_length (q : List (Bool × Bool)) : qActCount q ≤ q.length := by
  unfold qActCount
  exact List.length_filter_le _ _

private lemma qBreachCount_le_length (q : List (Bool × Bool)) : qBreachCount q ≤ q.length := by
  unfold qBreachCount
  exact List.length_filter_le _ _

private lemma fifoStep_length (q : List (Bool × Bool)) (a_new e_new : Bool) :
    (fifoStep q a_new e_new).2.length = q.length := by
  cases q with
  | nil => simp [fifoStep]
  | cons hd rest => simp [fifoStep]

private lemma fifoStep_breach_conservation (q : List (Bool × Bool)) (a_new e_new : Bool) :
    qBreachCount (fifoStep q a_new e_new).2 + (if (fifoStep q a_new e_new).1 then 1 else 0) =
      qBreachCount q + (if e_new then 1 else 0) := by
  cases q with
  | nil => simp [fifoStep, qBreachCount]
  | cons hd rest =>
    rcases hd with ⟨a_old, e_old⟩
    simp only [fifoStep, qBreachCount, List.filter_append, List.length_append, List.filter_cons]
    cases e_old <;> cases e_new <;> simp

private lemma settledBucket_append (B r : ℝ) (b : ℝ) (q1 q2 : List (Bool × Bool)) :
    settledBucket B r b (q1 ++ q2) = settledBucket B r (settledBucket B r b q1) q2 := by
  induction q1 generalizing b with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨_, e_old⟩
    exact ih (tokenBucketStep B r b (if e_old then 1 else 0))

private lemma settledBucket_fifoStep (B r : ℝ) (b_conf : ℝ) (q : List (Bool × Bool))
    (a_new e_new : Bool) :
    settledBucket B r
        (tokenBucketStep B r b_conf (if (fifoStep q a_new e_new).1 then 1 else 0))
        (fifoStep q a_new e_new).2 =
      tokenBucketStep B r (settledBucket B r b_conf q) (if e_new then 1 else 0) := by
  cases q with
  | nil => rfl
  | cons hd rest =>
    rcases hd with ⟨_, e_old⟩
    simp only [fifoStep, settledBucket]
    rw [settledBucket_append]
    rfl

private lemma settledBucket_le_B (B r : ℝ) (b_conf : ℝ) (q : List (Bool × Bool))
    (hb : b_conf ≤ B) : settledBucket B r b_conf q ≤ B := by
  induction q generalizing b_conf with
  | nil => exact hb
  | cons hd rest ih =>
    rcases hd with ⟨_, e_old⟩
    exact ih (tokenBucketStep B r b_conf (if e_old then 1 else 0)) (min_le_left _ _)

private lemma settledBucket_le_btrue_add (B r : ℝ) (b_conf : ℝ) (q : List (Bool × Bool)) :
    settledBucket B r b_conf q ≤ b_conf - (qBreachCount q : ℝ) + (q.length : ℝ) * r := by
  induction q generalizing b_conf with
  | nil => simp [settledBucket, qBreachCount]
  | cons hd rest ih =>
    rcases hd with ⟨_, e_old⟩
    have hstep_le : tokenBucketStep B r b_conf (if e_old then 1 else 0) ≤
        b_conf + r - (if e_old then 1 else 0) := min_le_right _ _
    have hih := ih (tokenBucketStep B r b_conf (if e_old then 1 else 0))
    cases e_old
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hstep_le hih ⊢
      simp only [settledBucket, qBreachCount, List.filter_cons, List.length_cons,
        Bool.false_eq_true, ↓reduceIte] at hih ⊢
      push_cast; linarith
    · simp only [↓reduceIte] at hstep_le hih ⊢
      simp only [settledBucket, qBreachCount, List.filter_cons, List.length_cons, ↓reduceIte] at hih ⊢
      push_cast; linarith

private lemma settledBucket_replicate_full (B r : ℝ) (hr_nn : 0 ≤ r) (tau_d : ℕ) :
    settledBucket B r B (List.replicate tau_d (false, false)) = B := by
  induction tau_d with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, settledBucket, Bool.false_eq_true, ↓reduceIte]
    have hmin : tokenBucketStep B r B 0 = B := by
      unfold tokenBucketStep; exact min_eq_left (by linarith)
    rw [hmin]
    exact ih

private lemma one_step_lyap_drift_any_b
    (B r p theta : ℝ)
    (hp_pos : 0 < p) (hp_lt_r : p < r) (hr_lt1 : r < 1)
    (htheta_pos : 0 < theta) (hM_le1 : bernMGF p r theta ≤ 1)
    (b p_t : ℝ) (hb_le : b ≤ B) (_hp_t_nn : 0 ≤ p_t) (hp_t_le : p_t ≤ p) :
    (1 - p_t) * lyapV B theta (tokenBucketStep B r b 0) +
      p_t * lyapV B theta (tokenBucketStep B r b 1) ≤
      lyapV B theta b + p * (Real.exp (theta * (1 - r)) - 1) := by
  unfold lyapV tokenBucketStep
  have h1r_pos : 0 < 1 - r := by linarith
  have h_e1_gt1 : 1 < Real.exp (theta * (1 - r)) := Real.one_lt_exp_iff.mpr (mul_pos htheta_pos h1r_pos)
  have hV0_le_V1 : Real.exp (theta * (B - min B (b + r - 0))) ≤
      Real.exp (theta * (B - min B (b + r - 1))) := by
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
  have hVb_ge1 : 1 ≤ Real.exp (theta * (B - b)) :=
    Real.one_le_exp (mul_nonneg (le_of_lt htheta_pos) (by linarith))
  have h_bound_p :
      (1 - p) * Real.exp (theta * (B - min B (b + r - 0))) +
        p * Real.exp (theta * (B - min B (b + r - 1))) ≤
      Real.exp (theta * (B - b)) + p * (Real.exp (theta * (1 - r)) - 1) := by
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
      have hC_nn : 0 ≤ p * (Real.exp (theta * (1 - r)) - 1) := mul_nonneg (le_of_lt hp_pos) (by linarith)
      nlinarith [hVb_ge1, hM_le1, hC_nn]
    · push Not at hcap
      have h_min0 : min B (b + r - 0) = B := by simp [min_eq_left (le_of_lt hcap)]
      rw [h_min0, sub_self, mul_zero, Real.exp_zero, mul_one]
      have h_pe_le1 : p * Real.exp (theta * (1 - r)) ≤ 1 := by
        unfold bernMGF at hM_le1
        have hnn : 0 ≤ (1 - p) * Real.exp (-theta * r) :=
          mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
        linarith
      nlinarith [hVb_ge1, h_pe_le1]
  linarith

/-- Exact finite-horizon expected lockout count for constant-FIFO `tau_d`-delayed Credit-Escrow
    over binary outcome history trees `List Bool` with arbitrary history-adapted `p_fn : List Bool → ℝ`. -/
noncomputable def expectedDelayedLockoutCountHist
    (p_fn : List Bool → ℝ) (B r : ℝ) :
    ℕ → List Bool → ℝ → List (Bool × Bool) → ℝ
  | 0, _, _, _ => 0
  | T + 1, hist, b_conf, q =>
    if 0 < b_conf - (qActCount q : ℝ) then
      let step0 := fifoStep q true false
      let step1 := fifoStep q true true
      (1 - p_fn hist) * expectedDelayedLockoutCountHist p_fn B r T (false :: hist)
          (tokenBucketStep B r b_conf (if step0.1 then 1 else 0)) step0.2 +
        p_fn hist * expectedDelayedLockoutCountHist p_fn B r T (true :: hist)
          (tokenBucketStep B r b_conf (if step1.1 then 1 else 0)) step1.2
    else
      let step0 := fifoStep q false false
      1 + expectedDelayedLockoutCountHist p_fn B r T (false :: hist)
        (tokenBucketStep B r b_conf (if step0.1 then 1 else 0)) step0.2

/-- Exact finite-horizon terminal Lyapunov expectation `E[V_theta(settledBucket_T)]` for
    constant-FIFO `tau_d`-delayed Credit-Escrow over binary outcome history trees. -/
noncomputable def expectedDelayedLyapHist
    (p_fn : List Bool → ℝ) (B r theta : ℝ) :
    ℕ → List Bool → ℝ → List (Bool × Bool) → ℝ
  | 0, _, b_conf, q => lyapV B theta (settledBucket B r b_conf q)
  | T + 1, hist, b_conf, q =>
    if 0 < b_conf - (qActCount q : ℝ) then
      let step0 := fifoStep q true false
      let step1 := fifoStep q true true
      (1 - p_fn hist) * expectedDelayedLyapHist p_fn B r theta T (false :: hist)
          (tokenBucketStep B r b_conf (if step0.1 then 1 else 0)) step0.2 +
        p_fn hist * expectedDelayedLyapHist p_fn B r theta T (true :: hist)
          (tokenBucketStep B r b_conf (if step1.1 then 1 else 0)) step1.2
    else
      let step0 := fifoStep q false false
      expectedDelayedLyapHist p_fn B r theta T (false :: hist)
        (tokenBucketStep B r b_conf (if step0.1 then 1 else 0)) step0.2

/--
Theorem 11e (Delayed `tau_d >= 0` Foster-Lyapunov Exponential Uptime in `B_eff = B - tau_d`):
For lossless constant-FIFO feedback delay `tau_d : ℕ` with effective post-escrow capacity
`B_eff := B - tau_d` satisfying `(tau_d + 1) * r ≤ B_eff` (recovering `r ≤ B` at `tau_d = 0`),
and ANY arbitrary history-dependent adapted miss-probability policy `p_fn : List Bool → ℝ`
(`0 ≤ p_fn hist ≤ p < r`, zero `MeasureTheory`):
1. **Virtual Settled-Bucket Structural Laws**:
   - On any unclamped tick (`b_conf + r - e_obs ≤ B`), FIFO ACK conservation yields
     `b_true_{t+1} = b_true_t + r - e_true_t`.
   - On any locked tick (`b_esc_t = b_conf_t - p_in_t ≤ 0`), `b_true_t ≤ tau_d`, so
     `V_theta(b_true_t) ≥ exp(theta * B_eff)`.
   - On any clamped tick (`b_conf_{t+1} = B`), `b_true_{t+1} ≥ B_eff`, so
     `V_theta(b_true_{t+1}) ≤ exp(theta * tau_d)`.
2. **Exact Finite-Horizon Delayed Exponential Lockout Bound**:
   Tracking `c_t := settledBucket B r b_conf_t q_t = b_conf(t + tau_d)` eliminates clamped-tick
   drift inflation (`C_act = p * (exp(theta*(1-r)) - 1)` is delay-free!) while preserving
   locked-tick contraction `C_lock_del := exp(theta * (B_eff - tau_d * r)) * (1 - exp(-theta * r))`:
   `(C_lock_del + C_act) * E[N_lock^{del}(T)] ≤ T * C_act + (V_theta(c_0) - 1)`,
   yielding exponential decay in `B_eff = B - tau_d`:
   `C_act / (C_lock_del + C_act) ≤ (1 - p) * exp(theta * tau_d * r) / (exp(theta * B_eff) + (1 - p) * exp(theta * tau_d * r))`.
3. **Zero-Transient Full-Bucket Initialization**: Starting from `b_conf_0 = B` and empty pipeline
   `List.replicate tau_d (false, false)` gives `V_theta(c_0) - 1 = 0` for every `T ≥ 1`.
-/
theorem thm11e_delayed_foster_lyapunov_uptime
    (B r p theta : ℝ)
    (tau_d : ℕ)
    (hp_pos : 0 < p)
    (hp_lt_r : p < r)
    (hr_lt1 : r < 1)
    (hBeff_ge : ((tau_d + 1 : ℕ) : ℝ) * r ≤ B - (tau_d : ℝ))
    (htheta_pos : 0 < theta)
    (hM_le1 : bernMGF p r theta ≤ 1)
    (p_fn : List Bool → ℝ)
    (hp_fn : ∀ hist, 0 ≤ p_fn hist ∧ p_fn hist ≤ p) :
    let B_eff := B - (tau_d : ℝ)
    let C_act := p * (Real.exp (theta * (1 - r)) - 1)
    let C_lock_del := Real.exp (theta * (B_eff - (tau_d : ℝ) * r)) * (1 - Real.exp (-theta * r))
    -- (1) Exact virtual settled-bucket structural laws (`b_true = b_conf - qBreachCount q`)
    ((∀ (b_conf : ℝ) (q : List (Bool × Bool)) (a_new e_new : Bool),
        let step := fifoStep q a_new e_new
        let e_obs_r : ℝ := if step.1 then 1 else 0
        let e_new_r : ℝ := if e_new then 1 else 0
        b_conf + r - e_obs_r ≤ B →
        tokenBucketStep B r b_conf e_obs_r - (qBreachCount step.2 : ℝ) =
          (b_conf - (qBreachCount q : ℝ)) + r - e_new_r) ∧
      (∀ (b_conf : ℝ) (q : List (Bool × Bool)),
        q.length = tau_d → b_conf - (qActCount q : ℝ) ≤ 0 →
        b_conf - (qBreachCount q : ℝ) ≤ (tau_d : ℝ) ∧
        Real.exp (theta * B_eff) ≤ lyapV B theta (b_conf - (qBreachCount q : ℝ))) ∧
      (∀ (q' : List (Bool × Bool)),
        q'.length = tau_d →
        B_eff ≤ B - (qBreachCount q' : ℝ) ∧
        lyapV B theta (B - (qBreachCount q' : ℝ)) ≤ Real.exp (theta * (tau_d : ℝ)))) ∧
    -- (2) Finite-horizon delayed expected lockout bound & exponential decay in `B_eff`
    (C_act / (C_lock_del + C_act) ≤
      (1 - p) * Real.exp (theta * (tau_d : ℝ) * r) /
        (Real.exp (theta * B_eff) + (1 - p) * Real.exp (theta * (tau_d : ℝ) * r))) ∧
    (∀ T : ℕ, ∀ hist0 : List Bool, ∀ b_conf0 : ℝ, ∀ q0 : List (Bool × Bool),
      b_conf0 ≤ B → q0.length = tau_d →
      (C_lock_del + C_act) * expectedDelayedLockoutCountHist p_fn B r T hist0 b_conf0 q0 ≤
        (T : ℝ) * C_act + (lyapV B theta (settledBucket B r b_conf0 q0) - 1) ∧
      (0 < T →
        expectedDelayedLockoutCountHist p_fn B r T hist0 b_conf0 q0 / (T : ℝ) ≤
          C_act / (C_lock_del + C_act) +
            (lyapV B theta (settledBucket B r b_conf0 q0) - 1) / ((T : ℝ) * (C_lock_del + C_act)))) ∧
    -- (3) Zero-transient specialization from full bucket + empty pipeline
    (∀ T : ℕ, 0 < T → ∀ hist0 : List Bool,
      expectedDelayedLockoutCountHist p_fn B r T hist0 B (List.replicate tau_d (false, false)) / (T : ℝ) ≤
        (1 - p) * Real.exp (theta * (tau_d : ℝ) * r) /
          (Real.exp (theta * B_eff) + (1 - p) * Real.exp (theta * (tau_d : ℝ) * r))) := by
  intro B_eff C_act C_lock_del
  have hr_pos : 0 < r := by linarith
  have h1r_pos : 0 < 1 - r := by linarith
  have h_em_lt1 : Real.exp (-theta * r) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1mem_pos : 0 < 1 - Real.exp (-theta * r) := by linarith
  have hC_act_pos : 0 < C_act :=
    mul_pos hp_pos (by linarith [Real.one_lt_exp_iff.mpr (mul_pos htheta_pos h1r_pos)])
  have hC_lock_pos : 0 < C_lock_del := mul_pos (Real.exp_pos _) h1mem_pos
  have hC_sum_pos : 0 < C_lock_del + C_act := add_pos hC_lock_pos hC_act_pos
  -- Part 1: Virtual settled-bucket structural laws
  have h_struct1 : ∀ (b_conf : ℝ) (q : List (Bool × Bool)) (a_new e_new : Bool),
      let step := fifoStep q a_new e_new
      let e_obs_r : ℝ := if step.1 then 1 else 0
      let e_new_r : ℝ := if e_new then 1 else 0
      b_conf + r - e_obs_r ≤ B →
      tokenBucketStep B r b_conf e_obs_r - (qBreachCount step.2 : ℝ) =
        (b_conf - (qBreachCount q : ℝ)) + r - e_new_r := by
    intro b_conf q a_new e_new step e_obs_r e_new_r hunclamped
    have hmin : tokenBucketStep B r b_conf e_obs_r = b_conf + r - e_obs_r :=
      min_eq_right hunclamped
    have hcons : (qBreachCount step.2 : ℝ) + e_obs_r = (qBreachCount q : ℝ) + e_new_r := by
      have hnat := fifoStep_breach_conservation q a_new e_new
      have hcast : ((qBreachCount step.2 + (if step.1 then 1 else 0) : ℕ) : ℝ) =
          ((qBreachCount q + (if e_new then 1 else 0) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      dsimp only [e_obs_r, e_new_r]
      cases h1 : step.1 <;> cases h2 : e_new <;> simp [h1, h2] at hcast ⊢ <;> linarith
    rw [hmin]
    linarith
  have h_struct2 : ∀ (b_conf : ℝ) (q : List (Bool × Bool)),
      q.length = tau_d → b_conf - (qActCount q : ℝ) ≤ 0 →
      b_conf - (qBreachCount q : ℝ) ≤ (tau_d : ℝ) ∧
      Real.exp (theta * B_eff) ≤ lyapV B theta (b_conf - (qBreachCount q : ℝ)) := by
    intro b_conf q hlen hlock
    have hact_le : (qActCount q : ℝ) ≤ (tau_d : ℝ) := by
      rw [← hlen]; exact_mod_cast qActCount_le_length q
    have hbr_nn : (0 : ℝ) ≤ (qBreachCount q : ℝ) := Nat.cast_nonneg _
    have hbtrue_le : b_conf - (qBreachCount q : ℝ) ≤ (tau_d : ℝ) := by linarith
    refine ⟨hbtrue_le, ?_⟩
    unfold lyapV
    apply Real.exp_le_exp.mpr
    dsimp only [B_eff]
    nlinarith [htheta_pos, hbtrue_le]
  have h_struct3 : ∀ (q' : List (Bool × Bool)),
      q'.length = tau_d →
      B_eff ≤ B - (qBreachCount q' : ℝ) ∧
      lyapV B theta (B - (qBreachCount q' : ℝ)) ≤ Real.exp (theta * (tau_d : ℝ)) := by
    intro q' hlen
    have hbr_le : (qBreachCount q' : ℝ) ≤ (tau_d : ℝ) := by
      rw [← hlen]; exact_mod_cast qBreachCount_le_length q'
    refine ⟨by dsimp only [B_eff]; linarith, ?_⟩
    unfold lyapV
    apply Real.exp_le_exp.mpr
    nlinarith [htheta_pos, hbr_le]
  -- Ratio bound in `B_eff`
  have hC_act_le : C_act ≤ (1 - p) * (1 - Real.exp (-theta * r)) := by
    unfold bernMGF at hM_le1
    dsimp only [C_act]
    linarith
  have h_ratio_bound :
      C_act / (C_lock_del + C_act) ≤
        (1 - p) * Real.exp (theta * (tau_d : ℝ) * r) /
          (Real.exp (theta * B_eff) + (1 - p) * Real.exp (theta * (tau_d : ℝ) * r)) := by
    have hexp_pos : 0 < Real.exp (theta * (tau_d : ℝ) * r) := Real.exp_pos _
    have hden2_pos : 0 < Real.exp (theta * B_eff) + (1 - p) * Real.exp (theta * (tau_d : ℝ) * r) :=
      add_pos (Real.exp_pos _) (mul_pos (by linarith) hexp_pos)
    rw [div_le_div_iff₀ hC_sum_pos hden2_pos]
    have hexp_split : Real.exp (theta * (B_eff - (tau_d : ℝ) * r)) * Real.exp (theta * (tau_d : ℝ) * r) =
        Real.exp (theta * B_eff) := by
      rw [← Real.exp_add]; congr 1; ring
    have h_mul : C_lock_del * Real.exp (theta * (tau_d : ℝ) * r) =
        Real.exp (theta * B_eff) * (1 - Real.exp (-theta * r)) := by
      dsimp only [C_lock_del]
      calc
        Real.exp (theta * (B_eff - (tau_d : ℝ) * r)) * (1 - Real.exp (-theta * r)) *
            Real.exp (theta * (tau_d : ℝ) * r)
          = (Real.exp (theta * (B_eff - (tau_d : ℝ) * r)) * Real.exp (theta * (tau_d : ℝ) * r)) *
              (1 - Real.exp (-theta * r)) := by ring
        _ = Real.exp (theta * B_eff) * (1 - Real.exp (-theta * r)) := by rw [hexp_split]
    have h_key : C_act * Real.exp (theta * B_eff) ≤
        (1 - p) * Real.exp (theta * (tau_d : ℝ) * r) * C_lock_del := by
      calc
        C_act * Real.exp (theta * B_eff)
          ≤ (1 - p) * (1 - Real.exp (-theta * r)) * Real.exp (theta * B_eff) :=
            mul_le_mul_of_nonneg_right hC_act_le (le_of_lt (Real.exp_pos _))
        _ = (1 - p) * (Real.exp (theta * B_eff) * (1 - Real.exp (-theta * r))) := by ring
        _ = (1 - p) * (C_lock_del * Real.exp (theta * (tau_d : ℝ) * r)) := by rw [← h_mul]
        _ = (1 - p) * Real.exp (theta * (tau_d : ℝ) * r) * C_lock_del := by ring
    linarith
  -- Tree induction on `T`
  have h_tree : ∀ T : ℕ, ∀ hist0 : List Bool, ∀ b_conf0 : ℝ, ∀ q0 : List (Bool × Bool),
      b_conf0 ≤ B → q0.length = tau_d →
      1 ≤ expectedDelayedLyapHist p_fn B r theta T hist0 b_conf0 q0 ∧
      expectedDelayedLyapHist p_fn B r theta T hist0 b_conf0 q0 +
        (C_lock_del + C_act) * expectedDelayedLockoutCountHist p_fn B r T hist0 b_conf0 q0 ≤
        lyapV B theta (settledBucket B r b_conf0 q0) + (T : ℝ) * C_act := by
    intro T
    induction T with
    | zero =>
      intro hist0 b_conf0 q0 hb_le _
      simp only [expectedDelayedLyapHist, expectedDelayedLockoutCountHist, mul_zero, add_zero,
        Nat.cast_zero, zero_mul]
      have hsb_le : settledBucket B r b_conf0 q0 ≤ B := settledBucket_le_B B r b_conf0 q0 hb_le
      refine ⟨Real.one_le_exp (mul_nonneg (le_of_lt htheta_pos) (by linarith)), le_refl _⟩
    | succ k ih =>
      intro hist0 b_conf0 q0 hb_le hlen
      simp only [expectedDelayedLyapHist, expectedDelayedLockoutCountHist]
      by_cases hpos : 0 < b_conf0 - (qActCount q0 : ℝ)
      · simp only [hpos, ↓reduceIte]
        set step0 := fifoStep q0 true false
        set step1 := fifoStep q0 true true
        have hb0_le : tokenBucketStep B r b_conf0 (if step0.1 then 1 else 0) ≤ B := min_le_left _ _
        have hb1_le : tokenBucketStep B r b_conf0 (if step1.1 then 1 else 0) ≤ B := min_le_left _ _
        have ih0 := ih (false :: hist0) _ step0.2 hb0_le (by rw [fifoStep_length, hlen])
        have ih1 := ih (true :: hist0) _ step1.2 hb1_le (by rw [fifoStep_length, hlen])
        have hpk := hp_fn hist0
        have hp_le1 : p_fn hist0 ≤ 1 := by linarith
        have h1mp_nn : 0 ≤ 1 - p_fn hist0 := by linarith
        have h_ge1 : 1 ≤ (1 - p_fn hist0) * expectedDelayedLyapHist p_fn B r theta k (false :: hist0)
              (tokenBucketStep B r b_conf0 (if step0.1 then 1 else 0)) step0.2 +
            p_fn hist0 * expectedDelayedLyapHist p_fn B r theta k (true :: hist0)
              (tokenBucketStep B r b_conf0 (if step1.1 then 1 else 0)) step1.2 := by
          nlinarith [ih0.1, ih1.1, h1mp_nn, hpk.1]
        have hsb0 : settledBucket B r (tokenBucketStep B r b_conf0 (if step0.1 then 1 else 0)) step0.2 =
            tokenBucketStep B r (settledBucket B r b_conf0 q0) 0 := by
          simpa [step0] using settledBucket_fifoStep B r b_conf0 q0 true false
        have hsb1 : settledBucket B r (tokenBucketStep B r b_conf0 (if step1.1 then 1 else 0)) step1.2 =
            tokenBucketStep B r (settledBucket B r b_conf0 q0) 1 := by
          simpa [step1] using settledBucket_fifoStep B r b_conf0 q0 true true
        have h_comb :
            (1 - p_fn hist0) * expectedDelayedLyapHist p_fn B r theta k (false :: hist0)
                (tokenBucketStep B r b_conf0 (if step0.1 then 1 else 0)) step0.2 +
              p_fn hist0 * expectedDelayedLyapHist p_fn B r theta k (true :: hist0)
                (tokenBucketStep B r b_conf0 (if step1.1 then 1 else 0)) step1.2 +
            (C_lock_del + C_act) *
              ((1 - p_fn hist0) * expectedDelayedLockoutCountHist p_fn B r k (false :: hist0)
                  (tokenBucketStep B r b_conf0 (if step0.1 then 1 else 0)) step0.2 +
                p_fn hist0 * expectedDelayedLockoutCountHist p_fn B r k (true :: hist0)
                  (tokenBucketStep B r b_conf0 (if step1.1 then 1 else 0)) step1.2) ≤
            ((1 - p_fn hist0) * lyapV B theta (tokenBucketStep B r (settledBucket B r b_conf0 q0) 0) +
              p_fn hist0 * lyapV B theta (tokenBucketStep B r (settledBucket B r b_conf0 q0) 1)) +
              (k : ℝ) * C_act := by
          rw [← hsb0, ← hsb1]
          nlinarith [ih0.2, ih1.2, h1mp_nn, hpk.1]
        have h_drift_act := one_step_lyap_drift_any_b B r p theta hp_pos hp_lt_r hr_lt1 htheta_pos hM_le1
          (settledBucket B r b_conf0 q0) (p_fn hist0)
          (settledBucket_le_B B r b_conf0 q0 hb_le) hpk.1 hpk.2
        refine ⟨h_ge1, ?_⟩
        push_cast
        linarith
      · simp only [hpos, ↓reduceIte]
        push Not at hpos
        set step0 := fifoStep q0 false false
        have hb0_le : tokenBucketStep B r b_conf0 (if step0.1 then 1 else 0) ≤ B := min_le_left _ _
        have ih0 := ih (false :: hist0) _ step0.2 hb0_le (by rw [fifoStep_length, hlen])
        have hsb0 : settledBucket B r (tokenBucketStep B r b_conf0 (if step0.1 then 1 else 0)) step0.2 =
            tokenBucketStep B r (settledBucket B r b_conf0 q0) 0 := by
          simpa [step0] using settledBucket_fifoStep B r b_conf0 q0 false false
        have hsb_ub : settledBucket B r b_conf0 q0 ≤ (tau_d : ℝ) + (tau_d : ℝ) * r := by
          have h1 := settledBucket_le_btrue_add B r b_conf0 q0
          have h2 := (h_struct2 b_conf0 q0 hlen hpos).1
          rw [hlen] at h1
          linarith
        have hsb_unclamped : settledBucket B r b_conf0 q0 + r ≤ B := by
          push_cast at hBeff_ge
          linarith
        have hstep_exact : tokenBucketStep B r (settledBucket B r b_conf0 q0) 0 =
            settledBucket B r b_conf0 q0 + r := by
          unfold tokenBucketStep
          simp [min_eq_right hsb_unclamped]
        have hV_step : lyapV B theta (tokenBucketStep B r (settledBucket B r b_conf0 q0) 0) =
            lyapV B theta (settledBucket B r b_conf0 q0) * Real.exp (-theta * r) := by
          rw [hstep_exact]
          unfold lyapV
          rw [← Real.exp_add]; congr 1; ring
        have hV_ge : Real.exp (theta * (B_eff - (tau_d : ℝ) * r)) ≤
            lyapV B theta (settledBucket B r b_conf0 q0) := by
          unfold lyapV
          apply Real.exp_le_exp.mpr
          dsimp only [B_eff]
          nlinarith [htheta_pos, hsb_ub]
        have h_lock_drop : lyapV B theta (tokenBucketStep B r (settledBucket B r b_conf0 q0) 0) ≤
            lyapV B theta (settledBucket B r b_conf0 q0) - C_lock_del := by
          rw [hV_step]
          dsimp only [C_lock_del]
          nlinarith [hV_ge, h_em_lt1]
        rw [hsb0] at ih0
        refine ⟨ih0.1, ?_⟩
        push_cast
        linarith [ih0.2, h_lock_drop]
  have h_fin : ∀ T : ℕ, ∀ hist0 : List Bool, ∀ b_conf0 : ℝ, ∀ q0 : List (Bool × Bool),
      b_conf0 ≤ B → q0.length = tau_d →
      (C_lock_del + C_act) * expectedDelayedLockoutCountHist p_fn B r T hist0 b_conf0 q0 ≤
        (T : ℝ) * C_act + (lyapV B theta (settledBucket B r b_conf0 q0) - 1) ∧
      (0 < T →
        expectedDelayedLockoutCountHist p_fn B r T hist0 b_conf0 q0 / (T : ℝ) ≤
          C_act / (C_lock_del + C_act) +
            (lyapV B theta (settledBucket B r b_conf0 q0) - 1) / ((T : ℝ) * (C_lock_del + C_act))) := by
    intro T hist0 b_conf0 q0 hb_le hlen
    have ht := h_tree T hist0 b_conf0 q0 hb_le hlen
    have h_sum : (C_lock_del + C_act) * expectedDelayedLockoutCountHist p_fn B r T hist0 b_conf0 q0 ≤
        (T : ℝ) * C_act + (lyapV B theta (settledBucket B r b_conf0 q0) - 1) := by
      linarith [ht.1, ht.2]
    refine ⟨h_sum, ?_⟩
    intro hT_pos
    have hT_real : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
    have hden : 0 < (T : ℝ) * (C_lock_del + C_act) := mul_pos hT_real hC_sum_pos
    have h1 : expectedDelayedLockoutCountHist p_fn B r T hist0 b_conf0 q0 / (T : ℝ) =
        ((C_lock_del + C_act) * expectedDelayedLockoutCountHist p_fn B r T hist0 b_conf0 q0) /
          ((T : ℝ) * (C_lock_del + C_act)) := by
      field_simp [ne_of_gt hT_real, ne_of_gt hC_sum_pos]
    rw [h1]
    have h2 : ((C_lock_del + C_act) * expectedDelayedLockoutCountHist p_fn B r T hist0 b_conf0 q0) /
          ((T : ℝ) * (C_lock_del + C_act)) ≤
        ((T : ℝ) * C_act + (lyapV B theta (settledBucket B r b_conf0 q0) - 1)) /
          ((T : ℝ) * (C_lock_del + C_act)) :=
      div_le_div_of_nonneg_right h_sum (le_of_lt hden)
    have h3 : ((T : ℝ) * C_act + (lyapV B theta (settledBucket B r b_conf0 q0) - 1)) /
          ((T : ℝ) * (C_lock_del + C_act)) =
        C_act / (C_lock_del + C_act) +
          (lyapV B theta (settledBucket B r b_conf0 q0) - 1) / ((T : ℝ) * (C_lock_del + C_act)) := by
      field_simp [ne_of_gt hT_real, ne_of_gt hC_sum_pos]
    linarith
  have h_zero_trans : ∀ T : ℕ, 0 < T → ∀ hist0 : List Bool,
      expectedDelayedLockoutCountHist p_fn B r T hist0 B (List.replicate tau_d (false, false)) / (T : ℝ) ≤
        (1 - p) * Real.exp (theta * (tau_d : ℝ) * r) /
          (Real.exp (theta * B_eff) + (1 - p) * Real.exp (theta * (tau_d : ℝ) * r)) := by
    intro T hT_pos hist0
    have hspec := (h_fin T hist0 B (List.replicate tau_d (false, false)) (le_refl B)
      (List.length_replicate)).2 hT_pos
    rw [settledBucket_replicate_full B r (le_of_lt hr_pos) tau_d] at hspec
    have hV_B : lyapV B theta B = 1 := by unfold lyapV; simp
    rw [hV_B, sub_self, zero_div, add_zero] at hspec
    linarith [hspec, h_ratio_bound]
  exact ⟨⟨h_struct1, h_struct2, h_struct3⟩, h_ratio_bound, h_fin, h_zero_trans⟩


end SelfBoundingACICBF
