/-
SelfBoundingACICBF/CompositeAutomaton.lean
==========================================
Module 5 of 7: Mode-Coupled Workspace Feasibility Separation (Theorem 10a)
and 3-Mode {Simplex, Staging, ACI} Composite Safety Automaton (Theorem 10b).
-/

import SelfBoundingACICBF.TwoRateIssfCbf
import SelfBoundingACICBF.CreditEscrowDelay

namespace SelfBoundingACICBF

open Finset

/-! ## Section 3 (Issue 3): Workspace Feasibility Separation & 3-Mode Composite Safety Filter (Theorems 10a, 10b) -/

/--
Theorem 10a (Mode-Coupled Workspace Feasibility Separation):
On any bounded physical workspace with finite barrier ceiling `h_max` satisfying
`B_max * phiTwoRateClosed < h_max < B_max / g_act`:
1. The static worst-case ISSf-CBF safe initialization set `{h <= h_max /\ h >= B_max / g_act}` is EMPTY,
   and any non-locking controller exposed to persistent active-mode shocks `err_t = 1` crashes `h T < 0`
   in finite time from EVERY `h_0 <= h_max`.
2. Self-Bounding ACI-ISSf-CBF has a strictly non-empty certified initialization interval
   `[B_max * phiTwoRateClosed, h_max]` guaranteeing `h T >= 0` for ALL `T : ℕ` (Theorem 8a)
   even with slower verified backup recharge `0 < g_bak < g_act`.
-/
theorem thm10a_workspace_feasibility_separation
    (a_tgt beta g_act g_bak B_max h_max : ℝ)
    (M : ℕ)
    (hbeta_nn : 0 ≤ beta)
    (ha_tgt_pos : 0 < a_tgt)
    (hg_bak_pos : 0 < g_bak)
    (hg_lt : g_bak < g_act)
    (hg_act_lt : g_act < 1)
    (hB_pos : 0 < B_max)
    (hM_beta : (M : ℝ) * (1 - a_tgt) ≤ beta)
    (h_sep_lo : B_max * phiTwoRateClosed g_act g_bak a_tgt beta M < h_max)
    (h_sep_hi : h_max < B_max / g_act) :
    -- (1a) Static worst-case robust set is EMPTY on `h <= h_max`
    (¬ ∃ h0 : ℝ, h0 ≤ h_max ∧ B_max / g_act ≤ h0) ∧
    -- (1b) Any non-locking controller (`m_buf <= h_max`) with persistent shocks breaches `h T < 0`
    (∀ m_buf h0 : ℝ, m_buf ≤ h_max → ∀ h : ℕ → ℝ, h 0 = h0 →
      (∀ t, h (t + 1) = (1 - g_act) * h t + g_act * m_buf - B_max) → ∃ T : ℕ, h T < 0) ∧
    -- (2) Self-Bounding ACI-ISSf-CBF has a strictly non-empty safe region `[h_handoff, h_max]`
    (∃ m_buf : ℝ,
      B_max * phiTwoRateClosed g_act g_bak a_tgt beta M < m_buf ∧
      m_buf ≤ h_max ∧
      ∀ h : ℕ → ℝ, ∀ err : ℕ → ℕ,
        (∀ t, err t ≤ 1) →
        (∀ s k : ℕ, (((Finset.range k).sum (fun j => err (s + j)) : ℕ) : ℤ) ≤ suffixCap a_tgt beta k) →
        (∀ t, err t = 1 → h (t + 1) ≥ (1 - g_act) * h t + g_act * m_buf - B_max) →
        (∀ t, err t = 0 → h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_buf) →
        h 0 ≥ B_max * phiTwoRateClosed g_act g_bak a_tgt beta M →
        ∀ T : ℕ, h T ≥ 0) := by
  have hga_pos : 0 < g_act := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h0, hle, hge⟩; linarith
  · intro m_buf h0 hm_le h hh0 hstep
    have h_nontriv : g_act * m_buf < B_max := by
      have : m_buf < B_max / g_act := lt_of_le_of_lt hm_le h_sep_hi
      exact (lt_div_iff₀' hga_pos).mp this
    exact persistent_shock_breaks_horizon_safety g_act m_buf B_max h0 hga_pos h_nontriv h hh0 hstep
  · refine ⟨h_max, h_sep_lo, le_refl h_max, ?_⟩
    intro h err hbin hsuf hact hnon hh0
    exact thm8a_two_rate_infinite_horizon_safety a_tgt beta g_act g_bak h_max B_max M
      hbeta_nn ha_tgt_pos hg_bak_pos hg_lt hg_act_lt (le_of_lt hB_pos) hM_beta
      h err hbin hsuf hact hnon hh0 (le_of_lt h_sep_lo)

/--
Honest Open-Loop Uncontrollability Remark (1D Double Integrator):
If an exogenous persistent acceleration disturbance exceeds peak braking authority (`u_max < w_gust`),
then EVERY control sequence `|u t| <= u_max` violates any finite position wall `p_T > x_wall` in
finite time (this kills ALL controllers equally, so exogenous gusts cannot be solved by software lockout).
-/
theorem thm10a_open_loop_uncontrollable_gust_remark
    (dt u_max w_gust x_wall : ℝ)
    (hdt : 0 < dt)
    (hw_gt : u_max < w_gust)
    (p v u : ℕ → ℝ)
    (hu_bd : ∀ t, -u_max ≤ u t)
    (hp_step : ∀ t, p (t + 1) = p t + v t * dt + (1 / 2 : ℝ) * (u t + w_gust) * dt ^ 2)
    (hv_step : ∀ t, v (t + 1) = v t + (u t + w_gust) * dt) :
    ∃ T : ℕ, x_wall < p T := by
  set a_net := w_gust - u_max
  have ha_pos : 0 < a_net := by linarith
  have h_kin : ∀ T : ℕ,
      v T ≥ v 0 + (T : ℝ) * a_net * dt ∧
      p T ≥ p 0 + (T : ℝ) * v 0 * dt + (1 / 2 : ℝ) * ((T : ℝ) ^ 2) * a_net * dt ^ 2 := by
    intro T
    induction T with
    | zero => simp
    | succ k ih =>
      have hu := hu_bd k
      have huv : a_net ≤ u k + w_gust := by dsimp only [a_net]; linarith
      have hv_next : v (k + 1) ≥ v 0 + ((k + 1 : ℕ) : ℝ) * a_net * dt := by
        rw [hv_step k]; push_cast; nlinarith [ih.1, huv, hdt]
      have hp_next : p (k + 1) ≥ p 0 + ((k + 1 : ℕ) : ℝ) * v 0 * dt +
          (1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2) * a_net * dt ^ 2 := by
        rw [hp_step k]; push_cast
        have hdt2 : 0 < dt ^ 2 := sq_pos_of_pos hdt
        nlinarith [ih.1, ih.2, huv, hdt, hdt2]
      exact ⟨hv_next, hp_next⟩
  -- For `T >= max(1, (2 * (|x_wall - p 0| + |v 0| * dt + 1)) / (a_net * dt^2))`, quadratic dominates linear!
  set c2 := (1 / 2 : ℝ) * a_net * dt ^ 2
  have hc2_pos : 0 < c2 := by dsimp only [c2]; positivity
  obtain ⟨T, hT⟩ := exists_nat_gt (max 1 ((|x_wall - p 0| + |v 0| * dt + 1) / c2))
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hT)
  have hT_gt_frac : (|x_wall - p 0| + |v 0| * dt + 1) / c2 < (T : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hT
  have hT_mul : |x_wall - p 0| + |v 0| * dt + 1 < (T : ℝ) * c2 := (div_lt_iff₀ hc2_pos).mp hT_gt_frac
  have hT_sq : (T : ℝ) * ((T : ℝ) * c2) ≥ (T : ℝ) * (|x_wall - p 0| + |v 0| * dt + 1) := by
    nlinarith [hT_ge1, hT_mul]
  have h_abs1 : x_wall - p 0 ≤ |x_wall - p 0| := le_abs_self _
  have h_abs2 : -(v 0 * dt) ≤ |v 0| * dt := by
    have : -v 0 ≤ |v 0| := neg_le_abs (v 0)
    nlinarith [hdt]
  refine ⟨T, ?_⟩
  have hk := (h_kin T).2
  have h_rew : (1 / 2 : ℝ) * (T : ℝ) ^ 2 * a_net * dt ^ 2 = (T : ℝ) * ((T : ℝ) * c2) := by
    dsimp only [c2]; ring
  rw [h_rew] at hk
  nlinarith [hk, hT_sq, hT_ge1, h_abs1, h_abs2, abs_nonneg (x_wall - p 0), abs_nonneg (v 0), hdt]

/-- 3-mode composite safety filter automaton eliminating unstaged switch crashes and staging deadlock. -/
inductive CompositeMode
  | simplex
  | staging
  | aci
  deriving DecidableEq

/--
Theorem 10b (Part 1 -- Finite-Time Staging Termination):
Because Theorem 8a relaxes initialization to `h_handoff = B_max * phiTwoRateClosed < m_buf`
with strict slack `eps = m_buf - h_handoff > 0`, Mode `staging` reaches `h >= h_handoff` from
ANY `h >= 0` within `K_stage` ticks whenever `(1 - g_bak)^K_stage * m_buf <= eps`
(avoiding the infinite exponential staging deadlock at `h = m_buf`).
-/
theorem thm10b_staging_finite_termination
    (g_bak m_buf h_handoff : ℝ)
    (K_stage : ℕ)
    (hg_pos : 0 < g_bak)
    (hg_lt : g_bak < 1)
    (hK : (1 - g_bak) ^ K_stage * m_buf ≤ m_buf - h_handoff)
    (h : ℕ → ℝ)
    (hh0 : 0 ≤ h 0)
    (h_stage : ∀ t, h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_buf) :
    h K_stage ≥ h_handoff := by
  have h1g_nn : 0 ≤ 1 - g_bak := by linarith
  have h_u := geom_recharge_unroll g_bak m_buf h1g_nn h h_stage K_stage
  have hpow_nn : 0 ≤ (1 - g_bak) ^ K_stage := pow_nonneg h1g_nn K_stage
  nlinarith [h_u, hK, hpow_nn, hh0]

/--
Theorem 10c (Flushed-Pipeline Delayed 3-Mode Composite Safety):
Composes the 3-mode `{simplex, staging, aci}` automaton directly with Kung-1994
ACK-tracked variable-delay Credit-Escrow (Theorem 11b): whenever every entry into Mode `aci`
enforces the Flushed Entry Guard (`h >= B_max * phiTwoRateClosed`, `-g_aci*(1-a_tgt) < a_conf <= a_max`,
and `p_in = 0`), arbitrary repeated mode transitions preserve `0 <= h t` for ALL `t : ℕ`
under bounded variable feedback delay `0 <= lag(t) <= tau_d`, out-of-order delivery, and
batched acknowledgments (`ack_t > 1`).
-/
theorem thm10c_flushed_delayed_composite_safety
    (a_max g_aci a_tgt g_act g_bak m_buf B_max : ℝ)
    (M tau_d : ℕ)
    (ha_max : 0 < a_max)
    (hg_aci : 0 < g_aci)
    (ha_tgt_pos : 0 < a_tgt)
    (ha_tgt_lt : a_tgt < 1)
    (hg_bak_pos : 0 < g_bak)
    (hg_lt : g_bak < g_act)
    (hg_act_lt : g_act < 1)
    (hB_nn : 0 ≤ B_max)
    (h_cap_guard : (tau_d : ℝ) * g_aci ≤ a_max)
    (hM_beta : (M : ℝ) * (1 - a_tgt) ≤ a_max / g_aci + 1 - a_tgt)
    (hbuf : m_buf ≥ B_max * phiTwoRateClosed g_act g_bak a_tgt (a_max / g_aci + 1 - a_tgt) M)
    (mode : ℕ → CompositeMode)
    (a_conf h : ℕ → ℝ)
    (err_true act ack err_obs p_in P_in : ℕ → ℕ)
    (hh0 : 0 ≤ h 0)
    (h_simplex : ∀ t, mode t = CompositeMode.simplex → 0 ≤ h t → 0 ≤ h (t + 1))
    (h_staging : ∀ t, mode t = CompositeMode.staging → h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_buf)
    (h_aci_p_step : ∀ t, mode t = CompositeMode.aci → p_in (t + 1) + ack t = p_in t + act t)
    (h_aci_P_step : ∀ t, mode t = CompositeMode.aci → P_in (t + 1) + err_obs t = P_in t + err_true t)
    (h_aci_true_le_act : ∀ t, mode t = CompositeMode.aci → err_true t ≤ act t)
    (h_aci_obs_le_ack : ∀ t, mode t = CompositeMode.aci → err_obs t ≤ ack t)
    (h_aci_P_le_p : ∀ t, mode t = CompositeMode.aci → P_in t ≤ p_in t)
    (h_aci_lag_bound : ∀ t, mode t = CompositeMode.aci → p_in t ≤ inFlightCount tau_d act t)
    (h_aci_act_rule : ∀ t, mode t = CompositeMode.aci →
      act t = if 0 < a_conf t - g_aci * (p_in t : ℝ) then 1 else 0)
    (h_aci_step : ∀ t, mode t = CompositeMode.aci →
      a_conf (t + 1) = sbAciStep a_max g_aci a_tgt (a_conf t) (err_obs t : ℝ))
    (h_aci_cbf_act : ∀ t, mode t = CompositeMode.aci → err_true t = 1 →
      h (t + 1) ≥ (1 - g_act) * h t + g_act * m_buf - B_max)
    (h_aci_cbf_non : ∀ t, mode t = CompositeMode.aci → err_true t = 0 →
      h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_buf)
    (h_entry0 : mode 0 = CompositeMode.aci →
      h 0 ≥ B_max * phiTwoRateClosed g_act g_bak a_tgt (a_max / g_aci + 1 - a_tgt) M ∧
      -g_aci * (1 - a_tgt) < a_conf 0 ∧ a_conf 0 ≤ a_max ∧ p_in 0 = 0)
    (h_entry : ∀ t, mode t ≠ CompositeMode.aci → mode (t + 1) = CompositeMode.aci →
      h (t + 1) ≥ B_max * phiTwoRateClosed g_act g_bak a_tgt (a_max / g_aci + 1 - a_tgt) M ∧
      -g_aci * (1 - a_tgt) < a_conf (t + 1) ∧ a_conf (t + 1) ≤ a_max ∧ p_in (t + 1) = 0) :
    ∀ t : ℕ, 0 ≤ h t := by
  set beta := a_max / g_aci + 1 - a_tgt
  have hbeta_nn : 0 ≤ beta := by
    have : 0 < a_max / g_aci := div_pos ha_max hg_aci; linarith
  obtain ⟨D_0, hD0_ge⟩ := exists_nat_ge ((1 - a_tgt) / a_tgt)
  have hD0 : 1 - a_tgt ≤ (D_0 : ℝ) * a_tgt := (div_le_iff₀ ha_tgt_pos).mp hD0_ge
  have h_epoch_start : ∀ t, mode t = CompositeMode.aci →
      ∃ t0 ≤ t,
        (t0 = 0 ∨ mode (t0 - 1) ≠ CompositeMode.aci) ∧
        (∀ u, t0 ≤ u → u ≤ t → mode u = CompositeMode.aci) := by
    intro t
    induction t with
    | zero =>
      intro h0
      exact ⟨0, le_refl 0, Or.inl rfl, fun u hu1 hu2 => by
        have hu0 : u = 0 := by omega
        rw [hu0]; exact h0⟩
    | succ k ih =>
      intro hk1
      by_cases hk : mode k = CompositeMode.aci
      · obtain ⟨t0, ht0_le, ht0_start, ht0_all⟩ := ih hk
        refine ⟨t0, by omega, ht0_start, fun u hu1 hu2 => ?_⟩
        by_cases hu : u ≤ k
        · exact ht0_all u hu1 hu
        · have : u = k + 1 := by omega
          rw [this]; exact hk1
      · refine ⟨k + 1, le_refl _, Or.inr (by simpa using hk), fun u hu1 hu2 => ?_⟩
        have : u = k + 1 := by omega
        rw [this]; exact hk1
  have hm_nn : 0 ≤ m_buf := by
    have h0 := pwMajorant_two_rate_abel_le_closed g_act g_bak a_tgt beta M
      hg_bak_pos hg_lt hg_act_lt (le_of_lt ha_tgt_pos) hM_beta 0
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero,
      pwMajorant, Nat.zero_le, ↓reduceIte, Nat.cast_zero, twoRateF_zero _] at h0
    nlinarith [h0, hB_nn, hbuf]
  intro t
  induction t with
  | zero => exact hh0
  | succ k ih =>
    cases hm : mode k with
    | simplex => exact h_simplex k hm ih
    | staging =>
      have hs := h_staging k hm
      have h1gb_nn : 0 ≤ 1 - g_bak := by linarith
      nlinarith [hs, ih, hm_nn, h1gb_nn, hg_bak_pos]
    | aci =>
      obtain ⟨t0, ht0_le, ht0_start, ht0_all⟩ := h_epoch_start k hm
      have hguard : h t0 ≥ B_max * phiTwoRateClosed g_act g_bak a_tgt beta M ∧
          -g_aci * (1 - a_tgt) < a_conf t0 ∧ a_conf t0 ≤ a_max ∧ p_in t0 = 0 := by
        rcases ht0_start with rfl | hprev
        · exact h_entry0 (ht0_all 0 (le_refl 0) ht0_le)
        · have ht0_pos : 0 < t0 := by
            by_contra h0; push Not at h0
            have hz : t0 = 0 := by omega
            have := ht0_all 0 (by omega) (Nat.zero_le k)
            rw [hz] at hprev; exact hprev this
          have hsub : t0 - 1 + 1 = t0 := by omega
          have he := h_entry (t0 - 1) hprev (by rw [hsub]; exact ht0_all t0 (le_refl t0) ht0_le)
          simpa [hsub] using he
      let len := k - t0 + 1
      have hlen_pos : 0 < len := by omega
      have h_t0_len : t0 + len = k + 1 := by omega
      -- Shifted trajectories matching the `aci` epoch on `[0, len)` (ticks `t0..k`),
      -- flushing in-flight counters cleanly at tick `len - 1` (`t0 + (len - 1) = k`, where `mode k = aci`),
      -- and settling with zero breaches (`ack' = act'`, `err_obs' = 0`) for `i >= len`.
      let p_in' : ℕ → ℕ := fun i => if i < len then p_in (t0 + i) else 0
      let P_in' : ℕ → ℕ := fun i => if i < len then P_in (t0 + i) else 0
      let err_true' : ℕ → ℕ := fun i => if i < len then err_true (t0 + i) else 0
      let err_obs' : ℕ → ℕ := fun i =>
        if i + 1 < len then err_obs (t0 + i)
        else if i + 1 = len then P_in k + err_true k
        else 0
      let a_conf' : ℕ → ℝ := Nat.rec (a_conf t0) (fun i prev =>
        sbAciStep a_max g_aci a_tgt prev (err_obs' i : ℝ))
      let act' : ℕ → ℕ := fun i =>
        if 0 < a_conf' i - g_aci * (p_in' i : ℝ) then 1 else 0
      let ack' : ℕ → ℕ := fun i =>
        if i + 1 < len then ack (t0 + i)
        else if i + 1 = len then p_in k + act k
        else act' i
      let h' : ℕ → ℝ := Nat.rec (h t0) (fun i prev =>
        if i < len then h (t0 + i + 1) else (1 - g_bak) * prev + g_bak * m_buf)
      have ha_conf'_eq : ∀ i < len, a_conf' i = a_conf (t0 + i) := by
        intro i hi
        induction i with
        | zero => simp [a_conf']
        | succ j ihj =>
          have hj1 : j + 1 < len := hi
          have hmode_j : mode (t0 + j) = CompositeMode.aci := ht0_all (t0 + j) (by omega) (by omega)
          change sbAciStep a_max g_aci a_tgt (a_conf' j) (err_obs' j : ℝ) = a_conf (t0 + (j + 1))
          rw [ihj (by omega)]
          simp only [err_obs', hj1, ↓reduceIte]
          rw [← Nat.add_assoc, h_aci_step (t0 + j) hmode_j]
      have hact'_eq : ∀ i < len, act' i = act (t0 + i) := by
        intro i hi
        have hmode_i : mode (t0 + i) = CompositeMode.aci := ht0_all (t0 + i) (by omega) (by omega)
        simp only [act', p_in', ha_conf'_eq i hi, hi, ↓reduceIte]
        exact (h_aci_act_rule (t0 + i) hmode_i).symm
      have hh'_eq : ∀ i ≤ len, h' i = h (t0 + i) := by
        intro i hi
        cases i with
        | zero => simp [h']
        | succ j =>
          have hj_lt : j < len := by omega
          change (if j < len then h (t0 + j + 1) else (1 - g_bak) * h' j + g_bak * m_buf) = h (t0 + (j + 1))
          simp [hj_lt, Nat.add_assoc]
      have hp0' : p_in' 0 = 0 := by simp [p_in', hlen_pos, hguard.2.2.2]
      have h_p_step' : ∀ i, p_in' (i + 1) + ack' i = p_in' i + act' i := by
        intro i
        by_cases h1 : i + 1 < len
        · have hi_lt : i < len := by omega
          have hmode_i : mode (t0 + i) = CompositeMode.aci := ht0_all (t0 + i) (by omega) (by omega)
          simp only [p_in', ack', h1, hi_lt, ↓reduceIte]
          rw [hact'_eq i hi_lt, ← Nat.add_assoc]
          exact h_aci_p_step (t0 + i) hmode_i
        · by_cases h2 : i + 1 = len
          · have hi_lt : i < len := by omega
            have hti_k : t0 + i = k := by omega
            simp only [p_in', ack', h2, lt_irrefl, hi_lt, ↓reduceIte]
            rw [hact'_eq i hi_lt, hti_k]; omega
          · have hi_ge : ¬ (i < len) := by omega
            simp only [p_in', ack', h1, h2, hi_ge, ↓reduceIte]
      have h_P_step' : ∀ i, P_in' (i + 1) + err_obs' i = P_in' i + err_true' i := by
        intro i
        by_cases h1 : i + 1 < len
        · have hi_lt : i < len := by omega
          have hmode_i : mode (t0 + i) = CompositeMode.aci := ht0_all (t0 + i) (by omega) (by omega)
          simp only [P_in', err_obs', err_true', h1, hi_lt, ↓reduceIte]
          rw [← Nat.add_assoc]
          exact h_aci_P_step (t0 + i) hmode_i
        · by_cases h2 : i + 1 = len
          · have hi_lt : i < len := by omega
            have hti_k : t0 + i = k := by omega
            simp only [P_in', err_obs', err_true', h2, lt_irrefl, hi_lt, ↓reduceIte]
            rw [hti_k]; omega
          · have hi_ge : ¬ (i < len) := by omega
            simp only [P_in', err_obs', err_true', h1, h2, hi_ge, ↓reduceIte]
      have h_obs_le_ack' : ∀ i, err_obs' i ≤ ack' i := by
        intro i
        by_cases h1 : i + 1 < len
        · have hmode_i : mode (t0 + i) = CompositeMode.aci := ht0_all (t0 + i) (by omega) (by omega)
          simp only [err_obs', ack', h1, ↓reduceIte]
          exact h_aci_obs_le_ack (t0 + i) hmode_i
        · by_cases h2 : i + 1 = len
          · simp only [err_obs', ack', h2, lt_irrefl, ↓reduceIte]
            exact Nat.add_le_add (h_aci_P_le_p k hm) (h_aci_true_le_act k hm)
          · simp only [err_obs', ack', h1, h2, ↓reduceIte]
            exact Nat.zero_le _
      have h_P_le_p' : ∀ i, P_in' i ≤ p_in' i := by
        intro i
        by_cases hi : i < len
        · have hmode_i : mode (t0 + i) = CompositeMode.aci := ht0_all (t0 + i) (by omega) (by omega)
          simp only [P_in', p_in', hi, ↓reduceIte]
          exact h_aci_P_le_p (t0 + i) hmode_i
        · simp [P_in', p_in', hi]
      have h_err_le_act' : ∀ i, err_true' i ≤ act' i := by
        intro i
        by_cases hi : i < len
        · have hmode_i : mode (t0 + i) = CompositeMode.aci := ht0_all (t0 + i) (by omega) (by omega)
          simp only [err_true', hi, ↓reduceIte]
          rw [hact'_eq i hi]
          exact h_aci_true_le_act (t0 + i) hmode_i
        · simp [err_true', hi]
      have h_lag_bound' : ∀ i, p_in' i ≤ inFlightCount tau_d act' i := by
        intro i
        by_cases hi : i < len
        · simp only [p_in', hi, ↓reduceIte]
          by_cases htau : tau_d ≤ i
          · have hmode_i : mode (t0 + i) = CompositeMode.aci := ht0_all (t0 + i) (by omega) (by omega)
            have hlag := h_aci_lag_bound (t0 + i) hmode_i
            unfold inFlightCount at hlag ⊢
            have hsub_eq : t0 + i - tau_d = t0 + (i - tau_d) := by omega
            rw [hsub_eq] at hlag
            have hsum_shift :
                (Finset.Ico (t0 + (i - tau_d)) (t0 + i)).sum act =
                (Finset.Ico (i - tau_d) i).sum act' := by
              rw [add_comm t0 (i - tau_d), add_comm t0 i, ← Finset.sum_Ico_add' act (i - tau_d) i t0]
              refine Finset.sum_congr rfl (fun j hj => ?_)
              have hj_lt : j < len := by
                have := (Finset.mem_Ico.mp hj).2
                omega
              rw [add_comm j t0, hact'_eq j hj_lt]
            rw [← hsum_shift]
            exact hlag
          · push Not at htau
            unfold inFlightCount
            have hsub0 : i - tau_d = 0 := by omega
            rw [hsub0, Nat.Ico_zero_eq_range]
            have h_pref : ∀ m ≤ i, p_in (t0 + m) ≤ (Finset.range m).sum act' := by
              intro m hm_le
              induction m with
              | zero => simp [hguard.2.2.2]
              | succ r ihr =>
                have hr_lt : r < len := by omega
                have hmode_r : mode (t0 + r) = CompositeMode.aci := ht0_all (t0 + r) (by omega) (by omega)
                have hp_st := h_aci_p_step (t0 + r) hmode_r
                have hih := ihr (by omega)
                have hsum_r : (Finset.range (r + 1)).sum act' = (Finset.range r).sum act' + act' r :=
                  Finset.sum_range_succ act' r
                have hact_r := hact'_eq r hr_lt
                rw [hsum_r, hact_r, ← Nat.add_assoc]
                omega
            exact h_pref i (le_refl i)
        · simp [p_in', hi]
      have h_escrow := thm11b_ack_tracked_variable_delay_credit_escrow
        a_max g_aci a_tgt tau_d D_0 ha_max hg_aci ha_tgt_pos ha_tgt_lt
        h_cap_guard hD0 a_conf' act' err_true' ack' err_obs' p_in' P_in'
        hguard.2.1 hguard.2.2.1 hp0' h_p_step' h_P_step' h_obs_le_ack' h_P_le_p'
        h_lag_bound' (fun _ => rfl) h_err_le_act' (fun _ => rfl)
      have h_suf' : ∀ s m : ℕ,
          (((Finset.range m).sum (fun j => err_true' (s + j)) : ℕ) : ℤ) ≤ suffixCap a_tgt beta m :=
        h_escrow.2.1
      have herr'_bin : ∀ i, err_true' i ≤ 1 := by
        intro i
        have hact_le : act' i ≤ 1 := by dsimp only [act']; split_ifs <;> omega
        exact le_trans (h_err_le_act' i) hact_le
      have h'_act : ∀ i, err_true' i = 1 → h' (i + 1) ≥ (1 - g_act) * h' i + g_act * m_buf - B_max := by
        intro i hi1
        have hi_lt : i < len := by
          by_contra hge
          simp [err_true', hge] at hi1
        have hmode_i : mode (t0 + i) = CompositeMode.aci := ht0_all (t0 + i) (by omega) (by omega)
        have het1 : err_true (t0 + i) = 1 := by simpa [err_true', hi_lt] using hi1
        rw [hh'_eq (i + 1) (by omega), hh'_eq i (by omega), ← Nat.add_assoc]
        exact h_aci_cbf_act (t0 + i) hmode_i het1
      have h'_non : ∀ i, err_true' i = 0 → h' (i + 1) ≥ (1 - g_bak) * h' i + g_bak * m_buf := by
        intro i hi0
        by_cases hi_lt : i < len
        · have hmode_i : mode (t0 + i) = CompositeMode.aci := ht0_all (t0 + i) (by omega) (by omega)
          have het0 : err_true (t0 + i) = 0 := by simpa [err_true', hi_lt] using hi0
          rw [hh'_eq (i + 1) (by omega), hh'_eq i (by omega), ← Nat.add_assoc]
          exact h_aci_cbf_non (t0 + i) hmode_i het0
        · change (if i < len then h (t0 + i + 1) else (1 - g_bak) * h' i + g_bak * m_buf) ≥
            (1 - g_bak) * h' i + g_bak * m_buf
          simp [hi_lt]
      have hh'_safe := thm8a_two_rate_infinite_horizon_safety
        a_tgt beta g_act g_bak m_buf B_max M
        hbeta_nn ha_tgt_pos hg_bak_pos hg_lt hg_act_lt hB_nn hM_beta
        h' err_true' herr'_bin h_suf' h'_act h'_non
        (by simpa [h'] using hguard.1) hbuf len
      rw [hh'_eq len (le_refl len), h_t0_len] at hh'_safe
      exact hh'_safe

/--
Theorem 10b (Part 2 -- Arbitrary-Switching Safety of 3-Mode Composite Automaton):
Zero-delay (`tau_d = 0`) specialization of Theorem 10c under arbitrary repeated switching among
`{simplex, staging, aci}` (immune to 1-tick unstaged crashes and Branicky chattering).
-/
theorem thm10b_three_mode_composite_safety
    (a_max g_aci a_tgt g_act g_bak m_buf B_max : ℝ)
    (M : ℕ)
    (ha_max : 0 < a_max)
    (hg_aci : 0 < g_aci)
    (ha_tgt_pos : 0 < a_tgt)
    (ha_tgt_lt : a_tgt < 1)
    (hg_bak_pos : 0 < g_bak)
    (hg_lt : g_bak < g_act)
    (hg_act_lt : g_act < 1)
    (hB_nn : 0 ≤ B_max)
    (hM_beta : (M : ℝ) * (1 - a_tgt) ≤ a_max / g_aci + 1 - a_tgt)
    (hbuf : m_buf ≥ B_max * phiTwoRateClosed g_act g_bak a_tgt (a_max / g_aci + 1 - a_tgt) M)
    (mode : ℕ → CompositeMode)
    (a h : ℕ → ℝ)
    (err : ℕ → ℕ)
    (hh0 : 0 ≤ h 0)
    (h_bin : ∀ t, err t ≤ 1)
    (h_simplex : ∀ t, mode t = CompositeMode.simplex → 0 ≤ h t → 0 ≤ h (t + 1))
    (h_staging : ∀ t, mode t = CompositeMode.staging → h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_buf)
    (h_aci_lock : ∀ t, mode t = CompositeMode.aci → a t ≤ 0 → err t = 0)
    (h_aci_step : ∀ t, mode t = CompositeMode.aci → a (t + 1) = sbAciStep a_max g_aci a_tgt (a t) (err t : ℝ))
    (h_aci_act : ∀ t, mode t = CompositeMode.aci → err t = 1 → h (t + 1) ≥ (1 - g_act) * h t + g_act * m_buf - B_max)
    (h_aci_non : ∀ t, mode t = CompositeMode.aci → err t = 0 → h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_buf)
    (h_entry0 : mode 0 = CompositeMode.aci →
      h 0 ≥ B_max * phiTwoRateClosed g_act g_bak a_tgt (a_max / g_aci + 1 - a_tgt) M ∧
      -g_aci * (1 - a_tgt) < a 0 ∧ a 0 ≤ a_max)
    (h_entry : ∀ t, mode t ≠ CompositeMode.aci → mode (t + 1) = CompositeMode.aci →
      h (t + 1) ≥ B_max * phiTwoRateClosed g_act g_bak a_tgt (a_max / g_aci + 1 - a_tgt) M ∧
      -g_aci * (1 - a_tgt) < a (t + 1) ∧ a (t + 1) ≤ a_max) :
    ∀ t : ℕ, 0 ≤ h t := by
  let act : ℕ → ℕ := fun t => if 0 < a t then 1 else 0
  have herr_le : ∀ t, mode t = CompositeMode.aci → err t ≤ act t := by
    intro t hm
    dsimp only [act]
    split_ifs with hpos
    · exact h_bin t
    · push Not at hpos; rw [h_aci_lock t hm hpos]
  exact thm10c_flushed_delayed_composite_safety a_max g_aci a_tgt g_act g_bak m_buf B_max M 0
    ha_max hg_aci ha_tgt_pos ha_tgt_lt hg_bak_pos hg_lt hg_act_lt hB_nn
    (by simp [le_of_lt ha_max]) hM_beta hbuf mode a h err act act err (fun _ => 0) (fun _ => 0)
    hh0 h_simplex h_staging (fun _ _ => by simp) (fun _ _ => by simp) herr_le herr_le
    (fun _ _ => le_refl 0) (fun _ _ => Nat.zero_le _)
    (fun t _ => by dsimp only [act]; simp) h_aci_step h_aci_act h_aci_non
    (fun h0 => let ⟨h1, h2, h3⟩ := h_entry0 h0; ⟨h1, h2, h3, rfl⟩)
    (fun t hn h1 => let ⟨g1, g2, g3⟩ := h_entry t hn h1; ⟨g1, g2, g3, rfl⟩)

end SelfBoundingACICBF
