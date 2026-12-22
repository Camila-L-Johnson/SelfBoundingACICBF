/-
SelfBoundingACICBF/Witnesses.lean
=================================
Module 8 of 8: Named Constructive Non-Vacuity & Split Compositional Witnesses.
Every witness is a named `theorem` audited fail-closed in `AxiomCheck.lean` and
exports universally quantified trajectory-level instantiations of the domain
theorems it certifies (zero degenerate constant-trajectory tautologies):
1. `witness_core_baseline`: Theorems 3.1--4.2 (`gamma = 1/5, B = 1, M = 2, m_buf = 2`),
   instantiating `thm5_anti_chatter_and_right_limit_pareto` and universally quantified
   `thm3_infinite_horizon_issf_cbf_safety`.
2. `witness_zero_delay_compositional`: Zero-delay compositional witness (`tau_d = 0,
   B = 3, M = 4, m_buf = 4.2, h_max = 4.5, K_stage = 34`), instantiating
   `thm8a_two_rate_strictly_tighter_than_static`, `thm9c_constructive_exponent_and_lundberg_root`,
   full `thm10a_workspace_feasibility_separation`, `thm10b_staging_finite_termination`,
   `thm10b_three_mode_composite_safety`, and a compact 2-state finite Markov stationary
   chain instantiating `thm9a_stationary_uptime_conservation` and
   `thm9b_stationary_exponential_lockout_bound`.
3. `witness_delayed_credit_escrow`: Delayed Credit-Escrow compositional witness
   (`tau_d = 2, B = 5, B_eff = B - tau_d = 3, M = 6, m_buf = 4.5, h_max = 4.75,
   K_stage = 45`), instantiating `thm8a_two_rate_strictly_tighter_than_static`,
   full `thm10a_workspace_feasibility_separation`, `thm10b_staging_finite_termination`,
   `thm11b_ack_tracked_variable_delay_credit_escrow`,
   `thm11b_ack_tracked_bdp_throughput_dichotomy`, and
   `thm10c_flushed_delayed_composite_safety` (scoped strictly to mechanized delayed
   theorems; zero-delay Foster--Lyapunov headroom is certified separately by
   `witness_zero_delay_compositional`).
4. `witness_rounding_v1_bonferroni`: Universally quantified non-vacuity witness
   covering `thm7_preclamp_rounding_bridge`, `thm7_postclamp_and_perturbed_dwell`,
   `thm8d_two_rate_barrier_rounding`, `prop8c_zero_drift_reserve_floor_closed_loop`,
   `thm9d_multi_cbf_bonferroni_bridge`, and `thm11a_raw_delayed_feedback_first_principles`.
5. `witness_coupled_delay_lag_and_staging`: Unified coherent-parameter witness
   certified via `thm12a_checkConfigCert_sound` on `cfgWitness5` feeding directly into
   `thm11c_coupled_delay_rounding_escrow`, `thm11c_coupled_cap_violation_cex`,
   `thm11d_outbound_actuation_lag_reserve_shift` (`t_cmd = 1, tau_act = 2`),
   `thm10d_affine_zoh_reserve_lifting`, `thm10d_perturbed_staging_escape_and_deadlock`
   (`h 0 = h_floor_reactive`), `thm10e_perturbed_flushed_delayed_composite_safety`,
   `thm11e_delayed_foster_lyapunov_uptime`, `thm9b_adapted_history_expected_lockout_bound`,
   `thm12b_exec_shield_refines_real_model`, `prop8d_distinct_backup_target_and_additive_rate`,
   and `abel_summation_concave`.
-/

import SelfBoundingACICBF.LinearIssfCbf
import SelfBoundingACICBF.TwoRateIssfCbf
import SelfBoundingACICBF.FosterLyapunov
import SelfBoundingACICBF.CompositeAutomaton
import SelfBoundingACICBF.CreditEscrowDelay
import SelfBoundingACICBF.ExecutableShield

namespace SelfBoundingACICBF

/-- Shared rational lower bound `99 / 100 <= (16 / 19)^(1 / 20)`. -/
private lemma rpow_16_19_inv20_ge : (99 / 100 : ℝ) ≤ (16 / 19 : ℝ) ^ (1 / 20 : ℝ) := by
  have hpow : (99 / 100 : ℝ) ^ (20 : ℕ) ≤ 16 / 19 := by norm_num
  have h1 : ((99 / 100 : ℝ) ^ (20 : ℕ)) ^ (1 / 20 : ℝ) ≤ (16 / 19 : ℝ) ^ (1 / 20 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have h2 : ((99 / 100 : ℝ) ^ (20 : ℕ)) ^ (1 / 20 : ℝ) = 99 / 100 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 99 / 100)]
    norm_num
  linarith

/--
Witness 1 (Core Baseline -- Theorems 3.1--4.2):
`gamma = 1/5, a_tgt = 1/20, a_max = g_aci = 1/25, B_max = 1, m_buf = 2, M = 2, D = 19, k_tol = 1`.
Exports exact anti-chatter right-limit jump (`thm5_anti_chatter_and_right_limit_pareto`) and
universally quantified infinite-horizon ISSf-CBF safety (`thm3_infinite_horizon_issf_cbf_safety`).
-/
theorem witness_core_baseline :
    let gamma : ℝ := 1 / 5
    let a_tgt : ℝ := 1 / 20
    let a_max : ℝ := 1 / 25
    let g_aci : ℝ := 1 / 25
    let B_max : ℝ := 1
    let m_buf : ℝ := 2
    let beta : ℝ := a_max / g_aci + 1 - a_tgt
    gamma * m_buf < B_max ∧
    g_aci * a_tgt ≤ a_max ∧
    ((2 : ℕ) : ℝ) * (1 - a_tgt) ≤ beta ∧
    B_max * phiInfClosed gamma a_tgt beta 2 ≤ m_buf ∧
    1 - a_tgt ≤ ((19 : ℕ) : ℝ) * a_tgt ∧
    g_aci < a_max / (((1 : ℕ) : ℝ) * (1 - a_tgt)) ∧
    (0 < a_max - ((1 : ℕ) : ℝ) * g_aci * (1 - a_tgt)) ∧
    (∀ (a h : ℕ → ℝ) (err : ℕ → ℕ),
      -g_aci * (1 - a_tgt) < a 0 →
      a 0 ≤ a_max →
      (∀ t, err t ≤ 1) →
      (∀ t, a t ≤ 0 → err t = 0) →
      (∀ t, a (t + 1) = sbAciStep a_max g_aci a_tgt (a t) (err t : ℝ)) →
      (∀ t, h (t + 1) ≥ (1 - gamma) * h t + gamma * m_buf - B_max * (err t : ℝ)) →
      h 0 ≥ m_buf →
      ∀ T : ℕ, h T ≥ 0) := by
  dsimp only
  have h_phi : (1 : ℝ) * phiInfClosed (1 / 5) (1 / 20) ((1 / 25) / (1 / 25) + 1 - 1 / 20) 2 ≤ 2 := by
    dsimp only [phiInfClosed]; norm_num
  have h_ac := thm5_anti_chatter_and_right_limit_pareto (1 / 25) (1 / 25) (1 / 20) 1
    (by omega) (by norm_num) (by norm_num)
  have h_ac_pos : (0 : ℝ) < (1 / 25) - ((1 : ℕ) : ℝ) * (1 / 25) * (1 - 1 / 20) :=
    (h_ac.2.2 (by norm_num)).1
  have h_safe : ∀ (a h : ℕ → ℝ) (err : ℕ → ℕ),
      -(1 / 25 : ℝ) * (1 - 1 / 20) < a 0 →
      a 0 ≤ 1 / 25 →
      (∀ t, err t ≤ 1) →
      (∀ t, a t ≤ 0 → err t = 0) →
      (∀ t, a (t + 1) = sbAciStep (1 / 25) (1 / 25) (1 / 20) (a t) (err t : ℝ)) →
      (∀ t, h (t + 1) ≥ (1 - 1 / 5 : ℝ) * h t + (1 / 5 : ℝ) * 2 - 1 * (err t : ℝ)) →
      h 0 ≥ 2 →
      ∀ T : ℕ, h T ≥ 0 := by
    intro a h err ha0_lo ha0_hi hbin hlock haci hcbf hh0
    exact thm3_infinite_horizon_issf_cbf_safety
      (1 / 25) (1 / 25) (1 / 20) (1 / 5) 2 1 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) a h err ha0_lo ha0_hi hbin hlock haci hcbf hh0 h_phi
  refine ⟨by norm_num, by norm_num, by norm_num, h_phi, by norm_num, by norm_num, h_ac_pos, h_safe⟩

/--
Shared Rational Upper-Bound Helper for Two-Rate Witnesses:
Unifies the identical `phiTwoRateClosed` rational upper-bound proof for `g_act = 1/5`,
`g_bak = 1/20`, `a_tgt = 1/20`, and knee `M` whenever `(M + 1) * (1/20) + beta = M + M * (1/20)`.
-/
private lemma phiTwoRateClosed_witness_bound (beta ub : ℝ) (M : ℕ)
    (hexp : ((M + 1 : ℕ) : ℝ) * (1 / 20 : ℝ) + beta = (M : ℝ) + (M : ℝ) * (1 / 20 : ℝ))
    (hnum : (1 - (1 / 20 : ℝ) * ((16 / 19 : ℝ) * (1 - (1 - 1 / 5 : ℝ) ^ M) / (1 / 5 : ℝ) +
      ((1 - (1 / 20 : ℝ)) ^ M * ((16 / 19 : ℝ) ^ M * (99 / 100 : ℝ) ^ M)) /
        (1 - (1 - (1 / 20 : ℝ)) * (99 / 100 : ℝ)))) / (1 - (16 / 19 : ℝ)) ≤ ub) :
    phiTwoRateClosed (1 / 5) (1 / 20) (1 / 20) beta M ≤ ub := by
  have h_r_eq : twoRateRatio (1 / 5 : ℝ) (1 / 20 : ℝ) = 16 / 19 := by unfold twoRateRatio; norm_num
  have hu_le : (99 / 100 : ℝ) ≤ (16 / 19 : ℝ) ^ (1 / 20 : ℝ) := rpow_16_19_inv20_ge
  unfold phiTwoRateClosed; dsimp only
  rw [h_r_eq, hexp]
  have hr_tail_ge : (16 / 19 : ℝ) ^ M * (99 / 100 : ℝ) ^ M ≤
      (16 / 19 : ℝ) ^ ((M : ℝ) + (M : ℝ) * (1 / 20 : ℝ)) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 16 / 19), Real.rpow_natCast]
    have hM : (16 / 19 : ℝ) ^ ((M : ℝ) * (1 / 20 : ℝ)) = ((16 / 19 : ℝ) ^ (1 / 20 : ℝ)) ^ M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16 / 19)]
      congr 1; ring
    rw [hM]
    have hpowM : (99 / 100 : ℝ) ^ M ≤ ((16 / 19 : ℝ) ^ (1 / 20 : ℝ)) ^ M :=
      pow_le_pow_left₀ (by norm_num) hu_le M
    exact mul_le_mul_of_nonneg_left hpowM (by positivity)
  have hr_at_lt1 : (16 / 19 : ℝ) ^ (1 / 20 : ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hden_pos : 0 < 1 - (1 - (1 / 20 : ℝ)) * (16 / 19 : ℝ) ^ (1 / 20 : ℝ) := by nlinarith
  have hden_le : 1 - (1 - (1 / 20 : ℝ)) * (16 / 19 : ℝ) ^ (1 / 20 : ℝ) ≤
      1 - (1 - (1 / 20 : ℝ)) * (99 / 100 : ℝ) := by nlinarith [hu_le]
  have hfrac_ge :
      ((1 - (1 / 20 : ℝ)) ^ M * ((16 / 19 : ℝ) ^ M * (99 / 100 : ℝ) ^ M)) /
        (1 - (1 - (1 / 20 : ℝ)) * (99 / 100 : ℝ)) ≤
      ((1 - (1 / 20 : ℝ)) ^ M * (16 / 19 : ℝ) ^ ((M : ℝ) + (M : ℝ) * (1 / 20 : ℝ))) /
        (1 - (1 - (1 / 20 : ℝ)) * (16 / 19 : ℝ) ^ (1 / 20 : ℝ)) := by
    calc
      ((1 - (1 / 20 : ℝ)) ^ M * ((16 / 19 : ℝ) ^ M * (99 / 100 : ℝ) ^ M)) /
          (1 - (1 - (1 / 20 : ℝ)) * (99 / 100 : ℝ))
        ≤ ((1 - (1 / 20 : ℝ)) ^ M * (16 / 19 : ℝ) ^ ((M : ℝ) + (M : ℝ) * (1 / 20 : ℝ))) /
          (1 - (1 - (1 / 20 : ℝ)) * (99 / 100 : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_tail_ge (by positivity)) (by norm_num)
      _ ≤ ((1 - (1 / 20 : ℝ)) ^ M * (16 / 19 : ℝ) ^ ((M : ℝ) + (M : ℝ) * (1 / 20 : ℝ))) /
          (1 - (1 - (1 / 20 : ℝ)) * (16 / 19 : ℝ) ^ (1 / 20 : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have h_div_le :
      (1 - (1 / 20 : ℝ) * ((16 / 19 : ℝ) * (1 - (1 - 1 / 5 : ℝ) ^ M) / (1 / 5 : ℝ) +
        ((1 - (1 / 20 : ℝ)) ^ M * (16 / 19 : ℝ) ^ ((M : ℝ) + (M : ℝ) * (1 / 20 : ℝ))) /
          (1 - (1 - (1 / 20 : ℝ)) * (16 / 19 : ℝ) ^ (1 / 20 : ℝ)))) / (1 - (16 / 19 : ℝ)) ≤
      (1 - (1 / 20 : ℝ) * ((16 / 19 : ℝ) * (1 - (1 - 1 / 5 : ℝ) ^ M) / (1 / 5 : ℝ) +
        ((1 - (1 / 20 : ℝ)) ^ M * ((16 / 19 : ℝ) ^ M * (99 / 100 : ℝ) ^ M)) /
          (1 - (1 - (1 / 20 : ℝ)) * (99 / 100 : ℝ)))) / (1 - (16 / 19 : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith [hfrac_ge]) (by norm_num)
  linarith [h_div_le, hnum]

/--
Witness 2 (Zero-Delay Compositional Witness -- Theorems 3.1--4.2, 4.4, 5.1--5.5 at `tau_d = 0`):
`g_act = 1/5, g_bak = 1/20, a_tgt = 1/20, a_max = 1/50, g_aci = 1/150` (`B = 3`),
`M = 4`, `B_max = 1`, `m_buf = 21/5` (4.2), `h_max = 9/2` (4.5 < 5 = `B_max/g_act`),
`D_0 = 19, k_tol = 3, K_stage = 34`.
Exports `thm8a_two_rate_strictly_tighter_than_static`, `thm9c_constructive_exponent_and_lundberg_root`,
full `thm10a_workspace_feasibility_separation`, universally quantified
`thm10b_staging_finite_termination`, universally quantified `thm10b_three_mode_composite_safety`,
and a 2-state finite Markov stationary witness (`B = r = 1/2, p = 1/4, theta = 2 * log 2`)
instantiating `thm9a_stationary_uptime_conservation` and `thm9b_stationary_exponential_lockout_bound`.
-/
theorem witness_zero_delay_compositional :
    let g_act : ℝ := 1 / 5
    let g_bak : ℝ := 1 / 20
    let a_tgt : ℝ := 1 / 20
    let a_max : ℝ := 1 / 50
    let g_aci : ℝ := 1 / 150
    let B_max : ℝ := 1
    let m_buf : ℝ := 21 / 5
    let h_max : ℝ := 9 / 2
    let beta : ℝ := a_max / g_aci + 1 - a_tgt
    g_aci * a_tgt ≤ a_max ∧
    g_aci < a_max / (((3 : ℕ) : ℝ) * (1 - a_tgt)) ∧
    1 - a_tgt ≤ ((19 : ℕ) : ℝ) * a_tgt ∧
    a_max < a_tgt ∧
    a_tgt ≤ a_max / g_aci ∧
    ((4 : ℕ) : ℝ) * (1 - a_tgt) ≤ beta ∧
    beta < ((5 : ℕ) : ℝ) * (1 - a_tgt) ∧
    B_max * phiTwoRateClosed g_act g_bak a_tgt beta 4 < m_buf ∧
    m_buf < h_max ∧
    h_max < B_max / g_act ∧
    (1 - g_bak) ^ 34 * m_buf ≤ m_buf - B_max * phiTwoRateClosed g_act g_bak a_tgt beta 4 ∧
    (phiTwoRateClosed g_act g_bak a_tgt beta 4 < 1 / g_act) ∧
    (∃ theta_star : ℝ, 0 < theta_star ∧ bernMGF a_max a_tgt theta_star = 1) ∧
    ((¬ ∃ h0 : ℝ, h0 ≤ h_max ∧ B_max / g_act ≤ h0) ∧
      (∀ mb h0 : ℝ, mb ≤ h_max → ∀ h : ℕ → ℝ, h 0 = h0 →
        (∀ t, h (t + 1) = (1 - g_act) * h t + g_act * mb - B_max) → ∃ T : ℕ, h T < 0)) ∧
    (∀ h : ℕ → ℝ, 0 ≤ h 0 → (∀ t, h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_buf) →
      h 34 ≥ B_max * phiTwoRateClosed g_act g_bak a_tgt beta 4) ∧
    (∀ (mode : ℕ → CompositeMode) (a h : ℕ → ℝ) (err : ℕ → ℕ),
      0 ≤ h 0 →
      (∀ t, err t ≤ 1) →
      (∀ t, mode t = CompositeMode.simplex → 0 ≤ h t → 0 ≤ h (t + 1)) →
      (∀ t, mode t = CompositeMode.staging → h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_buf) →
      (∀ t, mode t = CompositeMode.aci → a t ≤ 0 → err t = 0) →
      (∀ t, mode t = CompositeMode.aci → a (t + 1) = sbAciStep a_max g_aci a_tgt (a t) (err t : ℝ)) →
      (∀ t, mode t = CompositeMode.aci → err t = 1 → h (t + 1) ≥ (1 - g_act) * h t + g_act * m_buf - B_max) →
      (∀ t, mode t = CompositeMode.aci → err t = 0 → h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_buf) →
      (mode 0 = CompositeMode.aci →
        h 0 ≥ B_max * phiTwoRateClosed g_act g_bak a_tgt beta 4 ∧
        -g_aci * (1 - a_tgt) < a 0 ∧ a 0 ≤ a_max) →
      (∀ t, mode t ≠ CompositeMode.aci → mode (t + 1) = CompositeMode.aci →
        h (t + 1) ≥ B_max * phiTwoRateClosed g_act g_bak a_tgt beta 4 ∧
        -g_aci * (1 - a_tgt) < a (t + 1) ∧ a (t + 1) ≤ a_max) →
      ∀ t : ℕ, 0 ≤ h t) ∧
    (let S : Finset (Fin 2) := Finset.univ
      let w : Fin 2 → ℝ := fun i => if i = (0 : Fin 2) then (4 / 5 : ℝ) else 1 / 5
      let st : Fin 2 → ℝ := fun i => if i = (0 : Fin 2) then (1 / 2 : ℝ) else 0
      let theta_s : ℝ := 2 * Real.log 2
      let U_act := S.sum (fun i => if 0 < st i then w i else 0)
      let L_cap := S.sum (fun i => w i *
        (if 0 < st i then
          (1 - (1 / 4 : ℝ)) * capLoss (1 / 2) (1 / 2) (st i) 0 +
            (1 / 4 : ℝ) * capLoss (1 / 2) (1 / 2) (st i) 1
        else
          capLoss (1 / 2) (1 / 2) (st i) 0))
      let C_act := (1 / 4 : ℝ) * (Real.exp (theta_s * (1 - 1 / 2)) - 1)
      let C_lock := Real.exp (theta_s * (1 / 2)) * (1 - Real.exp (-theta_s * (1 / 2)))
      let pi_lock := S.sum (fun i => if st i ≤ 0 then w i else 0)
      S.sum w = 1 ∧
      bernMGF (1 / 4) (1 / 2) theta_s ≤ 1 ∧
      U_act = 4 / 5 ∧
      L_cap = 3 / 10 ∧
      (1 / 4 : ℝ) * U_act + L_cap = (1 / 2 : ℝ) * S.sum w ∧
      U_act ≤ (1 / 2 : ℝ) / (1 / 4 : ℝ) ∧
      pi_lock = 1 / 5 ∧
      C_act / (C_lock + C_act) = 1 / 5 ∧
      (1 - (1 / 4 : ℝ)) / (Real.exp (theta_s * (1 / 2)) + (1 - (1 / 4 : ℝ))) = 3 / 11 ∧
      pi_lock ≤ C_act / (C_lock + C_act) ∧
      pi_lock ≤ (1 - (1 / 4 : ℝ)) / (Real.exp (theta_s * (1 / 2)) + (1 - (1 / 4 : ℝ)))) := by
  dsimp only
  have h_phi_ub : phiTwoRateClosed (1 / 5) (1 / 20) (1 / 20) ((1 / 50) / (1 / 150) + 1 - 1 / 20) 4 ≤ 346 / 100 :=
    phiTwoRateClosed_witness_bound _ _ 4 (by norm_num) (by norm_num)
  have h_phi_lt_m : (1 : ℝ) * phiTwoRateClosed (1 / 5) (1 / 20) (1 / 20) ((1 / 50) / (1 / 150) + 1 - 1 / 20) 4 < 21 / 5 := by
    linarith
  have h_stage_ineq : (1 - (1 / 20 : ℝ)) ^ 34 * (21 / 5 : ℝ) ≤
      (21 / 5 : ℝ) - (1 : ℝ) * phiTwoRateClosed (1 / 5) (1 / 20) (1 / 20) ((1 / 50) / (1 / 150) + 1 - 1 / 20) 4 := by
    have hstage : (1 - (1 / 20 : ℝ)) ^ 34 * (21 / 5 : ℝ) ≤ (21 / 5 : ℝ) - 1 * (346 / 100 : ℝ) := by norm_num
    linarith
  have h_strict := thm8a_two_rate_strictly_tighter_than_static
    (1 / 5) (1 / 20) (1 / 20) ((1 / 50) / (1 / 150) + 1 - 1 / 20) 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_cl := thm9c_constructive_exponent_and_lundberg_root (1 / 50) (1 / 20)
    (by norm_num) (by norm_num) (by norm_num)
  have h_theta : ∃ theta_star : ℝ, 0 < theta_star ∧ bernMGF (1 / 50) (1 / 20) theta_star = 1 := by
    rcases h_cl.2.2 with ⟨ts, hts_gt, hts_eq⟩
    exact ⟨ts, lt_trans h_cl.1 hts_gt, hts_eq⟩
  have h_sep := thm10a_workspace_feasibility_separation
    (1 / 20) ((1 / 50) / (1 / 150) + 1 - 1 / 20) (1 / 5) (1 / 20) 1 (9 / 2) 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (by norm_num)
  have h_term : ∀ h : ℕ → ℝ, 0 ≤ h 0 →
      (∀ t, h (t + 1) ≥ (1 - (1 / 20 : ℝ)) * h t + (1 / 20 : ℝ) * (21 / 5 : ℝ)) →
      h 34 ≥ (1 : ℝ) * phiTwoRateClosed (1 / 5) (1 / 20) (1 / 20) ((1 / 50) / (1 / 150) + 1 - 1 / 20) 4 := by
    intro h hh0 hstep
    exact thm10b_staging_finite_termination (1 / 20) (21 / 5)
      ((1 : ℝ) * phiTwoRateClosed (1 / 5) (1 / 20) (1 / 20) ((1 / 50) / (1 / 150) + 1 - 1 / 20) 4) 34
      (by norm_num) (by norm_num) h_stage_ineq h hh0 hstep
  have h_comp : ∀ (mode : ℕ → CompositeMode) (a h : ℕ → ℝ) (err : ℕ → ℕ),
      0 ≤ h 0 → (∀ t, err t ≤ 1) →
      (∀ t, mode t = CompositeMode.simplex → 0 ≤ h t → 0 ≤ h (t + 1)) →
      (∀ t, mode t = CompositeMode.staging → h (t + 1) ≥ (1 - 1 / 20 : ℝ) * h t + (1 / 20 : ℝ) * (21 / 5)) →
      (∀ t, mode t = CompositeMode.aci → a t ≤ 0 → err t = 0) →
      (∀ t, mode t = CompositeMode.aci → a (t + 1) = sbAciStep (1 / 50) (1 / 150) (1 / 20) (a t) (err t : ℝ)) →
      (∀ t, mode t = CompositeMode.aci → err t = 1 → h (t + 1) ≥ (1 - 1 / 5 : ℝ) * h t + (1 / 5 : ℝ) * (21 / 5) - 1) →
      (∀ t, mode t = CompositeMode.aci → err t = 0 → h (t + 1) ≥ (1 - 1 / 20 : ℝ) * h t + (1 / 20 : ℝ) * (21 / 5)) →
      (mode 0 = CompositeMode.aci →
        h 0 ≥ 1 * phiTwoRateClosed (1 / 5) (1 / 20) (1 / 20) ((1 / 50) / (1 / 150) + 1 - 1 / 20) 4 ∧
        -(1 / 150 : ℝ) * (1 - 1 / 20) < a 0 ∧ a 0 ≤ 1 / 50) →
      (∀ t, mode t ≠ CompositeMode.aci → mode (t + 1) = CompositeMode.aci →
        h (t + 1) ≥ 1 * phiTwoRateClosed (1 / 5) (1 / 20) (1 / 20) ((1 / 50) / (1 / 150) + 1 - 1 / 20) 4 ∧
        -(1 / 150 : ℝ) * (1 - 1 / 20) < a (t + 1) ∧ a (t + 1) ≤ 1 / 50) →
      ∀ t : ℕ, 0 ≤ h t := by
    intro mode a h err hh0 hbin hsimp hstag hlock hstep hact hnon he0 he
    exact thm10b_three_mode_composite_safety (1 / 50) (1 / 150) (1 / 20) (1 / 5) (1 / 20) (21 / 5) 1 4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (le_of_lt h_phi_lt_m)
      mode a h err hh0 hbin hsimp hstag hlock hstep hact hnon he0 he
  have h_stat_chain :
      let S : Finset (Fin 2) := Finset.univ
      let w : Fin 2 → ℝ := fun i => if i = (0 : Fin 2) then (4 / 5 : ℝ) else 1 / 5
      let st : Fin 2 → ℝ := fun i => if i = (0 : Fin 2) then (1 / 2 : ℝ) else 0
      let theta_s : ℝ := 2 * Real.log 2
      let U_act := S.sum (fun i => if 0 < st i then w i else 0)
      let L_cap := S.sum (fun i => w i *
        (if 0 < st i then
          (1 - (1 / 4 : ℝ)) * capLoss (1 / 2) (1 / 2) (st i) 0 +
            (1 / 4 : ℝ) * capLoss (1 / 2) (1 / 2) (st i) 1
        else
          capLoss (1 / 2) (1 / 2) (st i) 0))
      let C_act := (1 / 4 : ℝ) * (Real.exp (theta_s * (1 - 1 / 2)) - 1)
      let C_lock := Real.exp (theta_s * (1 / 2)) * (1 - Real.exp (-theta_s * (1 / 2)))
      let pi_lock := S.sum (fun i => if st i ≤ 0 then w i else 0)
      S.sum w = 1 ∧
      bernMGF (1 / 4) (1 / 2) theta_s ≤ 1 ∧
      U_act = 4 / 5 ∧
      L_cap = 3 / 10 ∧
      (1 / 4 : ℝ) * U_act + L_cap = (1 / 2 : ℝ) * S.sum w ∧
      U_act ≤ (1 / 2 : ℝ) / (1 / 4 : ℝ) ∧
      pi_lock = 1 / 5 ∧
      C_act / (C_lock + C_act) = 1 / 5 ∧
      (1 - (1 / 4 : ℝ)) / (Real.exp (theta_s * (1 / 2)) + (1 - (1 / 4 : ℝ))) = 3 / 11 ∧
      pi_lock ≤ C_act / (C_lock + C_act) ∧
      pi_lock ≤ (1 - (1 / 4 : ℝ)) / (Real.exp (theta_s * (1 / 2)) + (1 - (1 / 4 : ℝ))) := by
    dsimp only
    let S : Finset (Fin 2) := Finset.univ
    let w : Fin 2 → ℝ := fun i => if i = (0 : Fin 2) then (4 / 5 : ℝ) else 1 / 5
    let st : Fin 2 → ℝ := fun i => if i = (0 : Fin 2) then (1 / 2 : ℝ) else 0
    let theta_s : ℝ := 2 * Real.log 2
    have hw_nn : ∀ i ∈ S, 0 ≤ w i := by
      intro i _; fin_cases i <;> norm_num [w]
    have hw_sum : S.sum w = 1 := by
      simp [S, Fin.sum_univ_two, w]; norm_num
    have hst_le : ∀ i ∈ S, st i ≤ 1 / 2 := by
      intro i _; fin_cases i <;> norm_num [st]
    have hstep00 : tokenBucketStep (1 / 2) (1 / 2) (1 / 2) 0 = 1 / 2 := by
      unfold tokenBucketStep; norm_num
    have hstep01 : tokenBucketStep (1 / 2) (1 / 2) (1 / 2) 1 = 0 := by
      unfold tokenBucketStep; norm_num
    have hstep10 : tokenBucketStep (1 / 2) (1 / 2) 0 0 = 1 / 2 := by
      unfold tokenBucketStep; norm_num
    have hstat_fn : ∀ f : ℝ → ℝ,
        S.sum (fun i => w i *
          (if 0 < st i then
            (1 - (1 / 4 : ℝ)) * f (tokenBucketStep (1 / 2) (1 / 2) (st i) 0) +
              (1 / 4 : ℝ) * f (tokenBucketStep (1 / 2) (1 / 2) (st i) 1)
          else
            f (tokenBucketStep (1 / 2) (1 / 2) (st i) 0))) =
        S.sum (fun i => w i * f (st i)) := by
      intro f
      simp only [S, Fin.sum_univ_two, w, st]
      norm_num
      rw [hstep00, hstep01, hstep10]
      ring
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have htheta_s_pos : (0 : ℝ) < theta_s := by dsimp only [theta_s]; linarith
    have hexp_pos : Real.exp (theta_s * (1 / 2)) = 2 := by
      dsimp only [theta_s]
      have harg : 2 * Real.log 2 * (1 / 2 : ℝ) = Real.log 2 := by ring
      rw [harg, Real.exp_log (by norm_num)]
    have hexp_1mr : Real.exp (theta_s * (1 - 1 / 2)) = 2 := by
      have h1 : theta_s * (1 - 1 / 2 : ℝ) = theta_s * (1 / 2) := by ring
      rw [h1, hexp_pos]
    have hexp_neg : Real.exp (-theta_s * (1 / 2)) = 1 / 2 := by
      dsimp only [theta_s]
      have harg : -(2 * Real.log 2) * (1 / 2 : ℝ) = -Real.log 2 := by ring
      rw [harg, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    have hM_le1 : bernMGF (1 / 4) (1 / 2) theta_s ≤ 1 := by
      unfold bernMGF
      rw [hexp_neg, hexp_1mr]
      norm_num
    have h9a := thm9a_stationary_uptime_conservation S (1 / 2) (1 / 2) (1 / 4)
      (by norm_num) (by norm_num) w st hw_nn (hstat_fn id)
    have h9b := thm9b_stationary_exponential_lockout_bound S (1 / 2) (1 / 2) (1 / 4) theta_s
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) htheta_s_pos hM_le1
      w st hw_nn hw_sum hst_le (hstat_fn (lyapV (1 / 2) theta_s))
    have hU_eq : S.sum (fun i => if 0 < st i then w i else 0) = 4 / 5 := by
      simp [S, Fin.sum_univ_two, w, st]
    have hL_eq : S.sum (fun i => w i *
        (if 0 < st i then
          (1 - (1 / 4 : ℝ)) * capLoss (1 / 2) (1 / 2) (st i) 0 +
            (1 / 4 : ℝ) * capLoss (1 / 2) (1 / 2) (st i) 1
        else
          capLoss (1 / 2) (1 / 2) (st i) 0)) = 3 / 10 := by
      simp only [S, Fin.sum_univ_two, w, st]
      unfold capLoss
      norm_num
    have hpi_eq : S.sum (fun i => if st i ≤ 0 then w i else 0) = 1 / 5 := by
      simp [S, Fin.sum_univ_two, w, st]
    have hC_ratio :
        ((1 / 4 : ℝ) * (Real.exp (theta_s * (1 - 1 / 2)) - 1)) /
          (Real.exp (theta_s * (1 / 2)) * (1 - Real.exp (-theta_s * (1 / 2))) +
            (1 / 4 : ℝ) * (Real.exp (theta_s * (1 - 1 / 2)) - 1)) = 1 / 5 := by
      rw [hexp_pos, hexp_1mr, hexp_neg]; norm_num
    have hclosed_ratio :
        (1 - (1 / 4 : ℝ)) / (Real.exp (theta_s * (1 / 2)) + (1 - (1 / 4 : ℝ))) = 3 / 11 := by
      rw [hexp_pos]; norm_num
    exact ⟨hw_sum, hM_le1, hU_eq, hL_eq, h9a.1, h9a.2 hw_sum, hpi_eq, hC_ratio, hclosed_ratio,
      h9b.1, h9b.2⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, h_phi_lt_m, by norm_num, by norm_num,
    h_stage_ineq, h_strict, h_theta, ⟨h_sep.1, h_sep.2.1⟩, h_term, h_comp, h_stat_chain⟩

/--
Witness 3 (Delayed Credit-Escrow Compositional Witness -- Theorems 3.1--4.2, 4.4, 5.4, 5.5(2), 6.2):
`tau_d = 2, g_act = 1/5, g_bak = 1/20, a_tgt = 1/20, a_max = 1/50, g_aci = 1/250` (`B = 5`,
effective post-escrow headroom `B_eff = B - tau_d = 3`), `M = 6`, `B_max = 1`, `m_buf = 9/2` (4.5),
`h_max = 19/4` (4.75 < 5 = `B_max/g_act`), `D_0 = 19`, `K_stage = 45`.
Exports universally quantified `thm8a_two_rate_strictly_tighter_than_static`,
full `thm10a_workspace_feasibility_separation`, `thm10b_staging_finite_termination`,
`thm11b_ack_tracked_variable_delay_credit_escrow`,
`thm11b_ack_tracked_bdp_throughput_dichotomy`, and
`thm10c_flushed_delayed_composite_safety`.
-/
theorem witness_delayed_credit_escrow :
    let g_act : ℝ := 1 / 5
    let g_bak : ℝ := 1 / 20
    let a_tgt : ℝ := 1 / 20
    let a_max : ℝ := 1 / 50
    let g_aci : ℝ := 1 / 250
    let B_max : ℝ := 1
    let m_buf : ℝ := 9 / 2
    let h_max : ℝ := 19 / 4
    let beta : ℝ := a_max / g_aci + 1 - a_tgt
    let tau_d : ℕ := 2
    let a_eff_headroom : ℝ := a_max - (tau_d : ℝ) * g_aci
    g_aci * a_tgt ≤ a_max ∧
    (tau_d : ℝ) * g_aci < a_max ∧
    a_eff_headroom / g_aci = 3 ∧
    g_aci < a_eff_headroom / (((3 : ℕ) : ℝ) * (1 - a_tgt)) ∧
    1 - a_tgt ≤ ((19 : ℕ) : ℝ) * a_tgt ∧
    a_max < a_tgt ∧
    a_tgt ≤ a_eff_headroom / g_aci ∧
    ((6 : ℕ) : ℝ) * (1 - a_tgt) ≤ beta ∧
    beta < ((7 : ℕ) : ℝ) * (1 - a_tgt) ∧
    B_max * phiTwoRateClosed g_act g_bak a_tgt beta 6 < m_buf ∧
    m_buf < h_max ∧
    h_max < B_max / g_act ∧
    (1 - g_bak) ^ 45 * m_buf ≤ m_buf - B_max * phiTwoRateClosed g_act g_bak a_tgt beta 6 ∧
    (phiTwoRateClosed g_act g_bak a_tgt beta 6 < 1 / g_act) ∧
    ((¬ ∃ h0 : ℝ, h0 ≤ h_max ∧ B_max / g_act ≤ h0) ∧
      (∀ mb h0 : ℝ, mb ≤ h_max → ∀ h : ℕ → ℝ, h 0 = h0 →
        (∀ t, h (t + 1) = (1 - g_act) * h t + g_act * mb - B_max) → ∃ T : ℕ, h T < 0)) ∧
    (∀ h : ℕ → ℝ, 0 ≤ h 0 → (∀ t, h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_buf) →
      h 45 ≥ B_max * phiTwoRateClosed g_act g_bak a_tgt beta 6) ∧
    (∀ (a_conf : ℕ → ℝ) (act err_true ack err_obs p_in P_in : ℕ → ℕ),
      -g_aci * (1 - a_tgt) < a_conf 0 →
      a_conf 0 ≤ a_max →
      p_in 0 = 0 →
      (∀ t, p_in (t + 1) + ack t = p_in t + act t) →
      (∀ t, P_in (t + 1) + err_obs t = P_in t + err_true t) →
      (∀ t, err_obs t ≤ ack t) →
      (∀ t, P_in t ≤ p_in t) →
      (∀ t, p_in t ≤ inFlightCount tau_d act t) →
      (∀ t, act t = if 0 < a_conf t - g_aci * (p_in t : ℝ) then 1 else 0) →
      (∀ t, err_true t ≤ act t) →
      (∀ t, a_conf (t + 1) = sbAciStep a_max g_aci a_tgt (a_conf t) (err_obs t : ℝ)) →
      (∀ t, -g_aci * (1 - a_tgt) < a_conf t - g_aci * (p_in t : ℝ)) ∧
      (∀ s k : ℕ, (((Finset.range k).sum (fun j => err_true (s + j)) : ℕ) : ℤ) ≤ suffixCap a_tgt beta k) ∧
      (∀ s : ℕ, ∃ k ≤ (19 : ℕ), act (s + k) = 1)) ∧
    (∀ (a_conf : ℕ → ℝ) (act p_in : ℕ → ℕ),
      a_conf 0 = a_max →
      (∀ t, p_in t ≤ inFlightCount tau_d act t) →
      (∀ t, act t = if 0 < a_conf t - g_aci * (p_in t : ℝ) then 1 else 0) →
      (∀ t, a_conf (t + 1) = sbAciStep a_max g_aci a_tgt (a_conf t) 0) →
      ∀ t : ℕ, act t = 1) ∧
    (∀ (mode : ℕ → CompositeMode) (a_conf h : ℕ → ℝ) (err_true act ack err_obs p_in P_in : ℕ → ℕ),
      0 ≤ h 0 →
      (∀ t, mode t = CompositeMode.simplex → 0 ≤ h t → 0 ≤ h (t + 1)) →
      (∀ t, mode t = CompositeMode.staging → h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_buf) →
      (∀ t, mode t = CompositeMode.aci → p_in (t + 1) + ack t = p_in t + act t) →
      (∀ t, mode t = CompositeMode.aci → P_in (t + 1) + err_obs t = P_in t + err_true t) →
      (∀ t, mode t = CompositeMode.aci → err_true t ≤ act t) →
      (∀ t, mode t = CompositeMode.aci → err_obs t ≤ ack t) →
      (∀ t, mode t = CompositeMode.aci → P_in t ≤ p_in t) →
      (∀ t, mode t = CompositeMode.aci → p_in t ≤ inFlightCount tau_d act t) →
      (∀ t, mode t = CompositeMode.aci → act t = if 0 < a_conf t - g_aci * (p_in t : ℝ) then 1 else 0) →
      (∀ t, mode t = CompositeMode.aci → a_conf (t + 1) = sbAciStep a_max g_aci a_tgt (a_conf t) (err_obs t : ℝ)) →
      (∀ t, mode t = CompositeMode.aci → err_true t = 1 → h (t + 1) ≥ (1 - g_act) * h t + g_act * m_buf - B_max) →
      (∀ t, mode t = CompositeMode.aci → err_true t = 0 → h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_buf) →
      (mode 0 = CompositeMode.aci →
        h 0 ≥ B_max * phiTwoRateClosed g_act g_bak a_tgt beta 6 ∧
        -g_aci * (1 - a_tgt) < a_conf 0 ∧ a_conf 0 ≤ a_max ∧ p_in 0 = 0) →
      (∀ t, mode t ≠ CompositeMode.aci → mode (t + 1) = CompositeMode.aci →
        h (t + 1) ≥ B_max * phiTwoRateClosed g_act g_bak a_tgt beta 6 ∧
        -g_aci * (1 - a_tgt) < a_conf (t + 1) ∧ a_conf (t + 1) ≤ a_max ∧ p_in (t + 1) = 0) →
      ∀ t : ℕ, 0 ≤ h t) := by
  dsimp only
  have h_phi_ub : phiTwoRateClosed (1 / 5) (1 / 20) (1 / 20) ((1 / 50) / (1 / 250) + 1 - 1 / 20) 6 ≤ 404 / 100 :=
    phiTwoRateClosed_witness_bound _ _ 6 (by norm_num) (by norm_num)
  have h_phi_lt_m : (1 : ℝ) * phiTwoRateClosed (1 / 5) (1 / 20) (1 / 20) ((1 / 50) / (1 / 250) + 1 - 1 / 20) 6 < 9 / 2 := by
    linarith
  have h_stage_ineq : (1 - (1 / 20 : ℝ)) ^ 45 * (9 / 2 : ℝ) ≤
      (9 / 2 : ℝ) - (1 : ℝ) * phiTwoRateClosed (1 / 5) (1 / 20) (1 / 20) ((1 / 50) / (1 / 250) + 1 - 1 / 20) 6 := by
    have hstage : (1 - (1 / 20 : ℝ)) ^ 45 * (9 / 2 : ℝ) ≤ (9 / 2 : ℝ) - 1 * (404 / 100 : ℝ) := by norm_num
    linarith
  have h_strict := thm8a_two_rate_strictly_tighter_than_static
    (1 / 5) (1 / 20) (1 / 20) ((1 / 50) / (1 / 250) + 1 - 1 / 20) 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_sep := thm10a_workspace_feasibility_separation
    (1 / 20) ((1 / 50) / (1 / 250) + 1 - 1 / 20) (1 / 5) (1 / 20) 1 (19 / 4) 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (by norm_num)
  have h_term : ∀ h : ℕ → ℝ, 0 ≤ h 0 →
      (∀ t, h (t + 1) ≥ (1 - (1 / 20 : ℝ)) * h t + (1 / 20 : ℝ) * (9 / 2 : ℝ)) →
      h 45 ≥ (1 : ℝ) * phiTwoRateClosed (1 / 5) (1 / 20) (1 / 20) ((1 / 50) / (1 / 250) + 1 - 1 / 20) 6 := by
    intro h hh0 hstep
    exact thm10b_staging_finite_termination (1 / 20) (9 / 2)
      ((1 : ℝ) * phiTwoRateClosed (1 / 5) (1 / 20) (1 / 20) ((1 / 50) / (1 / 250) + 1 - 1 / 20) 6) 45
      (by norm_num) (by norm_num) h_stage_ineq h hh0 hstep
  have h_escrow_all : ∀ (a_conf : ℕ → ℝ) (act err_true ack err_obs p_in P_in : ℕ → ℕ),
      -(1 / 250 : ℝ) * (1 - 1 / 20) < a_conf 0 → a_conf 0 ≤ 1 / 50 → p_in 0 = 0 →
      (∀ t, p_in (t + 1) + ack t = p_in t + act t) →
      (∀ t, P_in (t + 1) + err_obs t = P_in t + err_true t) →
      (∀ t, err_obs t ≤ ack t) → (∀ t, P_in t ≤ p_in t) →
      (∀ t, p_in t ≤ inFlightCount 2 act t) →
      (∀ t, act t = if 0 < a_conf t - (1 / 250 : ℝ) * (p_in t : ℝ) then 1 else 0) →
      (∀ t, err_true t ≤ act t) →
      (∀ t, a_conf (t + 1) = sbAciStep (1 / 50) (1 / 250) (1 / 20) (a_conf t) (err_obs t : ℝ)) →
      (∀ t, -(1 / 250 : ℝ) * (1 - 1 / 20) < a_conf t - (1 / 250 : ℝ) * (p_in t : ℝ)) ∧
      (∀ s k : ℕ, (((Finset.range k).sum (fun j => err_true (s + j)) : ℕ) : ℤ) ≤
        suffixCap (1 / 20) ((1 / 50) / (1 / 250) + 1 - 1 / 20) k) ∧
      (∀ s : ℕ, ∃ k ≤ (19 : ℕ), act (s + k) = 1) := by
    intro a_conf act err_true ack err_obs p_in P_in h0lo h0hi hp0 hp hP hobs hPp hlag hact herr hstep
    have he := thm11b_ack_tracked_variable_delay_credit_escrow
      (1 / 50) (1 / 250) (1 / 20) 2 19
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a_conf act err_true ack err_obs p_in P_in h0lo h0hi hp0 hp hP hobs hPp hlag hact herr hstep
    exact ⟨fun t => (he.1 t).1, he.2.1, he.2.2⟩
  have h_bdp_all : ∀ (a_conf : ℕ → ℝ) (act p_in : ℕ → ℕ),
      a_conf 0 = 1 / 50 →
      (∀ t, p_in t ≤ inFlightCount 2 act t) →
      (∀ t, act t = if 0 < a_conf t - (1 / 250 : ℝ) * (p_in t : ℝ) then 1 else 0) →
      (∀ t, a_conf (t + 1) = sbAciStep (1 / 50) (1 / 250) (1 / 20) (a_conf t) 0) →
      ∀ t : ℕ, act t = 1 := by
    intro a_conf act p_in h0 hlag hact hstep
    exact (thm11b_ack_tracked_bdp_throughput_dichotomy
      (1 / 50) (1 / 250) (1 / 20) 2 (by norm_num) (by norm_num)
      a_conf act p_in h0 hlag hact hstep).1 (by norm_num)
  have h_comp_delayed : ∀ (mode : ℕ → CompositeMode) (a_conf h : ℕ → ℝ)
      (err_true act ack err_obs p_in P_in : ℕ → ℕ),
      0 ≤ h 0 →
      (∀ t, mode t = CompositeMode.simplex → 0 ≤ h t → 0 ≤ h (t + 1)) →
      (∀ t, mode t = CompositeMode.staging → h (t + 1) ≥ (1 - 1 / 20 : ℝ) * h t + (1 / 20 : ℝ) * (9 / 2)) →
      (∀ t, mode t = CompositeMode.aci → p_in (t + 1) + ack t = p_in t + act t) →
      (∀ t, mode t = CompositeMode.aci → P_in (t + 1) + err_obs t = P_in t + err_true t) →
      (∀ t, mode t = CompositeMode.aci → err_true t ≤ act t) →
      (∀ t, mode t = CompositeMode.aci → err_obs t ≤ ack t) →
      (∀ t, mode t = CompositeMode.aci → P_in t ≤ p_in t) →
      (∀ t, mode t = CompositeMode.aci → p_in t ≤ inFlightCount 2 act t) →
      (∀ t, mode t = CompositeMode.aci → act t = if 0 < a_conf t - (1 / 250 : ℝ) * (p_in t : ℝ) then 1 else 0) →
      (∀ t, mode t = CompositeMode.aci → a_conf (t + 1) = sbAciStep (1 / 50) (1 / 250) (1 / 20) (a_conf t) (err_obs t : ℝ)) →
      (∀ t, mode t = CompositeMode.aci → err_true t = 1 → h (t + 1) ≥ (1 - 1 / 5 : ℝ) * h t + (1 / 5 : ℝ) * (9 / 2) - 1) →
      (∀ t, mode t = CompositeMode.aci → err_true t = 0 → h (t + 1) ≥ (1 - 1 / 20 : ℝ) * h t + (1 / 20 : ℝ) * (9 / 2)) →
      (mode 0 = CompositeMode.aci →
        h 0 ≥ 1 * phiTwoRateClosed (1 / 5) (1 / 20) (1 / 20) ((1 / 50) / (1 / 250) + 1 - 1 / 20) 6 ∧
        -(1 / 250 : ℝ) * (1 - 1 / 20) < a_conf 0 ∧ a_conf 0 ≤ 1 / 50 ∧ p_in 0 = 0) →
      (∀ t, mode t ≠ CompositeMode.aci → mode (t + 1) = CompositeMode.aci →
        h (t + 1) ≥ 1 * phiTwoRateClosed (1 / 5) (1 / 20) (1 / 20) ((1 / 50) / (1 / 250) + 1 - 1 / 20) 6 ∧
        -(1 / 250 : ℝ) * (1 - 1 / 20) < a_conf (t + 1) ∧ a_conf (t + 1) ≤ 1 / 50 ∧ p_in (t + 1) = 0) →
      ∀ t : ℕ, 0 ≤ h t := by
    intro mode a_conf h err_true act ack err_obs p_in P_in hh0 hsimp hstag hp hP herr hobs hPp hlag hact hstep hcact hcnon he0 he
    exact thm10c_flushed_delayed_composite_safety (1 / 50) (1 / 250) (1 / 20) (1 / 5) (1 / 20) (9 / 2) 1 6 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (le_of_lt h_phi_lt_m)
      mode a_conf h err_true act ack err_obs p_in P_in hh0 hsimp hstag hp hP herr hobs hPp hlag hact hstep hcact hcnon he0 he
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, h_phi_lt_m, by norm_num, by norm_num,
    h_stage_ineq, h_strict, ⟨h_sep.1, h_sep.2.1⟩, h_term, h_escrow_all, h_bdp_all, h_comp_delayed⟩

/--
Witness 4 (Rounding, Reserve-Floor, Multi-CBF Bonferroni & Raw Delay Witness):
Exports universally quantified trajectory-level statements covering all remaining
theorem families across Modules 1, 3, 4, and 6:
1. Pre-clamp & post-clamp bounded rounding perturbations (`thm7_preclamp_rounding_bridge`,
   `thm7_postclamp_and_perturbed_dwell`: `a_max = g_aci = a_tgt = 1/10, d_a = 9/1000, D_pert = 99`).
2. Two-rate barrier rounding (`thm8d_two_rate_barrier_rounding`: `g_act = 1/5, g_bak = 1/20,
   m_buf = 21/5, d_h = 1/100 -> m_eff = 4 > 0`).
3. Proposition 4.1 Reserve-Floor Closed-Loop Latch & Recovery
   (`prop8c_zero_drift_reserve_floor_closed_loop`: `g_act = 1/5, m_buf = 2, B_max = 1,
   h_floor = 1/4, K_rec = 3`, certifying `rho_min <= min 1 (rho_cap h)` and
   `h_gate <= h -> 1 <= rho_cap h`).
4. Dependence-free 4-CBF Bonferroni union bridge (`thm9d_multi_cbf_bonferroni_bridge`:
   `m = 4`, `sum p_i <= 1/50 < r = 1/20`, `B = 3`, exporting the full Foster--Lyapunov
   finite-horizon expected lockout bound).
5. Raw delayed feedback first-principles dwell (`thm11a_raw_delayed_feedback_first_principles`:
   `tau_d = 2, a_tgt = 1/20, D_raw = 59`).
-/
theorem witness_rounding_v1_bonferroni :
    (∀ (a eta : ℕ → ℝ) (err : ℕ → ℕ),
      -(1 / 10 : ℝ) * (1 - 1 / 10) - 9 / 1000 < a 0 → a 0 ≤ 1 / 10 →
      (∀ t, |eta t| ≤ 9 / 1000) → (∀ t, err t ≤ 1) → (∀ t, a t ≤ 0 → err t = 0) →
      (∀ t, a (t + 1) = min (1 / 10 : ℝ) (a t + (1 / 10) * (1 / 10 - (err t : ℝ)) + eta t)) →
      ∀ s k : ℕ, (((Finset.range k).sum (fun j => err (s + j)) : ℕ) : ℤ) ≤
        suffixCap (1 / 10 + (9 / 1000) / (1 / 10)) ((1 / 10) / (1 / 10) + 1 - (1 / 10 + (9 / 1000) / (1 / 10))) k) ∧
    (∀ (a eta : ℕ → ℝ) (err : ℕ → ℕ),
      -(1 / 10 : ℝ) * (1 - 1 / 10) - 9 / 1000 < a 0 → a 0 ≤ (1 / 10 : ℝ) + 9 / 1000 →
      (∀ t, |eta t| ≤ 9 / 1000) → (∀ t, err t ≤ 1) → (∀ t, a t ≤ 0 → err t = 0) →
      (∀ t, a (t + 1) = min (1 / 10 : ℝ) (a t + (1 / 10) * (1 / 10 - (err t : ℝ))) + eta t) →
      ∀ s : ℕ, ∃ k ≤ (99 : ℕ), 0 < a (s + k)) ∧
    (∀ (h : ℕ → ℝ) (err : ℕ → ℕ),
      (∀ t, err t = 1 → h (t + 1) ≥ (1 - 1 / 5 : ℝ) * h t + (1 / 5 : ℝ) * (21 / 5) - 1 - 1 / 100) →
      (∀ t, err t = 0 → h (t + 1) ≥ (1 - 1 / 20 : ℝ) * h t + (1 / 20 : ℝ) * (21 / 5) - 1 / 100) →
      (∀ t, err t = 1 → h (t + 1) ≥ (1 - 1 / 5 : ℝ) * h t + (1 / 5 : ℝ) * ((21 / 5 : ℝ) - (1 / 100) / (1 / 20)) - 1) ∧
      (∀ t, err t = 0 → h (t + 1) ≥ (1 - 1 / 20 : ℝ) * h t + (1 / 20 : ℝ) * ((21 / 5 : ℝ) - (1 / 100) / (1 / 20)))) ∧
    ((∀ h : ℝ, (1 / 4 : ℝ) ≤ h →
        (1 / 5 : ℝ) * ((2 : ℝ) - 1 / 4) / (1 : ℝ) ≤
          min 1 (((1 - 1 / 5 : ℝ) * h + (1 / 5 : ℝ) * 2 - 1 / 4) / (1 : ℝ))) ∧
      (∀ h : ℝ, ((1 : ℝ) + 1 / 4 - (1 / 5 : ℝ) * 2) / (1 - 1 / 5 : ℝ) ≤ h →
        1 ≤ ((1 - 1 / 5 : ℝ) * h + (1 / 5 : ℝ) * 2 - 1 / 4) / (1 : ℝ))) ∧
    (∃ theta : ℝ, 0 < theta ∧ bernMGF (1 / 50) (1 / 20) theta ≤ 1 ∧
      ∀ (p_union : ℕ → ℝ → ℝ) (p_bar : Fin 4 → ℕ → ℝ → ℝ),
        (∀ t b, 0 ≤ p_union t b) →
        (∀ t b, p_union t b ≤ (Finset.univ : Finset (Fin 4)).sum (fun i => p_bar i t b)) →
        (∀ t b, (Finset.univ : Finset (Fin 4)).sum (fun i => p_bar i t b) ≤ 1 / 50) →
        ∀ (T : ℕ) (b0 : ℝ), b0 ≤ 3 →
          (Real.exp (theta * 3) * (1 - Real.exp (-theta * (1 / 20))) +
            (1 / 50) * (Real.exp (theta * (1 - 1 / 20)) - 1)) * expectedLockoutCount p_union 3 (1 / 20) T b0 ≤
          (T : ℝ) * ((1 / 50) * (Real.exp (theta * (1 - 1 / 20)) - 1)) + (lyapV 3 theta b0 - 1)) ∧
    (∀ (a : ℕ → ℝ) (err_true : ℕ → ℕ),
      -(1 / 25 : ℝ) * (1 - 1 / 20) < a 0 → a 0 ≤ 1 / 25 →
      (∀ t, err_true t ≤ 1) → (∀ t, a t ≤ 0 → err_true t = 0) →
      (∀ t, a (t + 1) = sbAciStep (1 / 25) (1 / 25) (1 / 20) (a t) (obsDelayed 2 err_true t : ℝ)) →
      ∀ s : ℕ, ∃ k ≤ (59 : ℕ), 0 < a (s + k)) := by
  have h7a_all : ∀ (a eta : ℕ → ℝ) (err : ℕ → ℕ),
      -(1 / 10 : ℝ) * (1 - 1 / 10) - 9 / 1000 < a 0 → a 0 ≤ 1 / 10 →
      (∀ t, |eta t| ≤ 9 / 1000) → (∀ t, err t ≤ 1) → (∀ t, a t ≤ 0 → err t = 0) →
      (∀ t, a (t + 1) = min (1 / 10 : ℝ) (a t + (1 / 10) * (1 / 10 - (err t : ℝ)) + eta t)) →
      ∀ s k : ℕ, (((Finset.range k).sum (fun j => err (s + j)) : ℕ) : ℤ) ≤
        suffixCap (1 / 10 + (9 / 1000) / (1 / 10)) ((1 / 10) / (1 / 10) + 1 - (1 / 10 + (9 / 1000) / (1 / 10))) k := by
    intro a eta err hlo hhi heta hbin hlock hstep
    exact (thm7_preclamp_rounding_bridge (1 / 10) (1 / 10) (1 / 10) (9 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a eta err hlo hhi heta hbin hlock hstep).2.2
  have h7b_all : ∀ (a eta : ℕ → ℝ) (err : ℕ → ℕ),
      -(1 / 10 : ℝ) * (1 - 1 / 10) - 9 / 1000 < a 0 → a 0 ≤ (1 / 10 : ℝ) + 9 / 1000 →
      (∀ t, |eta t| ≤ 9 / 1000) → (∀ t, err t ≤ 1) → (∀ t, a t ≤ 0 → err t = 0) →
      (∀ t, a (t + 1) = min (1 / 10 : ℝ) (a t + (1 / 10) * (1 / 10 - (err t : ℝ))) + eta t) →
      ∀ s : ℕ, ∃ k ≤ (99 : ℕ), 0 < a (s + k) := by
    intro a eta err hlo hhi heta hbin hlock hstep
    exact (thm7_postclamp_and_perturbed_dwell (1 / 10) (1 / 10) (1 / 10) (9 / 1000) 99
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) a eta err hlo hhi heta hbin hlock hstep).2.2.2
  have h8d_all : ∀ (h : ℕ → ℝ) (err : ℕ → ℕ),
      (∀ t, err t = 1 → h (t + 1) ≥ (1 - 1 / 5 : ℝ) * h t + (1 / 5 : ℝ) * (21 / 5) - 1 - 1 / 100) →
      (∀ t, err t = 0 → h (t + 1) ≥ (1 - 1 / 20 : ℝ) * h t + (1 / 20 : ℝ) * (21 / 5) - 1 / 100) →
      (∀ t, err t = 1 → h (t + 1) ≥ (1 - 1 / 5 : ℝ) * h t + (1 / 5 : ℝ) * ((21 / 5 : ℝ) - (1 / 100) / (1 / 20)) - 1) ∧
      (∀ t, err t = 0 → h (t + 1) ≥ (1 - 1 / 20 : ℝ) * h t + (1 / 20 : ℝ) * ((21 / 5 : ℝ) - (1 / 100) / (1 / 20))) := by
    intro h err hact hnon
    exact (thm8d_two_rate_barrier_rounding (1 / 5) (1 / 20) (21 / 5) 1 (1 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h err hact hnon).2
  have h8c := prop8c_zero_drift_reserve_floor_closed_loop (1 / 5) 2 1 (1 / 4) 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9c := thm9c_constructive_exponent_and_lundberg_root (1 / 50) (1 / 20)
    (by norm_num) (by norm_num) (by norm_num)
  set th0 := Real.log (((1 / 20 : ℝ) * (1 - 1 / 50)) / ((1 / 50) * (1 - 1 / 20)))
  have h9d_all : ∀ (p_union : ℕ → ℝ → ℝ) (p_bar : Fin 4 → ℕ → ℝ → ℝ),
      (∀ t b, 0 ≤ p_union t b) →
      (∀ t b, p_union t b ≤ (Finset.univ : Finset (Fin 4)).sum (fun i => p_bar i t b)) →
      (∀ t b, (Finset.univ : Finset (Fin 4)).sum (fun i => p_bar i t b) ≤ 1 / 50) →
      ∀ (T : ℕ) (b0 : ℝ), b0 ≤ 3 →
        (Real.exp (th0 * 3) * (1 - Real.exp (-th0 * (1 / 20))) +
          (1 / 50) * (Real.exp (th0 * (1 - 1 / 20)) - 1)) * expectedLockoutCount p_union 3 (1 / 20) T b0 ≤
        (T : ℝ) * ((1 / 50) * (Real.exp (th0 * (1 - 1 / 20)) - 1)) + (lyapV 3 th0 b0 - 1) := by
    intro p_union p_bar hnn hule hsum T b0 hb0
    exact ((thm9d_multi_cbf_bonferroni_bridge (Finset.univ : Finset (Fin 4))
      3 (1 / 20) (1 / 50) th0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h9c.1 (le_of_lt h9c.2.1)
      p_union p_bar hnn hule hsum).2 T b0 hb0).1
  have h11a_all : ∀ (a : ℕ → ℝ) (err_true : ℕ → ℕ),
      -(1 / 25 : ℝ) * (1 - 1 / 20) < a 0 → a 0 ≤ 1 / 25 →
      (∀ t, err_true t ≤ 1) → (∀ t, a t ≤ 0 → err_true t = 0) →
      (∀ t, a (t + 1) = sbAciStep (1 / 25) (1 / 25) (1 / 20) (a t) (obsDelayed 2 err_true t : ℝ)) →
      ∀ s : ℕ, ∃ k ≤ (59 : ℕ), 0 < a (s + k) := by
    intro a err_true hlo hhi hbin hlock hstep
    exact (thm11a_raw_delayed_feedback_first_principles (1 / 25) (1 / 25) (1 / 20) 2 59
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a err_true hlo hhi hbin hlock hstep).2.2
  exact ⟨h7a_all, h7b_all, h8d_all, ⟨h8c.2.2.1, h8c.2.2.2.1⟩, ⟨th0, h9c.1, le_of_lt h9c.2.1, h9d_all⟩, h11a_all⟩

/-- Unified rational plant configuration for Witness 5 (`B = 5, tau_d = 2, tau_act = 2,
    B_eff = 3, d_a = 1/10000, d_h = 1/40, h_floor = 1/4, h_floor_reactive = 133/40,
    m_buf = 9, m_eff = 17/2, M = 6, h_handoff = 15/2`). -/
def cfgWitness5 : RatConfig :=
  { a_max := 1 / 50
    g_aci := 1 / 250
    a_tgt_num := 1
    a_tgt_den := 20
    g_act := 1 / 5
    g_bak := 1 / 20
    B_max := 1
    m_buf := 9
    h_floor := 1 / 4
    d_a := 1 / 10000
    d_h := 1 / 40
    tau_d := 2
    tau_act := 2
    M := 6
    h_handoff := 15 / 2 }

/--
Witness 5 (Unified Coherent-Parameter Compositional Witness):
Certifies `cfgWitness5` automatically via `thm12a_checkConfigCert_sound` with
`q_lb = 75 / 76` and feeds that ONE shared parameter tuple directly into:
1. `thm11c_coupled_delay_rounding_escrow` (`D_pert = 39`, `a_eff = 3/40`, `beta = 119/20`);
2. `thm11c_coupled_cap_violation_cex` (sharp exact-equality CEX at `a_max = 81/10000`);
3. `thm11d_outbound_actuation_lag_reserve_shift` at non-trivial `t_cmd = 1, tau_act = 2`
   (matching `h_floor_reactive = 1/4 + (1 + 2)*(1 + 1/40) = 133/40`);
4. `thm10d_affine_zoh_reserve_lifting` on `cfgWitness5` (`h_floor_reactive = 133/40`);
5. `thm10d_perturbed_staging_escape_and_deadlock` on `cfgWitness5` (both finite escape at
   `h_handoff = 15/2 < m_eff = 17/2` AND permanent deadlock starting directly at
   `h_dead 0 = 133/40` for `h_handoff_bad = 17/2`);
6. `thm10e_perturbed_flushed_delayed_composite_safety` on `cfgWitness5`;
7. `thm11e_delayed_foster_lyapunov_uptime` (`B = 5, tau_d = 2, B_eff = 3, r = 1/20, p = 1/50`)
   and `thm9b_adapted_history_expected_lockout_bound` (`B = 3, r = 1/20, p = 1/50`) for
   arbitrary history-dependent adapted policies `p_fn : List Bool → ℝ`;
8. `thm12b_exec_shield_refines_real_model` on `cfgWitness5`,
   `prop8d_distinct_backup_target_and_additive_rate` (`m_bak = 8 < m_buf = 9`, additive rate
   `Delta_bak = (1/20) * (8 - 133/40)`), and `abel_summation_concave`.
-/
theorem witness_coupled_delay_lag_and_staging :
    let a_max : ℝ := 1 / 50
    let g_aci : ℝ := 1 / 250
    let a_tgt : ℝ := 1 / 20
    let g_act : ℝ := 1 / 5
    let g_bak : ℝ := 1 / 20
    let B_max : ℝ := 1
    let m_buf : ℝ := 9
    let h_fl_raw : ℝ := 1 / 4
    let d_a : ℝ := 1 / 10000
    let d_h : ℝ := 1 / 40
    let h_fl : ℝ := 133 / 40
    let a_eff : ℝ := a_tgt + d_a / g_aci
    let beta : ℝ := a_max / g_aci + 1 - a_tgt
    let h_ho : ℝ := 15 / 2
    let m_eff : ℝ := m_buf - d_h / g_bak
    -- (0) Kernel-decidable certificate checker soundness on `cfgWitness5`
    checkConfigCert cfgWitness5 (75 / 76) = true ∧
    -- (1) Coupled delay-rounding Credit-Escrow (`thm11c`) on `cfgWitness5`
    (∀ (a_conf eta : ℕ → ℝ) (act err_true ack err_obs p_in P_in : ℕ → ℕ),
      -g_aci * (1 - a_tgt) - d_a < a_conf 0 →
      a_conf 0 ≤ a_max + d_a →
      p_in 0 = 0 →
      (∀ t, p_in (t + 1) + ack t = p_in t + act t) →
      (∀ t, P_in (t + 1) + err_obs t = P_in t + err_true t) →
      (∀ t, err_obs t ≤ ack t) →
      (∀ t, P_in t ≤ p_in t) →
      (∀ t, p_in t ≤ inFlightCount 2 act t) →
      (∀ t, act t = if 0 < a_conf t - g_aci * (p_in t : ℝ) then 1 else 0) →
      (∀ t, err_true t ≤ act t) →
      (∀ t, |eta t| ≤ d_a) →
      (∀ t, a_conf (t + 1) = sbAciStep a_max g_aci a_tgt (a_conf t) (err_obs t : ℝ) + eta t) →
      (∀ s k : ℕ,
        (((Finset.range k).sum (fun j => err_true (s + j)) : ℕ) : ℤ) ≤
          suffixCap a_eff beta k) ∧
      (∀ s : ℕ, ∃ k ≤ (39 : ℕ), act (s + k) = 1)) ∧
    -- (2) Sharpness CEX at exact equality `a_max = 81/10000 = 2 * g_aci + d_a`
    (∃ a_conf eta : ℕ → ℝ, ∃ act err_true ack err_obs p_in P_in : ℕ → ℕ,
      a_conf 0 = (81 / 10000 : ℝ) ∧
      (∀ t, err_true t = 0) ∧ (∀ t, |eta t| ≤ d_a) ∧
      p_in 0 = 0 ∧
      (∀ t, p_in (t + 1) + ack t = p_in t + act t) ∧
      (∀ t, P_in (t + 1) + err_obs t = P_in t + err_true t) ∧
      (∀ t, err_obs t ≤ ack t) ∧
      (∀ t, P_in t ≤ p_in t) ∧
      (∀ t, p_in t ≤ inFlightCount 2 act t) ∧
      (∀ t, act t = if 0 < a_conf t - g_aci * (p_in t : ℝ) then 1 else 0) ∧
      (∀ t, err_true t ≤ act t) ∧
      (∀ t, a_conf (t + 1) = sbAciStep (81 / 10000) g_aci a_tgt (a_conf t) (err_obs t : ℝ) + eta t) ∧
      (∀ t < 2, act t = 1) ∧
      a_conf 2 - g_aci * (p_in 2 : ℝ) ≤ 0 ∧ act 2 = 0) ∧
    -- (3) Outbound actuation lag (`thm11d`) at non-trivial `t_cmd = 1, tau_act = 2` -> `h_fl = 133/40`
    (∀ (h : ℕ → ℝ) (cmd err_true : ℕ → ℕ),
      (∀ t, err_true t = 0 ∨ err_true t = 1) →
      (∀ t, 1 ≤ t → cmd t = 0) →
      (∀ t, 2 ≤ t → err_true t ≤ cmd (t - 2)) →
      (∀ t, err_true t = 1 → h (t + 1) ≥ h t - B_max - d_h) →
      (∀ t, err_true t = 0 → h (t + 1) ≥ h t) →
      h 0 ≥ h_fl_raw + ((1 + 2 : ℕ) : ℝ) * (B_max + d_h) →
      ∀ t, h t ≥ h_fl_raw) ∧
    -- (4) Affine reserve-floor lifting (`thm10d-1`) on `cfgWitness5` (`h_fl = 133/40`)
    (∀ (h : ℕ → ℝ) (err : ℕ → ℕ),
      (∀ t, err t ≤ 1) →
      (∀ s k : ℕ, (((Finset.range k).sum (fun j => err (s + j)) : ℕ) : ℤ) ≤ suffixCap a_eff beta k) →
      (∀ t, err t = 1 → h (t + 1) ≥ (1 - g_act) * h t + g_act * m_buf - B_max - d_h) →
      (∀ t, err t = 0 → h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_buf - d_h) →
      h 0 ≥ h_fl + B_max * phiTwoRateClosed g_act g_bak a_eff beta 6 →
      ∀ T : ℕ, h T ≥ h_fl) ∧
    -- (5) Perturbed staging escape (`h_ho = 15/2 < m_eff = 17/2`) AND deadlock directly at `h_dead 0 = h_fl`
    ((∀ (h : ℕ → ℝ),
        h_fl ≤ h 0 →
        (∀ t, h t < h_ho → h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_buf - d_h) →
        ∃ K_min : ℕ,
          (1 - g_bak) ^ K_min * (m_eff - h_fl) ≤ m_eff - h_ho ∧
          (0 < K_min → m_eff - h_ho < (1 - g_bak) ^ (K_min - 1) * (m_eff - h_fl)) ∧
          ∃ k ≤ K_min, h_ho ≤ h k) ∧
     (∃ h_dead : ℕ → ℝ,
        h_dead 0 = h_fl ∧
        (∀ t, h_dead (t + 1) = (1 - g_bak) * h_dead t + g_bak * m_buf - d_h) ∧
        ∀ t, h_dead t < m_eff)) ∧
    -- (6) Unified perturbed flushed-pipeline delayed 3-mode composite safety (`thm10e`) on `cfgWitness5`
    (∀ (mode : ℕ → CompositeMode) (a_conf eta h : ℕ → ℝ)
      (err_true act ack err_obs p_in P_in : ℕ → ℕ),
      h_fl ≤ h 0 →
      (∀ t, mode t = CompositeMode.simplex → h_fl ≤ h t → h_fl ≤ h (t + 1)) →
      (∀ t, mode t = CompositeMode.staging → h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_buf - d_h) →
      (∀ t, mode t = CompositeMode.aci → p_in (t + 1) + ack t = p_in t + act t) →
      (∀ t, mode t = CompositeMode.aci → P_in (t + 1) + err_obs t = P_in t + err_true t) →
      (∀ t, mode t = CompositeMode.aci → err_true t ≤ act t) →
      (∀ t, mode t = CompositeMode.aci → err_obs t ≤ ack t) →
      (∀ t, mode t = CompositeMode.aci → P_in t ≤ p_in t) →
      (∀ t, mode t = CompositeMode.aci → p_in t ≤ inFlightCount 2 act t) →
      (∀ t, mode t = CompositeMode.aci → act t = if 0 < a_conf t - g_aci * (p_in t : ℝ) then 1 else 0) →
      (∀ t, mode t = CompositeMode.aci → |eta t| ≤ d_a) →
      (∀ t, mode t = CompositeMode.aci → a_conf (t + 1) = sbAciStep a_max g_aci a_tgt (a_conf t) (err_obs t : ℝ) + eta t) →
      (∀ t, mode t = CompositeMode.aci → err_true t = 1 → h (t + 1) ≥ (1 - g_act) * h t + g_act * m_buf - B_max - d_h) →
      (∀ t, mode t = CompositeMode.aci → err_true t = 0 → h (t + 1) ≥ (1 - g_bak) * h t + g_bak * m_buf - d_h) →
      (mode 0 = CompositeMode.aci →
        h 0 ≥ h_fl + B_max * phiTwoRateClosed g_act g_bak a_eff beta 6 ∧
        -g_aci * (1 - a_tgt) - d_a < a_conf 0 ∧ a_conf 0 ≤ a_max + d_a ∧ p_in 0 = 0) →
      (∀ t, mode t ≠ CompositeMode.aci → mode (t + 1) = CompositeMode.aci →
        h (t + 1) ≥ h_fl + B_max * phiTwoRateClosed g_act g_bak a_eff beta 6 ∧
        -g_aci * (1 - a_tgt) - d_a < a_conf (t + 1) ∧ a_conf (t + 1) ≤ a_max + d_a ∧ p_in (t + 1) = 0) →
      ∀ t : ℕ, h_fl ≤ h t) ∧
    -- (7) Delayed `tau_d = 2` (`thm11e`) & zero-delay history-adapted (`thm9b_adapted`) Foster-Lyapunov
    (∃ theta : ℝ, 0 < theta ∧ bernMGF (1 / 50) (1 / 20) theta ≤ 1 ∧
      (∀ (p_fn : List Bool → ℝ), (∀ hist, 0 ≤ p_fn hist ∧ p_fn hist ≤ 1 / 50) →
        ∀ (T : ℕ), 0 < T → ∀ (hist0 : List Bool),
          expectedDelayedLockoutCountHist p_fn 5 (1 / 20) T hist0 5 (List.replicate 2 (false, false)) / (T : ℝ) ≤
            (1 - 1 / 50) * Real.exp (theta * ((2 : ℕ) : ℝ) * (1 / 20)) /
              (Real.exp (theta * (5 - ((2 : ℕ) : ℝ))) +
                (1 - 1 / 50) * Real.exp (theta * ((2 : ℕ) : ℝ) * (1 / 20)))) ∧
      (∀ (p_fn : List Bool → ℝ), (∀ hist, 0 ≤ p_fn hist ∧ p_fn hist ≤ 1 / 50) →
        ∀ (T : ℕ) (hist0 : List Bool) (b0 : ℝ), b0 ≤ 3 →
          (Real.exp (theta * 3) * (1 - Real.exp (-theta * (1 / 20))) +
            (1 / 50) * (Real.exp (theta * (1 - 1 / 20)) - 1)) *
            expectedLockoutCountHist p_fn 3 (1 / 20) T hist0 b0 ≤
          (T : ℝ) * ((1 / 50) * (Real.exp (theta * (1 - 1 / 20)) - 1)) + (lyapV 3 theta b0 - 1))) ∧
    -- (8) Executable shield refinement (`thm12b`), distinct backup target + additive rate (`prop8d`),
    --     and abstract monotone-concave Abel combinator (`abel_summation_concave`)
    ((∀ (s : ExecShieldState) (h_val : ℚ) (sf : Bool) (ack br : ℕ) (eta : ℚ),
        let res := execStepDispatch cfgWitness5 s h_val sf
        (((execEObs cfgWitness5 s : ℚ) : ℝ) =
          (s.a_conf : ℝ) - (cfgWitness5.g_aci : ℝ) * (s.in_flight : ℝ)) ∧
        (br ≤ ack ∧ ack ≤ res.1.in_flight ∧ -cfgWitness5.d_a ≤ eta ∧ eta ≤ cfgWitness5.d_a →
          (execSettleTick cfgWitness5 res.1 ack br eta).in_flight + ack = s.in_flight + res.2.2) ∧
        ((ack < br ∨ res.1.in_flight < ack ∨ eta < -cfgWitness5.d_a ∨ cfgWitness5.d_a < eta) →
          (execSettleTick cfgWitness5 res.1 ack br eta).mode = CompositeMode.staging ∧
          (execSettleTick cfgWitness5 res.1 ack br eta).lag_fault = true) ∧
        (s.mode ≠ CompositeMode.aci → res.2.1 = CompositeMode.aci →
          s.in_flight = 0 ∧ (s.h_handoff : ℝ) ≤ (h_val : ℝ))) ∧
      (∀ (h : ℕ → ℝ) (err : ℕ → ℕ),
        (∀ t, err t ≤ 1) →
        (∀ s k : ℕ, (((Finset.range k).sum (fun j => err (s + j)) : ℕ) : ℤ) ≤ suffixCap a_eff beta k) →
        (∀ t, err t = 1 → h (t + 1) ≥ (1 - g_act) * h t + g_act * m_buf - B_max) →
        (∀ t, err t = 0 → h_fl ≤ h t → h (t + 1) ≥ min (8 : ℝ) (h t + (1 / 20 : ℝ) * (8 - h_fl))) →
        h 0 ≥ h_fl + B_max * phiTwoRateClosed g_act g_bak a_eff beta 6 →
        ∀ T : ℕ, h T ≥ h_fl) ∧
      (∀ (e cap : ℕ → ℕ) (T : ℕ),
        (∀ j, e j ≤ 1) → (∀ k ≤ T, partialSumNat e k ≤ cap k) →
        (Finset.range T).sum (fun j => (1 - g_bak) ^ j * (1 : ℝ) * (e j : ℝ)) ≤
          (1 - g_bak) ^ T * (cap T : ℝ) +
            (Finset.range T).sum (fun k => ((1 - g_bak) ^ k - (1 - g_bak) ^ (k + 1)) * (cap (k + 1) : ℝ)))) := by
  dsimp only
  have haeff_q : cfgWitness5.a_eff = 3 / 40 := by
    unfold cfgWitness5 RatConfig.a_eff RatConfig.a_tgt; norm_num
  have hbeta_q : cfgWitness5.beta = 119 / 20 := by
    unfold cfgWitness5 RatConfig.beta RatConfig.a_tgt; norm_num
  have hkap_q : cfgWitness5.kappa = 16 / 19 := by
    unfold cfgWitness5 RatConfig.kappa; norm_num
  have hflr_q : cfgWitness5.h_floor_reactive = 133 / 40 := by
    unfold cfgWitness5 RatConfig.h_floor_reactive; norm_num
  have hphi_q : cfgWitness5.phiUpperRat (75 / 76) ≤ 414 / 100 := by
    unfold RatConfig.phiUpperRat
    dsimp only
    rw [hkap_q, haeff_q, hbeta_q]
    have hexp : (((cfgWitness5.M + 1 : ℕ) : ℚ) * (3 / 40) + 119 / 20) = mkRat 259 40 := by
      rw [Rat.mkRat_eq_div]; unfold cfgWitness5; norm_num
    rw [hexp]
    have hn : ratFloorNat (mkRat 259 40) = 6 := rfl
    rw [hn]
    have hrem : (mkRat 259 40 - (6 : ℕ)) / (3 / 40) = mkRat 19 3 := by
      rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div]; norm_num
    rw [hrem]
    have hk : ratCeilNat (mkRat 19 3) = 7 := rfl
    rw [hk]
    unfold cfgWitness5; norm_num
  have hcert_true : checkConfigCert cfgWitness5 (75 / 76) = true := by
    unfold checkConfigCert
    dsimp only
    have haeff_mk : cfgWitness5.a_eff = mkRat 3 40 := by
      rw [haeff_q, Rat.mkRat_eq_div]; norm_num
    rw [haeff_mk, hbeta_q, hkap_q, hflr_q]
    have hden40 : (mkRat 3 40).den = 40 := rfl
    have hnum3 : (mkRat 3 40).num.toNat = 3 := rfl
    rw [hden40, hnum3]
    have hda_ne0 : (cfgWitness5.d_a == 0) = false := by
      rw [beq_eq_false_iff_ne]; unfold cfgWitness5; norm_num
    rw [hda_ne0]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by unfold cfgWitness5; norm_num,
      by unfold cfgWitness5; norm_num⟩,
      by unfold cfgWitness5; norm_num⟩,
      by unfold cfgWitness5; norm_num⟩,
      by unfold cfgWitness5; norm_num⟩,
      by unfold cfgWitness5; norm_num⟩,
      by unfold cfgWitness5; norm_num⟩,
      by unfold cfgWitness5; norm_num⟩,
      by unfold cfgWitness5; norm_num⟩,
      by unfold cfgWitness5; norm_num⟩,
      by unfold cfgWitness5; norm_num⟩,
      by unfold cfgWitness5 RatConfig.a_tgt; norm_num⟩,
      by unfold cfgWitness5 RatConfig.a_tgt; norm_num⟩,
      by unfold cfgWitness5; norm_num⟩,
      by unfold cfgWitness5; norm_num⟩,
      by unfold cfgWitness5; norm_num⟩,
      by rw [Rat.mkRat_eq_div]; unfold cfgWitness5; norm_num⟩,
      by rw [Rat.mkRat_eq_div]; unfold cfgWitness5; norm_num⟩,
      by norm_num⟩,
      by norm_num⟩,
      by norm_num⟩,
      by unfold cfgWitness5; norm_num⟩,
      by unfold cfgWitness5; norm_num⟩,
      by have hB1 : cfgWitness5.B_max = 1 := rfl
         have hho15 : cfgWitness5.h_handoff = 15 / 2 := rfl
         rw [hB1, hho15]
         linarith [hphi_q]⟩,
      by unfold cfgWitness5; norm_num⟩
  have hsound := thm12a_checkConfigCert_sound cfgWitness5 (75 / 76) hcert_true
  -- Cast helper equations linking `cfgWitness5` fields directly to Witness 5 real literals
  have ham_eq : (cfgWitness5.a_max : ℝ) = 1 / 50 := by unfold cfgWitness5; norm_num
  have hga_eq : (cfgWitness5.g_aci : ℝ) = 1 / 250 := by unfold cfgWitness5; norm_num
  have hat_eq : (cfgWitness5.a_tgt : ℝ) = 1 / 20 := by unfold cfgWitness5 RatConfig.a_tgt; norm_num
  have hgact_eq : (cfgWitness5.g_act : ℝ) = 1 / 5 := by unfold cfgWitness5; norm_num
  have hgbak_eq : (cfgWitness5.g_bak : ℝ) = 1 / 20 := by unfold cfgWitness5; norm_num
  have hB_eq : (cfgWitness5.B_max : ℝ) = 1 := by unfold cfgWitness5; norm_num
  have hmb_eq : (cfgWitness5.m_buf : ℝ) = 9 := by unfold cfgWitness5; norm_num
  have hda_eq : (cfgWitness5.d_a : ℝ) = 1 / 10000 := by unfold cfgWitness5; norm_num
  have hdh_eq : (cfgWitness5.d_h : ℝ) = 1 / 40 := by unfold cfgWitness5; norm_num
  have hfl_eq : (cfgWitness5.h_floor_reactive : ℝ) = 133 / 40 := by
    unfold cfgWitness5 RatConfig.h_floor_reactive; norm_num
  have hho_eq : (cfgWitness5.h_handoff : ℝ) = 15 / 2 := by unfold cfgWitness5; norm_num
  have hM_eq : cfgWitness5.M = 6 := rfl
  have htd_eq : cfgWitness5.tau_d = 2 := rfl
  have hsound_rw :
      ((0 : ℝ) < 1 / 50 ∧ (0 : ℝ) < 1 / 250 ∧ (0 : ℝ) < 1 / 20 ∧ (1 / 20 : ℝ) < 1) ∧
      ((0 : ℝ) < 1 / 20 ∧ (1 / 20 : ℝ) < 1 / 5 ∧ (1 / 5 : ℝ) < 1 ∧ (0 : ℝ) < 1) ∧
      ((0 : ℝ) ≤ 1 / 10000 ∧ (1 / 10000 : ℝ) < 1 / 50 ∧
        (1 / 10000 : ℝ) < (1 / 250) * (1 / 20) ∧ (1 / 10000 : ℝ) < (1 / 250) * (1 - 1 / 20) ∧
        (0 : ℝ) ≤ 1 / 40) ∧
      (((2 : ℕ) : ℝ) * (1 / 250) + 1 / 10000 < 1 / 50) ∧
      (((6 : ℕ) : ℝ) * (1 - (1 / 20 + (1 / 10000 : ℝ) / (1 / 250))) ≤ (1 / 50 : ℝ) / (1 / 250) + 1 - 1 / 20) ∧
      ((1 / 40 : ℝ) < (1 / 20) * (9 - 133 / 40) ∧
        (133 / 40 : ℝ) + 1 * phiTwoRateClosed (1 / 5) (1 / 20) (1 / 20 + (1 / 10000 : ℝ) / (1 / 250))
          ((1 / 50 : ℝ) / (1 / 250) + 1 - 1 / 20) 6 ≤ 15 / 2 ∧
        (15 / 2 : ℝ) < 9 - (1 / 40 : ℝ) / (1 / 20) ∧
        9 - (1 / 40 : ℝ) / (1 / 20) ≥ (133 / 40 : ℝ) + 1 * phiTwoRateClosed (1 / 5) (1 / 20)
          (1 / 20 + (1 / 10000 : ℝ) / (1 / 250)) ((1 / 50 : ℝ) / (1 / 250) + 1 - 1 / 20) 6) := by
    dsimp only at hsound
    rw [ham_eq, hga_eq, hat_eq, hgact_eq, hgbak_eq, hB_eq, hmb_eq, hda_eq, hdh_eq, hfl_eq, hho_eq, hM_eq, htd_eq] at hsound
    exact ⟨hsound.1, hsound.2.1, hsound.2.2.2.1, hsound.2.2.2.2.1.1, hsound.2.2.2.2.2.1.1,
      ⟨hsound.2.2.2.2.2.2.2.1, hsound.2.2.2.2.2.2.2.2.2.1, hsound.2.2.2.2.2.2.2.2.2.2.1,
       hsound.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  rcases hsound_rw with ⟨⟨ham, hga, hat_p, hat_lt⟩, ⟨hgb_p, hgb_lt, hga_lt, hB_p⟩,
    ⟨hda_nn, hda_am, hda_lo, hda_hi, hdh_nn⟩, hcap_s, hM_b, ⟨hdh_lt, hho_lo, hho_hi, hbuf_cert⟩⟩
  -- (1) Coupled delay-rounding Credit-Escrow (`thm11c`)
  have h11c_all : ∀ (a_conf eta : ℕ → ℝ) (act err_true ack err_obs p_in P_in : ℕ → ℕ),
      -(1 / 250 : ℝ) * (1 - 1 / 20) - 1 / 10000 < a_conf 0 →
      a_conf 0 ≤ 1 / 50 + 1 / 10000 →
      p_in 0 = 0 →
      (∀ t, p_in (t + 1) + ack t = p_in t + act t) →
      (∀ t, P_in (t + 1) + err_obs t = P_in t + err_true t) →
      (∀ t, err_obs t ≤ ack t) →
      (∀ t, P_in t ≤ p_in t) →
      (∀ t, p_in t ≤ inFlightCount 2 act t) →
      (∀ t, act t = if 0 < a_conf t - (1 / 250 : ℝ) * (p_in t : ℝ) then 1 else 0) →
      (∀ t, err_true t ≤ act t) →
      (∀ t, |eta t| ≤ (1 / 10000 : ℝ)) →
      (∀ t, a_conf (t + 1) = sbAciStep (1 / 50) (1 / 250) (1 / 20) (a_conf t) (err_obs t : ℝ) + eta t) →
      (∀ s k : ℕ,
        (((Finset.range k).sum (fun j => err_true (s + j)) : ℕ) : ℤ) ≤
          suffixCap (1 / 20 + (1 / 10000 : ℝ) / (1 / 250)) ((1 / 50 : ℝ) / (1 / 250) + 1 - 1 / 20) k) ∧
      (∀ s : ℕ, ∃ k ≤ (39 : ℕ), act (s + k) = 1) := by
    intro a_conf eta act err_true ack err_obs p_in P_in h0l h0h hp0 hps hPs hoa hPp hlag hact herr heta hstep
    have h := thm11c_coupled_delay_rounding_escrow (1 / 50) (1 / 250) (1 / 20) (1 / 10000) 2 39
      ham hga hat_p hat_lt hda_nn hda_am hda_lo hda_hi (le_of_lt hcap_s) (by norm_num)
      a_conf eta act err_true ack err_obs p_in P_in h0l h0h hp0 hps hPs hoa hPp hlag hact herr heta hstep
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  -- (2) Sharpness CEX at exact equality `a_max = 81/10000`
  have h11c_cex : ∃ a_conf eta : ℕ → ℝ, ∃ act err_true ack err_obs p_in P_in : ℕ → ℕ,
      a_conf 0 = (81 / 10000 : ℝ) ∧
      (∀ t, err_true t = 0) ∧ (∀ t, |eta t| ≤ (1 / 10000 : ℝ)) ∧
      p_in 0 = 0 ∧
      (∀ t, p_in (t + 1) + ack t = p_in t + act t) ∧
      (∀ t, P_in (t + 1) + err_obs t = P_in t + err_true t) ∧
      (∀ t, err_obs t ≤ ack t) ∧
      (∀ t, P_in t ≤ p_in t) ∧
      (∀ t, p_in t ≤ inFlightCount 2 act t) ∧
      (∀ t, act t = if 0 < a_conf t - (1 / 250 : ℝ) * (p_in t : ℝ) then 1 else 0) ∧
      (∀ t, err_true t ≤ act t) ∧
      (∀ t, a_conf (t + 1) = sbAciStep (81 / 10000) (1 / 250) (1 / 20) (a_conf t) (err_obs t : ℝ) + eta t) ∧
      (∀ t < 2, act t = 1) ∧
      a_conf 2 - (1 / 250 : ℝ) * (p_in 2 : ℝ) ≤ 0 ∧ act 2 = 0 := by
    have h := thm11c_coupled_cap_violation_cex (81 / 10000) (1 / 250) (1 / 20) (1 / 10000) 2
      (by norm_num) hga (by norm_num) hda_lo hda_hi (by norm_num) (by norm_num)
    rcases h.2 with ⟨ac, et, act, etr, ack, eo, pin, Pin, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _⟩
    exact ⟨ac, et, act, etr, ack, eo, pin, Pin, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  -- (3) Outbound actuation lag at non-trivial `t_cmd = 1, tau_act = 2`
  have h11d_all := (thm11d_outbound_actuation_lag_reserve_shift (1 / 4) 1 (1 / 40) 1 2
    hB_p hdh_nn (by norm_num)).2.1
  -- (4) Affine reserve-floor lifting (`thm10d-1`) on `cfgWitness5`
  have h10d_lift : ∀ (h : ℕ → ℝ) (err : ℕ → ℕ),
      (∀ t, err t ≤ 1) →
      (∀ s k : ℕ, (((Finset.range k).sum (fun j => err (s + j)) : ℕ) : ℤ) ≤
        suffixCap (1 / 20 + (1 / 10000 : ℝ) / (1 / 250)) ((1 / 50 : ℝ) / (1 / 250) + 1 - 1 / 20) k) →
      (∀ t, err t = 1 → h (t + 1) ≥ (1 - 1 / 5 : ℝ) * h t + (1 / 5 : ℝ) * 9 - 1 - 1 / 40) →
      (∀ t, err t = 0 → h (t + 1) ≥ (1 - 1 / 20 : ℝ) * h t + (1 / 20 : ℝ) * 9 - 1 / 40) →
      h 0 ≥ (133 / 40 : ℝ) + 1 * phiTwoRateClosed (1 / 5) (1 / 20)
        (1 / 20 + (1 / 10000 : ℝ) / (1 / 250)) ((1 / 50 : ℝ) / (1 / 250) + 1 - 1 / 20) 6 →
      ∀ T : ℕ, h T ≥ (133 / 40 : ℝ) := by
    intro h err hbin hsuf hact hnon hh0
    exact thm10d_affine_zoh_reserve_lifting (1 / 20 + (1 / 10000 : ℝ) / (1 / 250))
      ((1 / 50 : ℝ) / (1 / 250) + 1 - 1 / 20) (1 / 5) (1 / 20) 9 1 (1 / 40) (133 / 40) 6
      (by norm_num) (by norm_num) hgb_p hgb_lt hga_lt (le_of_lt hB_p) hdh_nn hdh_lt hM_b
      h err hbin hsuf hact hnon hh0 hbuf_cert
  -- (5) Perturbed staging escape + deadlock directly from `h_dead 0 = 133/40`
  have h10d_esc : ∀ (h : ℕ → ℝ),
      (133 / 40 : ℝ) ≤ h 0 →
      (∀ t, h t < (15 / 2 : ℝ) → h (t + 1) ≥ (1 - 1 / 20 : ℝ) * h t + (1 / 20 : ℝ) * 9 - 1 / 40) →
      ∃ K_min : ℕ,
        (1 - 1 / 20 : ℝ) ^ K_min * ((9 - (1 / 40 : ℝ) / (1 / 20 : ℝ)) - 133 / 40) ≤
          (9 - (1 / 40 : ℝ) / (1 / 20 : ℝ)) - 15 / 2 ∧
        (0 < K_min →
          (9 - (1 / 40 : ℝ) / (1 / 20 : ℝ)) - 15 / 2 <
            (1 - 1 / 20 : ℝ) ^ (K_min - 1) * ((9 - (1 / 40 : ℝ) / (1 / 20 : ℝ)) - 133 / 40)) ∧
        ∃ k ≤ K_min, (15 / 2 : ℝ) ≤ h k := by
    intro h hh0 hrec
    exact ((thm10d_perturbed_staging_escape_and_deadlock (1 / 20) 9 (1 / 40) (133 / 40) (15 / 2)
      hdh_nn).1 ⟨hgb_p, by norm_num, by norm_num, hho_hi⟩ h hh0 hrec).2
  have h10d_dead := (thm10d_perturbed_staging_escape_and_deadlock (1 / 20) 9 (1 / 40) (133 / 40)
    (9 - (1 / 40 : ℝ) / (1 / 20 : ℝ)) hdh_nn).2.1 ⟨hgb_p, by norm_num, by norm_num, le_refl _⟩
  -- (6) Unified perturbed flushed-pipeline delayed 3-mode composite safety (`thm10e`)
  have h10e_all : ∀ (mode : ℕ → CompositeMode) (a_conf eta h : ℕ → ℝ)
      (err_true act ack err_obs p_in P_in : ℕ → ℕ),
      (133 / 40 : ℝ) ≤ h 0 →
      (∀ t, mode t = CompositeMode.simplex → (133 / 40 : ℝ) ≤ h t → (133 / 40 : ℝ) ≤ h (t + 1)) →
      (∀ t, mode t = CompositeMode.staging → h (t + 1) ≥ (1 - 1 / 20 : ℝ) * h t + (1 / 20 : ℝ) * 9 - 1 / 40) →
      (∀ t, mode t = CompositeMode.aci → p_in (t + 1) + ack t = p_in t + act t) →
      (∀ t, mode t = CompositeMode.aci → P_in (t + 1) + err_obs t = P_in t + err_true t) →
      (∀ t, mode t = CompositeMode.aci → err_true t ≤ act t) →
      (∀ t, mode t = CompositeMode.aci → err_obs t ≤ ack t) →
      (∀ t, mode t = CompositeMode.aci → P_in t ≤ p_in t) →
      (∀ t, mode t = CompositeMode.aci → p_in t ≤ inFlightCount 2 act t) →
      (∀ t, mode t = CompositeMode.aci → act t = if 0 < a_conf t - (1 / 250 : ℝ) * (p_in t : ℝ) then 1 else 0) →
      (∀ t, mode t = CompositeMode.aci → |eta t| ≤ (1 / 10000 : ℝ)) →
      (∀ t, mode t = CompositeMode.aci → a_conf (t + 1) = sbAciStep (1 / 50) (1 / 250) (1 / 20) (a_conf t) (err_obs t : ℝ) + eta t) →
      (∀ t, mode t = CompositeMode.aci → err_true t = 1 → h (t + 1) ≥ (1 - 1 / 5 : ℝ) * h t + (1 / 5 : ℝ) * 9 - 1 - 1 / 40) →
      (∀ t, mode t = CompositeMode.aci → err_true t = 0 → h (t + 1) ≥ (1 - 1 / 20 : ℝ) * h t + (1 / 20 : ℝ) * 9 - 1 / 40) →
      (mode 0 = CompositeMode.aci →
        h 0 ≥ (133 / 40 : ℝ) + 1 * phiTwoRateClosed (1 / 5) (1 / 20)
          (1 / 20 + (1 / 10000 : ℝ) / (1 / 250)) ((1 / 50 : ℝ) / (1 / 250) + 1 - 1 / 20) 6 ∧
        -(1 / 250 : ℝ) * (1 - 1 / 20) - 1 / 10000 < a_conf 0 ∧ a_conf 0 ≤ 1 / 50 + 1 / 10000 ∧ p_in 0 = 0) →
      (∀ t, mode t ≠ CompositeMode.aci → mode (t + 1) = CompositeMode.aci →
        h (t + 1) ≥ (133 / 40 : ℝ) + 1 * phiTwoRateClosed (1 / 5) (1 / 20)
          (1 / 20 + (1 / 10000 : ℝ) / (1 / 250)) ((1 / 50 : ℝ) / (1 / 250) + 1 - 1 / 20) 6 ∧
        -(1 / 250 : ℝ) * (1 - 1 / 20) - 1 / 10000 < a_conf (t + 1) ∧ a_conf (t + 1) ≤ 1 / 50 + 1 / 10000 ∧ p_in (t + 1) = 0) →
      ∀ t : ℕ, (133 / 40 : ℝ) ≤ h t := by
    intro mode a_conf eta h err_true act ack err_obs p_in P_in hh0 hsimp hstag hp hP herr hobs hPp hlag hact heta hstep hcact hcnon he0 he
    exact thm10e_perturbed_flushed_delayed_composite_safety (1 / 50) (1 / 250) (1 / 20)
      (1 / 5) (1 / 20) 9 1 (1 / 10000) (1 / 40) (133 / 40) 6 2
      ham hga hat_p hat_lt hgb_p hgb_lt hga_lt (le_of_lt hB_p) hda_nn hda_am hda_lo hda_hi
      (le_of_lt hcap_s) hdh_nn hdh_lt hM_b hbuf_cert
      mode a_conf eta h err_true act ack err_obs p_in P_in
      hh0 hsimp hstag hp hP herr hobs hPp hlag hact heta hstep hcact hcnon he0 he
  -- (7) Delayed `thm11e` + adapted history `thm9b_adapted` Foster-Lyapunov
  have h9c := thm9c_constructive_exponent_and_lundberg_root (1 / 50) (1 / 20)
    (by norm_num) (by norm_num) (by norm_num)
  set th0 := Real.log (((1 / 20 : ℝ) * (1 - 1 / 50)) / ((1 / 50) * (1 - 1 / 20)))
  have h11e_del : ∀ (p_fn : List Bool → ℝ), (∀ hist, 0 ≤ p_fn hist ∧ p_fn hist ≤ 1 / 50) →
      ∀ (T : ℕ), 0 < T → ∀ (hist0 : List Bool),
        expectedDelayedLockoutCountHist p_fn 5 (1 / 20) T hist0 5 (List.replicate 2 (false, false)) / (T : ℝ) ≤
          (1 - 1 / 50) * Real.exp (th0 * ((2 : ℕ) : ℝ) * (1 / 20)) /
            (Real.exp (th0 * (5 - ((2 : ℕ) : ℝ))) +
              (1 - 1 / 50) * Real.exp (th0 * ((2 : ℕ) : ℝ) * (1 / 20))) := by
    intro p_fn hp_fn T hT hist0
    exact (thm11e_delayed_foster_lyapunov_uptime 5 (1 / 20) (1 / 50) th0 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h9c.1 (le_of_lt h9c.2.1)
      p_fn hp_fn).2.2.2 T hT hist0
  have h9b_adap : ∀ (p_fn : List Bool → ℝ), (∀ hist, 0 ≤ p_fn hist ∧ p_fn hist ≤ 1 / 50) →
      ∀ (T : ℕ) (hist0 : List Bool) (b0 : ℝ), b0 ≤ 3 →
        (Real.exp (th0 * 3) * (1 - Real.exp (-th0 * (1 / 20))) +
          (1 / 50) * (Real.exp (th0 * (1 - 1 / 20)) - 1)) *
          expectedLockoutCountHist p_fn 3 (1 / 20) T hist0 b0 ≤
        (T : ℝ) * ((1 / 50) * (Real.exp (th0 * (1 - 1 / 20)) - 1)) + (lyapV 3 th0 b0 - 1) := by
    intro p_fn hp_fn T hist0 b0 hb0
    exact (thm9b_adapted_history_expected_lockout_bound 3 (1 / 20) (1 / 50) th0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h9c.1 (le_of_lt h9c.2.1)
      p_fn hp_fn T hist0 b0 hb0).1
  -- (8) `thm12b`, `prop8d`, and `abel_summation_concave`
  have h12b_all : ∀ (s : ExecShieldState) (h_val : ℚ) (sf : Bool) (ack br : ℕ) (eta : ℚ),
      let res := execStepDispatch cfgWitness5 s h_val sf
      (((execEObs cfgWitness5 s : ℚ) : ℝ) =
        (s.a_conf : ℝ) - (cfgWitness5.g_aci : ℝ) * (s.in_flight : ℝ)) ∧
      (br ≤ ack ∧ ack ≤ res.1.in_flight ∧ -cfgWitness5.d_a ≤ eta ∧ eta ≤ cfgWitness5.d_a →
        (execSettleTick cfgWitness5 res.1 ack br eta).in_flight + ack = s.in_flight + res.2.2) ∧
      ((ack < br ∨ res.1.in_flight < ack ∨ eta < -cfgWitness5.d_a ∨ cfgWitness5.d_a < eta) →
        (execSettleTick cfgWitness5 res.1 ack br eta).mode = CompositeMode.staging ∧
        (execSettleTick cfgWitness5 res.1 ack br eta).lag_fault = true) ∧
      (s.mode ≠ CompositeMode.aci → res.2.1 = CompositeMode.aci →
        s.in_flight = 0 ∧ (s.h_handoff : ℝ) ≤ (h_val : ℝ)) := by
    intro s h_val sf ack br eta
    have hr := thm12b_exec_shield_refines_real_model cfgWitness5 s h_val sf ack br eta
    exact ⟨hr.1, hr.2.2.1,
      fun hinv => ⟨(hr.2.2.2.2.2.2.2.2.2.2 hinv).1, (hr.2.2.2.2.2.2.2.2.2.2 hinv).2.1⟩,
      fun hne hmo => ⟨(hr.2.2.2.2.2.2.1 hne hmo).2.1, (hr.2.2.2.2.2.2.1 hne hmo).2.2.1⟩⟩
  have h8d_prop : ∀ (h : ℕ → ℝ) (err : ℕ → ℕ),
      (∀ t, err t ≤ 1) →
      (∀ s k : ℕ, (((Finset.range k).sum (fun j => err (s + j)) : ℕ) : ℤ) ≤
        suffixCap (1 / 20 + (1 / 10000 : ℝ) / (1 / 250)) ((1 / 50 : ℝ) / (1 / 250) + 1 - 1 / 20) k) →
      (∀ t, err t = 1 → h (t + 1) ≥ (1 - 1 / 5 : ℝ) * h t + (1 / 5 : ℝ) * 9 - 1) →
      (∀ t, err t = 0 → (133 / 40 : ℝ) ≤ h t → h (t + 1) ≥ min (8 : ℝ) (h t + (1 / 20 : ℝ) * (8 - 133 / 40))) →
      h 0 ≥ (133 / 40 : ℝ) + 1 * phiTwoRateClosed (1 / 5) (1 / 20)
        (1 / 20 + (1 / 10000 : ℝ) / (1 / 250)) ((1 / 50 : ℝ) / (1 / 250) + 1 - 1 / 20) 6 →
      ∀ T : ℕ, h T ≥ (133 / 40 : ℝ) := by
    intro h err hbin hsuf hact hnon_add hh0
    have hp8d := (prop8d_distinct_backup_target_and_additive_rate
      (1 / 20 + (1 / 10000 : ℝ) / (1 / 250)) ((1 / 50 : ℝ) / (1 / 250) + 1 - 1 / 20)
      (1 / 5) 9 8 1 (133 / 40) 6
      (by norm_num) (by norm_num) (by norm_num) hga_lt (le_of_lt hB_p)
      (by norm_num) (by norm_num) hM_b).2 ((1 / 20 : ℝ) * (8 - 133 / 40))
      (by norm_num) (by norm_num)
    have hgb_eq_div : ((1 / 20 : ℝ) * (8 - 133 / 40)) / (8 - 133 / 40) = 1 / 20 := by norm_num
    rw [hgb_eq_div] at hp8d
    exact hp8d.2.2 h err hbin hsuf hact hnon_add hh0 (by linarith [hho_lo])
  have habel_ex : ∀ (e cap : ℕ → ℕ) (T : ℕ),
      (∀ j, e j ≤ 1) → (∀ k ≤ T, partialSumNat e k ≤ cap k) →
      (Finset.range T).sum (fun j => (1 - 1 / 20 : ℝ) ^ j * (1 : ℝ) * (e j : ℝ)) ≤
        (1 - 1 / 20 : ℝ) ^ T * (cap T : ℝ) +
          (Finset.range T).sum (fun k => ((1 - 1 / 20 : ℝ) ^ k - (1 - 1 / 20 : ℝ) ^ (k + 1)) * (cap (k + 1) : ℝ)) := by
    intro e cap T hbin hcap
    have hc := (abel_summation_concave (fun s => (s : ℝ)) (fun k => (1 - 1 / 20 : ℝ) ^ k) e cap T
      (by simp) (fun s => by push_cast; linarith) (fun s => by push_cast; linarith)
      (fun k => by positivity) (fun k => by dsimp only; rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1 / 20) k])
      hbin hcap).2.1
    have hdiff1 : ∀ s : ℕ, ((s + 1 : ℕ) : ℝ) - (s : ℝ) = 1 := fun s => by push_cast; ring
    simpa [hdiff1] using hc
  exact ⟨hcert_true, h11c_all, h11c_cex, h11d_all, h10d_lift, ⟨h10d_esc, h10d_dead⟩, h10e_all,
    ⟨th0, h9c.1, le_of_lt h9c.2.1, h11e_del, h9b_adap⟩, ⟨h12b_all, h8d_prop, habel_ex⟩⟩

end SelfBoundingACICBF
