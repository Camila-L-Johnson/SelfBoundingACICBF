/-
SelfBoundingACICBF/AxiomCheck.lean
==================================
Fail-closed module-provenance Lean 4 kernel axiom audit covering EVERY constant
(theorems, lemmas, definitions, inductives, constructors, private helpers, and
local declarations) owned by `SelfBoundingACICBF` across all 8 domain modules.

Elaboration FAILS with a hard error if:
  1. `auditedDecls` contains any duplicate entry or missing declaration.
  2. Any constant in any `SelfBoundingACICBF.*` module (or current module outside
     `SelfBoundingACICBF.AxiomAudit`) is a custom `.axiomInfo`, `.opaqueInfo`,
     `unsafe` declaration, or `@[implemented_by]` / `@[extern]` compiler override.
  3. Any theorem, lemma, private helper, or definition depends on any axiom
     outside `{propext, Classical.choice, Quot.sound}` (blocking `sorryAx`,
     `Lean.ofReduceBool`, `Lean.trustCompiler`, and custom axioms).
  4. Any primary `thm*` / `prop*` / `witness_*` theorem (including private or
     nested sub-namespace declarations) is omitted from `auditedDecls`.
-/

import Lean
import SelfBoundingACICBF

open Lean Elab Command

namespace SelfBoundingACICBF.AxiomAudit

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def auditedDecls : List Name :=
  [ -- Module 1: TokenBucket.lean
    `SelfBoundingACICBF.thm1_self_bounding_lower_invariant,
    `SelfBoundingACICBF.thm1_token_bucket_isomorphism,
    `SelfBoundingACICBF.thm2_all_suffix_breach_envelope,
    `SelfBoundingACICBF.thm2_delayed_feedback_envelope,
    `SelfBoundingACICBF.thm5_liveness_dwell_bound,
    `SelfBoundingACICBF.thm5_total_lockout_cap,
    `SelfBoundingACICBF.thm5_anti_chatter_and_right_limit_pareto,
    `SelfBoundingACICBF.thm7_preclamp_rounding_bridge,
    `SelfBoundingACICBF.thm7_postclamp_and_perturbed_dwell,
    `SelfBoundingACICBF.thm7_barrier_rounding_no_double_count,
    -- Module 2: LinearIssfCbf.lean
    `SelfBoundingACICBF.abel_summation_geom,
    `SelfBoundingACICBF.abel_summation_concave,
    `SelfBoundingACICBF.issf_cbf_unrolled_gronwall,
    `SelfBoundingACICBF.thm3_infinite_horizon_issf_cbf_safety,
    `SelfBoundingACICBF.issf_cbf_safety_of_suffixCap,
    `SelfBoundingACICBF.thm4_sturmian_forward_realizability_and_sharpness,
    `SelfBoundingACICBF.thm4_unit_fraction_not_necessary_witness,
    `SelfBoundingACICBF.thm4_non_unit_fraction_fails_sturmian_witness,
    `SelfBoundingACICBF.persistent_shock_breaks_horizon_safety,
    `SelfBoundingACICBF.thm6_clamped_aci_breaks_horizon_safety,
    `SelfBoundingACICBF.thm6_zero_drift_backup_breaks_safety,
    -- Module 3: TwoRateIssfCbf.lean
    `SelfBoundingACICBF.nonlinear_abel_two_rate,
    `SelfBoundingACICBF.two_rate_deficit_unroll,
    `SelfBoundingACICBF.thm8a_two_rate_infinite_horizon_safety,
    `SelfBoundingACICBF.thm8a_two_rate_strictly_tighter_than_static,
    `SelfBoundingACICBF.thm8b_zero_drift_impossibility_dichotomy,
    `SelfBoundingACICBF.thm8b_pure_aci_fails_zero_drift,
    `SelfBoundingACICBF.thm8b_zero_drift_finite_horizon_cap,
    `SelfBoundingACICBF.prop8c_zero_drift_safe_latch_and_damped_recovery,
    `SelfBoundingACICBF.prop8c_zero_drift_reserve_floor_closed_loop,
    `SelfBoundingACICBF.thm8d_two_rate_barrier_rounding,
    `SelfBoundingACICBF.prop8d_distinct_backup_target_and_additive_rate,
    -- Module 4: FosterLyapunov.lean
    `SelfBoundingACICBF.thm9a_pathwise_token_conservation,
    `SelfBoundingACICBF.thm9a_stationary_uptime_conservation,
    `SelfBoundingACICBF.thm9b_one_step_foster_lyapunov_drift,
    `SelfBoundingACICBF.thm9b_adapted_history_expected_lockout_bound,
    `SelfBoundingACICBF.thm9b_finite_horizon_expected_lockout_bound,
    `SelfBoundingACICBF.thm9b_stationary_exponential_lockout_bound,
    `SelfBoundingACICBF.thm9c_constructive_exponent_and_lundberg_root,
    `SelfBoundingACICBF.thm9d_multi_cbf_bonferroni_bridge,
    -- Module 5: CompositeAutomaton.lean
    `SelfBoundingACICBF.thm10a_workspace_feasibility_separation,
    `SelfBoundingACICBF.thm10a_open_loop_uncontrollable_gust_remark,
    `SelfBoundingACICBF.thm10b_staging_finite_termination,
    `SelfBoundingACICBF.thm10b_three_mode_composite_safety,
    `SelfBoundingACICBF.thm10c_flushed_delayed_composite_safety,
    `SelfBoundingACICBF.thm10d_affine_zoh_reserve_lifting,
    `SelfBoundingACICBF.thm10d_perturbed_staging_escape_and_deadlock,
    `SelfBoundingACICBF.thm10e_perturbed_flushed_delayed_composite_safety,
    -- Module 6: CreditEscrowDelay.lean
    `SelfBoundingACICBF.thm11a_raw_delayed_feedback_first_principles,
    `SelfBoundingACICBF.thm11b_ack_tracked_variable_delay_credit_escrow,
    `SelfBoundingACICBF.thm11b_credit_escrow_delay_compensation,
    `SelfBoundingACICBF.thm11b_ack_tracked_bdp_throughput_dichotomy,
    `SelfBoundingACICBF.thm11b_escrow_bdp_throughput_dichotomy,
    `SelfBoundingACICBF.thm11c_coupled_delay_rounding_escrow,
    `SelfBoundingACICBF.thm11c_coupled_cap_violation_cex,
    `SelfBoundingACICBF.thm11d_outbound_actuation_lag_reserve_shift,
    `SelfBoundingACICBF.thm11e_delayed_foster_lyapunov_uptime,
    -- Module 7: ExecutableShield.lean
    `SelfBoundingACICBF.thm12a_checkConfigCert_sound,
    `SelfBoundingACICBF.thm12b_exec_shield_refines_real_model,
    -- Module 8: Witnesses.lean
    `SelfBoundingACICBF.witness_core_baseline,
    `SelfBoundingACICBF.witness_zero_delay_compositional,
    `SelfBoundingACICBF.witness_delayed_credit_escrow,
    `SelfBoundingACICBF.witness_rounding_v1_bonferroni,
    `SelfBoundingACICBF.witness_coupled_delay_lag_and_staging
  ]

private def isPrimaryTheoremName (n : Name) : Bool :=
  let u := Lean.privateToUserName n
  match u with
  | .str _ base =>
    base.startsWith "thm" || base.startsWith "prop" || base.startsWith "witness_"
  | _ => false

private def isOwnedLibraryConstant (env : Environment) (name : Name) : Bool :=
  let u := Lean.privateToUserName name
  match env.getModuleIdxFor? name with
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | some modName =>
      (`SelfBoundingACICBF).isPrefixOf modName &&
      modName != `SelfBoundingACICBF.AxiomCheck
    | none => false
  | none =>
    -- Constants declared locally in the current elaboration unit (e.g. negative tests),
    -- excluding only the auditor's own namespace and Lean auxiliary compiler defs.
    !(`SelfBoundingACICBF.AxiomAudit).isPrefixOf u &&
    !(u.toString.startsWith "_aux_")

/-- Fail closed if `name` depends on any axiom outside `allowedAxioms`
    (such as `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`). -/
private def checkStdAxioms (kind : String) (name : Name) : CommandElabM Unit := do
  let axioms ← liftCoreM (Lean.collectAxioms name)
  let forbidden := axioms.filter (fun ax => !allowedAxioms.contains ax)
  if !forbidden.isEmpty then
    throwError "AXIOM AUDIT FAILED: {kind} '{name}' uses non-standard axioms: {forbidden}"

elab "#verify_standard_axioms" : command => do
  let env ← getEnv
  -- 0. Verify `auditedDecls` has zero duplicates
  if auditedDecls.eraseDups.length != auditedDecls.length then
    throwError "AXIOM AUDIT FAILED: duplicate entry detected in auditedDecls"
  -- 1. Forward audit: every expected primary declaration exists and uses only standard axioms
  for decl in auditedDecls do
    if !env.contains decl then
      throwError "AXIOM AUDIT FAILED: missing declaration '{decl}'"
    checkStdAxioms "declaration" decl
  -- 2. Reverse exhaustiveness by MODULE PROVENANCE across ALL owned constants:
  --    (a) zero custom axioms, opaque constants, `unsafe` decls, `@[implemented_by]`, or `@[extern]`;
  --    (b) every theorem, lemma, private helper, definition, inductive, constructor, and recursor
  --        uses only standard axioms (blocks `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`);
  --    (c) every primary `thm*`/`prop*`/`witness_*` declaration (any nesting depth or visibility)
  --        is listed in `auditedDecls`.
  let mut checkedThmCount : Nat := 0
  let mut checkedDefCount : Nat := 0
  let mut checkedRecCount : Nat := 0
  for (name, cinfo) in env.constants.toList do
    if isOwnedLibraryConstant env name then
      if cinfo.isUnsafe then
        throwError "AXIOM AUDIT FAILED: unsafe declaration '{name}' declared inside SelfBoundingACICBF"
      if (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "AXIOM AUDIT FAILED: @[implemented_by] override on '{name}' declared inside SelfBoundingACICBF"
      if Lean.isExtern env name then
        throwError "AXIOM AUDIT FAILED: @[extern] override on '{name}' declared inside SelfBoundingACICBF"
      match cinfo with
      | .axiomInfo _ =>
        throwError "AXIOM AUDIT FAILED: custom axiom '{name}' declared inside SelfBoundingACICBF"
      | .opaqueInfo _ =>
        throwError "AXIOM AUDIT FAILED: opaque constant '{name}' declared inside SelfBoundingACICBF"
      | .thmInfo _ =>
        checkedThmCount := checkedThmCount + 1
        checkStdAxioms "theorem/lemma" name
        if isPrimaryTheoremName name && !auditedDecls.contains (Lean.privateToUserName name) then
          throwError "AXIOM AUDIT FAILED: primary theorem '{name}' is missing from auditedDecls"
      | .defnInfo _ =>
        checkedDefCount := checkedDefCount + 1
        checkStdAxioms "definition" name
        if isPrimaryTheoremName name then
          throwError "AXIOM AUDIT FAILED: primary name '{name}' declared as def instead of theorem"
      | .inductInfo _ | .ctorInfo _ =>
        checkStdAxioms "inductive/ctor" name
      | .recInfo _ =>
        checkedRecCount := checkedRecCount + 1
        checkStdAxioms "recursor" name
      | _ => pure ()
  logInfo m!"AXIOM AUDIT PASSED: {auditedDecls.length}/{auditedDecls.length} primary declarations + {checkedThmCount} elaborated SelfBoundingACICBF .thmInfo constants + {checkedDefCount} .defnInfo constants + {checkedRecCount} .recInfo constants verified strictly within [propext, Classical.choice, Quot.sound]."

#verify_standard_axioms

end SelfBoundingACICBF.AxiomAudit
