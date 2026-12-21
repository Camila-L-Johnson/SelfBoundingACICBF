import Lake
open Lake DSL

package «self_bounding_aci_cbf» where
  -- Standalone formalization of Self-Bounding Fail-Closed ACI as a
  -- Token-Bucket Weakly-Hard Control Barrier Generator.
  moreLeanArgs := #["-DwarningAsError=true"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.30.0"

@[default_target]
lean_lib «SelfBoundingACICBF» where
  globs := #[.andSubmodules `SelfBoundingACICBF]

lean_exe «shield_oracle» where
  root := `ShieldOracleMain
