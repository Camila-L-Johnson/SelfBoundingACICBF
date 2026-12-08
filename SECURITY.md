# Security Policy

## Scope and Trust Boundary

`SelfBoundingACICBF` consists of:

1. **Kernel-Checked Formal Proofs (`lean4/`)**: Verified by Lean 4 (`v4.30.0` / Mathlib4 `v4.30.0`) with `-DwarningAsError=true` and reverse-exhaustive `AxiomCheck.lean` (`{propext, Classical.choice, Quot.sound}`).
2. **Pure-Stdlib Runtime Reference Shield (`shield/reference_shield.py`)**: An `O(1)` exact-`Fraction` Python runtime filter sitting outside the Lean 4 kernel (`Runtime TCB`). It performs zero outbound network calls, zero dynamic code execution, and zero filesystem writes.
3. **Verification & Paper Build Tooling (`diagnostics/`, `scripts/`, `paper/`)**: All verification scripts support read-only mounts (`--no-write`), LaTeX builds enforce `-no-shell-escape`, and CI pins actions by 40-hex commit SHA and Python packages by SHA-256 (`--require-hashes`).

## Reporting a Vulnerability

If you discover a soundness gap, runtime shield guard bypass (e.g., non-finite input handling, lag-window accounting, or rounding-guard violation), or supply-chain/build issue, please report it privately via GitHub Private Vulnerability Reporting:

- **Security Advisories:** https://github.com/Camila-L-Johnson/SelfBoundingACICBF/security/advisories/new

Please include:
- Affected commit SHA or release tag (`v1.0.0`, etc.) and Python / Lean version
- Minimal reproduction script or counterexample input
- Expected vs. observed invariant or guard behavior

For non-security questions or mathematical discussion, please open a public GitHub Issue at https://github.com/Camila-L-Johnson/SelfBoundingACICBF/issues.
