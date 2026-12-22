# SelfBoundingACICBF

[![Verify SelfBoundingACICBF](https://github.com/Camila-L-Johnson/SelfBoundingACICBF/actions/workflows/verify.yml/badge.svg)](https://github.com/Camila-L-Johnson/SelfBoundingACICBF/actions/workflows/verify.yml)

**Self-Bounding Fail-Closed Adaptive Conformal Inference as a Token-Bucket Weakly-Hard Control Barrier Generator**

- **Repository:** [https://github.com/Camila-L-Johnson/SelfBoundingACICBF](https://github.com/Camila-L-Johnson/SelfBoundingACICBF)

## What Is This?

Modern robots and control systems increasingly rely on learned predictors, but learned models make occasional mistakes when conditions shift. If you guard a safety shield using Adaptive Conformal Inference (ACI), you face a tough dilemma. Bottom-clamped ACI can suffer long streaks of errors that break safety, while standard unclamped ACI outputs vacuous full-space prediction sets that leave active CBF quadratic programs infeasible.

This repository solves that dilemma with one clean idea: treat the ACI error threshold like a **deficit (overdraft) discrete token bucket** (isomorphic to an affine-shifted **Cruz (1991)** token bucket). Clean ticks refill the budget slowly, misses spend one token, and hitting zero switches control to a verified fail-closed backup until the budget refills. That simple change guarantees deterministic, infinite-horizon safety for Input-to-State Safe Control Barrier Functions (ISSf-CBFs) with zero probabilistic assumptions.

The archive provides a machine-checked **Lean 4 (`v4.30.0` / Mathlib4 `v4.30.0`)** proof library, a zero-dependency Python 3 diagnostic suite, an `O(1)` exact-rational runtime shield, a standard-library regression suite, an acyclic parity verifier, and optional Z3 Satisfiability Modulo Theories (SMT) cross-checks. Together, they cover slow asymmetric backups, exponential stationary uptime, multi-CBF coupling, delayed 3-mode Simplex switching, and Kung (1994) ACK-tracked variable-delay channels.

---

## Verification Summary

- **Toolchain:** Stable **Lean `4.30.0`** with a single direct dependency in `lean4/lakefile.lean` (`mathlib4 @ v4.30.0`, commit `c5ea0035`, `-DwarningAsError=true`); all 8 remaining `lean4/lake-manifest.json` packages are `inherited: true` transitive dependencies pinned by 40-char commit SHA with zero direct imports.
- **In-Process Module-Provenance Kernel Audit (`AxiomCheck.lean`):** Certifies **64/64 primary audited declarations** within **112 source-authored theorems and lemmas** (`64 theorem` + `48 lemma`, plus `48` definitions and `3` inductive/structure types). The proofs span **8 modular Lean files** totaling **`8,414` domain lines of code (LOC)** (`8,183` non-blank) plus **`187` LOC** in `AxiomCheck.lean` (`8,601` combined LOC; plus `186` LOC in `ShieldOracleMain.lean` for standalone `shield_oracle` and `8` LOC in the root barrel). On an AMD Ryzen 5 7600X (6 vCPUs, 12.0 GiB Ubuntu 24.04.5 LTS WSL2 VM), sequential clean per-module `lake build` completes in `82.9 s` with `3.70 GiB` peak RSS (`AxiomCheck.lean` `46.4 s` / `3.43 GiB` RSS; `shield_oracle` `6.3 s` / `3.41 GiB` RSS). The auditor checks all **467 elaborated `.thmInfo`, 149 `.defnInfo`, and 3 `.recInfo` kernel constants** strictly inside `{propext, Classical.choice, Quot.sound}` with zero errors, zero warnings, zero `sorry`, zero custom or opaque axioms, and zero `unsafe`/`@[implemented_by]`/`@[extern]` overrides (complementing external `.olean` replay checkers such as `lean4checker`/`leanchecker`, `SafeVerify`, and `Lean4Lean`).
- **Kernel-Checked Computable Core (`ExecutableShield.lean` + `shield_oracle`):** Mechanizes a pure computable `Q`/`N`/`Bool` configuration certificate checker (`checkConfigCert`, Theorem 7.1, checking the tight knee window and reserve-floor ordering) and single-step exact-rational transition core (`ExecShieldState`, Theorem 7.2, enforcing `tick_open` and fail-closed invalid-input latching) with zero transcendental arithmetic and zero `native_decide`. Multi-step trace transfer into Theorem 5.7, sliding-window equivalence, rational denominator boundedness, and the `186`-LOC `ShieldOracleMain.lean` CLI wrapper remain runtime TCB. Deterministic differential smoke checks confirm parity with `shield/reference_shield.py` across `40/40` exact-rational ticks on `cfgWitness5`, `12/12` ticks on `lag_fault` recovery, and `3/3` negative certificate rejections.
- **Pure-Stdlib Runtime Shield (`shield/reference_shield.py`):** Ships an exact-`Fraction` implementation of Kung-1994 ACK-tracked Credit-Escrow, sliding-window `inFlightCount` lag-fault latching, the certified 3-mode `{simplex, staging, aci}` Flushed Entry Guard (`h_handoff < m_eff`), a zero-drift guard (`g_bak = 0`), a downward-rounded Proposition 4.1 reserve-floor shield, and outward-safe `compute_safe_envelope(...)` supporting `d_a`, `d_h`, reactive outbound lag shift `h_floor_reactive = h_floor + (tau_act + 1)*(B_max + d_h)`, strict coupled `(tau_d, d_a)` caps, and delayed Bonferroni headroom `B_eff >= (tau_d + 1) * a_tgt`. Everything stays safe under `python -O`.
- **Pure-Stdlib Diagnostics (`diagnostics/run_diagnostics.py`):** Runs `12/12` non-strippable exact-rational (`fractions.Fraction`) checks covering Sturmian sweeps, exact Markov stationary distributions, variable-jitter ACKs, Theorem 4.4(3) two-rate rounding, Witness 5 (`cfgWitness5`) 40-tick lagged simulation, Theorem 6.4 delayed Foster-Lyapunov 18-tick tree, Proposition 4.2 additive backup simulation, Theorem 7.1 `phiUpperRat` parity, and live shield parity. Supports `--no-write` and `--output` with atomic UTF-8 LF writes under normal and `-O` runs.
- **Optional Z3 Dual-Query Cross-Check (`diagnostics/z3_smt_crosscheck.py`):** Passes `14/14` deterministic seeded dual-query SMT audits (`73` leaf sub-queries; optional `--emit-smt2 <dir>` export) under Z3 `5.1.0` (`10` wheel SHA-256 digests in `requirements-z3.txt`). Each audit pairs constructive `sat` witnesses and `unsat` safety refutations with guard-removal counterexamples, covering the 16-atom Bonferroni simplex, Theorem 3.4 rounding, 4-tick Theorem 5.5 Flushed Entry Guard BMC, coupled `(tau_d, d_a)` Credit-Escrow, one-shot outbound actuation lag `tau_act`, perturbed staging escape/deadlock, Theorem 6.4 delayed Foster-Lyapunov `B_eff` shift conservation, and Proposition 4.2 additive domination + Theorem 7.1 rational power certificates.
- **Acyclic Parity Verifier (`scripts/check_paper_parity.py`):** Read-only standard-library script with zero `.aux`/`.pdf` cycle. It checks exact 64/64 declaration bijection, per-module and total Lean LOC (`8,414` domain / `8,601` combined), `112` source theorems/lemmas (`48` defs, `3` types), Lean import allowlist and `lake-manifest.json` transitive SHA provenance, `requirements-z3.txt` wheel-hash and Z3 leaf sub-query counts, BibTeX completeness (`65` entries) and publisher/address integrity, figure parity, LF line endings, CI workflow assertions, `THIRD_PARTY_LICENSES` SHA-256 hashes, cross-document parity (`README.md`, `PROOF_WALKTHROUGH.md`, `CITATION.cff`, `.zenodo.json`), and committed JSON reports.
- **Regression Tests (`tests/`):** Zero-dependency `unittest` suite testing adversarial edge cases across `shield/`, `diagnostics/`, `scripts/`, `lean4/`, CI pinning, and deterministic PDF metadata under normal and `python3 -O` execution.

---

## Repository Structure

```text
.
|-- LICENSE                              # Canonical SPDX Apache-2.0 (code & Lean 4 proofs)
|-- THIRD_PARTY_LICENSES                 # Springer style provenance & manuscript/figure copyright carve-out
|-- SECURITY.md                          # Vulnerability reporting policy (GitHub Private Vulnerability Reporting)
|-- CITATION.cff                         # Machine-readable citation metadata (v1.1.1)
|-- .zenodo.json                         # Zenodo archival software metadata
|-- Makefile                             # 1-command local verification targets (verify, lean, test, paper)
|-- .gitattributes                       # Enforces LF on text/code/Lean/TeX and binary on PDF/styles
|-- .gitignore                           # Excludes local build/, .lake/, and transient LaTeX artifacts
|-- requirements-z3.txt                  # Hash-locked optional Z3 5.1.0 dependency (Python 3.10-3.14)
|-- requirements-ci.txt                  # Hash-locked optional CI & figure deps (Python 3.12-3.14)
|-- README.md
|-- PROOF_WALKTHROUGH.md                 # Plain-English cheatsheet, Expanded TCB, Q&A, 13 refs
|-- .github/workflows/verify.yml         # Hardened Ubuntu CI (Lean v4.30.0 + Python/O/Z3/Parity/Figs + LaTeX)
|-- lean4/
|   |-- lean-toolchain                   # leanprover/lean4:v4.30.0
|   |-- lakefile.lean                    # mathlib4 @ v4.30.0 + -DwarningAsError=true + shield_oracle exe
|   |-- lake-manifest.json               # Committed deterministic lockfile
|   |-- SelfBoundingACICBF.lean          # Root library import (8 LOC)
|   |-- ShieldOracleMain.lean            # Standalone compiled CLI executable shield_oracle (186 LOC)
|   `-- SelfBoundingACICBF/
|       |-- TokenBucket.lean             # Module 1 (722 LOC): Thms 3.1-3.4 (thm1, thm2, thm5, thm7)
|       |-- LinearIssfCbf.lean           # Module 2 (1075 LOC): Lem. 4.1, Thms 4.1-4.3 (concave Abel, thm3, thm4, thm6)
|       |-- TwoRateIssfCbf.lean          # Module 3 (1138 LOC): Thms 4.4-4.5, Props 4.1-4.2 (thm8a-b,d, prop8c-d)
|       |-- FosterLyapunov.lean          # Module 4 (676 LOC): Thms 5.1-5.3, Cor. 5.1 (thm9a-d, adapted drift, Bonf.)
|       |-- CompositeAutomaton.lean      # Module 5 (1025 LOC): Thms 5.4-5.7 (thm10a-e, 3-mode, lifting, staging, perturbed)
|       |-- CreditEscrowDelay.lean       # Module 6 (1758 LOC): Thms 6.1-6.4 (thm11a-e, escrow, coupled, lag, delayed FL)
|       |-- ExecutableShield.lean        # Module 7 (872 LOC): Thms 7.1-7.2 (thm12a Q-cert checker, thm12b 1-step refinement)
|       |-- Witnesses.lean               # Module 8 (1148 LOC): 5 universally quantified witnesses (cfgWitness5 + nominal checks)
|       `-- AxiomCheck.lean              # In-process module-provenance audit (187 LOC; 64/64)
|-- shield/
|   `-- reference_shield.py              # Hardened zero-dep O(1) exact-Fraction shield + Decimal synthesizer
|-- diagnostics/
|   |-- run_diagnostics.py               # Zero-dep Python 3 suite (12 checks, --no-write/--output, LF atomic)
|   |-- diagnostics_report.json
|   |-- z3_smt_crosscheck.py             # Optional dual-query Z3 verifier (14 audits, --no-write/--output, LF atomic)
|   `-- z3_crosscheck_report.json
|-- scripts/
|   |-- benchmark_evaluation.py          # Reproducible 10k-tick shield/oracle latency, Z3 timings, & 20-seed IQR
|   |-- build_arxiv_bundle.py            # Deterministic clean-room article-class arXiv tarball builder
|   |-- check_paper_parity.py            # Acyclic pure-stdlib Lean/JSON/LaTeX/BibTeX/Docs parity verifier
|   `-- generate_figures.py              # Reproduces 5 scrubbed exact-Fraction vector PDFs (fig0..fig4, --out-dir)
|-- tests/
|   `-- test_hardening_regressions.py    # Zero-dep unittest regression suite covering shield, parity, CI, and PDF invariants
`-- paper/
    |-- .latexmkrc                       # Deterministic SOURCE_DATE_EPOCH + -no-shell-escape relative config
    |-- main.tex                         # Springer JAR manuscript (sn-jnl.cls, section-prefixed)
    |-- main.pdf                         # Compiled deterministic publication-ready PDF (100% embedded vector fonts)
    |-- references.bib                   # 65 verified primary-source BibTeX entries
    |-- figures/                         # 5 scrubbed vector PDFs (fig0_architecture_dag..fig4)
    `-- styles/springer/                 # Official Dec 2024 sn-jnl.cls + sn-mathphys-num.bst
```

---

## Quick Start (Step-by-Step Verification)

If GNU `make` is installed, run the pure-stdlib verification suite with one command (`make verify`), or include Lean 4 and LaTeX (`make lean`, `make z3`, `make figures`, `make paper`). Manual step-by-step commands follow below.

### 1. Verify All 64 Primary Declarations and `shield_oracle` in Lean 4

Install `elan` and `lake`, which automatically fetch `leanprover/lean4:v4.30.0`. With prebuilt Mathlib4 caches, sequential clean per-module `lake build` finishes in `82.9 s` (`3.70 GiB` peak RSS) on an AMD Ryzen 5 7600X (6 vCPUs, 12 GiB Linux VM):

```bash
cd lean4
lake exe cache get
lake build
lake build shield_oracle
lake env lean -DwarningAsError=true SelfBoundingACICBF/AxiomCheck.lean
lake exe shield_oracle cert 1/50 1/250 1 20 1/5 1/20 1 9 1/4 1/10000 1/40 2 2 6 15/2 75/76
```

`AxiomCheck.lean` is **reverse-exhaustive and fail-closed**. Elaboration exits non-zero if `auditedDecls` has missing or duplicate entries, or if any custom `axiom` or `opaque` constant exists anywhere in `SelfBoundingACICBF`. It also fails if any theorem, lemma, helper, or definition depends on axioms outside `[propext, Classical.choice, Quot.sound]`, or if any primary `thm*`, `prop*`, or `witness_*` declaration is omitted.

### 2. Run the Pure-Stdlib Shield, Diagnostics, Parity Verifier, and Tests

These commands need only Python 3.10+ with zero third-party packages. All of them work on read-only mounts and under `python3 -O`:

```bash
python3 shield/reference_shield.py
python3 -O shield/reference_shield.py
python3 diagnostics/run_diagnostics.py --no-write
python3 -O diagnostics/run_diagnostics.py --no-write
python3 scripts/check_paper_parity.py
python3 -m unittest discover -s tests -v
python3 -O -m unittest discover -s tests -v
python3 scripts/benchmark_evaluation.py --no-write
```

### 3. Run the Optional Z3 SMT Cross-Checks

Install `z3-solver==5.1.0.0` via `pip install --require-hashes -r requirements-z3.txt` (or install Z3 + Matplotlib via `requirements-ci.txt` on Python 3.12--3.14), then run:

```bash
python3 diagnostics/z3_smt_crosscheck.py --no-write
```

### 4. Build the Paper With a Minimal LaTeX Setup (~45 MB)

You do not need `texlive-full` to compile the Springer `sn-jnl.cls` paper under `paper/`. A minimal TeX Live or TinyTeX setup (~45 MB beyond `scheme-basic`) suffices. On Ubuntu LTS, you can instead install `latexmk texlive-latex-base texlive-latex-recommended texlive-latex-extra texlive-fonts-recommended`.

```bash
tlmgr install latexmk amsmath amsfonts amscls tools geometry hyperref \
  oberdiek hypcap etoolbox graphics xcolor booktabs natbib url breakurl \
  wrapfig listings upquote appendix lm ec microtype caption sttools \
  threeparttable setspace rotating
```

Regenerate all 5 vector figures (`matplotlib==3.11.1`) via `python3 scripts/generate_figures.py`. Compile deterministically from `paper/` (`latexmk -pdf main.tex`) or from the repository root (`mkdir -p build/pdf1 && latexmk -pdf -r paper/.latexmkrc -outdir=build/pdf1 paper/main.tex`).

---

## Formalized Results (8 Modular Lean Files -- 64 Primary Declarations, 112 Source Theorems/Lemmas, 8,414 Domain LOC)

| Module | Paper Result | LOC | Clean Elab | Plain-English Summary |
| :--- | :--- | ---: | ---: | :--- |
| **`TokenBucket.lean`** | Thms 3.1--3.4 | 722 | 17.2 s | Proves the ACI-to-token-bucket equivalence, all-suffix miss caps `c_k`, finite lockout dwell `D`, total lockout cap, the `+7.57%` right-limit Pareto jump, and abstract bounded additive rounding perturbation bridges over `Real`. |
| **`LinearIssfCbf.lean`** | Lem. 4.1, Thms 4.1--4.3 | 1075 | 6.4 s | Proves the abstract monotone-concave Abel combinator (`abel_summation_concave`), uniform ISSf-CBF safety (directly invoking `abel_summation_concave`), reversed Sturmian worst-case sharpness, and causal failure counterexamples for bottom-clamped ACI (`a_min > 0`) and zero-drift backups (`h_22 = -11/25`). |
| **`TwoRateIssfCbf.lean`** | Thms 4.4--4.5, Props 4.1--4.2 | 1138 | 7.5 s | Handles slow backups (`0 < g_bak < g_act`) via nonlinear two-rate Abel summation (directly invoking `abel_summation_concave`) beating static `1/g_act`, proves `d_h/g_bak` rounding, proves the `g_bak = 0` impossibility dichotomy, adds the Proposition 4.1 reserve-floor latch, and proves distinct backup target `m_bak` and constant additive backup rate `Delta_bak` (`prop8d`). |
| **`FosterLyapunov.lean`** | Thms 5.1--5.3, Cor. 5.1 | 676 | 6.4 s | Proves exact token conservation (`p * U_act + L_cap = r`), exponential lockout suppression over arbitrary history-dependent adapted policies (`thm9b_adapted`, zero `MeasureTheory`), the sharp Cramer-Lundberg exponent `theta*`, and a dependence-free Bonferroni multi-CBF corollary (`thm9d`). |
| **`CompositeAutomaton.lean`** | Thms 5.4--5.7 | 1025 | 8.6 s | Proves workspace feasibility separation, physical gust limits, finite staging `K_stage`, arbitrary 3-mode `{simplex, staging, aci}` switching (`thm10c`), affine reserve-floor lifting (`thm10d`), perturbed staging escape vs. closed-endpoint deadlock starting directly at `h_0 = h_floor`, and unified perturbed delayed 3-mode safety under synchronous actuation (`thm10e`). |
| **`CreditEscrowDelay.lean`** | Thms 6.1--6.4 | 1758 | 18.1 s | Analyzes raw delayed feedback (`D_raw = 59`), proves Kung-1994 ACK-tracked variable-delay Credit-Escrow (`D_esc = D_0 = 19` and BDP dichotomy), closes coupled `(tau_d, d_a)` Credit-Escrow + equality counterexample (`thm11c`), proves one-shot outbound actuation-lag reserve shifting (`thm11d`), and proves constant-FIFO delayed (`tau_d > 0`) Foster-Lyapunov exponential uptime with effective decay exponent `theta*(B_eff - tau_d*r)` (`thm11e`). |
| **`ExecutableShield.lean`** | Thms 7.1--7.2 | 872 | 9.5 s | Mechanizes the computable rational configuration certificate checker (`checkConfigCert`, `thm12a`) with zero transcendental arithmetic and the single-step exact-rational transition core (`ExecShieldState`, `thm12b`, with `tick_open` and fail-closed invalid-input latching), compiled via `ShieldOracleMain.lean` (`186` LOC) into `shield_oracle`. |
| **`Witnesses.lean`** | Sec. 7.3 (W1--W5) | 1148 | 9.3 s | Instantiates five concrete, universally quantified witnesses (`witness_core_baseline`, `witness_zero_delay_compositional` with 2-state finite Markov stationary sharpness, `witness_delayed_credit_escrow`, `witness_rounding_v1_bonferroni`, and `witness_coupled_delay_lag_and_staging` combining the `cfgWitness5`-coherent deterministic stack certified via `thm12a` with bundled nominal unperturbed non-vacuity checks). |

---

## Honest Scope, Trade-Offs, and Physical Boundaries

1. **Verified Interior-Restoring Fallback vs. Uncontrollable Gusts:** Fail-closed lockout (`a_t <= 0 -> e_t = 0`) works when switching off the learned predictor restores a verified interior-restoring fallback driving `h_t` toward `{h >= m_bak}` (`m_bak in (h_floor, m_buf]`) at rate `0 < g_bak <= g_act < 1` or constant additive rate `Delta_bak > 0` (Proposition 4.2). Software lockout cannot stop a physical gust exceeding actuator limits (Theorem 5.4(3)).
2. **Zero-Drift Backups (`g_bak = 0`):** Theorem 4.5 proves you cannot have both infinite safety and infinite full-authority liveness when `g_act * m_buf < B_max`. Proposition 4.1 provides a reserve-floor (`h_floor >= 0`) escape specifically for input-coupled uncertainty (`rho_t * B_max`).
3. **Calibration Margins and Delayed Uptime (Theorems 5.2 & 6.4):** Both zero-delay adapted history-dependent exponential uptime (Theorem 5.2(2)) and constant-FIFO delayed (`tau_d > 0`) exponential uptime in `B_eff = B - tau_d` (Theorem 6.4) are kernel-checked over arbitrary history-adapted policies `p_fn : List Bool -> [0, p]` with `p < a_tgt` (only variable-jitter / coupled ergodicity remains empirical). With finite calibration sample size `n` (Vovk, 2013; Massart, 1990), reserve a PAC margin `a_max + eps_cal(n, delta) < a_tgt`. Under arbitrary distribution shift, all deterministic safety theorems hold unconditionally.
4. **Equal-`beta` Delay Trade-Off (Theorem 6.2):** Continuous zero-miss throughput across delay `tau_d` needs `B_esc = tau_d + B_eff`, keeping `beta_esc(tau_d + B_eff) == beta_raw(B_eff)`. At equal `beta`, Credit-Escrow beats raw delay on both lockout dwell (`19` vs. `19 + 20*tau_d`) and uptime, at the cost of more frequent active/backup switching under contention.
5. **Multiple Barriers, Inter-Sample Margin, and One-Shot vs. Reactive Actuation Lag:** Sharing one bucket across `m` correlated CBFs requires a common interior-restoring backup (`g_bak^{(i)} > 0`) and uses Boole's union bound `p_union <= sum p_i <= p` via Corollary 5.1 (`thm9d_multi_cbf_bonferroni_bridge`). Two-rate rounding scales by `d_h / g_bak` (`thm8d_two_rate_barrier_rounding`). Theorem 6.3(3) (`thm11d`) proves outbound actuation-lag (`tau_act >= 1`) safety ONLY for **one-shot permanent-shutdown drain** (`cmd_t = 0` for `t >= t_cmd`, shift `(t_cmd + tau_act)*(B_max + d_h)`); multi-episode closed-loop outbound lag is not mechanized in Theorem 5.7 (which assumes synchronous actuation `err_true <= act` and zero shocks during `staging`), so the runtime reactive floor `h_floor_reactive = h_floor + (tau_act + 1)*(B_max + d_h)` is an engineering TCB heuristic motivated by Theorem 6.3(3).
6. **Kernel-Checked Executable Core vs. Runtime TCB:** `ExecutableShield.lean` kernel-checks `checkConfigCert` (Theorem 7.1) and single-step `ExecShieldState` transitions (Theorem 7.2), compiled into `shield_oracle`. Multi-step trace transfer into Theorem 5.7, sliding-window equivalence `inflight_ring.sum = inFlightCount`, rational denominator boundedness, `ShieldOracleMain.lean`, and Python `shield/reference_shield.py` remain runtime TCB obligations; deterministic differential smoke checks confirm parity between `shield_oracle` and `reference_shield.py` across `40/40` ticks on `cfgWitness5`, `12/12` ticks on `lag_fault` recovery, and `3/3` negative certificate rejections alongside self-tests, Check 12 parity, and pure-stdlib regressions.

For the plain-English derivation cheatsheet, Expanded TCB table, reviewer Q&A, and 13 primary references, see [PROOF_WALKTHROUGH.md](PROOF_WALKTHROUGH.md).

---

## Transparency and AI Co-Development Disclosure

Following Springer Nature transparency guidelines, the author discloses that large language model (LLM) assistants helped with mathematical exploration, hypothesis auditing, Lean 4 tactic drafting, Python/Z3 script authoring, and editorial polishing. Every theorem and witness is deterministically verified by the Lean 4 `v4.30.0` kernel (`-DwarningAsError=true`, `0 sorry`, `0` custom or opaque axioms via `AxiomCheck.lean`). All numerical claims are independently cross-checked by pure-stdlib Python, parity, `unittest`, and Z3 `5.1.0` suites under full human oversight.
