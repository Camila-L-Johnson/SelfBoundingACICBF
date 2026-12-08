# SelfBoundingACICBF

[![Verify SelfBoundingACICBF](https://github.com/Camila-L-Johnson/SelfBoundingACICBF/actions/workflows/verify.yml/badge.svg)](https://github.com/Camila-L-Johnson/SelfBoundingACICBF/actions/workflows/verify.yml)

**Self-Bounding Fail-Closed Adaptive Conformal Inference as a Token-Bucket Weakly-Hard Control Barrier Generator**

- **Repository:** [https://github.com/Camila-L-Johnson/SelfBoundingACICBF](https://github.com/Camila-L-Johnson/SelfBoundingACICBF)
- **Related Repositories:** [ConvMesh](https://github.com/Camila-L-Johnson/ConvMesh) | [ConvMeshFormal](https://github.com/Camila-L-Johnson/ConvMeshFormal) | [Interactive Proof Blueprint](https://camila-l-johnson.github.io/ConvMeshFormal/)

## What Is This?

Modern robots and control systems increasingly rely on learned predictors, but learned models make occasional mistakes when conditions shift. If you guard a safety shield using Adaptive Conformal Inference (ACI), you face a tough dilemma. Bottom-clamped ACI can suffer long streaks of errors that break safety, while standard unclamped ACI outputs empty-constraint sets that stall the controller.

This repository solves that dilemma with one clean idea: treat the ACI error threshold like a **Cruz (1991) discrete token bucket**. Clean ticks refill the budget slowly, misses spend one token, and hitting zero switches control to a verified fail-closed backup until the budget refills. That simple change guarantees deterministic, infinite-horizon safety for Input-to-State Safe Control Barrier Functions (ISSf-CBFs) with zero probabilistic assumptions.

The archive provides a machine-checked **Lean 4 (`v4.30.0` / Mathlib4 `v4.30.0`)** proof library, a zero-dependency Python 3 diagnostic suite, an `O(1)` exact-rational runtime shield, a standard-library regression suite, an acyclic parity verifier, and optional Z3 Satisfiability Modulo Theories (SMT) cross-checks. Together, they cover slow asymmetric backups, exponential stationary uptime, multi-CBF coupling, delayed 3-mode Simplex switching, and Kung (1994) ACK-tracked variable-delay channels.

---

## Verification Summary

- **Toolchain:** Stable **Lean `4.30.0`** pinned to Mathlib4 `v4.30.0` (`lean4/lean-toolchain`, `lean4/lakefile.lean`, `lean4/lake-manifest.json`, and `-DwarningAsError=true`).
- **Reverse-Exhaustive Kernel Audit (`AxiomCheck.lean`):** Certifies **51/51 primary audited declarations** within **73 source theorems and lemmas** (`51 theorem` + `22 lemma`, plus `22` definitions and `1` inductive type). The proofs span **7 modular Lean files** totaling **`4,719` domain lines of code (LOC)** plus **`166` LOC** in `AxiomCheck.lean` (`4,885` combined LOC). The auditor checks all **268 elaborated `.thmInfo` and 47 `.defnInfo` kernel constants** strictly inside `{propext, Classical.choice, Quot.sound}` with zero errors, zero warnings, zero `sorry`, and zero custom or opaque axioms.
- **Pure-Stdlib Runtime Shield (`shield/reference_shield.py`):** Ships an `O(1)` exact-`Fraction` implementation of Kung-1994 ACK-tracked Credit-Escrow with a sliding-window `inFlightCount` ring buffer and `lag_fault` latch. It also provides the certified 3-mode `{simplex, staging, aci}` Flushed Entry Guard, a downward-rounded Proposition 4.1 reserve-floor shield, and an outward-safe `compute_safe_envelope(...)` helper supporting `d_a`, `d_h`, and Bonferroni `p_bar_sum`. Everything stays safe under `python -O`.
- **Pure-Stdlib Diagnostics (`diagnostics/run_diagnostics.py`):** Runs `12/12` non-strippable exact-rational (`fractions.Fraction`) checks covering near-equal rates, exact Markov stationary distributions, variable-jitter ACKs, Theorem 4.4(3) two-rate rounding, Trusted Computing Base (TCB) metrics, and live shield parity. Supports `--no-write` and `--output` with atomic UTF-8 LF writes under normal and `-O` runs.
- **Optional Z3 Dual-Query Cross-Check (`diagnostics/z3_smt_crosscheck.py`):** Passes `9/9` deterministic seeded dual-query SMT audits under Z3 `5.1.0`. Each audit pairs constructive `sat` witnesses and `unsat` safety refutations with guard-removal counterexamples, including the 16-atom Bonferroni simplex, Theorem 3.4 rounding, and 4-tick Theorem 5.5 Flushed Entry Guard bounded model checking.
- **Acyclic Parity Verifier (`scripts/check_paper_parity.py`):** Read-only standard-library script with zero `.aux`/`.pdf` cycle. It checks exact 51/51 declaration bijection, per-module and total Lean LOC, BibTeX completeness and publisher/address integrity, figure parity, LF line endings, `THIRD_PARTY_LICENSES` SHA-256 hashes, cross-document parity (`README.md`, `PROOF_WALKTHROUGH.md`, `CITATION.cff`), and committed JSON reports.
- **Regression Tests (`tests/`):** Zero-dependency `unittest` suite testing adversarial edge cases across `shield/`, `diagnostics/`, `scripts/`, `lean4/`, CI pinning, and deterministic PDF metadata under normal and `python3 -O` execution.

---

## Repository Structure

```text
.
|-- LICENSE                              # Canonical SPDX Apache-2.0 (code & Lean 4 proofs)
|-- THIRD_PARTY_LICENSES                 # Springer style provenance & manuscript/figure copyright carve-out
|-- SECURITY.md                          # Vulnerability reporting policy (GitHub Private Vulnerability Reporting)
|-- CITATION.cff                         # Machine-readable citation metadata (v1.0.0)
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
|   |-- lakefile.lean                    # mathlib4 @ v4.30.0 + -DwarningAsError=true
|   |-- lake-manifest.json               # Committed deterministic lockfile
|   |-- SelfBoundingACICBF.lean          # Root library import
|   `-- SelfBoundingACICBF/
|       |-- TokenBucket.lean             # Module 1 (721 LOC): Thms 3.1-3.4 (thm1, thm2, thm5, thm7)
|       |-- LinearIssfCbf.lean           # Module 2 (917 LOC): Thms 4.1-4.3 (thm3, thm4a-c, thm6a-b)
|       |-- TwoRateIssfCbf.lean          # Module 3 (895 LOC): Thms 4.4-4.5, Prop 4.1 (thm8a-b,d, prop8c)
|       |-- FosterLyapunov.lean          # Module 4 (582 LOC): Thms 5.1-5.3 (thm9a-d, Bonferroni)
|       |-- CompositeAutomaton.lean      # Module 5 (498 LOC): Thms 5.4-5.5 (thm10a-c, delayed 3-mode)
|       |-- CreditEscrowDelay.lean       # Module 6 (567 LOC): Thms 6.1-6.2 (thm11a, ACK-tracked 11b)
|       |-- Witnesses.lean               # Module 7 (539 LOC): 4 universally quantified witnesses
|       `-- AxiomCheck.lean              # Module-provenance reverse-exhaustive audit (166 LOC; 51/51)
|-- shield/
|   `-- reference_shield.py              # Hardened zero-dep O(1) exact-Fraction shield + Decimal synthesizer
|-- diagnostics/
|   |-- run_diagnostics.py               # Zero-dep Python 3 suite (12 checks, --no-write/--output, LF atomic)
|   |-- diagnostics_report.json
|   |-- z3_smt_crosscheck.py             # Optional dual-query Z3 verifier (9 audits, --no-write/--output, LF atomic)
|   `-- z3_crosscheck_report.json
|-- scripts/
|   |-- check_paper_parity.py            # Acyclic pure-stdlib Lean/JSON/LaTeX/BibTeX/Docs parity verifier
|   `-- generate_figures.py              # Reproduces 5 scrubbed exact-Fraction vector PDFs (fig0..fig4, --out-dir)
|-- tests/
|   `-- test_hardening_regressions.py    # Zero-dep unittest regression suite covering shield, parity, CI, and PDF invariants
`-- paper/
    |-- .latexmkrc                       # Deterministic SOURCE_DATE_EPOCH + -no-shell-escape relative config
    |-- main.tex                         # Springer JAR manuscript (sn-jnl.cls, section-prefixed)
    |-- main.pdf                         # Compiled deterministic publication-ready PDF (100% embedded vector fonts)
    |-- references.bib                   # 31 verified primary-source BibTeX entries
    |-- figures/                         # 5 scrubbed vector PDFs (fig0_architecture_dag..fig4)
    `-- styles/springer/                 # Official Dec 2024 sn-jnl.cls + sn-mathphys-num.bst
```

---

## Quick Start (Step-by-Step Verification)

If GNU `make` is installed, run the pure-stdlib verification suite with one command (`make verify`), or include Lean 4 and LaTeX (`make lean`, `make z3`, `make figures`, `make paper`). Manual step-by-step commands follow below.

### 1. Verify All 51 Primary Declarations in Lean 4

Install `elan` and `lake`, which automatically fetch `leanprover/lean4:v4.30.0`. With prebuilt Mathlib4 caches, the full build takes about 1--2 minutes on a standard 8--16 GB laptop:

```bash
cd lean4
lake exe cache get
lake build
lake env lean -DwarningAsError=true SelfBoundingACICBF/AxiomCheck.lean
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

## Formalized Results (7 Modular Lean Files -- 51 Primary Declarations, 73 Source Theorems/Lemmas, 4,719 Domain LOC)

| Module | Paper Result | LOC | Plain-English Summary |
| :--- | :--- | ---: | :--- |
| **`TokenBucket.lean`** | Thms 3.1--3.4 | 721 | Proves the ACI-to-token-bucket equivalence, all-suffix miss caps `c_k`, finite lockout dwell `D`, total lockout cap, the `+7.57%` right-limit Pareto jump, and IEEE-754 floating-point rounding bridges. |
| **`LinearIssfCbf.lean`** | Thms 4.1--4.3 | 917 | Connects miss caps to infinite-horizon ISSf-CBF safety via uniform Abel summation, proves reversed Sturmian worst-case sharpness, and gives causal failure counterexamples for bottom-clamped ACI (`a_min > 0`) and zero-drift backups (`h_22 = -11/25`). |
| **`TwoRateIssfCbf.lean`** | Thms 4.4--4.5, Prop. 4.1 | 895 | Handles slow backups (`0 < g_bak < g_act`) via nonlinear two-rate Abel summation that strictly beats static `1/g_act`, proves `d_h/g_bak` rounding amplification, proves the `g_bak = 0` impossibility dichotomy, and adds the Proposition 4.1 reserve-floor latch (`h_floor >= 0`). |
| **`FosterLyapunov.lean`** | Thms 5.1--5.3 | 582 | Proves exact token conservation (`p * U_act + L_cap = r`), exponential lockout suppression via Foster-Lyapunov drift, the sharp Cramer-Lundberg exponent `theta*`, and a dependence-free Bonferroni multi-CBF bridge (`thm9d`). |
| **`CompositeAutomaton.lean`** | Thms 5.4--5.5 | 498 | Proves workspace feasibility separation, states the physical gust limit, bounds finite staging time `K_stage`, and certifies arbitrary 3-mode `{simplex, staging, aci}` switching under delayed feedback (`thm10c`, with zero-delay `thm10b` as a special case). |
| **`CreditEscrowDelay.lean`** | Thms 6.1--6.2 | 567 | Analyzes raw delayed feedback (`D_raw = 59` at `tau_d = 2`) and proves Kung-1994 ACK-tracked variable-delay Credit-Escrow (`0 <= lag(t) <= tau_d`, out-of-order and batched ACKs) keeps delay-free dwell `D_esc = D_0 = 19` and gives the sharp bandwidth-delay product (BDP) throughput boundary. |
| **`Witnesses.lean`** | Sec. 7.3 (W1--W4) | 539 | Instantiates concrete, universally quantified witnesses (`witness_core_baseline`, `witness_zero_delay_compositional`, `witness_delayed_credit_escrow`, and `witness_rounding_v1_bonferroni`) so every hypothesis tuple is guaranteed mutually consistent. |

---

## Honest Scope, Trade-Offs, and Physical Boundaries

1. **Verified Fallback vs. Uncontrollable Gusts:** Fail-closed lockout (`a_t <= 0 -> e_t = 0`) works when switching off the learned predictor restores a verified backup with `0 < g_bak <= g_act < 1`. Software lockout cannot stop a physical gust that exceeds maximum actuator force (Theorem 5.4(3)).
2. **Zero-Drift Backups (`g_bak = 0`):** Theorem 4.5 proves you cannot have both infinite safety and infinite full-authority liveness when `g_act * m_buf < B_max`. Proposition 4.1 provides a reserve-floor (`h_floor >= 0`) escape specifically for input-coupled uncertainty (`rho_t * B_max`).
3. **Calibration Margins and Uptime (Theorem 5.2):** Exponential lockout reduction (proven at zero delay `tau_d = 0`; delayed uptime is verified empirically) needs positive drift `p_t <= p < a_tgt`. With finite calibration sample size `n` (Vovk, 2013; Massart, 1990), reserve a Probably Approximately Correct (PAC) margin `a_max + eps_cal(n, delta) < a_tgt`. Under arbitrary distribution shift, all deterministic safety theorems still hold unconditionally.
4. **Equal-`beta` Delay Trade-Off (Theorem 6.2):** Continuous zero-miss throughput across delay `tau_d` needs `B_esc = tau_d + B_eff`, keeping `beta_esc(tau_d + B_eff) == beta_raw(B_eff)`. At equal `beta`, Credit-Escrow beats raw delay on both lockout dwell (`19` vs. `19 + 20*tau_d`) and uptime, at the cost of more frequent active/backup switching under contention.
5. **Multiple Barriers and Inter-Sample Margin:** Sharing one bucket across `m` correlated CBFs requires a common backup with `g_bak^{(i)} > 0` and uses Boole's union bound `p_union <= sum p_i <= p` via `thm9d_multi_cbf_bonferroni_bridge`. Two-rate rounding scales by `d_h / g_bak` (`thm8d_two_rate_barrier_rounding`). Continuous motion between discrete ticks requires an inter-sample zero-order-hold (ZOH) margin, supported directly via `h_floor > 0` in Proposition 4.1 and lifted to Theorems 4.1, 4.4, and 5.5 by shifting `h - h_floor` and `m_buf - h_floor`.
6. **Runtime Code Outside the Kernel:** `shield/reference_shield.py` sits outside the Lean 4 kernel TCB (`No (Runtime TCB)`). Its fidelity is checked via exact-`Fraction` math, self-tests, Check 12 parity, and pure-stdlib regressions rather than formal extraction.

For the plain-English derivation cheatsheet, Expanded TCB table, reviewer Q&A, and 13 primary references, see [PROOF_WALKTHROUGH.md](PROOF_WALKTHROUGH.md).

---

## Transparency and AI Co-Development Disclosure

Following Springer Nature transparency guidelines, the author discloses that large language model (LLM) assistants helped with mathematical exploration, hypothesis auditing, Lean 4 tactic drafting, Python/Z3 script authoring, and editorial polishing. Every theorem and witness is deterministically verified by the Lean 4 `v4.30.0` kernel (`-DwarningAsError=true`, `0 sorry`, `0` custom or opaque axioms via `AxiomCheck.lean`). All numerical claims are independently cross-checked by pure-stdlib Python, parity, `unittest`, and Z3 `5.1.0` suites under full human oversight.
