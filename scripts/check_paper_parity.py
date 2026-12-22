#!/usr/bin/env python3
"""
scripts/check_paper_parity.py
=============================
Acyclic pure-stdlib paper-to-artifact parity verifier for SelfBoundingACICBF.

Reads ONLY source artifacts (`lean4/`, `diagnostics/*.json`, `scripts/generate_figures.py`,
`paper/main.tex`, `paper/references.bib`, `paper/figures/*.pdf`, `paper/styles/springer/*`,
`README.md`, `PROOF_WALKTHROUGH.md`, `CITATION.cff`, `THIRD_PARTY_LICENSES`) with ZERO
dependency on compiled LaTeX `.aux` or `.pdf` files and ZERO disk writes (safe on
read-only mounts and in CI).
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Dict, List, Optional, Sequence, Set, Tuple

DOMAIN_MODULES = [
    "TokenBucket.lean",
    "LinearIssfCbf.lean",
    "TwoRateIssfCbf.lean",
    "FosterLyapunov.lean",
    "CompositeAutomaton.lean",
    "CreditEscrowDelay.lean",
    "ExecutableShield.lean",
    "Witnesses.lean",
]

EXPECTED_AUDITED_DECLS = 64
EXPECTED_SOURCE_THMS_LEMMAS = 112
EXPECTED_SOURCE_DEFS = 48
EXPECTED_SOURCE_TYPES = 3
EXPECTED_KERNEL_THM_INFO = 467
EXPECTED_KERNEL_DEFN_INFO = 149
EXPECTED_KERNEL_REC_INFO = 3
EXPECTED_Z3_AUDITS = 14
EXPECTED_BIB_ENTRIES = 65

EXPECTED_FIGURES = [
    "fig0_architecture_dag.pdf",
    "fig1_token_bucket_sturmian.pdf",
    "fig2_two_rate_frontier.pdf",
    "fig3_uptime_and_composite.pdf",
    "fig4_credit_escrow_delay.pdf",
]

APACHE_2_0_SHA256 = "c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4"
INTERNAL_TAG_RE = re.compile(
    r"\b(?:Q\d{2}|R\d+-Q\d{2}|P[12]-Q\d{2}|GATE-\d{2}|GAP-\d{2}|LB-TRAP-\d{2}|EXP-\d{3}[A-Z]?|TB_[A-Z0-9_]+)\b"
    r"|(?i:\bIssue\s+\d+\b|five-persona|8c-V1|8c\s*/\s*V1|prop8c-V1"
    r"|c:/users/|c:\\users\\|/mnt/c/users/|/home/[a-z0-9_.-]+/|/users/[a-z0-9_.-]+/)"
)


def strip_lean_comments(src: str) -> str:
    """Remove nested Lean 4 `/- ... -/` block comments and `-- ...` line comments."""
    out: List[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth == 0 and in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if depth == 0 and ch == '"':
            in_str = True
            out.append(ch)
            i += 1
            continue
        if ch == "/" and nxt == "-":
            depth += 1
            i += 2
            continue
        if depth > 0 and ch == "-" and nxt == "/":
            depth -= 1
            i += 2
            continue
        if depth == 0 and ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if depth == 0:
            out.append(ch)
        elif ch == "\n":
            out.append("\n")
        i += 1
    return "".join(out)


def strip_tex_comments(tex: str) -> str:
    """Strip unescaped `% ...` LaTeX comments while preserving line structure."""
    cleaned: List[str] = []
    for ln in tex.splitlines():
        # Find first `%` not preceded by an odd number of backslashes
        cut = len(ln)
        for m in re.finditer(r"%", ln):
            pos = m.start()
            bs = 0
            j = pos - 1
            while j >= 0 and ln[j] == "\\":
                bs += 1
                j -= 1
            if bs % 2 == 0:
                cut = pos
                break
        cleaned.append(ln[:cut])
    return "\n".join(cleaned)


def parse_audited_decls(axiom_check_path: Path) -> Tuple[List[str], List[str]]:
    """Parse `auditedDecls` and verify `allowedAxioms` + active `#verify_standard_axioms`."""
    errors: List[str] = []
    raw = axiom_check_path.read_text(encoding="utf-8")
    clean = strip_lean_comments(raw)

    # Verify allowedAxioms stays strictly [propext, Classical.choice, Quot.sound]
    m_ax = re.search(r"def\s+allowedAxioms\s*:\s*List\s+Name\s*:=\s*\[(.*?)\]", clean, flags=re.S)
    if not m_ax:
        errors.append("Could not locate `allowedAxioms` in AxiomCheck.lean")
    else:
        allowed_found = re.findall(r"``([A-Za-z0-9_.]+)", m_ax.group(1))
        if allowed_found != ["propext", "Classical.choice", "Quot.sound"]:
            errors.append(f"allowedAxioms drifted from standard Lean axioms: {allowed_found}")

    if not re.search(r"^\s*#verify_standard_axioms\b", clean, flags=re.M):
        errors.append("Uncommented `#verify_standard_axioms` command missing in AxiomCheck.lean")
    if "getModuleIdxFor?" not in clean or "privateToUserName" not in clean:
        errors.append("AxiomCheck.lean missing module-provenance (`getModuleIdxFor?`) or `privateToUserName` hardening")
    if "isUnsafe" not in clean or "getImplementedBy?" not in clean or "isExtern" not in clean:
        errors.append("AxiomCheck.lean missing `isUnsafe` / `getImplementedBy?` / `isExtern` compiler-override guards")

    m = re.search(r"def\s+auditedDecls\s*:\s*List\s+Name\s*:=\s*\[(.*?)\]", clean, flags=re.S)
    if not m:
        raise RuntimeError("Could not locate `auditedDecls` in AxiomCheck.lean")
    decls = re.findall(r"`SelfBoundingACICBF\.([A-Za-z0-9_]+)", m.group(1))
    return decls, errors


def collect_lean_stats(
    lean_dir: Path,
) -> Tuple[Dict[str, int], Dict[str, Set[str]], Set[str], Set[str], int, int, List[str]]:
    """Collect module LOCs, per-module theorems, all declared Lean identifiers, def/type counts, and disk completeness."""
    errors: List[str] = []
    on_disk = sorted(p.name for p in lean_dir.glob("*.lean"))
    expected_disk = sorted(DOMAIN_MODULES + ["AxiomCheck.lean"])
    if on_disk != expected_disk:
        errors.append(f"Unexpected .lean files in {lean_dir}: disk={on_disk}, expected={expected_disk}")

    loc_by_mod: Dict[str, int] = {}
    thms_by_mod: Dict[str, Set[str]] = {}
    declared_thms: Set[str] = set()
    all_declared_ids: Set[str] = set()
    declared_defs_count = 0
    declared_types_count = 0
    decl_re = re.compile(
        r"^\s*(?:(?:private|protected|noncomputable|scoped|local)\s+)*"
        r"(theorem|lemma|def|inductive|structure|abbrev)\s+([A-Za-z0-9_']+)"
    )

    for mod in DOMAIN_MODULES:
        p = lean_dir / mod
        raw = p.read_text(encoding="utf-8")
        loc_by_mod[mod] = len(raw.splitlines())
        clean = strip_lean_comments(raw)
        mod_thms: Set[str] = set()
        for ln in clean.splitlines():
            dm = decl_re.match(ln)
            if dm:
                kind, name = dm.group(1), dm.group(2)
                all_declared_ids.add(name)
                if kind in ("theorem", "lemma"):
                    declared_thms.add(name)
                    mod_thms.add(name)
                elif kind in ("def", "abbrev"):
                    declared_defs_count += 1
                elif kind in ("inductive", "structure"):
                    declared_types_count += 1
        thms_by_mod[mod] = mod_thms
    # Scan all Lean files for internal review or legacy QA tags
    lean_root = lean_dir.parent
    for lean_file in sorted(lean_root.rglob("*.lean")):
        if ".lake" in lean_file.parts:
            continue
        ltxt = lean_file.read_text(encoding="utf-8")
        m_tag = INTERNAL_TAG_RE.search(ltxt)
        if m_tag:
            errors.append(
                f"{lean_file.relative_to(lean_root)} contains internal QA tag: {m_tag.group(0)!r}"
            )
    return loc_by_mod, thms_by_mod, declared_thms, all_declared_ids, declared_defs_count, declared_types_count, errors


def extract_tex_lean_ids(tex_clean: str) -> Tuple[Set[str], Set[str]]:
    """Extract ALL `\\leanid{...}` (unfiltered) plus `\\texttt{...}` primary Lean IDs."""
    no_break = re.sub(r"\\allowbreak\s*", "", tex_clean)
    leanid_all: Set[str] = set()
    for raw in re.findall(r"\\leanid\{([A-Za-z0-9_\\]+)\}", no_break):
        leanid_all.add(raw.replace(r"\_", "_"))
    texttt_lean: Set[str] = set()
    for raw in re.findall(r"\\texttt\{([A-Za-z0-9_\\]+)\}", no_break):
        norm = raw.replace(r"\_", "_")
        if re.match(
            r"^(?:thm\d|prop\d|witness_|issf_cbf_|abel_summation_|nonlinear_abel_|two_rate_deficit_|persistent_shock_)",
            norm,
        ):
            texttt_lean.add(norm)
    return leanid_all, leanid_all | texttt_lean


ALLOWED_LEAN_EXACT_IMPORTS = frozenset({"Mathlib.Tactic", "Lean", "SelfBoundingACICBF"})


def _reject_nonfinite(val: str) -> object:
    raise ValueError(f"Non-finite JSON constant rejected: {val}")


def count_z3_leaf_queries(obj: object) -> int:
    """Recursively count leaf Z3 query result strings in nested audit structures."""
    if isinstance(obj, dict):
        return sum(count_z3_leaf_queries(v) for k, v in obj.items() if k != "passed")
    if isinstance(obj, (list, tuple)):
        return sum(count_z3_leaf_queries(item) for item in obj)
    if isinstance(obj, str) and (obj in ("sat", "unsat") or obj.startswith("unknown")):
        return 1
    return 0


def check_lean_imports_and_manifest(repo_root: Path) -> Tuple[Dict[str, int], List[str]]:
    """Enforce Lean module import allowlist and lake-manifest.json transitive SHA provenance."""
    errors: List[str] = []
    lean_root = repo_root / "lean4"
    lean_pkg_dir = lean_root / "SelfBoundingACICBF"
    lean_files = sorted(lean_pkg_dir.glob("*.lean")) + [
        lean_root / "SelfBoundingACICBF.lean",
        lean_root / "ShieldOracleMain.lean",
    ]
    checked_files = 0
    for lf in lean_files:
        if not lf.is_file():
            errors.append(f"Missing expected Lean file for import audit: {lf.relative_to(repo_root)}")
            continue
        checked_files += 1
        clean = strip_lean_comments(lf.read_text(encoding="utf-8"))
        for ln in clean.splitlines():
            m_imp = re.match(r"^\s*import\s+(.+?)\s*$", ln)
            if not m_imp:
                continue
            for mod in m_imp.group(1).split():
                if mod not in ALLOWED_LEAN_EXACT_IMPORTS and not mod.startswith("SelfBoundingACICBF."):
                    errors.append(
                        f"Disallowed Lean import '{mod}' in {lf.relative_to(repo_root)} "
                        "(must be Mathlib.Tactic, Lean, SelfBoundingACICBF, or SelfBoundingACICBF.*)"
                    )

    manifest_path = lean_root / "lake-manifest.json"
    pkg_count = 0
    if not manifest_path.is_file():
        errors.append("Missing lean4/lake-manifest.json")
    else:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"), parse_constant=_reject_nonfinite)
        pkgs = manifest.get("packages")
        if not isinstance(pkgs, list) or not pkgs:
            errors.append("lean4/lake-manifest.json missing non-empty packages list")
        else:
            non_inherited: List[str] = []
            for pkg in pkgs:
                pkg_count += 1
                if not isinstance(pkg, dict):
                    errors.append(f"Invalid package entry in lean4/lake-manifest.json: {pkg!r}")
                    continue
                pname = str(pkg.get("name") or "")
                inh = pkg.get("inherited")
                rev = pkg.get("rev")
                if inh is False:
                    non_inherited.append(pname)
                elif inh is not True:
                    errors.append(f"lake-manifest.json package '{pname}' has non-boolean inherited={inh!r}")
                if not isinstance(rev, str) or not re.fullmatch(r"[0-9a-f]{40}", rev):
                    errors.append(
                        f"lake-manifest.json package '{pname}' has invalid 40-char lowercase hex rev: {rev!r}"
                    )
            if non_inherited != ["mathlib"]:
                errors.append(
                    f"lake-manifest.json must have ['mathlib'] as sole inherited=false package; found {non_inherited}"
                )

    return {"lean_imports_checked": checked_files, "lake_manifest_packages": pkg_count}, errors


def _extract_bib_entries(bib_text: str) -> Dict[str, str]:
    """Parse BibTeX entries keyed by citation key."""
    entries: Dict[str, str] = {}
    starts = list(re.finditer(r"@\w+\{([^,\s]+)\s*,", bib_text))
    for i, m in enumerate(starts):
        key = m.group(1).strip()
        end = starts[i + 1].start() if i + 1 < len(starts) else len(bib_text)
        entries[key] = bib_text[m.start() : end]
    return entries


def check_parity(repo_root: Path) -> Dict[str, object]:
    errors: List[str] = []
    lean_dir = repo_root / "lean4" / "SelfBoundingACICBF"
    axiom_path = lean_dir / "AxiomCheck.lean"
    tex_path = repo_root / "paper" / "main.tex"
    bib_path = repo_root / "paper" / "references.bib"
    diag_path = repo_root / "diagnostics" / "diagnostics_report.json"
    z3_path = repo_root / "diagnostics" / "z3_crosscheck_report.json"
    fig_script_path = repo_root / "scripts" / "generate_figures.py"
    readme_path = repo_root / "README.md"
    walkthrough_path = repo_root / "PROOF_WALKTHROUGH.md"
    cff_path = repo_root / "CITATION.cff"
    tpl_path = repo_root / "THIRD_PARTY_LICENSES"

    # 0. Strict LF line-ending & completeness check across all non-vendored text files + zero stray root PDFs
    lf_targets = [
        tex_path,
        bib_path,
        repo_root / "paper" / ".latexmkrc",
        readme_path,
        walkthrough_path,
        cff_path,
        repo_root / "LICENSE",
        tpl_path,
        repo_root / "SECURITY.md",
        repo_root / ".zenodo.json",
        repo_root / "Makefile",
        repo_root / ".gitattributes",
        repo_root / ".gitignore",
        repo_root / "requirements-z3.txt",
        repo_root / "requirements-ci.txt",
        repo_root / ".github" / "workflows" / "verify.yml",
        diag_path,
        z3_path,
        repo_root / "shield" / "reference_shield.py",
        repo_root / "diagnostics" / "run_diagnostics.py",
        repo_root / "diagnostics" / "z3_smt_crosscheck.py",
        repo_root / "scripts" / "benchmark_evaluation.py",
        repo_root / "scripts" / "build_arxiv_bundle.py",
        repo_root / "scripts" / "check_paper_parity.py",
        repo_root / "tests" / "test_hardening_regressions.py",
        fig_script_path,
        repo_root / "lean4" / "SelfBoundingACICBF.lean",
        repo_root / "lean4" / "ShieldOracleMain.lean",
        repo_root / "lean4" / "lakefile.lean",
        repo_root / "lean4" / "lake-manifest.json",
        repo_root / "lean4" / "lean-toolchain",
    ] + [lean_dir / m for m in DOMAIN_MODULES + ["AxiomCheck.lean"]]
    for lf_p in lf_targets:
        if not lf_p.is_file():
            errors.append(f"Missing expected repository text file: {lf_p.relative_to(repo_root)}")
        elif b"\r\n" in lf_p.read_bytes():
            errors.append(f"CRLF line endings detected in {lf_p.relative_to(repo_root)}")

    lic_path = repo_root / "LICENSE"
    if lic_path.is_file():
        lic_sha = hashlib.sha256(lic_path.read_bytes()).hexdigest()
        if lic_sha != APACHE_2_0_SHA256:
            errors.append(f"LICENSE SHA-256 mismatch vs canonical SPDX Apache-2.0: {lic_sha} != {APACHE_2_0_SHA256}")

    stray_root_pdfs = sorted(p.name for p in repo_root.glob("*.pdf"))
    if stray_root_pdfs:
        errors.append(f"Stray root PDF build artifacts found (should live under paper/ only): {stray_root_pdfs}")

    # 1. Lean AxiomCheck & module LOCs
    audited, ax_errs = parse_audited_decls(axiom_path)
    errors.extend(ax_errs)
    audited_set = set(audited)
    if len(audited) != len(audited_set):
        errors.append("Duplicate entry in AxiomCheck.lean auditedDecls")
    if len(audited) != EXPECTED_AUDITED_DECLS:
        errors.append(f"Expected {EXPECTED_AUDITED_DECLS} audited declarations; found {len(audited)}")
    loc_by_mod, thms_by_mod, declared_thms, all_declared_ids, defs_cnt, types_cnt, lean_errs = collect_lean_stats(lean_dir)
    errors.extend(lean_errs)
    import_summary, import_errs = check_lean_imports_and_manifest(repo_root)
    errors.extend(import_errs)
    if len(declared_thms) != EXPECTED_SOURCE_THMS_LEMMAS:
        errors.append(f"Expected {EXPECTED_SOURCE_THMS_LEMMAS} source theorems/lemmas; found {len(declared_thms)}")
    if defs_cnt != EXPECTED_SOURCE_DEFS:
        errors.append(f"Expected {EXPECTED_SOURCE_DEFS} source definitions; found {defs_cnt}")
    if types_cnt != EXPECTED_SOURCE_TYPES:
        errors.append(f"Expected {EXPECTED_SOURCE_TYPES} source inductive/structure types; found {types_cnt}")
    axiom_loc = len(axiom_path.read_text(encoding="utf-8").splitlines())
    domain_loc = sum(loc_by_mod.values())
    combined_loc = domain_loc + axiom_loc
    missing_in_lean = sorted(audited_set - declared_thms)
    if missing_in_lean:
        errors.append(f"auditedDecls missing from domain .lean files: {missing_in_lean}")

    # 2. LaTeX declaration bijection (both \leanid and \texttt Lean IDs), Table 3 rows, & all-occurrence LOC/count checks
    tex_raw = tex_path.read_text(encoding="utf-8")
    if any(ord(ch) >= 128 for ch in tex_raw):
        errors.append("Non-ASCII character detected in paper/main.tex (use pure 7-bit ASCII LaTeX escapes)")
    tex_clean = strip_tex_comments(tex_raw)
    tex_no_break = re.sub(r"\\allowbreak\s*", "", tex_clean)
    leanid_all, tex_ids = extract_tex_lean_ids(tex_clean)
    missing_in_tex = sorted(audited_set - tex_ids)
    undeclared_tex_ids = sorted(tex_ids - all_declared_ids)
    if missing_in_tex:
        errors.append(f"Audited Lean declarations not cited in paper/main.tex: {missing_in_tex}")
    if undeclared_tex_ids:
        errors.append(f"paper/main.tex cites undeclared Lean identifiers: {undeclared_tex_ids}")

    # Scope Table 3 (\label{tab:declmap}) explicitly for exact module LOCs and per-module audited counts
    m_tab3 = re.search(r"\\label\{tab:declmap\}.*?\\end\{table\}", tex_no_break, flags=re.S)
    if not m_tab3:
        errors.append("Could not locate Table 3 (`\\label{tab:declmap}`) in paper/main.tex")
    else:
        tab3 = m_tab3.group(0)
        for mod, loc in loc_by_mod.items():
            esc_mod = mod.replace("_", r"\_")
            mod_audited_cnt = len(audited_set & thms_by_mod[mod])
            row_re = re.compile(rf"\\texttt\{{{re.escape(esc_mod)}\}}\s*\({loc}\)[^\n]*\({mod_audited_cnt}\)\s*&")
            if not row_re.search(tab3):
                errors.append(
                    f"Table 3 mismatch in paper/main.tex for {mod}: expected LOC ({loc}) and count ({mod_audited_cnt})"
                )

    # All-occurrence inline per-module LOC check across paper/main.tex (prevents stale prose LOC outside Table 3)
    for mod, loc in loc_by_mod.items():
        stem = mod[:-5]
        for pat in (
            rf"\\texttt\{{{re.escape(mod)}\}}(?:,\s*|\s*\()(\d{{3,4}})\s+LOC",
            rf"\\texttt\{{{re.escape(stem)}\}}\s*\((\d{{3,4}})\s+LOC",
        ):
            for m_mloc in re.finditer(pat, tex_no_break):
                if int(m_mloc.group(1)) != loc:
                    errors.append(
                        f"Stale inline module LOC '{m_mloc.group(0)}' in paper/main.tex (expected {loc} for {mod})"
                    )

    # All-occurrence word-bounded LOC & audited count verification across paper/main.tex
    total_str = f"{domain_loc:,}"
    for m_dom in re.finditer(r"\b([0-9],[0-9]{3})\s+(?:domain\s+)?LOC\b", tex_no_break):
        found_loc = m_dom.group(1)
        if found_loc not in (total_str, f"{combined_loc:,}"):
            errors.append(f"Stale domain/combined LOC '{found_loc}' in paper/main.tex (expected {total_str} or {combined_loc:,})")
    if total_str not in tex_no_break:
        errors.append(f"Domain total LOC {total_str} not found in paper/main.tex")
    if f"{combined_loc:,}" not in tex_no_break:
        errors.append(f"Combined Lean LOC {combined_loc:,} not found in paper/main.tex")
    if not re.search(rf"\b{axiom_loc}\s+LOC\s+in\s+\\texttt\{{AxiomCheck\.lean\}}", tex_no_break):
        errors.append(f"AxiomCheck.lean LOC ({axiom_loc}) not found in paper/main.tex")
    for ax_pat in (
        r"\b(\d+)\s+LOC\s+in\s+\\texttt\{AxiomCheck\.lean\}",
        r"\\texttt\{AxiomCheck(?:\.lean)?\}\s*\((\d{2,4})\s+LOC",
    ):
        for m_axloc in re.finditer(ax_pat, tex_no_break):
            if int(m_axloc.group(1)) != axiom_loc:
                errors.append(f"Stale AxiomCheck.lean LOC '{m_axloc.group(0)}' in paper/main.tex (expected {axiom_loc})")
    if not re.search(rf"\b{len(declared_thms)}\s+source-authored\s+theorems\s+and\s+lemmas\b", tex_no_break):
        errors.append(f"Source theorem/lemma count ({len(declared_thms)}) not found in paper/main.tex")
    if not re.search(rf"\b{defs_cnt}\s+definitions\b", tex_no_break):
        errors.append(f"Source definition count ({defs_cnt}) not found in paper/main.tex")
    if not re.search(rf"\b{types_cnt}\s+inductive/structure\s+types\b", tex_no_break):
        errors.append(f"Source inductive/structure count ({types_cnt}) not found in paper/main.tex")
    for k_cnt, k_tok in (
        (EXPECTED_KERNEL_THM_INFO, r"\.thmInfo"),
        (EXPECTED_KERNEL_DEFN_INFO, r"\.defnInfo"),
        (EXPECTED_KERNEL_REC_INFO, r"\.recInfo"),
    ):
        if not re.search(rf"\b{k_cnt}\b[^\n]{{0,35}}{k_tok}", tex_no_break):
            errors.append(f"Kernel constant count {k_cnt} for {k_tok} not found in paper/main.tex")
    if not re.search(rf"\b{len(audited)}/{len(audited)}\b", tex_no_break):
        errors.append(f"Audited declaration ratio {len(audited)}/{len(audited)} not found in paper/main.tex")
    for m_cnt in re.finditer(r"\b(\d+)/(\d+)\s+primary\b", tex_no_break):
        if m_cnt.group(1) != str(len(audited)) or m_cnt.group(2) != str(len(audited)):
            errors.append(f"Stale primary ratio '{m_cnt.group(0)}' in paper/main.tex (expected {len(audited)}/{len(audited)})")

    # 3. Section-prefixed numbering, prose hygiene, and strict BibTeX completeness
    if r"\newtheorem{theorem}{Theorem}[section]" not in tex_clean:
        errors.append("paper/main.tex must use section-prefixed theorem numbering [section]")
    for bad_pat, desc in [
        (r"\(Q\d{2}\b", "Internal QA tag (Q##) leaked into paper/main.tex"),
        (r"Prop 8c damping \(Prop 1\)", "Unresolved raw internal tag in defect table"),
        (r"1 - \(1 - p_i\)\^m", "Flawed independence Sidak formula still present in paper/main.tex"),
        (r"8c-V1", "Legacy internal tag '8c-V1' leaked into paper/main.tex"),
        (r"to be inserted|\bTODO\b|\bTBD\b|\?\?\?", "Unresolved placeholder found in paper/main.tex"),
    ]:
        if re.search(bad_pat, tex_clean, flags=re.I if "inserted" in bad_pat else 0):
            errors.append(desc)
    m_itex = INTERNAL_TAG_RE.search(tex_clean)
    if m_itex:
        errors.append(f"Internal tag or local path leaked into paper/main.tex: '{m_itex.group(0)}'")
    for scan_rel in (
        "shield/reference_shield.py",
        "diagnostics/run_diagnostics.py",
        "diagnostics/z3_smt_crosscheck.py",
        "scripts/benchmark_evaluation.py",
        "scripts/generate_figures.py",
        "scripts/build_arxiv_bundle.py",
    ):
        scan_p = repo_root / scan_rel
        if scan_p.is_file():
            m_isrc = INTERNAL_TAG_RE.search(scan_p.read_text(encoding="utf-8", errors="ignore"))
            if m_isrc:
                errors.append(f"Internal tag or local path leaked into {scan_rel}: '{m_isrc.group(0)}'")

    bib_text = bib_path.read_text(encoding="utf-8")
    bib_entries = _extract_bib_entries(bib_text)
    bib_keys = set(bib_entries.keys())
    cited_keys: Set[str] = set()
    for grp in re.findall(r"\\cite[a-zA-Z]*(?:\[[^\]]*\])*\{([^}]+)\}", tex_clean):
        for k in grp.split(","):
            ks = k.strip()
            if ks:
                cited_keys.add(ks)
    missing_bib = sorted(cited_keys - bib_keys)
    uncited_bib = sorted(bib_keys - cited_keys)
    if len(bib_keys) != EXPECTED_BIB_ENTRIES:
        errors.append(f"Expected {EXPECTED_BIB_ENTRIES} BibTeX entries; found {len(bib_keys)}")
    if missing_bib:
        errors.append(f"Citations missing from references.bib: {missing_bib}")
    if uncited_bib:
        errors.append(f"Uncited entries in references.bib: {uncited_bib}")
    for req_key in ("demoura2008", "massart1990", "seidel2026"):
        if req_key not in bib_keys:
            errors.append(f"Required reference '{req_key}' missing from references.bib")
    seidel_blk = bib_entries.get("seidel2026", "")
    if "arXiv:2601.00494" not in seidel_blk or "howpublished" not in seidel_blk:
        errors.append("seidel2026 entry in references.bib must include arXiv:2601.00494 via howpublished")
    for bkey, bblk in sorted(bib_entries.items()):
        if re.search(r"\bpublisher\s*=", bblk, flags=re.I) and not re.search(r"\baddress\s*=", bblk, flags=re.I):
            errors.append(
                f"BibTeX entry '{bkey}' has publisher without address (sn-mathphys-num.bst renders literal '???')"
            )

    # 4. Diagnostics & Z3 JSON report parity (fail closed on missing keys, ALL checks/audits, & paper-cited telemetry)
    diag = json.loads(diag_path.read_text(encoding="utf-8"))
    z3_rep = json.loads(z3_path.read_text(encoding="utf-8"))
    if not diag.get("all_passed"):
        errors.append("diagnostics_report.json all_passed is not True")
    if not z3_rep.get("all_passed"):
        errors.append("z3_crosscheck_report.json all_passed is not True")
    checks = diag.get("checks", {})
    if len(checks) != 12:
        errors.append(f"Expected 12 diagnostic checks; found {len(checks)}")
    for cname, cbody in checks.items():
        if not isinstance(cbody, dict) or cbody.get("passed") is not True:
            errors.append(f"Diagnostic check '{cname}' did not pass")
    z3_audits = z3_rep.get("audits", {})
    if len(z3_audits) != EXPECTED_Z3_AUDITS:
        errors.append(f"Expected {EXPECTED_Z3_AUDITS} Z3 dual-query audits; found {len(z3_audits)}")
    for aname, abody in z3_audits.items():
        if not isinstance(abody, dict) or abody.get("passed") is not True:
            errors.append(f"Z3 audit '{aname}' did not pass")
    z3_ver = z3_rep.get("z3_version")
    if not isinstance(z3_ver, str) or not z3_ver.strip() or z3_ver not in tex_clean:
        errors.append(f"z3_version '{z3_ver}' missing or not found in paper/main.tex")

    req_z3_path = repo_root / "requirements-z3.txt"
    z3_wheel_hashes_count = 0
    if not req_z3_path.is_file():
        errors.append("Missing requirements-z3.txt")
    else:
        req_z3_txt = req_z3_path.read_text(encoding="utf-8")
        z3_wheel_hashes_count = len(re.findall(r"--hash=sha256:[0-9a-f]{64}\b", req_z3_txt))
        if f"{z3_wheel_hashes_count} wheel SHA-256" not in tex_no_break:
            errors.append(
                f"paper/main.tex missing exact Z3 wheel hash count '{z3_wheel_hashes_count} wheel SHA-256'"
            )

    z3_leaf_subqueries_count = count_z3_leaf_queries(z3_audits)
    if (
        f"{z3_leaf_subqueries_count} total sub-queries" not in tex_no_break
        and f"{z3_leaf_subqueries_count}/{z3_leaf_subqueries_count}" not in tex_no_break
    ):
        errors.append(
            f"paper/main.tex missing exact Z3 leaf sub-query count '{z3_leaf_subqueries_count} total sub-queries' "
            f"or '{z3_leaf_subqueries_count}/{z3_leaf_subqueries_count}'"
        )

    c4 = checks.get("4_pareto_jump_and_exact_markov_uptime", {})
    rj_pct = c4.get("right_jump_pct")
    if rj_pct is None or str(rj_pct) not in tex_clean:
        errors.append(f"Check 4 right_jump_pct={rj_pct!r} missing or absent in paper/main.tex")
    c5 = checks.get("5_failure_counterexamples", {})
    if c5.get("zero_drift_backup_h_t22") != -0.44 or c5.get("zero_drift_backup_m_buf") != 2.0:
        errors.append(f"Check 5 zero-drift witness mismatch: {c5}")
    c7 = checks.get("7_quadrotor_applicability_boundary", {})
    for c7_key in (
        "simplex_tracking_cost",
        "aci_issf_cbf_tracking_cost",
        "aci_issf_cbf_lockout_ticks",
        "aci_cost_overhead_pct",
    ):
        c7_val = c7.get(c7_key)
        if c7_val is None or str(c7_val) not in tex_clean:
            errors.append(f"Check 7 {c7_key}={c7_val!r} missing or absent in paper/main.tex")
    c10 = checks.get("10_workspace_separation_and_three_mode_automaton", {})
    for c10_key in ("three_mode_aci_ticks", "three_mode_staging_ticks", "three_mode_seed"):
        c10_val = c10.get(c10_key)
        if c10_val is None or str(c10_val) not in tex_clean:
            errors.append(f"Check 10 {c10_key}={c10_val!r} missing or absent in paper/main.tex")
    c12 = checks.get("12_tcb_and_runtime_shield_parity", {})
    if not c12.get("passed") or not c12.get("reference_shield_live_parity_verified"):
        errors.append("Check 12 TCB & runtime shield parity missing or failed")
    for c12_bool in ("witness5_coupled_lag_envelope_ok", "witness5_40tick_zero_crashes"):
        if c12.get(c12_bool) is not True:
            errors.append(f"Check 12 '{c12_bool}' missing or not True")
    for c12_num in (
        "witness5_40tick_min_h",
        "thm11e_delayed_tree_T18_avg_lockout",
        "thm11e_delayed_beff3_bound",
        "prop8d_additive_200tick_min_h",
        "thm12a_witness5_phi_upper_rat",
    ):
        if c12.get(c12_num) is None:
            errors.append(f"Check 12 '{c12_num}' missing")
    unsplit_pct = c12.get("unsplit_B3_tau2_20k_lockout_pct")
    if unsplit_pct is None or str(unsplit_pct) not in tex_clean:
        errors.append(f"Check 12 unsplit_B3_tau2_20k_lockout_pct={unsplit_pct!r} missing or absent in paper/main.tex")

    # 5. Figure generator & committed figure parity
    fig_src = fig_script_path.read_text(encoding="utf-8")
    if "--out-dir" not in fig_src:
        errors.append("scripts/generate_figures.py must support --out-dir")
    for bad_fig, msg in [
        (r"Cram\\'e", "Raw LaTeX acute escape in generate_figures.py"),
        (r"(?<![A-Za-z])a_\{\\min\}", "a_min typo instead of \\alpha_{\\min} in generate_figures.py"),
    ]:
        if re.search(bad_fig, fig_src):
            errors.append(msg)
    tex_figs = sorted(
        Path(m).name for m in re.findall(r"\\includegraphics(?:\[[^\]]*\])*\{([^}]+)\}", tex_clean)
    )
    disk_figs = sorted(p.name for p in (repo_root / "paper" / "figures").glob("fig*.pdf"))
    if tex_figs != EXPECTED_FIGURES:
        errors.append(f"paper/main.tex \\includegraphics mismatch: found={tex_figs}, expected={EXPECTED_FIGURES}")
    if disk_figs != EXPECTED_FIGURES:
        errors.append(f"paper/figures/*.pdf mismatch: found={disk_figs}, expected={EXPECTED_FIGURES}")
    for fname in EXPECTED_FIGURES:
        if fname not in fig_src:
            errors.append(f"scripts/generate_figures.py missing figure target {fname}")

    # 6. Cross-document parity: README.md, PROOF_WALKTHROUGH.md, CITATION.cff, THIRD_PARTY_LICENSES
    readme = readme_path.read_text(encoding="utf-8")
    walkthrough = walkthrough_path.read_text(encoding="utf-8")
    cff = cff_path.read_text(encoding="utf-8")
    tpl = tpl_path.read_text(encoding="utf-8")

    for doc_name, doc_txt in (("README.md", readme), ("PROOF_WALKTHROUGH.md", walkthrough)):
        if total_str not in doc_txt:
            errors.append(f"{doc_name} missing exact domain LOC {total_str}")
        if f"{combined_loc:,}" not in doc_txt:
            errors.append(f"{doc_name} missing exact combined LOC {combined_loc:,}")
        if str(axiom_loc) not in doc_txt:
            errors.append(f"{doc_name} missing exact AxiomCheck.lean LOC {axiom_loc}")
        if str(len(declared_thms)) not in doc_txt:
            errors.append(f"{doc_name} missing exact source theorem/lemma count {len(declared_thms)}")
        if f"{len(audited)}/{len(audited)}" not in doc_txt and f"{len(audited)} primary" not in doc_txt:
            errors.append(f"{doc_name} missing primary count {len(audited)}")
        all_mod_locs = dict(loc_by_mod)
        all_mod_locs["AxiomCheck.lean"] = axiom_loc
        for mod, loc in all_mod_locs.items():
            matched_any = False
            for ln in doc_txt.splitlines():
                if mod not in ln:
                    continue
                m_locs = re.findall(r"(?:\((\d{3,4})\s*(?:LOC|;)|\|\s*(\d{3,4})\s*\|)", ln)
                nums = [int(a or b) for a, b in m_locs if (a or b)]
                if nums:
                    matched_any = True
                    for found_n in nums:
                        if found_n != loc:
                            errors.append(f"{doc_name} stale LOC {found_n} for {mod} (expected {loc})")
            if mod != "AxiomCheck.lean" and not matched_any:
                errors.append(f"{doc_name} LOC missing for {mod}: expected {loc}")
        if f"{len(z3_audits)}/{len(z3_audits)}" not in doc_txt and f"{len(z3_audits)} dual-query" not in doc_txt:
            errors.append(f"{doc_name} missing Z3 audit count {len(z3_audits)}")
        for k_cnt, k_tok in (
            (EXPECTED_KERNEL_THM_INFO, ".thmInfo"),
            (EXPECTED_KERNEL_DEFN_INFO, ".defnInfo"),
            (EXPECTED_KERNEL_REC_INFO, ".recInfo"),
        ):
            if str(k_cnt) not in doc_txt or k_tok not in doc_txt:
                errors.append(f"{doc_name} missing kernel constant count {k_cnt} ({k_tok})")
    ci_path = repo_root / ".github" / "workflows" / "verify.yml"
    if ci_path.is_file():
        ci_txt = ci_path.read_text(encoding="utf-8")
        for req_ci in (
            f"AXIOM AUDIT PASSED: {len(audited)}/{len(audited)} primary declarations",
            f"{EXPECTED_KERNEL_THM_INFO} elaborated SelfBoundingACICBF .thmInfo",
            f"{EXPECTED_KERNEL_DEFN_INFO} .defnInfo",
            f"{EXPECTED_KERNEL_REC_INFO} .recInfo",
            "shield_oracle",
        ):
            if req_ci not in ci_txt:
                errors.append(f".github/workflows/verify.yml missing expected check: {req_ci!r}")
    if re.search(r"\b(?:Q\d{2}|R\d-Q\d{2})\b|five-persona|8c-V1", readme, flags=re.I):
        errors.append("README.md contains legacy internal QA tag (Q##, R#-Q##, five-persona, or 8c-V1)")
    m_bib_readme = re.search(r"references\.bib\s*#\s*(\d+)\s+verified", readme)
    if not m_bib_readme or int(m_bib_readme.group(1)) != len(bib_keys):
        errors.append(
            f"README.md BibTeX count mismatch (found={m_bib_readme.group(1) if m_bib_readme else None}, "
            f"expected={len(bib_keys)})"
        )
    for rel_hyg in (
        "PROOF_WALKTHROUGH.md",
        "shield/reference_shield.py",
        "tests/test_hardening_regressions.py",
    ):
        hp = repo_root / rel_hyg
        if hp.is_file():
            htxt = hp.read_text(encoding="utf-8")
            if INTERNAL_TAG_RE.search(htxt):
                errors.append(f"{rel_hyg} contains internal review or legacy QA tag")

    if r"\equalcont{ORCID:" in tex_clean:
        errors.append("paper/main.tex misuses \\equalcont for solo-author ORCID")
    if "https://github.com/Camila-L-Johnson/SelfBoundingACICBF" not in tex_clean:
        errors.append("paper/main.tex missing canonical GitHub repository URL")
    for tpl_req in ("paper/main.tex", "paper/main.pdf", "paper/figures/"):
        if tpl_req not in tpl:
            errors.append(f"THIRD_PARTY_LICENSES missing manuscript/figure carve-out scope: {tpl_req}")
    sec_path = repo_root / "SECURITY.md"
    if sec_path.is_file():
        sec_txt = sec_path.read_text(encoding="utf-8")
        if "https://github.com/Camila-L-Johnson/SelfBoundingACICBF/security/advisories/new" not in sec_txt:
            errors.append("SECURITY.md missing GitHub Private Vulnerability Reporting advisory URL")
    zen_ver: Optional[str] = None
    zen_path = repo_root / ".zenodo.json"
    if zen_path.is_file():
        def _reject_nonfinite(val: str) -> object:
            raise ValueError(f"Non-finite JSON constant in .zenodo.json: {val}")
        zen_obj = json.loads(zen_path.read_text(encoding="utf-8"), parse_constant=_reject_nonfinite)
        if zen_obj.get("license") != "Apache-2.0":
            errors.append(".zenodo.json license must be 'Apache-2.0'")
        zen_ver = str(zen_obj.get("version") or "").strip() or None

    m_cff_ver = re.search(r'^version:\s*"([^"]+)"', cff, flags=re.M)
    cff_ver = m_cff_ver.group(1).strip() if m_cff_ver else None
    if not cff_ver:
        errors.append("CITATION.cff missing top-level version field")
    if zen_ver and cff_ver and zen_ver != cff_ver:
        errors.append(f"Version mismatch between CITATION.cff ({cff_ver}) and .zenodo.json ({zen_ver})")
    if cff_ver and f"(v{cff_ver})" not in readme:
        errors.append(f"README.md missing matching version tag '(v{cff_ver})' for CITATION.cff")

    if "Theorems 1-11" in cff or "Proposition 8c-V1" in cff:
        errors.append("CITATION.cff still uses legacy flat numbering (Theorems 1-11 / Proposition 8c-V1)")
    if f"{len(audited)} primary" not in cff:
        errors.append(f"CITATION.cff missing updated primary count '{len(audited)} primary'")
    if total_str not in cff:
        errors.append(f"CITATION.cff missing exact domain LOC '{total_str}'")
    if "L_{T-t} > 0" in walkthrough:
        errors.append("PROOF_WALKTHROUGH.md still has strict `L_{T-t} > 0` typo (should be `0 <= L_{T-t} < a_t`)")
    if "tests/" not in tpl:
        errors.append("THIRD_PARTY_LICENSES missing tests/ in Apache-2.0 scope")
    gitattr_txt = (repo_root / ".gitattributes").read_text(encoding="utf-8")
    if "paper/styles/** binary" not in gitattr_txt:
        errors.append(".gitattributes missing `paper/styles/** binary` protection")

    # Verify vendored Springer style SHA-256 digests in THIRD_PARTY_LICENSES
    for sty_name in ("sn-jnl.cls", "sn-mathphys-num.bst"):
        sty_path = repo_root / "paper" / "styles" / "springer" / sty_name
        if not sty_path.is_file():
            errors.append(f"Missing vendored Springer style file: {sty_path}")
        else:
            digest = hashlib.sha256(sty_path.read_bytes()).hexdigest()
            if digest not in tpl:
                errors.append(f"THIRD_PARTY_LICENSES SHA-256 mismatch for {sty_name}: actual={digest}")

    return {
        "ok": len(errors) == 0,
        "audited_decls_count": len(audited),
        "source_thms_lemmas_count": len(declared_thms),
        "source_defs_count": defs_cnt,
        "source_types_count": types_cnt,
        "domain_lean_loc": domain_loc,
        "axiom_check_loc": axiom_loc,
        "combined_lean_loc": combined_loc,
        "module_loc": loc_by_mod,
        "diagnostics_checks": len(checks),
        "z3_audits": len(z3_audits),
        "z3_wheel_hashes_count": z3_wheel_hashes_count,
        "z3_leaf_subqueries_count": z3_leaf_subqueries_count,
        "lean_imports_checked": import_summary["lean_imports_checked"],
        "lake_manifest_packages": import_summary["lake_manifest_packages"],
        "bib_entries": len(bib_keys),
        "cited_entries": len(cited_keys),
        "figures_verified": disk_figs,
        "errors": errors,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Acyclic pure-stdlib paper-to-artifact parity verifier.")
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Path to the SelfBoundingACICBF repository root.",
    )
    args = parser.parse_args(argv)
    try:
        result = check_parity(args.repo_root.resolve())
    except Exception as exc:
        result = {
            "ok": False,
            "errors": [f"{type(exc).__name__}: {exc}"],
        }
    print(json.dumps(result, indent=2, allow_nan=False))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
