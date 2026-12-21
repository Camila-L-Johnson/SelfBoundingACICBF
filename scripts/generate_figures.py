#!/usr/bin/env python3
"""
scripts/generate_figures.py
===========================
Generates all 5 Springer JAR vector PDF figures directly from
`diagnostics/run_diagnostics.py`, `shield/reference_shield.py`, and
`lean4/SelfBoundingACICBF/AxiomCheck.lean`, asserting non-strippable numeric
parity against `diagnostics/diagnostics_report.json`, all-suffix Theorem 3.2
`suffixCap` invariance, and programmatic axis-clipping checks.

Produces scrubbed, deterministic vector PDFs (Type 42 TrueType fonts,
fixed SOURCE_DATE_EPOCH, blank PDF metadata dictionary, atomic writes) under
`paper/figures/` (or a custom directory passed via `--out-dir`).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
import os
from pathlib import Path
import random
import re
import sys
import tempfile
from typing import Sequence

os.environ.setdefault("SOURCE_DATE_EPOCH", "1704067200")

import matplotlib
matplotlib.use("Agg")
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
if str(ROOT / "diagnostics") not in sys.path:
    sys.path.insert(0, str(ROOT / "diagnostics"))
import run_diagnostics as rd  # noqa: E402
from shield.reference_shield import SelfBoundingShield  # noqa: E402

DEFAULT_OUT_DIR = ROOT / "paper" / "figures"
BLANK_META = {"Creator": "", "Producer": "", "Title": "", "Author": ""}
EXPECTED_FIGURES = [
    "fig0_architecture_dag.pdf",
    "fig1_token_bucket_sturmian.pdf",
    "fig2_two_rate_frontier.pdf",
    "fig3_uptime_and_composite.pdf",
    "fig4_credit_escrow_delay.pdf",
]

# Okabe-Ito colorblind-safe palette
C_BLUE = "#0072B2"
C_ORANGE = "#D55E00"
C_GREEN = "#009E73"
C_PURPLE = "#CC79A7"
C_SKY = "#56B4E9"
C_YELLOW = "#E69F00"
C_DARK = "#222222"
C_GRAY = "#666666"


def _require(cond: bool, msg: str) -> None:
    """Non-strippable validation check (immune to `python -O`)."""
    if not cond:
        raise RuntimeError(msg)


def _configure_style() -> None:
    plt.rcParams.update({
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "font.family": "serif",
        "font.size": 8.5,
        "axes.titlesize": 9.0,
        "axes.labelsize": 8.5,
        "xtick.labelsize": 7.8,
        "ytick.labelsize": 7.8,
        "legend.fontsize": 7.2,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.grid": True,
        "grid.alpha": 0.25,
        "grid.linewidth": 0.6,
        "lines.linewidth": 1.6,
    })


def _assert_unclipped(ax: plt.Axes, ys: Sequence[float], label: str) -> None:
    ylo, yhi = ax.get_ylim()
    lo_val, hi_val = min(ys), max(ys)
    _require(lo_val >= ylo - 1e-9, f"{label} clipped at bottom: min={lo_val:.4f} < ylim[0]={ylo:.4f}")
    _require(hi_val <= yhi + 1e-9, f"{label} clipped at top: max={hi_val:.4f} > ylim[1]={yhi:.4f}")


def _verify_all_suffix_cap(errs: Sequence[int], a_tgt: Fraction, beta: Fraction, label: str) -> None:
    """Non-strippable verification of Theorem 3.2 all-suffix weakly-hard cap."""
    n = len(errs)
    pref = [0]
    for e in errs:
        pref.append(pref[-1] + int(e))
    for s in range(n):
        for k in range(1, n - s + 1):
            w_sum = pref[s + k] - pref[s]
            cap = rd.suffix_cap(a_tgt, beta, k)
            _require(w_sum <= cap, f"{label} violated suffixCap at s={s}, k={k}: {w_sum} > {cap}")


def _save(fig: plt.Figure, out_dir: Path, name: str) -> Path:
    """Atomically write scrubbed vector PDF via temp file + `os.replace()`."""
    out_dir.mkdir(parents=True, exist_ok=True)
    dst = out_dir / name
    fd, tmp_name = tempfile.mkstemp(prefix=".tmp_", suffix=".pdf", dir=str(out_dir))
    os.close(fd)
    tmp_path = Path(tmp_name)
    try:
        fig.savefig(tmp_path, format="pdf", bbox_inches="tight", pad_inches=0.05, metadata=BLANK_META)
        plt.close(fig)
        os.replace(tmp_path, dst)
    except Exception:
        plt.close(fig)
        try:
            tmp_path.unlink(missing_ok=True)
        except OSError:
            pass
        raise
    return dst


def _strip_lean_comments(src: str) -> str:
    """Remove nested Lean 4 `/- ... -/` block comments and `-- ...` line comments."""
    out: list[str] = []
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


def _parse_audited_counts(lean_dir: Path) -> tuple[int, int]:
    """Read audited primary declaration count and witness count from AxiomCheck.lean."""
    text = _strip_lean_comments((lean_dir / "AxiomCheck.lean").read_text(encoding="utf-8"))
    m = re.search(r"def\s+auditedDecls\s*:\s*List\s+Name\s*:=\s*\[(.*?)\]", text, flags=re.S)
    _require(m is not None, "Could not locate auditedDecls in AxiomCheck.lean")
    decls = re.findall(r"`SelfBoundingACICBF\.([A-Za-z0-9_]+)", m.group(1))
    witness_count = sum(1 for d in decls if d.startswith("witness_"))
    return len(decls), witness_count


def make_fig0_architecture_dag(out_dir: Path) -> None:
    """Clean 8-module Lean 4 dependency and theorem-flow overview diagram (pure matplotlib)."""
    fig, ax = plt.subplots(figsize=(8.85, 5.20))
    ax.set_xlim(0.0, 14.6)
    ax.set_ylim(0.0, 8.25)
    ax.axis("off")

    placed_boxes: list[tuple[mpatches.FancyBboxPatch, list[plt.Text], str]] = []

    def draw_box(
        x: float, y: float, w: float, h: float,
        title: str, subtitle: str, edge: str, fill: str,
        title_y: float = 0.69, sub_y: float = 0.25,
        title_fs: float = 7.2, sub_fs: float = 6.2,
    ) -> None:
        box = mpatches.FancyBboxPatch(
            (x, y), w, h,
            boxstyle="round,pad=0.05,rounding_size=0.14",
            linewidth=1.25, edgecolor=edge, facecolor=fill, zorder=3,
        )
        ax.add_patch(box)
        t1 = ax.text(
            x + w / 2.0, y + h * title_y, title,
            ha="center", va="center", fontsize=title_fs, fontweight="bold",
            color=C_DARK, linespacing=1.12, zorder=4,
        )
        t2 = ax.text(
            x + w / 2.0, y + h * sub_y, subtitle,
            ha="center", va="center", fontsize=sub_fs, color="#333333",
            linespacing=1.18, zorder=4,
        )
        placed_boxes.append((box, [t1, t2], title.replace("\n", " ")))

    def arrow(x1: float, y1: float, x2: float, y2: float, color: str = "#444444", rad: float = 0.0) -> None:
        conn = mpatches.FancyArrowPatch(
            (x1, y1), (x2, y2),
            arrowstyle="-|>,head_length=4.5,head_width=2.5",
            connectionstyle=f"arc3,rad={rad}",
            linewidth=1.15, color=color, shrinkA=2.0, shrinkB=2.0, zorder=2,
        )
        ax.add_patch(conn)

    lean_dir = ROOT / "lean4" / "SelfBoundingACICBF"
    domain_mods = [
        "TokenBucket.lean", "LinearIssfCbf.lean", "TwoRateIssfCbf.lean",
        "FosterLyapunov.lean", "CompositeAutomaton.lean", "CreditEscrowDelay.lean",
        "ExecutableShield.lean", "Witnesses.lean",
    ]
    loc = {m: len((lean_dir / m).read_text(encoding="utf-8").splitlines()) for m in domain_mods + ["AxiomCheck.lean"]}
    total_domain_loc = sum(loc[m] for m in domain_mods)
    primary_count, witness_count = _parse_audited_counts(lean_dir)
    z3_rep = json.loads((ROOT / "diagnostics" / "z3_crosscheck_report.json").read_text(encoding="utf-8"))
    z3_audit_count = len(z3_rep.get("audits", {}))

    # Count comment-stripped source-authored theorems & lemmas directly from domain .lean files
    source_thm_count = 0
    decl_re = re.compile(r"^\s*(?:(?:private|protected|noncomputable|scoped|local)\s+)*(?:theorem|lemma)\s+")
    for mod in domain_mods:
        raw_mod = (lean_dir / mod).read_text(encoding="utf-8")
        stripped = _strip_lean_comments(raw_mod)
        for ln in stripped.splitlines():
            if decl_re.match(ln):
                source_thm_count += 1

    # Row 1 (Top): Foundation
    draw_box(
        2.95, 6.62, 8.70, 0.98,
        f"1. TokenBucket.lean (Sec. 3; {loc['TokenBucket.lean']} LOC)",
        "Thms 3.1\u20133.4: Self-Bounding Invariant, Suffix Cap, Dwell & Rounding",
        C_BLUE, "#EAF4FA",
        title_y=0.68, sub_y=0.28, title_fs=7.4, sub_fs=6.4,
    )

    # Row 2 (Upper-Mid): 3 parallel branches from TokenBucket (+ FosterLyapunov -> CreditEscrowDelay)
    draw_box(
        0.15, 4.62, 4.42, 1.28,
        f"2. LinearIssfCbf.lean\n(Sec. 4.1; {loc['LinearIssfCbf.lean']} LOC)",
        "Thms 4.1\u20134.3 & Lem. 4.1: Concave Abel,\nUniform Abel, Sturmian & CEXs",
        C_BLUE, "#EEF6FC",
        title_y=0.71, sub_y=0.24, title_fs=7.1, sub_fs=6.1,
    )
    draw_box(
        5.09, 4.62, 4.42, 1.28,
        f"4. FosterLyapunov.lean\n(Sec. 5.1; {loc['FosterLyapunov.lean']} LOC)",
        "Thms 5.1\u20135.3 & Cor. 5.1:\nConservation, Adapted Drift & Bonf.",
        C_GREEN, "#EBF7F2",
        title_y=0.71, sub_y=0.24, title_fs=7.1, sub_fs=6.1,
    )
    draw_box(
        10.03, 4.62, 4.42, 1.28,
        f"6. CreditEscrowDelay.lean\n(Sec. 6; {loc['CreditEscrowDelay.lean']} LOC)",
        "Thms 6.1\u20136.4: Raw Delay, Escrow,\nCoupled Rounding, Lag & Delayed FL",
        C_ORANGE, "#FDF1EA",
        title_y=0.71, sub_y=0.24, title_fs=7.1, sub_fs=6.0,
    )

    # Row 3 (Lower-Mid): Two-Rate -> CompositeAutomaton -> ExecutableShield (+ shield_oracle)
    draw_box(
        0.15, 2.52, 4.42, 1.28,
        f"3. TwoRateIssfCbf.lean\n(Sec. 4.2; {loc['TwoRateIssfCbf.lean']} LOC)",
        "Thms 4.4\u20134.5 & Props 4.1\u20134.2:\nTwo-Rate Abel, Zero-Drift & Additive $m_{\\mathrm{bak}}$",
        C_BLUE, "#EEF6FC",
        title_y=0.71, sub_y=0.24, title_fs=7.1, sub_fs=6.0,
    )
    draw_box(
        5.09, 2.52, 4.42, 1.28,
        f"5. CompositeAutomaton.lean\n(Sec. 5.2; {loc['CompositeAutomaton.lean']} LOC)",
        "Thms 5.4\u20135.7: Separation, 3-Mode,\nLifting, Staging & Perturbed 3-Mode",
        C_PURPLE, "#F9EFF5",
        title_y=0.71, sub_y=0.24, title_fs=7.1, sub_fs=6.0,
    )
    draw_box(
        10.03, 2.52, 4.42, 1.28,
        f"7. ExecutableShield.lean\n(Sec. 7.2; {loc['ExecutableShield.lean']} LOC + shield_oracle)",
        "Thms 7.1\u20137.2: $\\mathbb{Q}$-Cert Checker,\nExecShieldState Refinement & CLI",
        C_YELLOW, "#FEF9E7",
        title_y=0.71, sub_y=0.24, title_fs=6.9, sub_fs=6.0,
    )

    # Row 4 (Bottom): Witnesses + Module-Provenance AxiomCheck
    draw_box(
        0.25, 0.18, 6.75, 1.12,
        f"8. Witnesses.lean (Sec. 7.3; {loc['Witnesses.lean']} LOC)",
        f"{witness_count} Universally Quantified Compositional Witnesses\n(Baseline, Zero-Delay, Delayed, Rounding/Bonf., Unified cfgWitness5)",
        C_DARK, "#F4F4F4",
        title_y=0.71, sub_y=0.27, title_fs=7.2, sub_fs=6.0,
    )
    draw_box(
        7.60, 0.18, 6.75, 1.12,
        f"AxiomCheck.lean (Kernel Audit; {loc['AxiomCheck.lean']} LOC)",
        f"{primary_count}/{primary_count} Primary ({source_thm_count} Source Thms & Lemmas; 12 Diag, {z3_audit_count} Z3)\nStrictly [propext, Classical.choice, Quot.sound]",
        C_DARK, "#ECEFF1",
        title_y=0.71, sub_y=0.27, title_fs=7.2, sub_fs=6.0,
    )

    # Exact Lean import DAG edges
    arrow(5.45, 6.62, 2.36, 5.90, C_BLUE)
    arrow(7.30, 6.62, 7.30, 5.90, C_GREEN)
    arrow(9.15, 6.62, 12.24, 5.90, C_ORANGE)
    arrow(9.51, 5.26, 10.03, 5.26, C_GREEN)

    arrow(2.36, 4.62, 2.36, 3.80, C_BLUE)
    arrow(4.57, 3.16, 5.09, 3.16, C_PURPLE)
    arrow(10.65, 4.62, 8.65, 3.80, C_ORANGE)
    arrow(9.51, 3.16, 10.03, 3.16, C_YELLOW)

    # Collector bus into Witnesses & AxiomCheck
    bus_y = 1.88
    ax.plot([0.85, 13.75], [bus_y, bus_y], color="#777777", linewidth=1.0, zorder=1)
    ax.plot([0.85, 0.85], [4.62, bus_y], color="#777777", linewidth=0.85, linestyle=":", zorder=1)
    ax.plot([2.36, 2.36], [2.52, bus_y], color="#777777", linewidth=1.0, zorder=1)
    ax.plot([5.80, 5.80], [4.62, bus_y], color="#777777", linewidth=0.85, linestyle=":", zorder=1)
    ax.plot([7.30, 7.30], [2.52, bus_y], color="#777777", linewidth=1.0, zorder=1)
    ax.plot([12.24, 12.24], [2.52, bus_y], color="#777777", linewidth=1.0, zorder=1)
    ax.plot([13.75, 13.75], [4.62, bus_y], color="#777777", linewidth=0.85, linestyle=":", zorder=1)
    arrow(3.62, bus_y, 3.62, 1.30, "#555555")
    arrow(10.97, bus_y, 10.97, 1.30, C_DARK)
    arrow(7.00, 0.74, 7.60, 0.74, C_DARK)

    ax.text(
        7.30, 7.98,
        f"SelfBoundingACICBF Lean 4 Import DAG & Theorem Flow (8 Domain Modules, {total_domain_loc:,} LOC)",
        ha="center", va="center", fontsize=8.9, fontweight="bold", color=C_DARK,
    )

    # Programmatic post-render bbox-containment guard: every text sits strictly inside its box
    fig.canvas.draw()
    renderer = fig.canvas.get_renderer()
    pad_px = 2.0
    box_bbs = []
    for box_patch, texts, label in placed_boxes:
        bb = box_patch.get_window_extent(renderer)
        box_bbs.append((bb, label))
        for t_obj in texts:
            tb = t_obj.get_window_extent(renderer)
            _require(
                tb.x0 >= bb.x0 + pad_px and tb.x1 <= bb.x1 - pad_px
                and tb.y0 >= bb.y0 + pad_px and tb.y1 <= bb.y1 - pad_px,
                f"Fig0 text overflow in '{label}': "
                f"text=({tb.x0:.1f},{tb.y0:.1f},{tb.x1:.1f},{tb.y1:.1f}) vs "
                f"box=({bb.x0:.1f},{bb.y0:.1f},{bb.x1:.1f},{bb.y1:.1f})",
            )
    for i in range(len(box_bbs)):
        for j in range(i + 1, len(box_bbs)):
            b1, l1 = box_bbs[i]
            b2, l2 = box_bbs[j]
            overlap = (b1.x0 < b2.x1 and b2.x0 < b1.x1 and b1.y0 < b2.y1 and b2.y0 < b1.y1)
            _require(not overlap, f"Fig0 box collision between '{l1}' and '{l2}'")

    _save(fig, out_dir, "fig0_architecture_dag.pdf")


def make_fig1_token_bucket_and_sturmian(diag: dict, out_dir: Path) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.3, 2.45))

    # Panel (a): Self-Bounding ACI (exact Fraction token evolution!) vs Bottom-Clamped ACI
    gamma, m_buf, B_max = 0.20, 2.0, 1.0
    a_max_f, g_aci_f, a_tgt_f = Fraction(1, 25), Fraction(1, 25), Fraction(1, 20)
    T = 48
    h_sb, h_cl = [m_buf], [m_buf]
    a_sb = a_max_f
    a_cl = float(a_max_f)
    errs_sb = []
    for _ in range(T):
        err_sb = 1 if a_sb > 0 else 0
        errs_sb.append(err_sb)
        h_sb.append((1.0 - gamma) * h_sb[-1] + gamma * m_buf - B_max * err_sb)
        a_sb = min(a_max_f, a_sb + g_aci_f * (a_tgt_f - err_sb))
        err_cl = 1
        h_cl.append((1.0 - gamma) * h_cl[-1] + gamma * m_buf - B_max * err_cl)
        a_cl = min(float(a_max_f), max(0.005, a_cl + float(g_aci_f) * (float(a_tgt_f) - err_cl)))

    _verify_all_suffix_cap(errs_sb, a_tgt_f, a_max_f / g_aci_f + 1 - a_tgt_f, "Fig1(a) Self-Bounding ACI")

    ts = list(range(T + 1))
    ax1.axhline(0.0, color=C_DARK, linestyle="--", linewidth=0.9, label=r"Safety floor $h=0$")
    ax1.plot(ts, h_sb, color=C_BLUE, label="Self-Bounding ACI (Thms 3.1\u20133.2, 4.1)")
    ax1.plot(ts, h_cl, color=C_ORANGE, linestyle="-.", label=r"Clamped ACI $\alpha_{\min}>0$ (Thm 4.3)")
    ax1.set_title("(a) Self-Bounding vs. Clamped ACI")
    ax1.set_xlabel("Time step $t$")
    ax1.set_ylabel("Barrier value $h_t$")
    ax1.set_ylim(-3.3, 2.35)
    _assert_unclipped(ax1, h_sb, "Fig1(a) h_sb")
    _assert_unclipped(ax1, h_cl, "Fig1(a) h_cl")
    ax1.legend(
        frameon=True, facecolor="white", edgecolor="#DDDDDD", framealpha=0.95,
        loc="center right", bbox_to_anchor=(0.99, 0.34), fontsize=6.6,
    )

    # Panel (b): Sturmian tightness & right-limit Pareto jump formatted dynamically from diagnostics_report.json
    c4 = diag["checks"]["4_pareto_jump_and_exact_markov_uptime"]
    jump_pct = float(c4["right_jump_pct"])
    phi_right = float(c4["acc_beta_crit_phi_right"])
    at_f = Fraction(1, 20)
    # Strictly inside Definition 2.1's B > 0 domain (beta = B + 1 - a_tgt > 0.95)
    betas = sorted(set([round(0.97 + 0.02 * i, 4) for i in range(110)] + [1.899, 1.90, 1.901, 2.849, 2.85, 2.851]))
    phi_ex = []
    phi_cl = []
    for b in betas:
        bf = Fraction(round(b * 1000), 1000)
        phi_ex.append(rd.phi_finite(0.15, at_f, bf, 200))
        M = rd.floor_frac(bf / (1 - at_f))
        phi_cl.append(rd.phi_inf_closed(0.15, 0.05, b, M))
    ax2.plot(betas, phi_ex, color=C_BLUE, label=r"Exact Sturmian $\Phi_T$ (Thm 4.2)")
    ax2.plot(betas, phi_cl, color=C_GREEN, linestyle="--", label=r"Closed-form $\Phi_\infty^{\mathrm{closed}}$")
    ax2.axvline(1.90, color=C_ORANGE, linestyle=":", linewidth=1.1)
    ax2.annotate(
        f"+{jump_pct:.2f}% jump\n(Thm 3.3)",
        xy=(1.901, phi_right),
        xytext=(2.20, 1.52),
        fontsize=7.0,
        color=C_ORANGE,
        arrowprops={"arrowstyle": "->", "color": C_ORANGE, "lw": 0.9},
    )
    ax2.set_title(r"(b) Sturmian Envelope & Jump at $\beta_{\mathrm{crit}}$")
    ax2.set_xlabel(r"Burst parameter $\beta = B + 1 - \alpha_{\mathrm{tgt}}$")
    ax2.set_ylabel(r"Normalized margin $\Phi$")
    ax2.set_ylim(0.75, 3.55)
    _assert_unclipped(ax2, phi_ex, "Fig1(b) phi_ex")
    _assert_unclipped(ax2, phi_cl, "Fig1(b) phi_cl")
    ax2.legend(
        frameon=True, facecolor="white", edgecolor="#DDDDDD", framealpha=0.95,
        loc="upper left", fontsize=6.8,
    )

    _require(abs(jump_pct - 7.57) < 0.02, f"unexpected Pareto jump_pct={jump_pct}")
    _require(min(h_sb) >= 0.0 and h_cl[3] < 0.0, "Fig1(a) safety separation check failed")

    fig.tight_layout(w_pad=2.2)
    _save(fig, out_dir, "fig1_token_bucket_sturmian.pdf")


def make_fig2_two_rate_frontier(diag: dict, out_dir: Path) -> None:
    fig, ax = plt.subplots(figsize=(5.1, 2.65))
    rows = diag["checks"]["8_two_rate_abel_and_zero_drift"]["two_rate_sweep"]
    gbaks = [r["g_bak"] for r in rows]
    greedy = [r["greedy_adversary_max_deficit"] for r in rows]
    ex2 = [r["phi_2rate_exact"] for r in rows]
    cl2 = [r["phi_2rate_closed"] for r in rows]
    naive = [r["naive_single_rate_gbak"] for r in rows]

    ax.axhline(5.0, color=C_DARK, linestyle="--", linewidth=1.0, label=r"Static ISSf-CBF $1/\gamma_{\mathrm{act}} = 5.0$")
    ax.plot(gbaks, naive, color=C_ORANGE, marker="^", markersize=4.5, linestyle=":", label=r"Naive single-rate at $\gamma_{\mathrm{bak}}$")
    ax.plot(gbaks, cl2, color=C_BLUE, marker="s", markersize=4.2, label=r"Two-rate closed $\Phi_{2\text{-rate}}^{\mathrm{closed}}$ (Thm 4.4)")
    ax.plot(gbaks, ex2, color=C_GREEN, marker="o", markersize=4.0, linestyle="-.", label=r"Two-rate exact $\Phi_{2\text{-rate}}$")
    ax.plot(gbaks, greedy, color=C_PURPLE, marker="d", markersize=3.8, linestyle="--", label="Greedy adversary max deficit")

    ax.set_xscale("log")
    ax.invert_xaxis()
    ax.set_xlabel(r"Backup recharge rate $\gamma_{\mathrm{bak}}$ (log scale, $40\times$ slowdown right)")
    ax.set_ylabel("Normalized barrier buffer")
    ax.set_title(r"Two-Rate Nonlinear Abel Frontier ($\gamma_{\mathrm{act}}=0.20, B=1, \alpha_{\mathrm{tgt}}=0.05$)")
    ax.set_ylim(1.2, 13.0)
    for arr, nm in [(naive, "naive"), (cl2, "cl2"), (ex2, "ex2"), (greedy, "greedy")]:
        _assert_unclipped(ax, arr, f"Fig2 {nm}")
    ax.legend(
        frameon=True, facecolor="white", edgecolor="#DDDDDD", framealpha=0.92,
        loc="upper left", fontsize=7.0,
    )

    _require(all(r["phi_2rate_closed"] < 5.0 for r in rows), "Fig2 two-rate exceeded static 5.0")
    fig.tight_layout()
    _save(fig, out_dir, "fig2_two_rate_frontier.pdf")


def make_fig3_uptime_and_composite(diag: dict, out_dir: Path) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.35, 2.55))

    # Panel (a): Semilog Foster-Lyapunov exponential lockout bound vs exact Markov (p=0.02, r=0.05)
    t9 = diag["checks"]["9_conservation_and_foster_lyapunov"]["drift_headroom_p002_table"]
    Bs = [r["B"] for r in t9]
    ex_lock = [r["exact_lockout_pct"] for r in t9]
    cl_star = [r["bound_theta_star_pct"] for r in t9]
    th_min = [r["bound_theta_min_sharp_pct"] for r in t9]

    ax1.semilogy(Bs, th_min, color=C_ORANGE, marker="^", linestyle="--", label=r"KL bound $\theta_{\min}$ (Thm 5.3)")
    ax1.semilogy(Bs, cl_star, color=C_BLUE, marker="s", label="Cram\u00e9r\u2013Lundberg $\\theta^*$ (Thms 5.2\u20135.3)")
    ax1.semilogy(Bs, ex_lock, color=C_GREEN, marker="o", linestyle="-.", label="Exact Markov lockout")
    ax1.set_xticks(Bs)
    ax1.set_ylim(4e-4, 25.0)
    for arr, nm in [(th_min, "th_min"), (cl_star, "cl_star"), (ex_lock, "ex_lock")]:
        _assert_unclipped(ax1, arr, f"Fig3(a) {nm}")
    ax1.set_xlabel("Token-bucket capacity $B$")
    ax1.set_ylabel("Stationary lockout rate (%)")
    ax1.set_title(r"(a) Exponential Lockout Decay ($p=0.02, r=0.05$)")
    ax1.legend(
        frameon=True, facecolor="white", edgecolor="#DDDDDD", framealpha=0.92,
        loc="lower left", fontsize=6.8,
    )

    # Panel (b): 3-Mode Composite Automaton driven directly by hardened SelfBoundingShield (exact Fraction)
    g_act, g_bak, m_buf, h_max = 0.20, 0.05, 4.2, 4.5
    sh = SelfBoundingShield(
        a_max=Fraction(1, 50), g_aci=Fraction(1, 150), a_tgt=Fraction(1, 20), tau_d=0,
        g_act=Fraction(1, 5), g_bak=Fraction(1, 20), B_max=1, m_buf=Fraction(21, 5),
    )
    h_handoff = sh.h_handoff
    rng = random.Random(1001)
    h_val = 0.8
    hs = [h_val]
    tick_modes: list[str] = []
    aci_epochs: list[list[int]] = []
    cur_epoch: list[int] = []
    T_plot = 160
    for t in range(T_plot):
        want_aci = ((t // 45) % 2) == 1
        mode, act = sh.step_dispatch(h_val=h_val, simplex_feasible=(not want_aci))
        tick_modes.append(mode)
        if mode == "simplex":
            if cur_epoch:
                aci_epochs.append(cur_epoch)
                cur_epoch = []
            h_val = min(h_max, max(0.05, h_val - 0.08 if t % 12 < 6 else h_val + 0.12))
            sh.settle_tick(ack_count=0, breach_count=0)
        elif mode == "staging":
            if cur_epoch:
                aci_epochs.append(cur_epoch)
                cur_epoch = []
            h_val = (1.0 - g_bak) * h_val + g_bak * m_buf
            sh.settle_tick(ack_count=0, breach_count=0)
        else:
            err = (1 if rng.random() < 0.75 else 0) if act == 1 else 0
            cur_epoch.append(err)
            if err == 1:
                h_val = (1.0 - g_act) * h_val + g_act * m_buf - 1.0
            else:
                h_val = (1.0 - g_bak) * h_val + g_bak * m_buf
            sh.settle_tick(ack_count=act, breach_count=err)
        hs.append(h_val)
    if cur_epoch:
        aci_epochs.append(cur_epoch)

    # Verify exact Theorem 3.2 all-suffix cap on EVERY plotted ACI epoch
    beta_b = Fraction(1, 50) / Fraction(1, 150) + 1 - Fraction(1, 20)
    for ep_idx, ep_errs in enumerate(aci_epochs):
        _verify_all_suffix_cap(ep_errs, Fraction(1, 20), beta_b, f"Fig3(b) ACI epoch {ep_idx}")

    # Shade contiguous non-gapped mode intervals [seg_start, idx] across all T_plot ticks
    shade_colors = {"simplex": "#EFEFEF", "staging": "#FDEBD0", "aci": "#D6EAF8"}
    first_spans: dict[str, tuple[int, int]] = {}
    seg_start = 0
    for idx in range(1, T_plot + 1):
        if idx == T_plot or tick_modes[idx] != tick_modes[seg_start]:
            m_name = tick_modes[seg_start]
            ax2.axvspan(seg_start, idx, color=shade_colors[m_name], alpha=0.55, lw=0)
            if m_name not in first_spans:
                first_spans[m_name] = (seg_start, idx)
            seg_start = idx

    ax2.axhline(5.0, color=C_ORANGE, linestyle=":", linewidth=1.1, label=r"Static $B_{\max}/\gamma_{\mathrm{act}}=5.0$")
    ax2.axhline(h_max, color=C_DARK, linestyle="--", linewidth=0.9, label=r"Ceiling $h_{\max}=4.5$")
    ax2.axhline(h_handoff, color=C_GREEN, linestyle="-.", linewidth=0.95, label=rf"Handoff $h_{{\mathrm{{ho}}}}={h_handoff:.2f}$")
    ax2.plot(range(T_plot + 1), hs, color=C_BLUE, linewidth=1.55, label="3-Mode $h_t$ (Thms 5.4\u20135.5)")
    label_styles = {"simplex": ("Simplex", "#555555"), "staging": ("Staging", "#A0522D"), "aci": ("ACI", C_BLUE)}
    for m_key, (lbl, col) in label_styles.items():
        if m_key in first_spans:
            s0, s1 = first_spans[m_key]
            ax2.text(0.5 * (s0 + s1), 0.12, lbl, ha="center", fontsize=6.2, color=col)
    ax2.set_xlabel("Time step $t$")
    ax2.set_ylabel("Barrier value $h_t$")
    ax2.set_title("(b) Workspace Separation & 3-Mode Filter")
    ax2.set_ylim(-0.15, 6.70)
    _assert_unclipped(ax2, hs, "Fig3(b) hs")
    ax2.legend(
        frameon=True, facecolor="white", edgecolor="#DDDDDD", framealpha=0.95,
        loc="upper center", ncol=2, fontsize=6.1, columnspacing=0.9, handlelength=1.6,
    )

    _require(min(hs) >= 0.0, f"Fig3(b) breached h < 0: {min(hs)}")
    _require(abs(t9[2]["exact_uptime_pct"] - 99.767) < 0.01, f"Fig3(a) uptime mismatch: {t9[2]}")
    fig.tight_layout(w_pad=2.3)
    _save(fig, out_dir, "fig3_uptime_and_composite.pdf")


def make_fig4_credit_escrow_delay(diag: dict, out_dir: Path) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.3, 2.50))
    c11 = diag["checks"]["11_delay_first_principles_and_credit_escrow"]
    prows = c11["equal_beta_pareto_comparison"]
    esc_obs = c11["escrow_max_observed_dwell_by_tau"]

    # Panel (a): Worst-case lockout dwell D_raw vs delay-free Credit-Escrow D_esc = D_0
    at_f = Fraction(1, 20)
    d0 = rd.ceil_frac((1 - at_f) / at_f)
    taus = [0, 1, 2, 3, 4, 5]
    d_raw = [rd.ceil_frac((1 - at_f + td) / at_f) for td in taus]
    d_esc = [d0 for _ in taus]
    for r in prows:
        td_i = int(r["tau_d"])
        _require(r["raw_D_max"] == d_raw[td_i] and r["escrow_D_max"] == d0, f"Fig4(a) Pareto D_max mismatch: {r}")
    for key, val in esc_obs.items():
        _require(int(val) <= d0, f"Fig4(a) observed escrow dwell exceeded D_0={d0}: {key}={val}")

    ax1.plot(taus, d_raw, color=C_ORANGE, marker="^", label=r"Raw delay $D_{\mathrm{raw}} = 19 + 20\tau_d$ (Thm 6.1)")
    ax1.plot(taus, d_esc, color=C_BLUE, marker="o", label=r"ACK Credit-Escrow $D_{\mathrm{esc}} = D_0 = 19$ (Thm 6.2)")
    ax1.set_xticks(taus)
    ax1.set_xlabel(r"Maximum feedback delay $\tau_d$ (ticks)")
    ax1.set_ylabel("Worst-case lockout dwell (ticks)")
    ax1.set_title(r"(a) Delay-Free Dwell Guarantee ($\alpha_{\mathrm{tgt}}=0.05$)")
    ax1.set_ylim(0, 168)
    _assert_unclipped(ax1, d_raw, "Fig4(a) d_raw")
    _assert_unclipped(ax1, d_esc, "Fig4(a) d_esc")
    ax1.legend(
        frameon=True, facecolor="white", edgecolor="#DDDDDD", framealpha=0.95,
        loc="upper left", fontsize=6.7,
    )

    # Panel (b): Honest equal-beta Pareto comparison (Raw vs Escrow uptime)
    labels = [f"$\\tau_d$={r['tau_d']}\n$p$={r['p_miss']}" for r in prows]
    x = list(range(len(prows)))
    w = 0.35
    raw_up = [r["raw_uptime_pct"] for r in prows]
    esc_up = [r["escrow_uptime_pct"] for r in prows]
    ax2.bar([i - w / 2 for i in x], raw_up, width=w, color=C_ORANGE, alpha=0.88, label=r"Raw($B_{\mathrm{eff}}$)")
    ax2.bar([i + w / 2 for i in x], esc_up, width=w, color=C_BLUE, alpha=0.92, label=r"Escrow($B_{\mathrm{eff}}+\tau_d$)")
    ax2.set_xticks(x)
    ax2.set_xticklabels(labels)
    ax2.set_yticks([60, 70, 80, 90, 100])
    ax2.set_ylim(60.0, 109.5)
    _assert_unclipped(ax2, raw_up, "Fig4(b) raw_up")
    _assert_unclipped(ax2, esc_up, "Fig4(b) esc_up")
    ax2.set_ylabel("20k-tick active uptime (%)")
    ax2.set_title(r"(b) Equal-$\beta$ Uptime Comparison")
    ax2.legend(
        frameon=True, facecolor="white", edgecolor="#DDDDDD", framealpha=0.94,
        loc="upper center", ncol=2, fontsize=6.9,
    )

    _require(c11["sharp_raw_dwell_tau2_r005"] == 59, "Fig4 sharp raw dwell != 59")
    _require(c11["ack_tracked_variable_delay_B5_tau2"]["max_observed_dwell"] <= 19, "Fig4 var dwell > 19")
    fig.tight_layout(w_pad=1.6)
    _save(fig, out_dir, "fig4_credit_escrow_delay.pdf")


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Generate scrubbed vector PDF figures for SelfBoundingACICBF.")
    ap.add_argument(
        "--out-dir", type=Path, default=DEFAULT_OUT_DIR,
        help="Output directory for generated PDF figures (defaults to paper/figures).",
    )
    args = ap.parse_args(argv)
    out_dir = args.out_dir.resolve()

    _configure_style()
    diag = json.loads((ROOT / "diagnostics" / "diagnostics_report.json").read_text(encoding="utf-8"))
    _require(bool(diag.get("all_passed")), "diagnostics_report.json must pass before generating figures")

    make_fig0_architecture_dag(out_dir)
    make_fig1_token_bucket_and_sturmian(diag, out_dir)
    make_fig2_two_rate_frontier(diag, out_dir)
    make_fig3_uptime_and_composite(diag, out_dir)
    make_fig4_credit_escrow_delay(diag, out_dir)

    generated = sorted(p.name for p in out_dir.glob("fig*.pdf"))
    _require(
        generated == EXPECTED_FIGURES,
        f"Expected exact figure set {EXPECTED_FIGURES}; found {generated}",
    )
    print(f"Generated {len(generated)} scrubbed vector PDFs in {out_dir}: {generated}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
