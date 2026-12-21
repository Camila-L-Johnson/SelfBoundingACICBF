#!/usr/bin/env python3
"""
scripts/build_arxiv_bundle.py
=============================
Builds a deterministic, clean-room, LaTeXML-safe `article`-class arXiv source
tarball (`main.tex` + precompiled `main.bbl` + `figures/fig0..fig4.pdf`) from
the Springer JAR manuscript in `paper/main.tex`.

Zero `.aux`, `.log`, `.out`, or main `.pdf` files are included; tar headers use
deterministic sorted order, uid=0, gid=0, and fixed mtime.
"""

from __future__ import annotations

import argparse
import gzip
import io
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
from typing import Optional, Sequence

FIXED_MTIME = 1704067200
EXPECTED_FIGURES = [
    "fig0_architecture_dag.pdf",
    "fig1_token_bucket_sturmian.pdf",
    "fig2_two_rate_frontier.pdf",
    "fig3_uptime_and_composite.pdf",
    "fig4_credit_escrow_delay.pdf",
]


def _extract_braced(text: str, macro: str) -> tuple[str, str]:
    """Extract balanced `{...}` argument following `macro` and return (arg, remaining_or_match)."""
    idx = text.find(macro)
    if idx < 0:
        raise ValueError(f"Could not find {macro} in paper/main.tex")
    pos = idx + len(macro)
    while pos < len(text) and text[pos] in " \t\r\n":
        pos += 1
    if pos < len(text) and text[pos] == "[":
        b_depth = 1
        pos += 1
        while pos < len(text) and b_depth > 0:
            if text[pos] == "[":
                b_depth += 1
            elif text[pos] == "]":
                b_depth -= 1
            pos += 1
        while pos < len(text) and text[pos] in " \t\r\n":
            pos += 1
    if pos >= len(text) or text[pos] != "{":
        raise ValueError(f"Expected '{{' after {macro}")
    depth = 1
    start = pos + 1
    pos = start
    while pos < len(text) and depth > 0:
        ch = text[pos]
        if ch == "\\" and pos + 1 < len(text):
            pos += 2
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
        pos += 1
    if depth != 0:
        raise ValueError(f"Unbalanced braces in {macro}")
    return text[start : pos - 1], text[idx:pos]


def convert_to_article_tex(sn_tex: str) -> str:
    """Convert `sn-jnl` manuscript source to clean `article`-class arXiv TeX."""
    out = sn_tex.replace("\r\n", "\n")
    out = out.replace(
        r"\documentclass[pdflatex,sn-mathphys-num]{sn-jnl}",
        "\n".join([
            r"\pdfoutput=1",
            r"\documentclass[11pt]{article}",
            r"\usepackage[margin=1in]{geometry}",
            r"\usepackage[numbers,sort&compress]{natbib}",
            r"\setlength{\emergencystretch}{3em}",
            r"\raggedbottom",
            r"\providecommand{\botrule}{\bottomrule}",
            r"\providecommand{\backmatter}{}",
            r"\providecommand{\bibcommenthead}{}",
            r"\providecommand{\bibfont}{\footnotesize}",
            r"\providecommand{\unboldmath}{}",
        ]),
        1,
    )
    # Load hyperref strictly AFTER amsmath/amsthm/listings (right before \hypersetup)
    if r"\hypersetup{" not in out:
        raise ValueError("Could not locate \\hypersetup{ anchor for late hyperref loading")
    out = out.replace(
        r"\hypersetup{",
        "\\usepackage[colorlinks=true,citecolor=blue,linkcolor=blue,urlcolor=blue]{hyperref}\n\\hypersetup{",
        1,
    )
    if r"\bibliographystyle{" not in out and r"\bibliography{references}" in out:
        out = out.replace(
            r"\bibliography{references}",
            "\\bibliographystyle{plainnat}\n\\bibliography{references}",
            1,
        )

    # Convert \title[short]{full} -> \title{full}
    title_arg, title_full = _extract_braced(out, r"\title")
    out = out.replace(title_full, rf"\title{{{title_arg}}}", 1)

    # Replace Springer author/affil/abstract/keywords/pacs/maketitle block cleanly
    abs_arg, abs_full = _extract_braced(out, r"\abstract")
    kw_arg, kw_full = _extract_braced(out, r"\keywords")
    pacs_arg, pacs_full = _extract_braced(out, r"\pacs")

    # Strip \unboldmath prefix inside abstract if present
    abs_clean = abs_arg.lstrip()
    if abs_clean.startswith(r"\unboldmath"):
        abs_clean = abs_clean[len(r"\unboldmath") :].lstrip()

    front_pattern = re.compile(
        r"\\author\*\[1\].*?\\maketitle",
        flags=re.DOTALL,
    )
    m_front = front_pattern.search(out)
    if not m_front:
        raise ValueError("Could not locate Springer frontmatter block (\\author* ... \\maketitle)")

    article_front = "\n".join([
        r"\author{Camila L. Johnson\thanks{Independent Researcher. Email: \texttt{Camila.L.Johnson@proton.me}. ORCID: \href{https://orcid.org/0009-0000-3565-9014}{0009-0000-3565-9014}}}",
        r"\date{}",
        r"\maketitle",
        "",
        r"\begin{abstract}",
        abs_clean,
        r"\end{abstract}",
        "",
        rf"\noindent\textbf{{Keywords:}} {kw_arg}\par\smallskip",
        rf"\noindent\textbf{{MSC Classification:}} {pacs_arg}\par\bigskip",
    ])
    out = out[: m_front.start()] + article_front + out[m_front.end() :]

    # Map Springer theorem styles to standard amsthm styles
    out = out.replace(r"\theoremstyle{thmstyleone}", r"\theoremstyle{plain}")
    out = out.replace(r"\theoremstyle{thmstyletwo}", r"\theoremstyle{remark}")
    out = out.replace(r"\theoremstyle{thmstylethree}", r"\theoremstyle{definition}")

    # Normalize venue-specific editorial disclosure wording for the arXiv preprint
    out = out.replace(
        "In accordance with Springer Nature editorial transparency guidelines",
        "In accordance with academic editorial transparency guidelines",
    )

    # Remove unused Springer macros if any remain in comments/metadata
    _ = (abs_full, kw_full, pacs_full)
    if not all(ord(ch) < 128 for ch in out):
        raise ValueError("Converted article main.tex contains non-ASCII character")
    return out


def _compile_plainnat_bbl(repo_root: Path, article_tex: bytes) -> bytes:
    """Compile a clean article+natbib (plainnat) main.bbl from paper/references.bib."""
    if not shutil.which("pdflatex") or not shutil.which("bibtex"):
        raise RuntimeError(
            "pdflatex and bibtex are required to build a clean plainnat main.bbl (or pass --bbl <plainnat.bbl>)"
        )
    bib_src = repo_root / "paper" / "references.bib"
    if not bib_src.is_file():
        raise FileNotFoundError(f"references.bib not found: {bib_src}")
    with tempfile.TemporaryDirectory(prefix="sbaci_arxiv_bbl_") as td:
        work = Path(td)
        (work / "main.tex").write_bytes(article_tex)
        (work / "references.bib").write_bytes(bib_src.read_bytes().replace(b"\r\n", b"\n"))
        fig_dst = work / "figures"
        fig_dst.mkdir()
        for fname in sorted(EXPECTED_FIGURES):
            shutil.copy2(repo_root / "paper" / "figures" / fname, fig_dst / fname)
        env = dict(os.environ, SOURCE_DATE_EPOCH=str(FIXED_MTIME))
        p1 = subprocess.run(
            ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "main.tex"],
            cwd=str(work), env=env, capture_output=True, text=True, check=False,
        )
        if p1.returncode != 0:
            raise RuntimeError(f"pdflatex pass 1 failed while building plainnat .bbl:\n{p1.stdout[-1200:]}")
        pb = subprocess.run(
            ["bibtex", "main"],
            cwd=str(work), env=env, capture_output=True, text=True, check=False,
        )
        if pb.returncode != 0:
            raise RuntimeError(f"bibtex failed while building plainnat .bbl:\n{pb.stdout[-800:]}\n{pb.stderr[-400:]}")
        bbl_path = work / "main.bbl"
        if not bbl_path.is_file():
            raise RuntimeError("bibtex succeeded without producing main.bbl")
        return bbl_path.read_bytes().replace(b"\r\n", b"\n")


def write_arxiv_tarball(
    repo_root: Path,
    out_tar: Path,
    bbl_path: Optional[Path] = None,
) -> Path:
    """Create deterministic `.tar.gz` containing article `main.tex`, clean `plainnat` `main.bbl`, and 5 figures."""
    tex_src = (repo_root / "paper" / "main.tex").read_text(encoding="utf-8")
    article_tex = convert_to_article_tex(tex_src).encode("ascii")

    if bbl_path is not None:
        if not bbl_path.is_file():
            raise FileNotFoundError(f"Precompiled main.bbl not found: {bbl_path}")
        bbl_bytes = bbl_path.read_bytes().replace(b"\r\n", b"\n")
    else:
        bbl_bytes = _compile_plainnat_bbl(repo_root, article_tex)
    if b"\\begin{barticle}" in bbl_bytes or b"BioMed_Central" in bbl_bytes:
        raise ValueError("Refusing to pack Springer BMC main.bbl into article-class arXiv tarball; compile plainnat .bbl")

    members: list[tuple[str, bytes]] = [
        ("main.bbl", bbl_bytes),
        ("main.tex", article_tex),
    ]
    fig_dir = repo_root / "paper" / "figures"
    for fname in sorted(EXPECTED_FIGURES):
        fpath = fig_dir / fname
        if not fpath.is_file():
            raise FileNotFoundError(f"Missing required figure PDF: {fpath}")
        members.append((f"figures/{fname}", fpath.read_bytes()))

    members.sort(key=lambda item: item[0])
    out_tar.parent.mkdir(parents=True, exist_ok=True)
    tmp_tar = out_tar.with_suffix(".tmp.gz")

    buf = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=buf, mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w", format=tarfile.USTAR_FORMAT) as tf:
            for arcname, payload in members:
                ti = tarfile.TarInfo(name=arcname)
                ti.size = len(payload)
                ti.mode = 0o644
                ti.uid = 0
                ti.gid = 0
                ti.uname = ""
                ti.gname = ""
                ti.mtime = FIXED_MTIME
                tf.addfile(ti, io.BytesIO(payload))

    tmp_tar.write_bytes(buf.getvalue())
    tmp_tar.replace(out_tar)
    return out_tar


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Build deterministic clean-room arXiv tarball for SelfBoundingACICBF.")
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Path to SelfBoundingACICBF repository root.",
    )
    parser.add_argument(
        "--out-tar",
        type=Path,
        default=None,
        help="Output .tar.gz path (e.g., build/paper1_SelfBoundingACICBF_arxiv.tar.gz).",
    )
    parser.add_argument(
        "--bbl",
        type=Path,
        default=None,
        help="Optional explicit path to compiled main.bbl.",
    )
    parser.add_argument(
        "--check-convert-only",
        action="store_true",
        help="Validate article-class TeX conversion in memory without writing a tarball.",
    )
    args = parser.parse_args(argv)
    repo_root = args.repo_root.resolve()

    if args.check_convert_only:
        tex_src = (repo_root / "paper" / "main.tex").read_text(encoding="utf-8")
        converted = convert_to_article_tex(tex_src)
        print(f"ARXIV_TEX_CONVERT_OK: bytes={len(converted)}, lines={len(converted.splitlines())}")
        return 0

    out_tar = args.out_tar
    if out_tar is None:
        out_tar = repo_root / "build" / "paper1_SelfBoundingACICBF_arxiv.tar.gz"
    written = write_arxiv_tarball(repo_root, out_tar.resolve(), args.bbl.resolve() if args.bbl else None)
    print(f"ARXIV_TARBALL_WRITTEN: {written} ({written.stat().st_size} bytes)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
