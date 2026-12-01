#!/usr/bin/env python3
"""Parse arXiv:2611.36584v1 LaTeX source (3D-global.tex) into a compact indexed dossier + run SOP-19 Turn-0 interposition."""
from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

EXP = Path.home() / "Projects" / "expedition"
SCRATCH = EXP / "scratch"
TEX_PATH = Path.home() / ".cache" / "arxiv-2611.36584v1" / "src" / "3D-global.tex"
LINKS_JSON = SCRATCH / "PORTAL_ARXIV_2611_36584_LINKS.json"


def main() -> None:
    tex = TEX_PATH.read_text(encoding="utf-8", errors="replace")
    lines = tex.splitlines()
    meta = json.loads(LINKS_JSON.read_text(encoding="utf-8"))

    # Sections & subsections
    sections = []
    for idx, ln in enumerate(lines, 1):
        m = re.match(r"^\s*\\((?:sub)*section\*?)\{(.+?)\}", ln)
        if m:
            sections.append((idx, m.group(1), m.group(2).strip()))

    # Theorem-like environments
    env_pat = re.compile(
        r"\\begin\{(theorem|proposition|lemma|corollary|definition|remark|conjecture)\}(?:\[([^\]]*)\])?(.*?)\\end\{\1\}",
        flags=re.S,
    )
    envs = []
    for m in env_pat.finditer(tex):
        start_line = tex[: m.start()].count("\n") + 1
        end_line = tex[: m.end()].count("\n") + 1
        kind = m.group(1)
        opt = (m.group(2) or "").strip()
        body = m.group(3).strip()
        lbl_m = re.search(r"\\label\{([^}]+)\}", body)
        label = lbl_m.group(1) if lbl_m else ""
        # Keep theorem/prop/def/conj fuller, lemma/remark concise
        cap = 900 if kind in ("theorem", "proposition", "definition", "conjecture") else 320
        snippet = re.sub(r"\s+", " ", body)[:cap]
        envs.append((start_line, end_line, kind, opt, label, snippet))

    # Bibliography / arXiv citations in tex
    bib_items = []
    for m in re.finditer(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}(.*?)(?=\\bibitem|\\end\{thebibliography\})", tex, flags=re.S):
        key = m.group(1).strip()
        val = re.sub(r"\s+", " ", m.group(2)).strip()[:240]
        bib_items.append((key, val))
    arxiv_refs = sorted(set(re.findall(r"(?:arXiv:|arxiv\.org/(?:abs|html|pdf)/)([0-9]{4}\.[0-9]{4,5}(?:v\d+)?|[a-z\-]+/[0-9]{7})", tex, flags=re.I)))

    # Key mathematical keyword frequencies (Stage A primitives)
    keywords = [
        "Dirichlet", "Neumann", "Steklov", "Besov", "Strichartz", "paralinear",
        "holomorphic", "normal form", "modified energy", "balanced", "nonlocalized",
        "Hadamard", "scaling", "wave packet", "bilinear", "trilinear", "symplectic",
        "Hamiltonian", "Eulerian", "Lagrangian", "vorticity", "surface tension",
        "dispersion", "Fourier", "Paley", "Littlewood", "Bony", "Moser", "Nash",
        "1/12", "1/24", "\\pi", "quasilinear", "paradifferential", "frequency envelope",
    ]
    kw_counts = {k: len(re.findall(re.escape(k), tex, flags=re.I)) for k in keywords}

    out = []
    out.append(f"# Dossier J — arXiv:2611.36584v1: {meta['title']}")
    out.append("")
    out.append(f"- **URL**: https://arxiv.org/html/2611.36584v1")
    out.append(f"- **Source TeX**: `$HOME/.cache/arxiv-2611.36584v1/src/3D-global.tex` ({len(lines)} lines, {len(tex)} bytes)")
    out.append(f"- **Authors**: {', '.join(meta['authors'])}")
    out.append(f"- **Date**: {meta['date']}")
    out.append(f"- **Code Links**: NONE (pure analytic PDE monograph/preprint; LaTeXML footer links only)")
    out.append(f"- **Bibliography entries**: {len(bib_items)} | **arXiv refs in TeX**: {len(arxiv_refs)}")
    out.append("")
    out.append("## Full Abstract")
    out.append(meta["abstract"])
    out.append("")
    out.append("## Stage-A Primitive Frequency Profile")
    out.append(", ".join(f"`{k}`:{v}" for k, v in kw_counts.items() if v > 0))
    out.append("")
    out.append(f"## Section Hierarchy ({len(sections)} entries)")
    for ln, kind, title in sections:
        indent = "  " * kind.count("sub")
        out.append(f"- {indent}L{ln}: `{kind}` — {title}")
    out.append("")
    out.append(f"## Theorems, Propositions, Definitions & Key Lemmas ({len(envs)} total)")
    counts_by_kind: dict[str, int] = {}
    for _, _, k, _, _, _ in envs:
        counts_by_kind[k] = counts_by_kind.get(k, 0) + 1
    out.append(f"Counts: {counts_by_kind}")
    out.append("")
    for s, e, kind, opt, label, snip in envs:
        if kind in ("theorem", "proposition", "definition", "conjecture", "corollary"):
            out.append(f"- **L{s}–L{e} {kind.upper()}** `{label}` {f'[{opt}]' if opt else ''}: {snip}")
    out.append("")
    out.append("### Selected Lemmas & Remarks (first 40)")
    lem_rems = [x for x in envs if x[2] in ("lemma", "remark")]
    for s, e, kind, opt, label, snip in lem_rems[:40]:
        out.append(f"- L{s}–L{e} `{kind}` `{label}` {f'[{opt}]' if opt else ''}: {snip[:220]}")
    out.append("")
    out.append(f"## Outbound Bibliography & arXiv Citations (SOP-18 Depth-1; {len(bib_items)} bibitems)")
    if arxiv_refs:
        out.append(f"arXiv IDs found: {', '.join(arxiv_refs)}")
    for key, val in bib_items:
        out.append(f"- `[{key}]` {val}")

    dossier_path = SCRATCH / "DOSSIER_J_IFRIM_PINEAU_TATARU_2611_36584.md"
    dossier_path.write_text("\n".join(out) + "\n", encoding="utf-8")

    # Run SOP-19 Turn-0 Domain-Stripped Interposition
    stripped_text = (
        "Nonlocalized global and local well-posedness for quasilinear dispersive free-boundary PDE "
        "(Dirichlet-to-Neumann / Steklov operator on infinite hypersurface in d=n-1 >= 2, n >= 3). "
        "Initial data small in critical homogeneous Besov space without spatial localization or decay. "
        "Hadamard well-posedness in Sobolev spaces at 1/12 derivative above scaling in n=3. "
        "Methods: paralinearization, paradifferential calculus, normal forms, balanced/modified energies, "
        "frequency envelopes, wave packet testing, Strichartz and bilinear dispersive estimates, "
        "Eulerian and holomorphic coordinates, quasilinear dispersion, continuum scaling threshold."
    )
    interpose_out = SCRATCH / "INTERPOSE_ARXIV_2611_36584.json"
    cmd = [
        sys.executable, "-I", "-B",
        str(EXP / "tools" / "portal_ingest_interpose.py"),
        "--title", "arXiv:2611.36584v1 Rough global solutions for 3D gravity waves with nonlocalized data (Ifrim-Pineau-Tataru)",
        "--text", stripped_text,
        "--json",
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    if proc.returncode == 0 and proc.stdout.strip():
        interpose_out.write_text(proc.stdout, encoding="utf-8")
        interpose_status = f"OK ({len(proc.stdout)} B)"
    else:
        interpose_out.write_text(json.dumps({"rc": proc.returncode, "stderr": proc.stderr[:1000], "stdout": proc.stdout[:1000]}, indent=2), encoding="utf-8")
        interpose_status = f"RC={proc.returncode}"

    print(f"TEX_LINES: {len(lines)} | SECTIONS: {len(sections)} | ENVS: {counts_by_kind} | BIB: {len(bib_items)}")
    print(f"DOSSIER_J: {dossier_path.name} ({dossier_path.stat().st_size} B, {len(out)} lines)")
    print(f"INTERPOSE: {interpose_status} -> {interpose_out.name}")
    # Print theorem titles/lines (bounded)
    thms = [x for x in envs if x[2] == "theorem"]
    for s, e, kind, opt, label, snip in thms[:8]:
        print(f"  THM L{s}-L{e} [{opt}] ({label}): {snip[:140]}")


if __name__ == "__main__":
    main()
