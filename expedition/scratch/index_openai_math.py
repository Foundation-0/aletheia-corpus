#!/usr/bin/env python3
"""2-second keyword index of all 761 preprints in openai/math + target 27-file listing."""
import os
import sys
from pathlib import Path

KWS = [
    "continuum", "asymptotic-spectrum", "tensor", "schur", "bregman", "fisher",
    "ricci", "ollivier", "kigami", "fractal", "dirichlet", "clifford", "cayley",
    "octonion", "leech", "voronoi", "hadwiger", "hadamard", "boltzmann", "farkas",
    "quotient", "lipschitz", "decoher", "entrop", "ruzsa", "laurent", "monodrom",
    "ultrametric", "p-adic", "padic", "bruhat", "gravity", "jeans", "coulomb",
    "thomson", "rigid", "covering", "sandpile", "apollonian", "hankel",
    "renormaliz", "holonom", "krawczyk", "taylor", "spinor", "lattice", "spectral",
    "curvature", "markov", "kantorovich", "wasserstein", "fubini", "berry", "krein",
    "horn", "cholesky", "sos", "sum-of-squares", "moment", "packing", "e8", "d4",
]

def main() -> int:
    home = Path(os.environ["HOME"])
    root = home / ".cache/openai-math-mirror"
    tdir = root / "preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026"
    tfiles = sorted(str(p.relative_to(tdir)) for p in tdir.rglob("*") if p.is_file())
    pdir = root / "preprints"
    all_pp = sorted(p.name for p in pdir.iterdir() if p.is_dir())
    hits = []
    for name in all_pp:
        low = name.lower()
        matched = [k for k in KWS if k in low]
        if matched:
            nfiles = sum(1 for _ in (pdir / name).rglob("*") if _.is_file())
            nlean = sum(1 for _ in (pdir / name).rglob("*.lean"))
            hits.append((name, matched, nfiles, nlean))

    out = [
        "# `openai/math` Target 27-File Map & Continuum-Relevant Sibling Preprint Index",
        "",
        f"- Total preprints in `openai/math/preprints/`: **{len(all_pp)}** | Keyword-matched siblings: **{len(hits)}**",
        "",
        "## Target Portal (`Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026` — 27 files)",
    ]
    for f in tfiles:
        sz = (tdir / f).stat().st_size
        out.append(f"- `{f}` ({sz} B)")

    out += ["", "## Continuum-Relevant Sibling Preprints in `openai/math/preprints/`", "| Preprint | Matched Terms | Files | `.lean` |", "|---|---|---:|---:|"]
    for name, m, nf, nl in hits:
        out.append(f"| `{name}` | `{', '.join(m[:5])}` | {nf} | {nl} |")

    out_path = home / "Projects/expedition/scratch/DOSSIER_H_OPENAI_MATH_INDEX.md"
    out_path.write_text("\n".join(out) + "\n", encoding="utf-8")
    print(f"TARGET_FILES={len(tfiles)} TOTAL_PP={len(all_pp)} SIBLING_HITS={len(hits)} INDEX_BYTES={out_path.stat().st_size}")
    print("TARGET_LIST:", ", ".join(tfiles[:15]))
    print("TOP_SIBLINGS_WITH_LEAN:", ", ".join(f"{n}(lean={nl})" for n, _, _, nl in hits if nl > 0)[:150])
    return 0

if __name__ == "__main__":
    sys.exit(main())
