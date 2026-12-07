#!/usr/bin/env python3
"""Fast deterministic structural + Lock-C1..C11 index of facebookresearch/atlas-lean."""
import os
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

LOCK_TERMS = {
    "LOCK-C1_Schur_DarkMode": ["schur", "associator", "complement", "quotient_functor", "block_matrix"],
    "LOCK-C2_QuotientLP_Farkas_Boltzmann": ["farkas", "lipschitz", "boltzmann", "gibbs", "hankel", "spectral_gap", "markov_chain", "transition"],
    "LOCK-C3_Bregman_FisherRao_Curvature": ["bregman", "fisher", "fubini", "ollivier", "ricci", "geodesic", "riemannian", "entropy", "kullback", "divergence", "berry"],
    "LOCK-C4_Jets_Taylor_Kigami_Continuum": ["taylor", "jet", "krawczyk", "kigami", "mosco", "dirichlet_form", "fractal", "hausdorff", "ifs", "self_similar", "continuum", "renormaliz"],
    "LOCK-C5_Lattices_Spinor_Clifford_CD": ["clifford", "spinor", "cayley", "octonion", "leech", "niemeier", "voronoi", "hadamard", "hadwiger", "e8", "lattice", "packing", "covering", "radon", "hurwitz"],
    "LOCK-C6_Decoherence_DSI_SpectralFloor": ["decoher", "pauli", "contextuality", "stabilizer", "scale_invari", "sandpile", "apollonian", "spectral_floor"],
    "LOCK-C7_Audit_Claims_Reduction": ["axiom", "sorry", "vacu", "reduc", "blueprint", "formal_claim", "verifier", "audit"],
    "LOCK-C8_Classical_Gravity_Electrostatics": ["laurent", "horner", "stereograph", "jeans", "poisson", "coulomb", "thomson", "three_body", "gravitat", "rigidity", "laman"],
}

def main() -> int:
    home = Path(os.environ["HOME"])
    root = home / ".cache/atlas-lean-mirror"
    if not root.is_dir():
        print("ERROR: mirror not found")
        return 1

    top_dirs = sorted(p.name for p in root.iterdir() if p.name != ".git")
    toolchain = (root / "lean-toolchain").read_text(encoding="utf-8", errors="replace").strip() if (root / "lean-toolchain").is_file() else "?"

    # Count files by depth-1 and depth-2 paths
    top_counts = Counter()
    domain_lean = Counter()
    domain_md = Counter()
    lock_hits = defaultdict(list)

    for p in root.rglob("*"):
        if ".git" in p.parts or not p.is_file():
            continue
        rel = p.relative_to(root)
        parts = rel.parts
        top_counts[parts[0]] += 1
        rel_str = str(rel)
        low = rel_str.lower()
        is_lean = rel_str.endswith(".lean")
        is_md = rel_str.endswith(".md")

        if parts[0] in ("Domains", "Atlas", "Domain", "CSLibExt") and len(parts) >= 2:
            sub = "/".join(parts[:min(3, len(parts)-1)])
            if is_lean:
                domain_lean[sub] += 1
            elif is_md:
                domain_md[sub] += 1

        if is_lean or (is_md and len(parts) <= 4):
            for lock, kws in LOCK_TERMS.items():
                if any(kw in low for kw in kws):
                    if len(lock_hits[lock]) < 40:
                        lock_hits[lock].append(rel_str)

    # Read first 45 lines of README.md & AGENTS.md
    readme_head = []
    if (root / "README.md").is_file():
        readme_head = (root / "README.md").read_text(encoding="utf-8", errors="replace").splitlines()[:50]
    agents_head = []
    if (root / "AGENTS.md").is_file():
        agents_head = (root / "AGENTS.md").read_text(encoding="utf-8", errors="replace").splitlines()[:50]

    out = [
        "# Structural & Continuum-Lock Index: `facebookresearch/atlas-lean`",
        "",
        f"- **Local mirror:** `$HOME/.cache/atlas-lean-mirror/`",
        f"- **lean-toolchain:** `{toolchain}`",
        f"- **Top-level entries ({len(top_dirs)}):** `{', '.join(top_dirs)}`",
        "",
        "## Top-Level File Counts",
        "| Entry | Files |",
        "|---|---:|",
    ]
    for k, v in top_counts.most_common(30):
        out.append(f"| `{k}` | {v} |")

    out += [
        "",
        "## Top 50 Domain/Atlas Subtrees by `.lean` File Count",
        "| Subtree | `.lean` | `.md` |",
        "|---|---:|---:|",
    ]
    for sub, cnt in domain_lean.most_common(50):
        out.append(f"| `{sub}` | {cnt} | {domain_md.get(sub, 0)} |")

    out += ["", "## Lock-C1..C8 Filename Hit Map (up to 40 paths per Lock)"]
    for lock, paths in lock_hits.items():
        out.append(f"\n### {lock} ({len(paths)} sampled path hits)")
        for fp in paths[:30]:
            out.append(f"- `{fp}`")

    if readme_head:
        out += ["", "## README.md (first 50 lines)", "```markdown", *readme_head, "```"]
    if agents_head:
        out += ["", "## AGENTS.md (first 50 lines)", "```markdown", *agents_head, "```"]

    out_path = home / "Projects/expedition/scratch/DOSSIER_G_ATLAS_LEAN_INDEX.md"
    out_path.write_text("\n".join(out) + "\n", encoding="utf-8")

    print(f"TOOLCHAIN={toolchain} SUBTREES={len(domain_lean)} INDEX_BYTES={out_path.stat().st_size}")
    print("TOP_12_SUBTREES:")
    for sub, cnt in domain_lean.most_common(12):
        print(f"  {sub}: lean={cnt} md={domain_md.get(sub,0)}")
    print("LOCK_HITS:", ", ".join(f"{k.split('_')[0]}={len(v)}" for k, v in lock_hits.items()))
    return 0

if __name__ == "__main__":
    sys.exit(main())
