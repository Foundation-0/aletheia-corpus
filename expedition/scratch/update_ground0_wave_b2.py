#!/usr/bin/env python3
"""Update Foundation-0/ground0 for Wave B2 (+2 N1 entries, +639 decls)."""

import argparse
import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path


def canonical(obj) -> str:
    return json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n"


def render_topic_entry_md(e: dict) -> str:
    sha = e["origin_commit_sha"]
    repo = e["origin_repo"]
    pr_url = e["pull_request_url"]
    pr_num = pr_url.rsplit("/", 1)[-1]
    tag = e["preservation_tag"]
    lines = [
        "",
        f"## {e['title']}",
        "",
        f"- **Slug:** `{e['slug']}`",
        f"- **Original Published Date & Time (ISO-8601 UTC):** `{e['original_published_utc']}`",
        f"- **Author date (UTC):** `{e['author_date_utc']}` &nbsp;|&nbsp; **Committer date (UTC):** `{e['committer_date_utc']}`",
        f"- **Originating commit:** [`{sha}`]({e['origin_commit_url']})",
        f"- **Preservation tag:** [`{tag}`]({e['preservation_tag_url']})",
        "- **Preservation label:** `preservation-critical` (`#B60205`)",
        f"- **Origin repository:** [`{repo}`](https://github.com/{repo}) (public)",
        f"- **Publication state:** pending merge ([`{repo}#{pr_num}`]({pr_url}), ref `{e['origin_ref']}`)",
        f"- **Originating license (SPDX):** `{e['license']}`",
        f"- **Novelty tier:** `{e['novelty_tier']}` &nbsp;|&nbsp; **Oracle:** `{e['oracle_type']}` - machine-checked by the Lean kernel",
        f"- **Theorems indexed:** {e['theorem_count']}",
        "",
        f"**Discovery.** {e['summary']}",
        "",
        f"**Verification.** {e['verification_summary']}",
        "",
        f"**Law-4 novelty and scope.** {e['novelty_scope']}",
        "",
        "**Key files at the originating commit.**",
        "",
    ]
    for kf, link in zip(e["key_files"], e["key_file_permalinks"]):
        lines.append(f"- [`{kf}`]({link})")
    lines.append("")
    return "\n".join(lines)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo-dir", required=True)
    ap.add_argument("--sha", required=True)
    ap.add_argument("--author-utc", required=True)
    ap.add_argument("--committer-utc", required=True)
    ap.add_argument("--pr-num", required=True, type=int)
    ap.add_argument("--generated-utc", default=None)
    args = ap.parse_args()

    root = Path(args.repo_dir)
    sha = args.sha
    pr_num = args.pr_num
    repo = "Foundation-0/continuum"
    pr_url = f"https://github.com/{repo}/pull/{pr_num}"
    origin_ref = f"pull/{pr_num}/head"
    commit_url = f"https://github.com/{repo}/commit/{sha}"
    gen_utc = args.generated_utc or datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    pkg = "packages/lattice-isotropy-upgrade"
    shared_files = [
        f"{pkg}/ATTRIBUTION.md",
        f"{pkg}/LICENSE",
        f"{pkg}/README.md",
        f"{pkg}/VERIFICATION_RECEIPT.md",
        f"{pkg}/VerifyAxioms.lean",
        f"{pkg}/lake-manifest.json",
        f"{pkg}/lakefile.toml",
        f"{pkg}/lean-toolchain",
        f"{pkg}/test_lattice_isotropy.py",
        f"{pkg}/verify_lattice_isotropy.py",
    ]
    li_files = sorted(
        shared_files
        + [
            f"{pkg}/LatticeIsotropy.lean",
            f"{pkg}/LatticeIsotropy/ChebyshevObstruction.lean",
            f"{pkg}/LatticeIsotropy/FourDesignIsotropy.lean",
            f"{pkg}/LatticeIsotropy/V120Geometry.lean",
            f"{pkg}/LatticeIsotropy/V720Covering.lean",
            f"{pkg}/LatticeIsotropy/ZPhi.lean",
        ]
    )
    up_files = sorted(
        shared_files
        + [
            f"{pkg}/SchurLatticeUpgrade.lean",
            f"{pkg}/SchurLatticeUpgrade/CRealComplexCore.lean",
            f"{pkg}/SchurLatticeUpgrade/LatticeUpgrade.lean",
            f"{pkg}/SchurLatticeUpgrade/SchurUpgrade.lean",
        ]
    )

    e_li = {
        "author_date_utc": args.author_utc,
        "committer_date_utc": args.committer_utc,
        "key_file_permalinks": [f"https://github.com/{repo}/blob/{sha}/{f}" for f in li_files],
        "key_files": li_files,
        "license": "MIT",
        "merge_status": "pull-request-head-pending-merge",
        "novelty_scope": (
            "Tier N1 under Law 4 (honest novelty and mechanism-first prior art). Classical 4D regular polytopes "
            "and H4 reflection geometry (Coxeter 1948/1973), Gauss's Lemma (1801), Chebyshev polynomials "
            "(1854/1859), Niven/Conway-Jones rationality criteria (1956/1976), cubic Zener elastic anisotropy "
            "(1948), spherical 4-designs (Delsarte-Goethals-Seidel 1977; Venkov 1984/2001), the Golay code G24 "
            "(1949), and the Leech lattice (Leech 1967; Conway & Sloane 1999) are credited prior art. Honest "
            "boundaries: LatticeIsotropy is purely algebraic over Z, Z[phi], and Z[phi,sqrt(2)] (constructive "
            "CReal pi/cos/arccos/Niven upgrades live in companion entry schur-lattice-creal-upgrade at the same "
            "commit); Lean certifies single-circumcenter Voronoi optimality on 2V120, the Z[phi,sqrt(2)]>=0 H4 "
            "fundamental-chamber cone covering bound, and the concrete 4,096-word G24 Conway-Sloane shape "
            "evaluation, while explicit enumeration of all 600 V120 tetrahedral cells, 120 V600 dodecahedral "
            "cells, 196,560 minimal Leech vectors, and H4 reflection closure live in verify_lattice_isotropy.py. "
            "Read-only SHA-pinned upstream mirrors in deps/ are excluded from the 449-declaration count. No N2 "
            "claim is made."
        ),
        "novelty_tier": "N1",
        "oracle_type": "Lean4",
        "origin_commit_sha": sha,
        "origin_commit_url": commit_url,
        "origin_ref": origin_ref,
        "origin_repo": repo,
        "original_published_utc": args.author_utc,
        "preservation_label": "preservation-critical",
        "preservation_tag": "preserve/ground0/lattice-isotropy-v120-four-design",
        "preservation_tag_url": f"https://github.com/{repo}/releases/tag/preserve/ground0/lattice-isotropy-v120-four-design",
        "pull_request_url": pr_url,
        "slug": "lattice-isotropy-v120-four-design",
        "summary": (
            "Self-contained pure-Init Lean 4.36.0 algebraic formalization across five modules (ZPhi 181, "
            "ChebyshevObstruction 50, V120Geometry 36, FourDesignIsotropy 106, V720Covering 76; 449 public "
            "declarations including 259 theorems): constructs ordered integral domains Z[phi] and Z[phi,sqrt(2)] "
            "with exported conj/norm homomorphisms; proves all-q Gauss-Lemma, F4, and mod-151 Chebyshev "
            "obstructions for V120, V600, and V720 (including v720_cov_double_annihilating_quartic); proves "
            "non-degenerate FourthMomentBalance (beta > 0, excluding 0/0) and cleared Cauchy-Born Zener ratios "
            "across all-n concrete dnRootList n (isotropic iff n = 4), directional degrees 1-4 for 2V120 and "
            "2E8 (with twoE8Shell_nodup and combined e8_odd_moment_zero), and concrete 4,096-word G24 "
            "(lambda_1=253, lambda_2=77) Conway-Sloane shape evaluation; and proves duplicate-free 720-vertex "
            "v720S2, entrywise nonnegative H4 chamber certificate matrices M^(0) (4x4) and M^(3) (6x6), "
            "v720_chamber_cone_covering_bound with explicit nonnegative winning inner products, and tight "
            "bisector witness W1, paired with a zero-float exact-arithmetic Python verifier and test suite."
        ),
        "theorem_count": 449,
        "title": (
            "Pure-Init Z[phi,sqrt(2)] 4D V120/V600/V720 geometry, Cauchy-Born Zener 4-design isotropy, "
            "H4 chamber covering, and Chebyshev obstructions (449 pure-Init Lean 4.36.0 declarations)"
        ),
        "topic_folder": "01-pi-base-polytopes-and-lattices",
        "verification_summary": (
            "Lean 4.36.0 pure Init (lake-manifest.json packages: [], zero external requires, zero Mathlib); "
            "isolated temporary-directory lake build RC=0 (55/55 jobs, 0 errors, 0 warnings). VerifyAxioms.lean "
            "runs a live 1-for-1 #print axioms sweep across all 449 LatticeIsotropy public declarations: 247 "
            "axiom-free, 40 [propext], 1 [Quot.sound], and 161 [propext, Quot.sound] (0 Classical.choice, 0 "
            "sorryAx, 0 compiler-trust axioms). verify_lattice_isotropy.py --check --test passes byte-identically "
            "across python3 -I -B, -I -O -B, and -I -B -W error (19,625 AST nodes with 0 floats and 0 bare "
            "asserts, 14/14 deep negative controls rejected, 5/5 zero-arg pytest groups passing, 16/16 deps/ "
            "mirrors SHA-256 verified and excluded from the 449 count). Pinned at open pull-request head "
            f"{repo}#{pr_num} ({sha}); pending merge."
        ),
    }

    e_up = {
        "author_date_utc": args.author_utc,
        "committer_date_utc": args.committer_utc,
        "key_file_permalinks": [f"https://github.com/{repo}/blob/{sha}/{f}" for f in up_files],
        "key_files": up_files,
        "license": "MIT",
        "merge_status": "pull-request-head-pending-merge",
        "novelty_scope": (
            "Tier N1 under Law 4 (honest novelty and mechanism-first prior art). Classical Steklov-Schur "
            "complements (Steklov 1902; Schur 1917), Archimedes pi brackets, Bishop constructive reals "
            "(Bishop 1967; Bishop & Bridges 1985), De Moivre's theorem, Taylor series, Niven's theorem (1956), "
            "classical Mathlib/Mizar/Isabelle/Coq formalizations, and the prior anchored algebraic packages "
            "schur-steklov-galois (d12fcf82f43f3469941b46ed742c32fb6355cc4a), trig-creal-niven-engine "
            "(0994c4c7fe93b0b28c472fd537c94f9ef9f7736c), and companion lattice-isotropy-v120-four-design "
            f"({sha}) are credited prior art. Honest boundaries: upgrades SchurSteklov and LatticeIsotropy to "
            "unconditional constructive CReal theorems without mutating prior anchors; read-only SHA-pinned "
            "upstream source mirrors in deps/trig-creal/ (9 files) and deps/schur-steklov-galois/ (7 files) "
            "are bundled strictly for standalone builds and excluded from the 190-declaration count (zero "
            "double-counting). No N2 claim is made."
        ),
        "novelty_tier": "N1",
        "oracle_type": "Lean4",
        "origin_commit_sha": sha,
        "origin_commit_url": commit_url,
        "origin_ref": origin_ref,
        "origin_repo": repo,
        "original_published_utc": args.author_utc,
        "preservation_label": "preservation-critical",
        "preservation_tag": "preserve/ground0/schur-lattice-creal-upgrade",
        "preservation_tag_url": f"https://github.com/{repo}/releases/tag/preserve/ground0/schur-lattice-creal-upgrade",
        "pull_request_url": pr_url,
        "slug": "schur-lattice-creal-upgrade",
        "summary": (
            "Unconditional pure-Init Lean 4.36.0 constructive-real (TrigCReal.CReal) analytic upgrade across "
            "three modules (CRealComplexCore 64 [49 theorems], SchurUpgrade 70 [57 theorems], LatticeUpgrade "
            "56 [47 theorems]; 190 public declarations including 153 theorems): builds positive CReal reciprocal "
            "crealInvPos, continuity-lifted sinCReal Taylor sandwiches and positivity on (0, pi), and "
            "constructive complex ring CComplex with De Moivre's theorem; upgrades schur-steklov-galois "
            "(d12fcf82f43f3469941b46ed742c32fb6355cc4a) unconditionally across GaloisDescent (10 theorems), "
            "ConcreteRings (10 theorems, including constructive irrationality of S_10(0,1)), and SteklovEnvelope "
            "(8 theorems via Archimedes pi brackets); and embeds ZPhi and ZPhiSqrt2 injectively and "
            "order-preservingly into CReal to upgrade companion lattice-isotropy-v120-four-design "
            f"({sha}) with exact arccosCReal angles, theta_pack(V120) = pi/10, theta_cov(V120) + "
            "theta_pack(V600) = pi/6, unconditional Niven irrationality (~IsRealPiRational) for theta_cov(V120), "
            "theta_pack(V600), and theta_cov(V720), and CReal lifting of the V720 chamber cone covering bound."
        ),
        "theorem_count": 190,
        "title": (
            "Unconditional constructive-real CReal analytic upgrades of SchurSteklov Galois descent and "
            "LatticeIsotropy V120/V600/V720 angles (190 pure-Init Lean 4.36.0 declarations)"
        ),
        "topic_folder": "03-steklov-schur-and-spectral-galois-descent",
        "verification_summary": (
            "Lean 4.36.0 pure Init (lake-manifest.json packages: [], referencing SHA-256-pinned read-only local "
            "source mirrors deps/trig-creal and deps/schur-steklov-galois plus sibling LatticeIsotropy via "
            "srcDir with zero external Lake downloads); isolated temporary-directory lake build RC=0 (55/55 "
            "jobs, 0 errors, 0 warnings). VerifyAxioms.lean runs a live 1-for-1 #print axioms sweep across all "
            "190 SchurLatticeUpgrade public declarations: 1 [propext] and 189 [propext, Quot.sound] (0 "
            "Classical.choice, 0 sorryAx, 0 compiler-trust axioms). Upgrades schur-steklov-galois "
            "(d12fcf82f43f3469941b46ed742c32fb6355cc4a) and companion lattice-isotropy-v120-four-design "
            f"({sha}) without altering prior anchors. Pinned at open pull-request head {repo}#{pr_num} "
            f"({sha}); pending merge."
        ),
    }

    # 1. Update topic 01 and topic 03 PROVENANCE.json and README.md
    for folder, entry in [
        ("01-pi-base-polytopes-and-lattices", e_li),
        ("03-steklov-schur-and-spectral-galois-descent", e_up),
    ]:
        pjson = root / folder / "PROVENANCE.json"
        tdata = json.loads(pjson.read_text(encoding="utf-8"))
        tdata["entries"] = [x for x in tdata["entries"] if x["slug"] != entry["slug"]] + [entry]
        tdata["entries"].sort(key=lambda x: (x["original_published_utc"], x["slug"]))
        tdata["entry_count"] = len(tdata["entries"])
        tdata["theorem_count_total"] = sum(x.get("theorem_count") or 0 for x in tdata["entries"])
        pjson.write_text(canonical(tdata), encoding="utf-8")

        rm_path = root / folder / "README.md"
        rm = rm_path.read_text(encoding="utf-8")
        old_ec = tdata["entry_count"] - 1
        old_tc = tdata["theorem_count_total"] - entry["theorem_count"]
        rm = rm.replace(
            f"{old_ec} verified public entries.",
            f"{tdata['entry_count']} verified public entries.",
            1,
        )
        rm = rm.replace(
            f"**Pure-Init Lean 4.36.0 theorems in this topic: {old_tc}.**",
            f"**Pure-Init Lean 4.36.0 theorems in this topic: {tdata['theorem_count_total']}.**",
            1,
        )
        # Insert Contents table row before first `---`
        new_row = (
            f"| {tdata['entry_count']} | [{entry['title']}](#{entry['slug']}) (pending merge) "
            f"| `{entry['original_published_utc']}` | `{entry['novelty_tier']}` | `{entry['oracle_type']}` |"
        )
        marker = "\n\n---\n\n## "
        assert marker in rm, f"Missing contents marker in {folder}/README.md"
        rm = rm.replace(marker, "\n" + new_row + marker, 1)

        # Insert detail block right before trailing footer
        footer = "\n---\nMachine-readable metadata for every entry above:"
        footer_alt = "\n---\n\n\nMachine-readable metadata for every entry above:"
        block = render_topic_entry_md(entry)
        if footer in rm:
            rm = rm.replace(footer, "\n---\n" + block + footer, 1)
        elif footer_alt in rm:
            rm = rm.replace(footer_alt, "\n---\n" + block + "\n---\n\n\nMachine-readable metadata for every entry above:", 1)
        else:
            raise RuntimeError(f"Missing footer in {folder}/README.md")
        rm_path.write_text(rm, encoding="utf-8")

    # 2. Update PROVENANCE_MANIFEST.json
    mpath = root / "PROVENANCE_MANIFEST.json"
    manifest = json.loads(mpath.read_text(encoding="utf-8"))
    manifest["generated_at_utc"] = gen_utc
    new_slugs = {e_li["slug"], e_up["slug"]}
    entries = [x for x in manifest["entries"] if x["slug"] not in new_slugs] + [e_li, e_up]
    entries.sort(key=lambda x: (x["topic_folder"], x["original_published_utc"], x["slug"]))
    manifest["entries"] = entries
    manifest["entry_count"] = len(entries)
    manifest["theorem_count_total"] = sum(x.get("theorem_count") or 0 for x in entries)
    tiers = {}
    oracles = {}
    for x in entries:
        tiers[x["novelty_tier"]] = tiers.get(x["novelty_tier"], 0) + 1
        oracles[x["oracle_type"]] = oracles.get(x["oracle_type"], 0) + 1
    manifest["novelty_tier_counts"] = dict(sorted(tiers.items()))
    manifest["oracle_type_counts"] = dict(sorted(oracles.items()))
    for t in manifest["topics"]:
        te = [x for x in entries if x["topic_folder"] == t["folder"]]
        t["entry_count"] = len(te)
        t["theorem_count"] = sum(x.get("theorem_count") or 0 for x in te)
    mpath.write_text(canonical(manifest), encoding="utf-8")

    # 3. Update root README.md
    rpath = root / "README.md"
    readme = rpath.read_text(encoding="utf-8")
    replacements = [
        ("| Verified public breakthroughs indexed | **84** |", "| Verified public breakthroughs indexed | **86** |"),
        ("| Pure-Init Lean 4.36.0 theorems indexed | **3,054** |", "| Pure-Init Lean 4.36.0 theorems indexed | **3,693** |"),
        ("| Annotated preservation tags | 84 |", "| Annotated preservation tags | 86 |"),
        ("| Novelty tiers | `N1` x 71, `N2` x 13 |", "| Novelty tiers | `N1` x 73, `N2` x 13 |"),
        (
            "The 3,054 indexed declarations are kernel-checked in Lean 4.36.0 with **no Mathlib and no external Lake packages**: every declaration depends on at most `[propext, Quot.sound]`, with zero `sorryAx` and zero `Classical.choice`. They are distributed across eleven packages:",
            "The 3,693 indexed declarations are kernel-checked in Lean 4.36.0 with **no Mathlib and no external Lake packages**: every declaration depends on at most `[propext, Quot.sound]`, with zero `sorryAx` and zero `Classical.choice`. They are distributed across thirteen entries:",
        ),
        (
            "- **266** - [`kahler-schur-ptkrein`](04-kahler-geometry-bregman-and-pt-krein/README.md) in `Foundation-0/continuum`\n",
            "- **266** - [`kahler-schur-ptkrein`](04-kahler-geometry-bregman-and-pt-krein/README.md) in `Foundation-0/continuum`\n"
            "- **449** - [`lattice-isotropy-v120-four-design`](01-pi-base-polytopes-and-lattices/README.md) in `Foundation-0/continuum` (pending merge)\n",
        ),
        (
            "- **203** - [`pi-packing-covering-dichotomy`](01-pi-base-polytopes-and-lattices/README.md) in `Foundation-0/continuum`\n",
            "- **203** - [`pi-packing-covering-dichotomy`](01-pi-base-polytopes-and-lattices/README.md) in `Foundation-0/continuum`\n"
            "- **190** - [`schur-lattice-creal-upgrade`](03-steklov-schur-and-spectral-galois-descent/README.md) in `Foundation-0/continuum` (pending merge)\n",
        ),
        (
            "Five theorem packages (`1,203` declarations) are **squash-merged to `main`** in their originating repositories, each anchored at its merged `main` commit. Six additional theorem packages (`1,851` net distinct declarations; `trig-creal-niven-engine` incorporates and supersedes the earlier 416-declaration Pisot-period baseline with zero double-counting) are anchored at their audited **open pull-request heads** (`pull-request-head-pending-merge`) with Layer 2 annotated tags and Layer 3 anchor comments in place. Overall, 78 of 84 entries are published on `main` and 6 are pinned at open pull-request heads.",
            "Five theorem packages (`1,203` declarations) are **squash-merged to `main`** in their originating repositories, each anchored at its merged `main` commit. Eight additional theorem entries (`2,490` net distinct declarations; `trig-creal-niven-engine` incorporates and supersedes the earlier 416-declaration Pisot-period baseline with zero double-counting, and `lattice-isotropy-v120-four-design` + `schur-lattice-creal-upgrade` exclude their read-only `deps/` upstream mirrors) are anchored at their audited **open pull-request heads** (`pull-request-head-pending-merge`) with Layer 2 annotated tags and Layer 3 anchor comments in place. Overall, 78 of 86 entries are published on `main` and 8 are pinned at open pull-request heads.",
        ),
        (
            "| `coxeter-pi-dichotomy-nonade` | [Foundation-0/continuum#33](https://github.com/Foundation-0/continuum/pull/33) | [`0994c4c7fe93b0b28c472fd537c94f9ef9f7736c`](https://github.com/Foundation-0/continuum/commit/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c) | pending (`pull/33/head`) |\n",
            "| `coxeter-pi-dichotomy-nonade` | [Foundation-0/continuum#33](https://github.com/Foundation-0/continuum/pull/33) | [`0994c4c7fe93b0b28c472fd537c94f9ef9f7736c`](https://github.com/Foundation-0/continuum/commit/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c) | pending (`pull/33/head`) |\n"
            f"| `lattice-isotropy-v120-four-design` | [{repo}#{pr_num}]({pr_url}) | [`{sha}`]({commit_url}) | pending (`{origin_ref}`) |\n"
            f"| `schur-lattice-creal-upgrade` | [{repo}#{pr_num}]({pr_url}) | [`{sha}`]({commit_url}) | pending (`{origin_ref}`) |\n",
        ),
        (
            "the six pending packages are pinned at their audited pull-request heads",
            "the eight pending theorem entries are pinned at their audited pull-request heads",
        ),
        (
            "| [`01-pi-base-polytopes-and-lattices`](01-pi-base-polytopes-and-lattices/README.md)<br>**Pi-Base Polytopes and Lattices** | Exact packing, rigidity and access-geometry results for polytopes, contact frameworks and lattice constructions, each pinned to a replayable certificate. | 8 | 458 |",
            "| [`01-pi-base-polytopes-and-lattices`](01-pi-base-polytopes-and-lattices/README.md)<br>**Pi-Base Polytopes and Lattices** | Exact packing, rigidity and access-geometry results for polytopes, contact frameworks and lattice constructions, each pinned to a replayable certificate. | 9 | 907 |",
        ),
        (
            "| [`03-steklov-schur-and-spectral-galois-descent`](03-steklov-schur-and-spectral-galois-descent/README.md)<br>**Steklov-Schur and Spectral Galois Descent** | Steklov and Schur-complement analysis, spectral inertia envelopes, and the algebraic Galois-descent classification of odd-harmonic coupling rings. | 7 | 230 |",
            "| [`03-steklov-schur-and-spectral-galois-descent`](03-steklov-schur-and-spectral-galois-descent/README.md)<br>**Steklov-Schur and Spectral Galois Descent** | Steklov and Schur-complement analysis, spectral inertia envelopes, and the algebraic Galois-descent classification of odd-harmonic coupling rings. | 8 | 420 |",
        ),
        (
            "- [`PROVENANCE_MANIFEST.json`](PROVENANCE_MANIFEST.json) - canonical sorted union of all 84 entries.",
            "- [`PROVENANCE_MANIFEST.json`](PROVENANCE_MANIFEST.json) - canonical sorted union of all 86 entries.",
        ),
        (
            "| `Lean4` | machine-checked by the Lean kernel (33 entries) |",
            "| `Lean4` | machine-checked by the Lean kernel (35 entries) |",
        ),
        (
            "The eleven theorem packages ship their own `LICENSE` inside the package directory",
            "The thirteen indexed theorem entries ship their own `LICENSE` inside their package directories",
        ),
    ]
    for old, new in replacements:
        assert old in readme, f"README replacement target not found: {old[:80]!r}"
        readme = readme.replace(old, new, 1)
    rpath.write_text(readme, encoding="utf-8")

    # 4. Update INDEX.md
    ipath = root / "INDEX.md"
    idx = ipath.read_text(encoding="utf-8")
    idx_repls = [
        (
            "84 verified public entries - 3,054 pure-Init Lean 4.36.0 theorems - 52 originating public repositories.",
            "86 verified public entries - 3,693 pure-Init Lean 4.36.0 theorems - 52 originating public repositories.",
        ),
        (
            "78 of the 84 entries are anchored on their originating repository's `main` branch (including the first five squash-merged theorem packages); the other 6 are pinned at open pull-request heads and marked pending merge.",
            "78 of the 86 entries are anchored on their originating repository's `main` branch (including the first five squash-merged theorem packages); the other 8 are pinned at open pull-request heads and marked pending merge.",
        ),
        (
            "Directory: [`01-pi-base-polytopes-and-lattices`](01-pi-base-polytopes-and-lattices/README.md) - 8 entries, 458 pure-Init Lean 4.36.0 theorems.",
            "Directory: [`01-pi-base-polytopes-and-lattices`](01-pi-base-polytopes-and-lattices/README.md) - 9 entries, 907 pure-Init Lean 4.36.0 theorems.",
        ),
        (
            "Directory: [`03-steklov-schur-and-spectral-galois-descent`](03-steklov-schur-and-spectral-galois-descent/README.md) - 7 entries, 230 pure-Init Lean 4.36.0 theorems.",
            "Directory: [`03-steklov-schur-and-spectral-galois-descent`](03-steklov-schur-and-spectral-galois-descent/README.md) - 8 entries, 420 pure-Init Lean 4.36.0 theorems.",
        ),
        (
            "| [`Foundation-0/continuum`](https://github.com/Foundation-0/continuum) | 16 | 16 |",
            "| [`Foundation-0/continuum`](https://github.com/Foundation-0/continuum) | 18 | 18 |",
        ),
    ]
    for old, new in idx_repls:
        assert old in idx, f"INDEX replacement target not found: {old[:80]!r}"
        idx = idx.replace(old, new, 1)

    chrono_rows = []
    for tnum, e in [("01", e_li), ("03", e_up)]:
        chrono_rows.append(
            f"| `{e['original_published_utc']}` | [{e['title']} (pending merge)]({e['topic_folder']}/README.md#{e['slug']}) "
            f"| [`{tnum}`]({e['topic_folder']}/README.md) | [`{repo}`](https://github.com/{repo}) "
            f"| [`{sha}`]({commit_url}) | [`{e['preservation_tag']}`]({e['preservation_tag_url']}) "
            f"| `{e['novelty_tier']}` | `{e['oracle_type']}` | pending - {origin_ref} |"
        )
    idx_marker = "\n\n## Topical index\n"
    assert idx_marker in idx
    idx = idx.replace(idx_marker, "\n" + "\n".join(chrono_rows) + idx_marker, 1)

    t01_row = (
        f"| `{e_li['original_published_utc']}` | [{e_li['title']} (pending merge)](01-pi-base-polytopes-and-lattices/README.md#{e_li['slug']}) "
        f"| [`{repo}`](https://github.com/{repo}) | [`{sha}`]({commit_url}) "
        f"| [`{e_li['preservation_tag']}`]({e_li['preservation_tag_url']}) | `N1` | `Lean4` |"
    )
    t01_marker = "\n\n### 02 - Continuum Foundations and Constructive Limits\n"
    assert t01_marker in idx
    idx = idx.replace(t01_marker, "\n" + t01_row + t01_marker, 1)

    t03_row = (
        f"| `{e_up['original_published_utc']}` | [{e_up['title']} (pending merge)](03-steklov-schur-and-spectral-galois-descent/README.md#{e_up['slug']}) "
        f"| [`{repo}`](https://github.com/{repo}) | [`{sha}`]({commit_url}) "
        f"| [`{e_up['preservation_tag']}`]({e_up['preservation_tag_url']}) | `N1` | `Lean4` |"
    )
    t03_marker = "\n\n### 04 - Kahler Geometry, Bregman and PT-Krein\n"
    assert t03_marker in idx
    idx = idx.replace(t03_marker, "\n" + t03_row + t03_marker, 1)

    ipath.write_text(idx, encoding="utf-8")

    # 5. Regenerate SHA256SUMS over all tracked files except SHA256SUMS
    tracked = []
    for p in sorted(root.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(root).as_posix()
        if rel.startswith(".git/") or "__pycache__" in rel or rel.endswith(".pyc") or rel == "SHA256SUMS":
            continue
        tracked.append(rel)
    tracked.sort()
    sum_lines = [
        f"{hashlib.sha256((root / rel).read_bytes()).hexdigest()}  {rel}"
        for rel in tracked
    ]
    (root / "SHA256SUMS").write_text("\n".join(sum_lines) + "\n", encoding="utf-8")
    print(f"UPDATED ground0: entries={manifest['entry_count']}, theorems={manifest['theorem_count_total']}, sha256sums={len(sum_lines)}")


if __name__ == "__main__":
    main()
