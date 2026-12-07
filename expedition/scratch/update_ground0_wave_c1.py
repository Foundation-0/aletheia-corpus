#!/usr/bin/env python3
"""Update Foundation-0/ground0 clone for Wave C1 (+467 decls: 86 -> 88 entries, 3,693 -> 4,160 theorems)."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

EXPEDITION = Path.home() / "Projects" / "expedition"
G0 = EXPEDITION / "publish" / "ground0-wave-c1"
CONT = EXPEDITION / "publish" / "continuum-wave-c1"

ORIGIN_REPO = "Foundation-0/continuum"
ORIGIN_SHA = "e3486ec1455e4f202a0cbda199dd8d47241e261a"
ORIGIN_UTC = "2026-12-02T21:41:44Z"
PR_NUM = "36"
PR_URL = f"https://github.com/{ORIGIN_REPO}/pull/{PR_NUM}"
GENERATED_UTC = "2026-12-02T21:44:00Z"


def canonical_json(obj: object) -> str:
    return json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n"


def list_pkg_files(pkg_rel: str) -> list[str]:
    base = CONT / pkg_rel
    files = sorted(
        p.relative_to(CONT).as_posix()
        for p in base.rglob("*")
        if p.is_file()
    )
    if not files:
        raise RuntimeError(f"No files found under {base}")
    return files


def make_entry(
    *,
    slug: str,
    title: str,
    topic_folder: str,
    pkg_rel: str,
    theorem_count: int,
    summary: str,
    verification_summary: str,
    novelty_scope: str,
) -> dict[str, object]:
    kf = list_pkg_files(pkg_rel)
    return {
        "author_date_utc": ORIGIN_UTC,
        "committer_date_utc": ORIGIN_UTC,
        "key_file_permalinks": [
            f"https://github.com/{ORIGIN_REPO}/blob/{ORIGIN_SHA}/{f}" for f in kf
        ],
        "key_files": kf,
        "license": "Apache-2.0",
        "merge_status": "pull-request-head-pending-merge",
        "novelty_scope": novelty_scope,
        "novelty_tier": "N1",
        "oracle_type": "Lean4",
        "origin_commit_sha": ORIGIN_SHA,
        "origin_commit_url": f"https://github.com/{ORIGIN_REPO}/commit/{ORIGIN_SHA}",
        "origin_ref": f"pull/{PR_NUM}/head",
        "origin_repo": ORIGIN_REPO,
        "original_published_utc": ORIGIN_UTC,
        "preservation_label": "preservation-critical",
        "preservation_tag": f"preserve/ground0/{slug}",
        "preservation_tag_url": f"https://github.com/{ORIGIN_REPO}/releases/tag/preserve/ground0/{slug}",
        "pull_request_url": PR_URL,
        "slug": slug,
        "summary": summary,
        "theorem_count": theorem_count,
        "title": title,
        "topic_folder": topic_folder,
        "verification_summary": verification_summary,
    }


def render_topic_section(e: dict[str, object]) -> str:
    kf_lines = "\n".join(
        f"- [`{f}`]({url})"
        for f, url in zip(e["key_files"], e["key_file_permalinks"])
    )
    return (
        f"\n## {e['title']}\n\n"
        f"- **Slug:** `{e['slug']}`\n"
        f"- **Original Published Date & Time (ISO-8601 UTC):** `{e['original_published_utc']}`\n"
        f"- **Author date (UTC):** `{e['author_date_utc']}` &nbsp;|&nbsp; **Committer date (UTC):** `{e['committer_date_utc']}`\n"
        f"- **Originating commit:** [`{e['origin_commit_sha']}`]({e['origin_commit_url']})\n"
        f"- **Preservation tag:** [`{e['preservation_tag']}`]({e['preservation_tag_url']})\n"
        f"- **Preservation label:** `preservation-critical` (`#B60205`)\n"
        f"- **Origin repository:** [`{e['origin_repo']}`](https://github.com/{e['origin_repo']}) (public)\n"
        f"- **Publication state:** pending merge ([`{e['origin_repo']}#{PR_NUM}`]({e['pull_request_url']}), ref `{e['origin_ref']}`)\n"
        f"- **Originating license (SPDX):** `{e['license']}`\n"
        f"- **Novelty tier:** `{e['novelty_tier']}` &nbsp;|&nbsp; **Oracle:** `{e['oracle_type']}` - machine-checked by the Lean kernel\n"
        f"- **Theorems indexed:** {e['theorem_count']}\n\n"
        f"**Discovery.** {e['summary']}\n\n"
        f"**Verification.** {e['verification_summary']}\n\n"
        f"**Law-4 novelty and scope.** {e['novelty_scope']}\n\n"
        f"**Key files at the originating commit.**\n\n"
        f"{kf_lines}\n\n"
        f"---\n"
    )


def replace_once(text: str, old: str, new: str, label: str) -> str:
    cnt = text.count(old)
    if cnt != 1:
        raise RuntimeError(f"{label}: expected 1 match for {old[:80]!r}, found {cnt}")
    return text.replace(old, new)


def main() -> int:
    entry_gl = make_entry(
        slug="gl-gauge-theory",
        title="Pure-Init bilinear GL(d) gauge obstructions, Vandermonde/periodic Hankel rank lower bounds, and Kronecker Fourier-Walsh PMI spectra (315 pure-Init Lean 4.36.0 declarations)",
        topic_folder="05-strassen-tensors-open-systems-and-lumpability",
        pkg_rel="packages/gl-gauge-theory",
        theorem_count=315,
        summary=(
            "Self-contained pure-Init Lean 4.36.0 formalization across four modules "
            "(FieldQ 169, BilinearGLGaugeObstruction 37, HankelRankLowerBound 40, "
            "KroneckerWalshSpectral 69; 315 public declarations including 220 theorems): "
            "constructs OrderedCharZeroField, zero-choice QRat := Quot QFrac.eqv, and "
            "finite-dimensional Mat F m n orthogonal Frobenius invariance; proves exact "
            "GL(d) dual and left readout invariance, symmetric Gram PSD versus indefinite "
            "sign-flip obstruction, diagonal balance collapse to O(d), arbitrary-dimension "
            "unscaled and scaled O(d) Procrustes lower bounds (2||sR - A||_F^2 >= "
            "(sigma_p - sigma_q)^2) lifted to SVD-factored gauges versus zero-error "
            "oblique/whitened quotient recovery, and parametric plus concrete qField "
            "isotropic 1-NN inversion (mKNN mechanism witness) versus readout-pullback "
            "sensitivity separation; proves constructive zero-choice rank-nullity, "
            "factorization dimension lower bound m <= d, Vandermonde/exponential Hankel "
            "lower bounds versus the repeated-node rank <= 1 sharpness boundary, periodic "
            "mod-P character-count lower bounds (P <= d), and nonergodic direct-sum rank "
            "additivity (P=4 + P=8 -> d >= 12); and proves arbitrary-dimension Boolean "
            "Walsh-Hadamard orthogonality/inversion/Parseval, binary-spin factorization, "
            "Kronecker Fourier x Walsh orthogonality/Parseval, combined seasonal x "
            "binary-attribute PMI eigenvector diagonalization, and concrete Fourier_4 x "
            "Walsh_d eigenbasis instantiation, paired with a zero-float exact-Fraction "
            "Python verifier and 27-control tamper suite."
        ),
        verification_summary=(
            "Lean 4.36.0 pure Init (lean/lake-manifest.json packages: [], zero external "
            "requires, zero Mathlib); isolated temporary-directory lake build RC=0 (0 errors, "
            "0 warnings). lean/VerifyAxioms.lean runs a live 1-to-1 #print axioms sweep "
            "across all 315 public declarations (185 axiom-free, 23 [propext], 1 [Quot.sound], "
            "106 [propext, Quot.sound]; 0 Classical.choice, 0 sorryAx, 0 compiler-trust axioms) "
            "plus full compiled-environment Lean.collectAxioms audit (657/657 constants, "
            "0 unaudited, 0 forbidden). verify_gl_gauge.py --standalone --check --test passes "
            "byte-identically across python3 -I -B, -I -O -B, and -I -B -W error (4/4 exact-Q "
            "scientific oracles, 27/27 negative/tamper controls, 0 floats, 0 bare asserts). "
            "Pinned at open pull-request head Foundation-0/continuum#36 "
            "(e3486ec1455e4f202a0cbda199dd8d47241e261a); pending merge."
        ),
        novelty_scope=(
            "Tier N1 under Law 4 (honest novelty and mechanism-first prior art). Bilinear "
            "GL(d) representation symmetry, binary-spin factorization, and combined seasonal x "
            "binary-attribute PMI spectral diagonalization (Karkada, Korchinski, Nava, Wyart "
            "& Bahri 2026, arXiv:2602.15029v3), periodic character-count feature manifolds "
            "(Michaud, Ray, Chaudhari & Shai 2026), nonergodic predictive-state direct sums "
            "(Ray, Riechers & Shai 2026), Plato's Key Procrustes/mKNN geometry (Cheng, Liu, "
            "Yau & Re 2026), Orthogonal Procrustes (Schonemann 1966), and classical "
            "Vandermonde/Hankel/Walsh-Hadamard/Fourier algebra are credited prior art. "
            "Honest boundaries: all formal proofs are finite-dimensional and algebraic over "
            "OrderedCharZeroField / constructive QRat (SVD factors are hypotheses where used "
            "in the Procrustes lift; no real-analysis spectral theorem or empirical LLM "
            "benchmark claim is made inside this formal package); FieldQ.lean is self-contained "
            "under namespace GLGaugeTheory with zero full-name collisions against sibling "
            "packages. No N2 claim is made."
        ),
    )

    entry_wq = make_entry(
        slug="sm86-workqueue-verifier",
        title="Pure-Init persistent GPU work-queue safety, bounded EF epoch-drain liveness, 6/6 reachable protocol mutations, and Ampere sm_86 static SASS/PTX auditor (152 pure-Init Lean 4.36.0 declarations)",
        topic_folder="08-inference-kernels-and-silicon-architectures",
        pkg_rel="packages/sm86-workqueue-verifier",
        theorem_count=152,
        summary=(
            "Self-contained pure-Init Lean 4.36.0 concurrency library (S262WorkQueue: "
            "Model 51, Invariants 34, FiniteExhaustive 33, Mutations 34; 152 public "
            "declarations) paired with a zero-dependency Ampere sm_86 static SASS/PTX auditor "
            "(sm_86_sass_audit.py, 23 R5 controls): formalizes a lock-free persistent GPU "
            "work-queue and last-arriver epoch-drain protocol with relational Step and "
            "computable step? equivalence (step?_iff_Step); proves parametric universal safety "
            "for all capacities T >= 1 and workers W >= 1 (conservation, no-double-claim, "
            "epoch monotonicity, drain safety, last-arriver uniqueness, deadlock freedom, "
            "1-step CTA claim/finish enabledness, and bounded existential EF epoch drain within "
            "3T + 1 steps via workMeasure s <= 3 * s.capacity); verifies 6 exhaustive finite-state "
            "BFS suites via pure kernel decide (zero native_decide); proves 6/6 broken/deadlock "
            "protocol mutations (missing GPU atomic, missing release fence, premature epoch drain, "
            "unbounded ticket claims, ABA epoch reset, predicated-barrier deadlock) both "
            "reachable from initState and caught by safety/deadlock counterexamples; and pairs "
            "with a static Ampere sm_86 SASS/PTX auditor closing strong GPU-scope atomics/MMA, "
            "LDL/STL spill and 4-bank GPR conflict, dual-issue/predicated-barrier, and orthogonal "
            "cache-hint blind spots plus an exact-Fraction multi-metric Pareto gate."
        ),
        verification_summary=(
            "Lean 4.36.0 pure Init (lean/lake-manifest.json packages: [], zero external "
            "requires, zero Mathlib); isolated temporary-directory lake build RC=0 (0 errors, "
            "0 warnings). lean/VerifyAxioms.lean executes a live 1-to-1 #print axioms sweep "
            "across all 152 public declarations (31 axiom-free, 91 [propext], 30 [propext, "
            "Quot.sound]; 0 Classical.choice, 0 sorryAx, 0 compiler-trust axioms) plus full "
            "compiled-environment Lean.collectAxioms audit (423/423 constants, 0 forbidden). "
            "sm_86_sass_audit.py --check --test passes byte-identically across python3 -I -B, "
            "-I -O -B, and -I -B -W error (23/23 R5 controls, O_NOFOLLOW ancestor-walked I/O, "
            "strict JSON, 6/6 broken mutations caught and proved reachable). Pinned at open "
            "pull-request head Foundation-0/continuum#36 "
            "(e3486ec1455e4f202a0cbda199dd8d47241e261a); pending merge."
        ),
        novelty_scope=(
            "Tier N1 under Law 4 (honest novelty and mechanism-first prior art). Lock-free "
            "GPU-scope persistent work-queue atomics, streaming cache hints, multi-metric "
            "Pareto governance, and static SASS auditing (dgx-station-autoresearch, "
            "sm103_static_audit.ts), TLA+ mutation-testing methodology (everystate), and "
            "prior GPU kernel verification tools (GPUVerify, Faial, Coq PTX semantics, Lean 4 "
            "GPU DSLs) are credited prior art. Honest boundaries: all claims are strictly "
            "static (Ampere sm_86 SASS/PTX analysis anchored to offline ptxas V13.4.92 / "
            "cuobjdump reference syntax) and mathematical (pure-Init Lean 4.36.0 transition "
            "system); no live GPU silicon speedup or NVML energy measurement is claimed; "
            "parametric liveness establishes 1-step claim/finish enabledness and bounded "
            "existential EF epoch drain within 3T + 1 steps rather than fair-scheduled "
            "per-CTA starvation freedom under an adversarial scheduler; headerless PTX snippets "
            "without .version/.entry headers are a documented non-blocking parser edge. No N2 "
            "claim is made."
        ),
    )

    new_entries = [entry_gl, entry_wq]

    # 1. Update per-topic PROVENANCE.json and README.md
    for entry in new_entries:
        folder = str(entry["topic_folder"])
        pjson_path = G0 / folder / "PROVENANCE.json"
        pdata = json.loads(pjson_path.read_text(encoding="utf-8"))
        pdata["entries"].append(entry)
        pdata["entries"].sort(key=lambda x: (x["original_published_utc"], x["slug"]))
        pdata["entry_count"] = len(pdata["entries"])
        pdata["theorem_count_total"] = sum(x.get("theorem_count") or 0 for x in pdata["entries"])
        pjson_path.write_text(canonical_json(pdata), encoding="utf-8")

        readme_path = G0 / folder / "README.md"
        rtxt = readme_path.read_text(encoding="utf-8")
        if folder == "05-strassen-tensors-open-systems-and-lumpability":
            rtxt = replace_once(rtxt, "6 verified public entries.", "7 verified public entries.", "t05 count")
            rtxt = replace_once(
                rtxt,
                "**Pure-Init Lean 4.36.0 theorems in this topic: 695.**",
                "**Pure-Init Lean 4.36.0 theorems in this topic: 1,010.**",
                "t05 thm total",
            )
            rtxt = replace_once(
                rtxt,
                "| 6 | [Pure-Init neural DAG cumulant sign laws, bilinear gated curl and gauge obstructions (191 pure-Init Lean 4.36.0 declarations)](#transverse-dag-smooth-theory) (pending merge) | `2026-12-02T16:09:06Z` | `N1` | `Lean4` |",
                "| 6 | [Pure-Init neural DAG cumulant sign laws, bilinear gated curl and gauge obstructions (191 pure-Init Lean 4.36.0 declarations)](#transverse-dag-smooth-theory) (pending merge) | `2026-12-02T16:09:06Z` | `N1` | `Lean4` |\n"
                f"| 7 | [{entry['title']}](#{entry['slug']}) (pending merge) | `{ORIGIN_UTC}` | `N1` | `Lean4` |",
                "t05 table",
            )
            rtxt = replace_once(
                rtxt,
                "\n---\nMachine-readable metadata for every entry above: [`PROVENANCE.json`](PROVENANCE.json).",
                "\n---\n" + render_topic_section(entry) + "Machine-readable metadata for every entry above: [`PROVENANCE.json`](PROVENANCE.json).",
                "t05 body",
            )
        elif folder == "08-inference-kernels-and-silicon-architectures":
            rtxt = replace_once(rtxt, "11 verified public entries.", "12 verified public entries.", "t08 count")
            rtxt = replace_once(
                rtxt,
                "Every result below is published in its own originating public repository. Ground Zero stores no copy of the research; it records the exact commit that first published it and the preservation tag that pins that commit permanently.\n\n## Contents",
                "Every result below is published in its own originating public repository. Ground Zero stores no copy of the research; it records the exact commit that first published it and the preservation tag that pins that commit permanently.\n\n**Pure-Init Lean 4.36.0 theorems in this topic: 152.**\n\n## Contents",
                "t08 thm total",
            )
            rtxt = replace_once(
                rtxt,
                "| 11 | [Moissanite Labs stack reproducibility manifest and DAG planner](#silistack-reproducibility-dag) | `2026-11-28T12:00:46Z` | `N1` | `methodology` |",
                "| 11 | [Moissanite Labs stack reproducibility manifest and DAG planner](#silistack-reproducibility-dag) | `2026-11-28T12:00:46Z` | `N1` | `methodology` |\n"
                f"| 12 | [{entry['title']}](#{entry['slug']}) (pending merge) | `{ORIGIN_UTC}` | `N1` | `Lean4` |",
                "t08 table",
            )
            rtxt = replace_once(
                rtxt,
                "\n---\n\n\nMachine-readable metadata for every entry above: [`PROVENANCE.json`](PROVENANCE.json).",
                "\n---\n" + render_topic_section(entry) + "\nMachine-readable metadata for every entry above: [`PROVENANCE.json`](PROVENANCE.json).",
                "t08 body",
            )
        readme_path.write_text(rtxt, encoding="utf-8")

    # 2. Update PROVENANCE_MANIFEST.json
    mpath = G0 / "PROVENANCE_MANIFEST.json"
    mdata = json.loads(mpath.read_text(encoding="utf-8"))
    mdata["generated_at_utc"] = GENERATED_UTC
    mdata["entries"].extend(new_entries)
    mdata["entries"].sort(key=lambda x: (x["topic_folder"], x["original_published_utc"], x["slug"]))
    mdata["entry_count"] = len(mdata["entries"])
    mdata["theorem_count_total"] = sum(x.get("theorem_count") or 0 for x in mdata["entries"])

    tiers: dict[str, int] = {}
    oracles: dict[str, int] = {}
    for x in mdata["entries"]:
        tiers[x["novelty_tier"]] = tiers.get(x["novelty_tier"], 0) + 1
        oracles[x["oracle_type"]] = oracles.get(x["oracle_type"], 0) + 1
    mdata["novelty_tier_counts"] = tiers
    mdata["oracle_type_counts"] = oracles

    for t in mdata["topics"]:
        f = t["folder"]
        te = [x for x in mdata["entries"] if x["topic_folder"] == f]
        t["entry_count"] = len(te)
        t["theorem_count"] = sum(x.get("theorem_count") or 0 for x in te)

    mpath.write_text(canonical_json(mdata), encoding="utf-8")

    # 3. Update root README.md
    rpath = G0 / "README.md"
    rtxt = rpath.read_text(encoding="utf-8")
    rtxt = replace_once(rtxt, "| Verified public breakthroughs indexed | **86** |", "| Verified public breakthroughs indexed | **88** |", "rm entries")
    rtxt = replace_once(rtxt, "| Pure-Init Lean 4.36.0 theorems indexed | **3,693** |", "| Pure-Init Lean 4.36.0 theorems indexed | **4,160** |", "rm theorems")
    rtxt = replace_once(rtxt, "| Annotated preservation tags | 86 |", "| Annotated preservation tags | 88 |", "rm tags")
    rtxt = replace_once(rtxt, "| Novelty tiers | `N1` x 73, `N2` x 13 |", "| Novelty tiers | `N1` x 75, `N2` x 13 |", "rm tiers")
    rtxt = replace_once(
        rtxt,
        "The 3,693 indexed declarations are kernel-checked in Lean 4.36.0 with **no Mathlib and no external Lake packages**: every declaration depends on at most `[propext, Quot.sound]`, with zero `sorryAx` and zero `Classical.choice`. They are distributed across thirteen entries:",
        "The 4,160 indexed declarations are kernel-checked in Lean 4.36.0 with **no Mathlib and no external Lake packages**: every declaration depends on at most `[propext, Quot.sound]`, with zero `sorryAx` and zero `Classical.choice`. They are distributed across fifteen entries:",
        "rm intro",
    )
    rtxt = replace_once(
        rtxt,
        "- **255** - [`coxeter-pi-dichotomy-nonade`](01-pi-base-polytopes-and-lattices/README.md) in `Foundation-0/continuum` (pending merge)",
        "- **255** - [`coxeter-pi-dichotomy-nonade`](01-pi-base-polytopes-and-lattices/README.md) in `Foundation-0/continuum` (pending merge)\n"
        "- **315** - [`gl-gauge-theory`](05-strassen-tensors-open-systems-and-lumpability/README.md) in `Foundation-0/continuum` (pending merge)",
        "rm bullet gl",
    )
    rtxt = replace_once(
        rtxt,
        "- **31** - [`series-parallel-resistance-lean`](06-combinatorics-quotient-lp-and-formal-mathematics/README.md) in `Foundation-0/math0` (pending merge)",
        "- **31** - [`series-parallel-resistance-lean`](06-combinatorics-quotient-lp-and-formal-mathematics/README.md) in `Foundation-0/math0` (pending merge)\n"
        "- **152** - [`sm86-workqueue-verifier`](08-inference-kernels-and-silicon-architectures/README.md) in `Foundation-0/continuum` (pending merge)",
        "rm bullet wq",
    )
    rtxt = replace_once(
        rtxt,
        "Five theorem packages (`1,203` declarations) are **squash-merged to `main`** in their originating repositories, each anchored at its merged `main` commit. Eight additional theorem entries (`2,490` net distinct declarations; `trig-creal-niven-engine` incorporates and supersedes the earlier 416-declaration Pisot-period baseline with zero double-counting, and `lattice-isotropy-v120-four-design` + `schur-lattice-creal-upgrade` exclude their read-only `deps/` upstream mirrors) are anchored at their audited **open pull-request heads** (`pull-request-head-pending-merge`) with Layer 2 annotated tags and Layer 3 anchor comments in place. Overall, 78 of 86 entries are published on `main` and 8 are pinned at open pull-request heads.",
        "Five theorem packages (`1,203` declarations) are **squash-merged to `main`** in their originating repositories, each anchored at its merged `main` commit. Ten additional theorem entries (`2,957` net distinct declarations; `trig-creal-niven-engine` incorporates and supersedes the earlier 416-declaration Pisot-period baseline with zero double-counting, and `lattice-isotropy-v120-four-design` + `schur-lattice-creal-upgrade` exclude their read-only `deps/` upstream mirrors) are anchored at their audited **open pull-request heads** (`pull-request-head-pending-merge`) with Layer 2 annotated tags and Layer 3 anchor comments in place. Overall, 78 of 88 entries are published on `main` and 10 are pinned at open pull-request heads.",
        "rm state para",
    )
    rtxt = replace_once(
        rtxt,
        "| `coxeter-pi-dichotomy-nonade` | [Foundation-0/continuum#33](https://github.com/Foundation-0/continuum/pull/33) | [`0994c4c7fe93b0b28c472fd537c94f9ef9f7736c`](https://github.com/Foundation-0/continuum/commit/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c) | pending (`pull/33/head`) |",
        "| `coxeter-pi-dichotomy-nonade` | [Foundation-0/continuum#33](https://github.com/Foundation-0/continuum/pull/33) | [`0994c4c7fe93b0b28c472fd537c94f9ef9f7736c`](https://github.com/Foundation-0/continuum/commit/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c) | pending (`pull/33/head`) |\n"
        f"| `gl-gauge-theory` | [Foundation-0/continuum#{PR_NUM}]({PR_URL}) | [`{ORIGIN_SHA}`](https://github.com/{ORIGIN_REPO}/commit/{ORIGIN_SHA}) | pending (`pull/{PR_NUM}/head`) |",
        "rm table gl",
    )
    rtxt = replace_once(
        rtxt,
        "| `series-parallel-resistance-lean` | [Foundation-0/math0#76](https://github.com/Foundation-0/math0/pull/76) | [`4b6a0cca23e8a88b92fae69f5203f6d035671904`](https://github.com/Foundation-0/math0/commit/4b6a0cca23e8a88b92fae69f5203f6d035671904) | pending (`pull/76/head`) |",
        "| `series-parallel-resistance-lean` | [Foundation-0/math0#76](https://github.com/Foundation-0/math0/pull/76) | [`4b6a0cca23e8a88b92fae69f5203f6d035671904`](https://github.com/Foundation-0/math0/commit/4b6a0cca23e8a88b92fae69f5203f6d035671904) | pending (`pull/76/head`) |\n"
        f"| `sm86-workqueue-verifier` | [Foundation-0/continuum#{PR_NUM}]({PR_URL}) | [`{ORIGIN_SHA}`](https://github.com/{ORIGIN_REPO}/commit/{ORIGIN_SHA}) | pending (`pull/{PR_NUM}/head`) |",
        "rm table wq",
    )
    rtxt = replace_once(
        rtxt,
        "the eight pending theorem entries are pinned at their audited pull-request heads",
        "the ten pending theorem entries are pinned at their audited pull-request heads",
        "rm 10 pending",
    )
    rtxt = replace_once(
        rtxt,
        "| [`05-strassen-tensors-open-systems-and-lumpability`](05-strassen-tensors-open-systems-and-lumpability/README.md)<br>**Strassen Tensors, Open Systems and Lumpability** | Tensor and asymptotic-spectrum certificates, open-system and lumpability obstructions, recurrent loop dynamics, and exact weight-space invariants. | 6 | 695 |",
        "| [`05-strassen-tensors-open-systems-and-lumpability`](05-strassen-tensors-open-systems-and-lumpability/README.md)<br>**Strassen Tensors, Open Systems and Lumpability** | Tensor and asymptotic-spectrum certificates, open-system and lumpability obstructions, recurrent loop dynamics, and exact weight-space invariants. | 7 | 1,010 |",
        "rm topic05",
    )
    rtxt = replace_once(
        rtxt,
        "| [`08-inference-kernels-and-silicon-architectures`](08-inference-kernels-and-silicon-architectures/README.md)<br>**Inference Kernels and Silicon Architectures** | Measured inference kernels, quantized model releases, verified compilers and the silicon and telemetry constraints that bound them. | 11 | - |",
        "| [`08-inference-kernels-and-silicon-architectures`](08-inference-kernels-and-silicon-architectures/README.md)<br>**Inference Kernels and Silicon Architectures** | Measured inference kernels, quantized model releases, verified compilers and the silicon and telemetry constraints that bound them. | 12 | 152 |",
        "rm topic08",
    )
    rtxt = replace_once(
        rtxt,
        "- [`PROVENANCE_MANIFEST.json`](PROVENANCE_MANIFEST.json) - canonical sorted union of all 86 entries.",
        "- [`PROVENANCE_MANIFEST.json`](PROVENANCE_MANIFEST.json) - canonical sorted union of all 88 entries.",
        "rm manifest 88",
    )
    rtxt = replace_once(
        rtxt,
        "| `Lean4` | machine-checked by the Lean kernel (35 entries) |",
        "| `Lean4` | machine-checked by the Lean kernel (37 entries) |",
        "rm lean4 37",
    )
    rtxt = replace_once(
        rtxt,
        "The thirteen indexed theorem entries ship their own `LICENSE` inside their package directories",
        "The fifteen indexed theorem entries ship their own `LICENSE` inside their package directories",
        "rm fifteen",
    )
    rpath.write_text(rtxt, encoding="utf-8")

    # 4. Update INDEX.md
    ipath = G0 / "INDEX.md"
    itxt = ipath.read_text(encoding="utf-8")
    itxt = replace_once(
        itxt,
        "86 verified public entries - 3,693 pure-Init Lean 4.36.0 theorems - 52 originating public repositories.",
        "88 verified public entries - 4,160 pure-Init Lean 4.36.0 theorems - 52 originating public repositories.",
        "idx header",
    )
    itxt = replace_once(
        itxt,
        "78 of the 86 entries are anchored on their originating repository's `main` branch (including the first five squash-merged theorem packages); the other 8 are pinned at open pull-request heads and marked pending merge.",
        "78 of the 88 entries are anchored on their originating repository's `main` branch (including the first five squash-merged theorem packages); the other 10 are pinned at open pull-request heads and marked pending merge.",
        "idx state",
    )

    def idx_chrono_row(e: dict[str, object], tnum: str) -> str:
        return (
            f"| `{e['original_published_utc']}` | [{e['title']} (pending merge)]({e['topic_folder']}/README.md#{e['slug']}) | "
            f"[`{tnum}`]({e['topic_folder']}/README.md) | [`{ORIGIN_REPO}`](https://github.com/{ORIGIN_REPO}) | "
            f"[`{ORIGIN_SHA}`]({e['origin_commit_url']}) | [`{e['preservation_tag']}`]({e['preservation_tag_url']}) | "
            f"`N1` | `Lean4` | pending - pull/{PR_NUM}/head |"
        )

    def idx_topical_row(e: dict[str, object]) -> str:
        return (
            f"| `{e['original_published_utc']}` | [{e['title']} (pending merge)]({e['topic_folder']}/README.md#{e['slug']}) | "
            f"[`{ORIGIN_REPO}`](https://github.com/{ORIGIN_REPO}) | "
            f"[`{ORIGIN_SHA}`]({e['origin_commit_url']}) | [`{e['preservation_tag']}`]({e['preservation_tag_url']}) | "
            f"`N1` | `Lean4` |"
        )

    # Append to chronological index (after schur-lattice-creal-upgrade)
    lines = itxt.splitlines()
    new_lines = []
    chrono_done = False
    t05_row_done = False
    t08_row_done = False
    for ln in lines:
        new_lines.append(ln)
        if (not chrono_done) and "schur-lattice-creal-upgrade" in ln and "| pending - pull/35/head |" in ln:
            new_lines.append(idx_chrono_row(entry_gl, "05"))
            new_lines.append(idx_chrono_row(entry_wq, "08"))
            chrono_done = True
        elif (not t05_row_done) and "transverse-dag-smooth-theory" in ln and "| pending - pull/33/head |" not in ln:
            new_lines.append(idx_topical_row(entry_gl))
            t05_row_done = True
        elif (not t08_row_done) and "silistack-reproducibility-dag" in ln and "08-inference-kernels-and-silicon-architectures/README.md#silistack-reproducibility-dag" in ln and "| on main |" not in ln:
            new_lines.append(idx_topical_row(entry_wq))
            t08_row_done = True
    if not (chrono_done and t05_row_done and t08_row_done):
        raise RuntimeError(f"INDEX insertion failed: chrono={chrono_done} t05={t05_row_done} t08={t08_row_done}")
    itxt = "\n".join(new_lines) + "\n"

    itxt = replace_once(
        itxt,
        "Directory: [`05-strassen-tensors-open-systems-and-lumpability`](05-strassen-tensors-open-systems-and-lumpability/README.md) - 6 entries, 695 pure-Init Lean 4.36.0 theorems.",
        "Directory: [`05-strassen-tensors-open-systems-and-lumpability`](05-strassen-tensors-open-systems-and-lumpability/README.md) - 7 entries, 1,010 pure-Init Lean 4.36.0 theorems.",
        "idx t05 dir",
    )
    itxt = replace_once(
        itxt,
        "Directory: [`08-inference-kernels-and-silicon-architectures`](08-inference-kernels-and-silicon-architectures/README.md) - 11 entries.",
        "Directory: [`08-inference-kernels-and-silicon-architectures`](08-inference-kernels-and-silicon-architectures/README.md) - 12 entries, 152 pure-Init Lean 4.36.0 theorems.",
        "idx t08 dir",
    )
    itxt = replace_once(
        itxt,
        "| [`Foundation-0/continuum`](https://github.com/Foundation-0/continuum) | 18 | 18 |",
        "| [`Foundation-0/continuum`](https://github.com/Foundation-0/continuum) | 20 | 20 |",
        "idx repo continuum",
    )
    ipath.write_text(itxt, encoding="utf-8")

    # 5. Regenerate SHA256SUMS cleanly
    tracked = sorted(
        p.relative_to(G0).as_posix()
        for p in G0.rglob("*")
        if p.is_file()
        and not p.relative_to(G0).as_posix().startswith(".git/")
        and "__pycache__" not in p.relative_to(G0).as_posix()
        and not p.name.endswith(".pyc")
        and p.relative_to(G0).as_posix() != "SHA256SUMS"
    )
    sum_lines = []
    for rel in tracked:
        digest = hashlib.sha256((G0 / rel).read_bytes()).hexdigest()
        sum_lines.append(f"{digest}  {rel}")
    (G0 / "SHA256SUMS").write_text("\n".join(sum_lines) + "\n", encoding="utf-8")
    print(f"Updated ground0 Wave C1: {len(mdata['entries'])} entries, {mdata['theorem_count_total']} theorems, {len(tracked)} SHA256SUMS rows")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
