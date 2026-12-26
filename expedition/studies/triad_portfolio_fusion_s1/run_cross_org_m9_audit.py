"""
Cross-Org Verge M9 + M3 Live Lean 4.36.0 Proof-DAG Unification & Duplicate-Lemma Auditor (LPI-26).

Runs `verge.lean_axiom_auditor.audit_lean_library` sequentially (`LEAN_NUM_THREADS=1`) across
Pure-Init Lean 4.36.0 cores spanning Foundation-0 and Moissanite-Labs without mutating any target
repository (packages without prebuilt .oleans are built inside an isolated TemporaryDirectory).
Zero floats, zero bare asserts, zero host-path leakage in emitted JSON.
"""

from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import sys
import tempfile


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def frac_str(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}"


def frac_decimal(q: Fraction, places: int = 3) -> str:
    q = Fraction(q)
    neg = q < 0
    q = abs(q)
    scale = 10**places
    scaled = q * scale
    whole, rem = divmod(scaled.numerator, scaled.denominator)
    if 2 * rem >= scaled.denominator:
        whole += 1
    ip, fp = divmod(whole, scale)
    sign = "-" if neg and (ip > 0 or fp > 0) else ""
    return f"{sign}{ip}.{fp:0{places}d}"


def normalize_lemma_stem(full_name: str) -> str:
    """Extract canonical bare theorem name after namespace/private prefixes."""
    parts = [p for p in full_name.split(".") if p and p != "_private"]
    stem = parts[-1] if parts else full_name
    return stem


PRIMITIVE_FAMILIES: list[tuple[str, str, re.Pattern[str]]] = [
    (
        "int_ring_comm_assoc_distrib",
        "Zero-axiom Int ring commutativity / associativity / distributivity / sub-add-neg",
        re.compile(
            r"(^|_)(z?(add|mul)_(comm|assoc|zero|one|left_comm|right_comm|neg|sub)"
            r"|z?(left|right)_distrib|z?sub_eq_add_neg|z?neg_(neg|add|mul|zero)"
            r"|int_(add|mul|sub|neg)_[a-z_]+|mul_add|add_mul|sub_add|add_sub)$",
            re.IGNORECASE,
        ),
    ),
    (
        "eq_congr_trans_chain",
        "Constructive Eq.trans / Eq.symm / congrArg / rewrite combinators",
        re.compile(r"(^|_)(eq_(trans|symm|refl)|congr|rw_[a-z_]+|trans_eq)$", re.IGNORECASE),
    ),
    (
        "sq_sum_nonneg_order",
        "Integer square non-negativity, Cauchy-Schwarz, AM-GM & order monotonicity",
        re.compile(
            r"(sq_nonneg|square_nonneg|sum_sq_nonneg|nonneg|cauchy|am_gm|le_trans|lt_of|pos_mul|mul_nonneg|abs_)",
            re.IGNORECASE,
        ),
    ),
    (
        "exact_rational_q_arith",
        "Exact rational Q (num/den) arithmetic, cross-multiplication & positivity",
        re.compile(r"(^q_|_q_|rat_|cross_mul|frac_|denom_pos|qadd|qmul|qsub|qle|qeq)", re.IGNORECASE),
    ),
    (
        "matrix_vec_dot_norm",
        "Small-dim integer vector/matrix dot product, norm^2, determinant & transpose",
        re.compile(r"(dot_|norm_?sq|mat2|mat3|vec2|vec3|vec4|det_|trace_|transpose|gram|quad_form)", re.IGNORECASE),
    ),
    (
        "schur_wishart_cayley_gauge",
        "Schur complement, Wishart ridge, Cayley/orthogonal/sphere gauge invariants",
        re.compile(r"(schur|wishart|cayley|mobius|orth|unitary|sphere|gauge|rope|kbias|commutator)", re.IGNORECASE),
    ),
    (
        "farkas_positivity_lumpability",
        "Farkas exclusion, Hankel/Stieltjes positivity & Markov/RG lumpability telescopes",
        re.compile(r"(farkas|hankel|stieltjes|positivity|lump|telescope|contraction|banach|monotone)", re.IGNORECASE),
    ),
    (
        "bitpack_quant_ternary_bf16",
        "Bit-packing, ternary/lattice quantization, Sterbenz/BF16 & LUT safety bounds",
        re.compile(r"(ternary|trit|bf16|sterbenz|bitpack|quant|pack|unpack|lut|spill|feistel)", re.IGNORECASE),
    ),
]


def classify_primitive_family(stem: str) -> str:
    for fam_id, _desc, pat in PRIMITIVE_FAMILIES:
        if pat.search(stem):
            return fam_id
    return "domain_specific"


def scan_source_decls(pkg_dir: Path) -> dict[str, int]:
    """Count helper def/structure/theorem boilerplate lines across .lean sources (excluding .lake)."""
    lean_files = sorted(
        f for f in pkg_dir.rglob("*.lean") if ".lake" not in f.parts and f.name != "VerifyAxioms.lean"
    )
    total_lines = 0
    def_count = 0
    thm_count = 0
    for f in lean_files:
        txt = f.read_text(encoding="utf-8", errors="replace")
        lines = txt.splitlines()
        total_lines += len(lines)
        for line in lines:
            s = line.strip()
            if re.match(r"^(private\s+|protected\s+)?(theorem|lemma)\s+", s):
                thm_count += 1
            elif re.match(r"^(private\s+|protected\s+)?(def|abbrev|structure|inductive)\s+", s):
                def_count += 1
    return {
        "lean_files": len(lean_files),
        "total_lines": total_lines,
        "source_decls_def_struct": def_count,
        "source_decls_thm": thm_count,
    }


def main() -> int:
    home = Path.home()
    projects = home / "Projects"
    verge_root = projects / "verge"
    sys.path.insert(0, str(verge_root))

    from verge.lean_axiom_auditor import audit_lean_library  # type: ignore

    targets: list[dict[str, object]] = [
        # Foundation-0 cores
        {
            "org": "Foundation-0",
            "repo": "Foundation-0/verge",
            "package": "lean",
            "module": "VergeCore",
            "path": projects / "verge" / "lean",
            "prebuilt": True,
        },
        {
            "org": "Foundation-0",
            "repo": "Foundation-0/math0",
            "package": "studies/physics-positivity-lumpability (PR #85)",
            "module": "PhysicsPositivityLumpability",
            "path": projects / "math0-physics-fold" / "studies" / "physics-positivity-lumpability",
            "prebuilt": False,
        },
        {
            "org": "Foundation-0",
            "repo": "Foundation-0/math0",
            "package": "packages/geodesic-interp-operators-lean (PR #84)",
            "module": "GeodesicInterp",
            "path": projects / "math0-physics-fold" / "packages" / "geodesic-interp-operators-lean",
            "prebuilt": False,
        },
        {
            "org": "Foundation-0",
            "repo": "Foundation-0/math0",
            "package": "packages/continuum-wave-algebra-lean (PR #83)",
            "module": "ContinuumWaveAlgebra",
            "path": projects / "math0-physics-fold" / "packages" / "continuum-wave-algebra-lean",
            "prebuilt": False,
        },
        {
            "org": "Foundation-0",
            "repo": "Foundation-0/math0",
            "package": "packages/gauge-sterbenz-frobenius-lean (PR #82)",
            "module": "GaugeSterbenzFrobenius",
            "path": projects / "math0-physics-fold" / "packages" / "gauge-sterbenz-frobenius-lean",
            "prebuilt": False,
        },
        {
            "org": "Foundation-0",
            "repo": "Foundation-0/incentre-lattices",
            "package": "studies/brocot-unimodular-lattices",
            "module": "BrocotUnimodularLattices",
            "path": projects / "incentre-lattices" / "studies" / "brocot-unimodular-lattices",
            "prebuilt": False,
        },
        {
            "org": "Foundation-0",
            "repo": "Foundation-0/bayt-al-hikma",
            "package": "studies/horology-operators-v1/lean",
            "module": "HorologyOperators",
            "path": projects / "bayt-al-hikma" / "studies" / "horology-operators-v1" / "lean",
            "prebuilt": False,
        },
        {
            "org": "Foundation-0",
            "repo": "Foundation-0/continuum",
            "package": "packages/schur-steklov-galois",
            "module": "SchurSteklov",
            "path": projects / "continuum" / "packages" / "schur-steklov-galois",
            "prebuilt": False,
        },
        {
            "org": "Foundation-0",
            "repo": "Foundation-0/aletheia",
            "package": "studies/aletheia_sop27_formal",
            "module": "Sop27RecursiveWhyGate",
            "path": projects / "expedition" / "studies" / "aletheia_sop27_formal",
            "prebuilt": True,
        },
        {
            "org": "Foundation-0",
            "repo": "Foundation-0/aletheia-frontier-specs",
            "package": "lean (Packed24Ternary)",
            "module": "Packed24Ternary",
            "path": projects / "expedition" / "repos" / "aletheia-frontier-specs" / "lean",
            "prebuilt": False,
        },
        # Moissanite-Labs cores
        {
            "org": "Moissanite-Labs",
            "repo": "Moissanite-Labs/hone",
            "package": "lean",
            "module": "HoneCore",
            "path": projects / "hone-prereg" / "lean",
            "prebuilt": True,
        },
        {
            "org": "Moissanite-Labs",
            "repo": "Moissanite-Labs/pc-wsc",
            "package": "studies/pc-wsc-v1/lean",
            "module": "PCWSCCompositionCert",
            "path": projects / "pc-wsc" / "studies" / "pc-wsc-v1" / "lean",
            "prebuilt": False,
        },
        {
            "org": "Moissanite-Labs",
            "repo": "Moissanite-Labs/holoemit",
            "package": "lean",
            "module": "HoloEmit",
            "path": projects / "holoemit" / "lean",
            "prebuilt": False,
        },
        {
            "org": "Moissanite-Labs",
            "repo": "Moissanite-Labs/silikernels",
            "package": "lean",
            "module": "ProximityBarrierSilicon",
            "path": projects / "silikernels" / "lean",
            "prebuilt": False,
        },
        {
            "org": "Moissanite-Labs",
            "repo": "Moissanite-Labs/transverse-interp",
            "package": "gl-gauge-theory/lean",
            "module": "GLGaugeTheory",
            "path": projects / "transverse-interp" / "gl-gauge-theory" / "lean",
            "prebuilt": False,
        },
        {
            "org": "Moissanite-Labs",
            "repo": "Moissanite-Labs/siliquant",
            "package": "studies/feistel-had163-rho-star",
            "module": "ChantlessFeistelCert",
            "path": projects / "siliquant" / "studies" / "feistel-had163-rho-star",
            "prebuilt": False,
        },
    ]

    os.environ["LEAN_NUM_THREADS"] = "1"
    results: list[dict[str, object]] = []
    stem_to_cores: dict[str, set[str]] = defaultdict(set)
    stem_to_repos: dict[str, set[str]] = defaultdict(set)
    stem_to_examples: dict[str, list[str]] = defaultdict(list)
    family_to_cores: dict[str, set[str]] = defaultdict(set)
    family_to_repos: dict[str, set[str]] = defaultdict(set)
    family_thm_count: Counter[str] = Counter()
    family_dag_nodes: Counter[str] = Counter()
    reused_stem_sites: Counter[str] = Counter()
    reused_stem_cores: dict[str, set[str]] = defaultdict(set)

    for idx, t in enumerate(targets, start=1):
        pkg_path = Path(str(t["path"]))
        mod = str(t["module"])
        repo = str(t["repo"])
        org = str(t["org"])
        pkg_label = str(t["package"])
        core_id = f"{repo}::{mod}"
        require(pkg_path.is_dir(), f"Missing target dir for {core_id}")

        src_stats = scan_source_decls(pkg_path)
        has_olean = (pkg_path / ".lake" / "build" / "lib" / "lean").exists() and any(
            (pkg_path / ".lake" / "build" / "lib" / "lean").rglob("*.olean")
        )

        print(f"[{idx:02d}/{len(targets)}] Auditing {core_id} (prebuilt={has_olean}) ...", flush=True)
        if has_olean:
            rep = audit_lean_library(pkg_path, mod, build_first=False, timeout_seconds=180)
        else:
            with tempfile.TemporaryDirectory(prefix=f"m9_iso_{mod}_") as tmp_root:
                iso_dir = Path(tmp_root) / "pkg"
                shutil.copytree(
                    pkg_path,
                    iso_dir,
                    ignore=shutil.ignore_patterns(".lake", ".git", "__pycache__"),
                )
                rep = audit_lean_library(iso_dir, mod, build_first=True, timeout_seconds=180)

        s = rep["summary"]
        ef = rep["ef_compression"]
        pub_thms = rep["public_theorems"]

        for thm in pub_thms:
            stem = normalize_lemma_stem(thm["name"])
            stem_to_cores[stem].add(core_id)
            stem_to_repos[stem].add(repo)
            if len(stem_to_examples[stem]) < 6:
                stem_to_examples[stem].append(f"{mod}:{thm['name']}")
            fam = classify_primitive_family(stem)
            family_to_cores[fam].add(core_id)
            family_to_repos[fam].add(repo)
            family_thm_count[fam] += 1
            family_dag_nodes[fam] += int(thm["expr_dag_nodes"])

        for lem in ef["top_reused_lemmas"]:
            lstem = normalize_lemma_stem(lem["theorem"])
            reused_stem_sites[lstem] += int(lem["dag_call_sites"])
            reused_stem_cores[lstem].add(core_id)

        rec = {
            "core_id": core_id,
            "org": org,
            "repo": repo,
            "package": pkg_label,
            "root_module": mod,
            "target_modules_count": rep["target_modules_count"],
            "source_stats": src_stats,
            "public_theorems": s["public_theorems"],
            "private_theorems": s["private_theorems"],
            "total_user_theorems": s["total_user_theorems"],
            "pure_empty_public": s["pure_empty_axiom_theorems"],
            "all_public_pure_empty": s["all_public_pure_empty"],
            "all_user_pure_empty": s["all_user_pure_empty"],
            "axiom_union": s["axiom_union"],
            "private_axiom_union": s["private_axiom_union"],
            "compiler_synthesized_count": s["compiler_synthesized_count"],
            "compiler_synthesized_non_empty_count": len(s["compiler_synthesized_non_empty_axioms"]),
            "total_public_binders": s["total_public_binders"],
            "total_public_prop_hypotheses": s["total_public_prop_hypotheses"],
            "unused_prop_hypotheses_count": s["unused_prop_hypotheses_count"],
            "unused_value_binders_count": s["unused_value_binders_count"],
            "theorems_with_unused_prop_hypotheses": s["theorems_with_unused_prop_hypotheses"][:10],
            "theorems_with_unused_value_binders": s["theorems_with_unused_value_binders"][:10],
            "intra_dag_sharing_ratio_exact": ef["intra_dag_sharing_ratio_exact"],
            "intra_dag_sharing_ratio_3dp": ef["intra_dag_sharing_ratio_decimal_3dp"],
            "ef_lemma_reuse_ratio_exact": ef["ef_lemma_reuse_ratio_exact"],
            "ef_lemma_reuse_ratio_3dp": ef["ef_lemma_reuse_ratio_decimal_3dp"],
            "total_library_dag_nodes_all": ef["total_library_dag_nodes_all"],
            "public_inlined_dag_nodes": ef["public_inlined_dag_nodes"],
            "max_single_theorem_dag_expansion": ef["max_single_theorem_dag_expansion"],
            "top_reused_lemmas": ef["top_reused_lemmas"][:5],
        }
        results.append(rec)
        print(
            f"    -> pub={s['public_theorems']} priv={s['private_theorems']} "
            f"empty={s['pure_empty_axiom_theorems']}/{s['public_theorems']} "
            f"axioms={s['axiom_union']} unused_prop={s['unused_prop_hypotheses_count']} "
            f"unused_val={s['unused_value_binders_count']} "
            f"intra={ef['intra_dag_sharing_ratio_decimal_3dp']}x "
            f"ef={ef['ef_lemma_reuse_ratio_decimal_3dp']}x",
            flush=True,
        )

    # Aggregate statistics in exact integers / Fractions
    tot_pub = sum(int(r["public_theorems"]) for r in results)
    tot_priv = sum(int(r["private_theorems"]) for r in results)
    tot_user = sum(int(r["total_user_theorems"]) for r in results)
    tot_empty = sum(int(r["pure_empty_public"]) for r in results)
    tot_prop_hyps = sum(int(r["total_public_prop_hypotheses"]) for r in results)
    tot_unused_prop = sum(int(r["unused_prop_hypotheses_count"]) for r in results)
    tot_binders = sum(int(r["total_public_binders"]) for r in results)
    tot_unused_val = sum(int(r["unused_value_binders_count"]) for r in results)
    tot_dag_nodes = sum(int(r["total_library_dag_nodes_all"]) for r in results)
    tot_inlined_dag = sum(int(r["public_inlined_dag_nodes"]) for r in results)
    distinct_repos = sorted({str(r["repo"]) for r in results})
    f0_repos = sorted({str(r["repo"]) for r in results if r["org"] == "Foundation-0"})
    ml_repos = sorted({str(r["repo"]) for r in results if r["org"] == "Moissanite-Labs"})

    exact_dup_stems = [
        {
            "stem": stem,
            "core_count": len(cores),
            "repo_count": len(stem_to_repos[stem]),
            "repos": sorted(stem_to_repos[stem]),
            "examples": stem_to_examples[stem],
            "primitive_family": classify_primitive_family(stem),
        }
        for stem, cores in stem_to_cores.items()
        if len(cores) >= 2
    ]
    exact_dup_stems.sort(key=lambda x: (-int(x["repo_count"]), -int(x["core_count"]), str(x["stem"])))

    family_summary = []
    for fam_id, desc, _pat in PRIMITIVE_FAMILIES:
        if family_thm_count[fam_id] > 0:
            family_summary.append(
                {
                    "family": fam_id,
                    "description": desc,
                    "cores_count": len(family_to_cores[fam_id]),
                    "repos_count": len(family_to_repos[fam_id]),
                    "repos": sorted(family_to_repos[fam_id]),
                    "public_theorems_count": family_thm_count[fam_id],
                    "dag_nodes_sum": family_dag_nodes[fam_id],
                }
            )
    family_summary.sort(key=lambda x: (-int(x["repos_count"]), -int(x["public_theorems_count"]), str(x["family"])))

    top_hot_reused = [
        {
            "stem": stem,
            "total_dag_call_sites": sites,
            "cores_in_top10": len(reused_stem_cores[stem]),
            "cores": sorted(reused_stem_cores[stem]),
            "primitive_family": classify_primitive_family(stem),
        }
        for stem, sites in sorted(reused_stem_sites.items(), key=lambda kv: (-kv[1], kv[0]))[:20]
    ]

    empty_rate = Fraction(tot_empty, tot_pub) if tot_pub > 0 else Fraction(0)
    agg_ef_ratio = Fraction(tot_inlined_dag, tot_dag_nodes) if tot_dag_nodes > 0 else Fraction(0)
    # Peak child RSS in KiB on Linux
    ru_self = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    ru_child = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    peak_kib = max(ru_self, ru_child)
    peak_mib = Fraction(peak_kib, 1024)

    out_payload = {
        "schema_version": "lpi26-cross-org-verge-m9-audit-v1",
        "toolchain": "leanprover/lean4:v4.36.0",
        "lean_num_threads": 1,
        "peak_rss_kib": peak_kib,
        "peak_rss_mib_exact": frac_str(peak_mib),
        "peak_rss_mib_2dp": frac_decimal(peak_mib, 2),
        "aggregate": {
            "cores_audited": len(results),
            "distinct_repos_audited": len(distinct_repos),
            "foundation0_repos": f0_repos,
            "moissanite_labs_repos": ml_repos,
            "total_public_theorems": tot_pub,
            "total_private_theorems": tot_priv,
            "total_user_theorems": tot_user,
            "total_pure_empty_public": tot_empty,
            "pure_empty_public_rate_exact": frac_str(empty_rate),
            "pure_empty_public_rate_pct_2dp": frac_decimal(empty_rate * 100, 2),
            "cores_100pct_pure_empty": sum(1 for r in results if r["all_public_pure_empty"]),
            "total_public_binders": tot_binders,
            "total_public_prop_hypotheses": tot_prop_hyps,
            "total_unused_prop_hypotheses": tot_unused_prop,
            "total_unused_value_binders": tot_unused_val,
            "total_library_dag_nodes_all": tot_dag_nodes,
            "total_public_inlined_dag_nodes": str(tot_inlined_dag),
            "aggregate_ef_reuse_ratio_exact": frac_str(agg_ef_ratio),
            "aggregate_ef_reuse_ratio_3dp": frac_decimal(agg_ef_ratio, 3),
            "exact_duplicate_stem_count": len(exact_dup_stems),
            "cross_repo_duplicate_stem_count": sum(1 for d in exact_dup_stems if int(d["repo_count"]) >= 2),
        },
        "cores": results,
        "cross_repo_duplicate_stems_top30": exact_dup_stems[:30],
        "primitive_families_for_core_init": family_summary,
        "top_hot_reused_stems": top_hot_reused,
    }

    out_dir = projects / "expedition" / "studies" / "triad_portfolio_fusion_s1"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "cross_org_verge_m9_audit.json"
    serialized = json.dumps(out_payload, indent=2, sort_keys=True) + "\n"
    out_path.write_text(serialized, encoding="utf-8")
    digest = hashlib.sha256(serialized.encode("utf-8")).hexdigest()

    print("\n=== CROSS-ORG VERGE M9+M3 SUMMARY ===")
    print(f"Cores audited: {len(results)} across {len(distinct_repos)} repos ({len(f0_repos)} F0 + {len(ml_repos)} ML)")
    print(f"Public thms: {tot_pub} | Private: {tot_priv} | Total user: {tot_user}")
    print(f"Literal []-axiom public: {tot_empty}/{tot_pub} ({frac_decimal(empty_rate * 100, 2)}%)")
    print(f"Unused Prop hyps: {tot_unused_prop}/{tot_prop_hyps} | Unused val binders: {tot_unused_val}/{tot_binders}")
    print(f"Aggregate EF reuse ratio: {frac_decimal(agg_ef_ratio, 3)}x")
    print(f"Duplicate stems across >=2 cores: {len(exact_dup_stems)} (across >=2 repos: {sum(1 for d in exact_dup_stems if int(d['repo_count']) >= 2)})")
    print(f"Peak RSS: {frac_decimal(peak_mib, 2)} MiB")
    print(f"Report SHA-256: {digest}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
