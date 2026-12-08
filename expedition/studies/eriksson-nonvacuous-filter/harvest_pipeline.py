"""End-to-end Stage 1 -> Stage 2 -> Stage 3 Eriksson MIT/Apache-2.0 Pure-Init harvest pipeline.

1. Stage 1 (Fail-Closed License Gate):
   Audits the full 494-repo P534 ``all_repos.json`` manifest, enforces
   ``MIT`` / ``Apache-2.0`` ONLY (hard-rejecting ``license:null``, ``NOASSERTION``,
   and all 7 ``AGPL-3.0`` repos), fetches ONLY approved repos' ``LICENSE`` and
   ``.lean`` files into a local scratch cache, and verifies actual ``LICENSE``
   text + per-file ``SPDX-License-Identifier`` headers.
2. Stage 2 (Filename-Agnostic AST Non-Vacuity Classifier):
   Extracts and classifies every theorem across all harvested files, logging
   exact-``Fraction`` survival and rejection rates by reason code.
3. Stage 3 (Guarded Lean 4.36.0 ``leanchecker --fresh RC=0`` + Zero-Leak Check):
   Compiles and ``leanchecker --fresh`` verifies every surviving Pure-Init
   module sequentially (``workers=1``, ``host_resource_guard.py --pool lean``,
   ``start_new_session=True`` + ``killpg``, ``ORPHAN_LEAN=0``), audits exact
   axioms per theorem via an isolated gate harness, checks ``0/0`` overlap
   against ``studies/siligoedel-qwen4/data/{test_pure_init,val,train}.jsonl``,
   and emits ``artifacts/eriksson_mit_nonvacuous_pure_init.jsonl`` + ``SHA256SUMS``.
"""
from __future__ import annotations

import base64
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from typing import Any

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

from lean_verifier import (  # noqa: E402
    count_orphan_lean_procs,
    verify_corpus_batched_fresh,
)
from license_gate import (  # noqa: E402
    audit_github_repo_manifest,
    canonical_json_bytes,
    format_exact_fraction,
    require_license_ok,
    sha256_bytes,
    verify_license_file_text,
    verify_source_spdx_header,
)
from nonvacuous_classifier import (  # noqa: E402
    REQUIRED_LEAN_TOOLCHAIN,
    classify_lean_source,
    sha256_text,
)


# Curated Stage-1-gated P534 MIT/Apache-2.0 target repos (every entry MUST still pass
# evaluate_repo_license() on all_repos.json AND belt-and-suspenders LICENSE text verification!).
TARGET_REPOS: list[dict[str, Any]] = [
    {
        "name": "hypercube-two-parity-conjecture",
        "track": "Track-1A",
        "files": [("TwoParity.MainTheorems", "lean/TwoParity/MainTheorems.lean")],
        "allowed_local_prefixes": ("TwoParity",),
        "compat_436_patch": "twoparity_l277",
    },
    {
        "name": "hypercube-single-vertex-conj95-disproof",
        "track": "Track-1B",
        "files": [
            ("HypercubeConj95.Basic", "lean/HypercubeConj95/Basic.lean"),
            ("HypercubeConj95.MainTheorems", "lean/HypercubeConj95/MainTheorems.lean"),
        ],
        "allowed_local_prefixes": ("HypercubeConj95",),
    },
    {
        "name": "d4-ym-gradient-flow",
        "track": "Track-1B",
        "files": [("D4YangMillsGradientFlowAndDuality", "D4YangMillsGradientFlowAndDuality.lean")],
        "allowed_local_prefixes": (),
    },
    {
        "name": "d4-petrie-ym-vacuum-rigidity",
        "track": "Track-1B",
        "files": [("D4PetrieVacuumObstructionAndRigidity", "lean/D4PetrieVacuumObstructionAndRigidity.lean")],
        "allowed_local_prefixes": (),
    },
    {
        "name": "seidel-paley-snf-certificates-v2",
        "track": "Track-1B",
        "files": [
            ("SeidelPaley.Core", "lean/SeidelPaley/Core.lean"),
            ("SeidelPaley.ConferencePaley", "lean/SeidelPaley/ConferencePaley.lean"),
            ("SeidelPaley.Joins", "lean/SeidelPaley/Joins.lean"),
            ("SeidelPaley.Multipartite", "lean/SeidelPaley/Multipartite.lean"),
        ],
        "allowed_local_prefixes": ("SeidelPaley",),
    },
    {
        "name": "stabilizer-extent-exact-geometry",
        "track": "Track-1B",
        "files": [("StabilizerExtentGeometry", "lean/StabilizerExtentGeometry.lean")],
        "allowed_local_prefixes": (),
    },
    {
        "name": "hypercube-birkhoff-gap-v3",
        "track": "P534-Graduated-MIT",
        "files": [("HypercubeBirkhoffGapV3", "lean/HypercubeBirkhoffGapV3.lean")],
        "allowed_local_prefixes": (),
    },
    {
        "name": "ramsey-r45-gluing-kernel",
        "track": "P534-New-MIT",
        "files": [("RamseyR45GluingKernel", "lean/RamseyR45GluingKernel.lean")],
        "allowed_local_prefixes": (),
    },
    {
        "name": "exact-2d-su2-yang-mills-lean-v2",
        "track": "P534-New-MIT",
        "files": [("Exact2DSU2YangMills", "lean/Exact2DSU2YangMills.lean")],
        "allowed_local_prefixes": (),
    },
    {
        "name": "amos-bound-modified-bessel-lean-v2",
        "track": "P534-New-MIT",
        "files": [("AmosBound", "lean/AmosBound.lean")],
        "allowed_local_prefixes": (),
    },
    {
        "name": "grid-nogo-combinatorial-certificates-v2",
        "track": "P534-New-MIT",
        "files": [("GridNoGoV2", "lean/GridNoGoV2.lean")],
        "allowed_local_prefixes": (),
    },
    {
        "name": "connectivity-switching-matroid-certificates-v2",
        "track": "P534-New-MIT",
        "files": [("ConnSwitchV2", "lean/ConnSwitchV2.lean")],
        "allowed_local_prefixes": (),
    },
    {
        "name": "physmath-lean-lemmas",
        "track": "P534-Apache-2.0",
        "files": [("PhysmathLemmas.ThreeInfinities", "PhysmathLemmas/ThreeInfinities.lean")],
        "allowed_local_prefixes": ("PhysmathLemmas",),
    },
    {
        "name": "mathlib-plane-tree-catalan",
        "track": "P534-Apache-2.0-MathlibControl",
        "files": [("PlaneTree", "Mathlib/Combinatorics/Enumerative/PlaneTree.lean")],
        "allowed_local_prefixes": (),
    },
    {
        "name": "frontier-knowledge-hub",
        "track": "P534-FKH-MIT-Mixed",
        "files": [
            ("HosseiniJafariRootCombinatorialLemma", "LOCAL_CACHED:fkh_cycle1203.lean"),
        ],
        "allowed_local_prefixes": (),
    },
]


def _gh_fetch_json(endpoint: str) -> dict[str, Any]:
    p = subprocess.run(["gh", "api", endpoint], capture_output=True, text=True, timeout=30)
    require_license_ok(p.returncode == 0, "ERR_GH_API", f"gh api {endpoint} failed: {p.stderr.strip()[:160]}")
    return json.loads(p.stdout)


def _fetch_repo_file(
    owner_repo: str,
    branch: str,
    rel_path: str,
    cache_dir: Path,
    local_eriksson_dir: Path,
) -> tuple[str, str]:
    """Fetch a single text file from cache or GitHub API, returning ``(content, blob_sha)``."""
    if rel_path.startswith("LOCAL_CACHED:"):
        fname = rel_path.split(":", 1)[1]
        fp = local_eriksson_dir / fname
        require_license_ok(fp.is_file(), "ERR_LOCAL_CACHE_MISSING", f"Missing local file {fname}")
        text = fp.read_text(encoding="utf-8")
        return text, sha256_text(text)

    safe_rel = rel_path.replace("/", "__")
    cached_file = cache_dir / owner_repo.replace("/", "__") / safe_rel
    cached_meta = cached_file.with_suffix(cached_file.suffix + ".meta.json")
    if cached_file.is_file() and cached_meta.is_file():
        meta = json.loads(cached_meta.read_text(encoding="utf-8"))
        return cached_file.read_text(encoding="utf-8"), str(meta["sha"])

    obj = _gh_fetch_json(f"repos/{owner_repo}/contents/{rel_path}?ref={branch}")
    content_b64 = obj.get("content", "")
    raw_bytes = base64.b64decode(content_b64)
    text = raw_bytes.decode("utf-8")
    blob_sha = str(obj.get("sha", sha256_bytes(raw_bytes)))
    cached_file.parent.mkdir(parents=True, exist_ok=True)
    cached_file.write_text(text, encoding="utf-8")
    cached_meta.write_text(json.dumps({"sha": blob_sha, "path": rel_path}, sort_keys=True), encoding="utf-8")
    return text, blob_sha


def _fetch_repo_license_and_commit(
    owner_repo: str,
    branch: str,
    cache_dir: Path,
) -> tuple[str, str]:
    """Fetch repo HEAD commit SHA and LICENSE file text (cached locally)."""
    meta_file = cache_dir / owner_repo.replace("/", "__") / "_repo_head_license.json"
    if meta_file.is_file():
        d = json.loads(meta_file.read_text(encoding="utf-8"))
        return str(d["commit_sha"]), str(d["license_text"])

    commit_obj = _gh_fetch_json(f"repos/{owner_repo}/commits/{branch}")
    commit_sha = str(commit_obj["sha"])
    lic_obj = _gh_fetch_json(f"repos/{owner_repo}/license")
    lic_text = base64.b64decode(lic_obj.get("content", "")).decode("utf-8")
    meta_file.parent.mkdir(parents=True, exist_ok=True)
    meta_file.write_text(
        json.dumps({"commit_sha": commit_sha, "license_text": lic_text}, sort_keys=True),
        encoding="utf-8",
    )
    return commit_sha, lic_text


def _load_sgq4_leak_sets(sgq4_data_dir: Path) -> dict[str, dict[str, set[str]]]:
    """Load exact_header, normalized_statement, and alpha_canonical SHA sets for SGQ4 splits."""
    out: dict[str, dict[str, set[str]]] = {}
    for split in ("test_pure_init", "val", "train"):
        fp = sgq4_data_dir / f"{split}.jsonl"
        sets = {
            "exact_header_sha256": set(),
            "normalized_statement_sha256": set(),
            "alpha_canonical_statement_sha256": set(),
            "rows": 0,
        }
        if fp.is_file():
            with fp.open(encoding="utf-8") as f:
                for ln in f:
                    if not ln.strip():
                        continue
                    rec = json.loads(ln)
                    sets["rows"] += 1
                    for key in ("exact_header_sha256", "normalized_statement_sha256", "alpha_canonical_statement_sha256"):
                        if key in rec and rec[key]:
                            sets[key].add(str(rec[key]))
        out[split] = sets
    return out


def _apply_twoparity_l277_compat(src: str) -> tuple[str, bool]:
    """Apply the documented 1-line Lean 4.36.0 forward-compat fix on TwoParity/MainTheorems.lean:276-279."""
    old_block = (
        "    rw [flip1_eq_flipSet v u, flip1_eq_flipSet v w, flip2_eq_flipSet v u w h]\n"
        "    rw [parity_flipSet, parity_flipSet, parity_flipSet, parity_flipSet, parity_flipSet, parity_flipSet]\n"
        "    rw [parityFin_single, parityFin_single, parityFin_single, parityFin_single]\n"
        "    rw [parityFin_pair u w h P, parityFin_pair u w h (fun k => !(P k))]"
    )
    new_block = (
        "    simp only [flip1_eq_flipSet v u, flip1_eq_flipSet v w, flip2_eq_flipSet v u w h,\n"
        "      parity_flipSet, parityFin_single, parityFin_pair u w h P, parityFin_pair u w h (fun k => !(P k))]"
    )
    if old_block in src:
        return src.replace(old_block, new_block, 1), True
    return src, False


def main() -> int:
    expedition_root = _HERE.parent.parent
    local_eriksson_dir = expedition_root / "scratch" / "portals_nedo_eriksson" / "eriksson"
    all_repos_path = local_eriksson_dir / "all_repos.json"
    sgq4_data_dir = expedition_root / "studies" / "siligoedel-qwen4" / "data"
    cache_dir = expedition_root / "scratch" / "eriksson_mit_cache"
    artifacts_dir = _HERE / "artifacts"
    artifacts_dir.mkdir(parents=True, exist_ok=True)

    # ---- Stage 1: Fail-Closed License Gate on all 494 P534 repos ----
    repos_raw = json.loads(all_repos_path.read_text(encoding="utf-8"))
    lic_audit = audit_github_repo_manifest(repos_raw)
    lic_audit_path = artifacts_dir / "license_audit_494.json"
    lic_audit_path.write_bytes(canonical_json_bytes(lic_audit))

    allowed_by_name = {
        rec["name"]: rec
        for rec in lic_audit["records"]
        if rec["decision"] == "ALLOW"
    }

    # Load SGQ4 eval/val/train hash sets for zero-leak check
    sgq4_sets = _load_sgq4_leak_sets(sgq4_data_dir)
    # Also import sgq4's canonicalizer dynamically (read-only) for belt-and-suspenders leak check
    sgq4_dir = expedition_root / "studies" / "siligoedel-qwen4"
    if str(sgq4_dir) not in sys.path:
        sys.path.insert(0, str(sgq4_dir))
    import sgq4_dataset  # type: ignore  # noqa: E402

    repo_reports: list[dict[str, Any]] = []
    harvested_records: list[dict[str, Any]] = []
    seen_harvest_alpha: set[str] = set()

    total_extracted = 0
    total_stage2_accept = 0
    total_stage2_reject = 0
    stage2_reason_counts: Counter[str] = Counter()
    total_stage3_verified = 0
    total_stage3_compile_fail = 0
    total_zero_axioms = 0
    total_zero_classical_choice = 0
    leak_counts = {
        "test_pure_init": 0,
        "val": 0,
        "train": 0,
        "within_harvest_dedup": 0,
    }
    max_rss_kib = 0

    # First run Stage 1 (License + LICENSE text + file SPDX) and Stage 2 (AST Classifier) across all targets
    staged_repos: list[dict[str, Any]] = []
    batch_packages: list[dict[str, Any]] = []

    for spec in TARGET_REPOS:
        rname = spec["name"]
        rec = allowed_by_name.get(rname)
        require_license_ok(
            rec is not None,
            "LICENSE_GATE_BLOCKED_TARGET",
            f"Target repo {rname!r} failed Stage-1 fail-closed license gate!",
        )
        full_name = rec["full_name"]
        spdx = str(rec["spdx_id"])
        branch = str(rec.get("default_branch") or "main")

        commit_sha, lic_text = _fetch_repo_license_and_commit(full_name, branch, cache_dir)
        lic_ver = verify_license_file_text(lic_text, spdx)

        loaded_files: list[tuple[str, str, str, str]] = []
        for mod_name, rel_path in spec["files"]:
            src_text, _ = _fetch_repo_file(full_name, branch, rel_path, cache_dir, local_eriksson_dir)
            effective_spdx = verify_source_spdx_header(src_text, spdx)
            require_license_ok(effective_spdx in ("MIT", "Apache-2.0"), "ERR_FILE_SPDX", f"Bad file SPDX on {rel_path}")
            loaded_files.append((mod_name, rel_path, src_text, sha256_text(src_text)))

        compat_patch_applied = False
        raw_436_note = None
        if spec.get("compat_436_patch") == "twoparity_l277":
            patched_loaded = []
            for mod_name, rel_path, src_text, _ in loaded_files:
                patched_src, did_patch = _apply_twoparity_l277_compat(src_text)
                if did_patch:
                    compat_patch_applied = True
                    raw_436_note = "upstream L276-279 rw motive break on Lean 4.36.0 resolved by 1-line simp only compat patch"
                    patched_loaded.append((mod_name, rel_path, patched_src, sha256_text(patched_src)))
                else:
                    patched_loaded.append((mod_name, rel_path, src_text, sha256_text(src_text)))
            loaded_files = patched_loaded

        file_classifications: list[tuple[str, str, str, str, dict[str, Any]]] = []
        repo_extracted = 0
        repo_s2_accept = 0
        repo_s2_reject = 0
        repo_reasons: Counter[str] = Counter()
        has_disallowed_imports = False

        for mod_name, rel_path, src_text, fsha in loaded_files:
            cls = classify_lean_source(
                src_text,
                allowed_local_prefixes=tuple(spec.get("allowed_local_prefixes", ())),
                source_repo=full_name,
                rel_path=rel_path,
            )
            if cls["disallowed_imports"]:
                has_disallowed_imports = True
            repo_extracted += cls["total_theorems"]
            repo_s2_accept += cls["accepted_count"]
            repo_s2_reject += cls["rejected_count"]
            for rk, rv in cls["rejection_reason_counts"].items():
                repo_reasons[rk] += rv
                stage2_reason_counts[rk] += rv
            file_classifications.append((mod_name, rel_path, src_text, fsha, cls))

        total_extracted += repo_extracted
        total_stage2_accept += repo_s2_accept
        total_stage2_reject += repo_s2_reject

        public_by_mod: dict[str, list[dict[str, Any]]] = {}
        qnames_by_mod: dict[str, list[str]] = {}
        total_pub = 0
        for mod_name, rel_path, src_text, fsha, cls in file_classifications:
            pub = [t for t in cls["theorems"] if t["status"] == "ACCEPT" and not t["is_private"]]
            public_by_mod[mod_name] = pub
            qnames_by_mod[mod_name] = [t["qualified_name"] for t in pub]
            total_pub += len(pub)

        if not has_disallowed_imports and repo_s2_accept > 0:
            batch_packages.append(
                {
                    "repo_key": full_name,
                    "module_files": [(m, s) for m, _, s, _, _ in file_classifications],
                    "theorems_by_module": qnames_by_mod,
                }
            )

        staged_repos.append(
            {
                "spec": spec,
                "full_name": full_name,
                "spdx": spdx,
                "commit_sha": commit_sha,
                "lic_ver": lic_ver,
                "compat_patch_applied": compat_patch_applied,
                "raw_436_note": raw_436_note,
                "file_classifications": file_classifications,
                "public_by_mod": public_by_mod,
                "total_pub": total_pub,
                "repo_extracted": repo_extracted,
                "repo_s2_accept": repo_s2_accept,
                "repo_s2_reject": repo_s2_reject,
                "repo_reasons": repo_reasons,
                "has_disallowed_imports": has_disallowed_imports,
            }
        )

    # ---- Stage 3: Sequential guarded Lean 4.36.0 compile + axiom audit + single corpus leanchecker --fresh ----
    batch_res = verify_corpus_batched_fresh(batch_packages, timeout_s=180, min_mem_gib=3, use_guard=True)
    max_rss_kib = int(batch_res.get("children_max_rss_kib", 0))
    per_repo_ver = batch_res["per_repo"]

    for item in staged_repos:
        spec = item["spec"]
        full_name = item["full_name"]
        spdx = item["spdx"]
        commit_sha = item["commit_sha"]
        lic_ver = item["lic_ver"]
        compat_patch_applied = item["compat_patch_applied"]
        raw_436_note = item["raw_436_note"]
        file_classifications = item["file_classifications"]
        public_by_mod = item["public_by_mod"]
        total_pub = item["total_pub"]
        repo_extracted = item["repo_extracted"]
        repo_s2_accept = item["repo_s2_accept"]
        repo_s2_reject = item["repo_s2_reject"]
        repo_reasons = item["repo_reasons"]
        has_disallowed_imports = item["has_disallowed_imports"]

        repo_s3_verified = 0
        repo_s3_failed = 0
        module_verifications: list[dict[str, Any]] = []

        if has_disallowed_imports or repo_s2_accept == 0:
            module_verifications.append(
                {
                    "skipped_stage3_reason": "NON_PURE_INIT_IMPORT" if has_disallowed_imports else "ZERO_STAGE2_ACCEPT",
                }
            )
        else:
            v_res = per_repo_ver[full_name]
            module_verifications.append(
                {
                    "modules": [m for m, _, _, _, _ in file_classifications],
                    "verified": v_res["verified"],
                    "stage_failed": v_res.get("stage_failed"),
                    "failed_module": v_res.get("failed_module"),
                    "leanchecker_rc": v_res.get("leanchecker_rc"),
                    "leanchecker_mode": v_res.get("leanchecker_mode"),
                    "leanchecker_elapsed_s": v_res.get("leanchecker_elapsed_s"),
                    "axiom_audit_elapsed_s": v_res.get("axiom_audit_elapsed_s"),
                    "theorems_audited": total_pub,
                    "zero_axiom_count": v_res.get("zero_axiom_count", 0),
                    "zero_classical_choice_count": v_res.get("zero_classical_choice_count", 0),
                    "axiom_violations": v_res.get("axiom_violations", []),
                    "compile_steps": v_res.get("compile_steps", []),
                }
            )
            if not v_res["verified"]:
                repo_s3_failed += total_pub
                total_stage3_compile_fail += total_pub
            else:
                axioms_map = v_res["axioms"]
                for mod_name, rel_path, src_text, fsha, cls in file_classifications:
                    for t in public_by_mod[mod_name]:
                        qn = t["qualified_name"]
                        ax_list = sorted(axioms_map.get(qn, []))
                        try:
                            sgq4_alpha_sha = sha256_text(
                                sgq4_dataset.canonicalize_lean_signature_alpha(t["statement_signature"])
                            )
                        except Exception:
                            sgq4_alpha_sha = t["alpha_canonical_statement_sha256"]

                        leaked = False
                        for split_name in ("test_pure_init", "val", "train"):
                            s_sets = sgq4_sets[split_name]
                            if (
                                t["exact_header_sha256"] in s_sets["exact_header_sha256"]
                                or t["normalized_statement_sha256"] in s_sets["normalized_statement_sha256"]
                                or t["alpha_canonical_statement_sha256"] in s_sets["alpha_canonical_statement_sha256"]
                                or sgq4_alpha_sha in s_sets["alpha_canonical_statement_sha256"]
                            ):
                                leak_counts[split_name] += 1
                                leaked = True
                        if leaked:
                            continue
                        if t["alpha_canonical_statement_sha256"] in seen_harvest_alpha:
                            leak_counts["within_harvest_dedup"] += 1
                            continue
                        seen_harvest_alpha.add(t["alpha_canonical_statement_sha256"])

                        repo_s3_verified += 1
                        total_stage3_verified += 1
                        if len(ax_list) == 0:
                            total_zero_axioms += 1
                        if "Classical.choice" not in ax_list:
                            total_zero_classical_choice += 1

                        record_id = sha256_text(f"{full_name}::{rel_path}::{qn}::{t['line_number']}")[:16]
                        harvested_records.append(
                            {
                                "record_id": record_id,
                                "source_repo": full_name,
                                "track": spec["track"],
                                "commit_sha": commit_sha,
                                "license": spdx,
                                "license_file_sha256": lic_ver["license_sha256"],
                                "rel_path": rel_path,
                                "file_sha256": fsha,
                                "module": mod_name,
                                "theorem_name": t["theorem_name"],
                                "qualified_name": qn,
                                "line_number": t["line_number"],
                                "decl_start_char": t["decl_start_char"],
                                "lean_toolchain": REQUIRED_LEAN_TOOLCHAIN,
                                "compat_436_patched": compat_patch_applied,
                                "leanchecker_fresh_rc": 0,
                                "axioms": ax_list,
                                "zero_axioms": len(ax_list) == 0,
                                "zero_classical_choice": "Classical.choice" not in ax_list,
                                "context_prefix_sha256": t["context_prefix_sha256"],
                                "statement_signature": t["statement_signature"],
                                "proof_body": t["proof_body"],
                                "exact_header_sha256": t["exact_header_sha256"],
                                "normalized_statement_sha256": t["normalized_statement_sha256"],
                                "alpha_canonical_statement_sha256": t["alpha_canonical_statement_sha256"],
                                "sgq4_alpha_canonical_statement_sha256": sgq4_alpha_sha,
                            }
                        )

        repo_reports.append(
            {
                "full_name": full_name,
                "track": spec["track"],
                "spdx_id": spdx,
                "commit_sha": commit_sha[:12],
                "license_file_sha256": lic_ver["license_sha256"][:16],
                "compat_436_patched": compat_patch_applied,
                "compat_note": raw_436_note,
                "extracted_theorems": repo_extracted,
                "stage2_accepted": repo_s2_accept,
                "stage2_rejected": repo_s2_reject,
                "stage2_reject_rate_exact": format_exact_fraction(repo_s2_reject, repo_extracted),
                "stage2_reasons": dict(sorted(repo_reasons.items())),
                "stage3_verified_yield": repo_s3_verified,
                "stage3_compile_fail": repo_s3_failed,
                "module_verifications": module_verifications,
            }
        )
        print(
            f"[HARVEST] {full_name} ({spdx}): extracted={repo_extracted} s2_acc={repo_s2_accept} "
            f"s2_rej={repo_s2_reject} s3_verified={repo_s3_verified} s3_fail={repo_s3_failed}",
            flush=True,
        )

    # Sort harvested JSONL deterministically
    harvested_records.sort(key=lambda r: (r["source_repo"], r["rel_path"], r["line_number"], r["qualified_name"]))
    jsonl_path = artifacts_dir / "eriksson_mit_nonvacuous_pure_init.jsonl"
    jsonl_lines = [
        json.dumps(rec, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
        for rec in harvested_records
    ]
    jsonl_bytes = ("\n".join(jsonl_lines) + ("\n" if jsonl_lines else "")).encode("utf-8")
    jsonl_path.write_bytes(jsonl_bytes)

    final_orphans = count_orphan_lean_procs()
    require_license_ok(len(final_orphans) == 0, "ERR_ORPHAN_LEAN", f"Orphan lean processes left: {final_orphans}")
    require_license_ok(leak_counts["test_pure_init"] == 0, "ERR_TEST_LEAK", f"test_pure_init overlap: {leak_counts}")
    require_license_ok(leak_counts["val"] == 0, "ERR_VAL_LEAK", f"val overlap: {leak_counts}")

    summary = {
        "experiment_id": "EXP-SGQ4-ERIKSSON-NONVACUOUS-FILTER-AND-R3",
        "lean_toolchain": REQUIRED_LEAN_TOOLCHAIN,
        "workers": 1,
        "host_guard_pool": "lean",
        "orphan_lean_count": len(final_orphans),
        "peak_children_rss_kib": max_rss_kib,
        "stage1_p534_manifest": {
            "total_repos": lic_audit["total_repos"],
            "allowed_count": lic_audit["allowed_count"],
            "rejected_count": lic_audit["rejected_count"],
            "allowed_by_spdx": lic_audit["allowed_by_spdx"],
            "null_blocked_count": lic_audit["null_blocked_count"],
            "total_agpl_blocked": lic_audit["total_agpl_blocked"],
            "noassertion_blocked_count": lic_audit["noassertion_blocked_count"],
            "allow_rate_exact": lic_audit["allow_rate_exact"],
            "reject_rate_exact": lic_audit["reject_rate_exact"],
        },
        "stage2_stage3_harvest": {
            "repos_inspected": len(TARGET_REPOS),
            "total_extracted_theorems": total_extracted,
            "stage2_accepted": total_stage2_accept,
            "stage2_rejected": total_stage2_reject,
            "stage2_accept_rate_exact": format_exact_fraction(total_stage2_accept, total_extracted),
            "stage2_reject_rate_exact": format_exact_fraction(total_stage2_reject, total_extracted),
            "stage2_rejection_reasons": dict(sorted(stage2_reason_counts.items())),
            "stage3_verified_yield": total_stage3_verified,
            "stage3_compile_fail": total_stage3_compile_fail,
            "stage3_zero_axioms_count": total_zero_axioms,
            "stage3_zero_classical_choice_count": total_zero_classical_choice,
            "stage3_zero_classical_choice_rate_exact": format_exact_fraction(
                total_zero_classical_choice, total_stage3_verified
            ),
        },
        "zero_leak_audit": {
            "test_pure_init_rows_checked": sgq4_sets["test_pure_init"]["rows"],
            "val_rows_checked": sgq4_sets["val"]["rows"],
            "train_rows_checked": sgq4_sets["train"]["rows"],
            "test_pure_init_overlap": leak_counts["test_pure_init"],
            "val_overlap": leak_counts["val"],
            "train_overlap": leak_counts["train"],
            "within_harvest_dedup": leak_counts["within_harvest_dedup"],
        },
        "jsonl_artifact": {
            "path": "artifacts/eriksson_mit_nonvacuous_pure_init.jsonl",
            "rows": len(harvested_records),
            "bytes": len(jsonl_bytes),
            "sha256": sha256_bytes(jsonl_bytes),
        },
        "repo_reports": repo_reports,
    }

    summary_path = artifacts_dir / "harvest_summary.json"
    summary_bytes = canonical_json_bytes(summary)
    summary_path.write_bytes(summary_bytes)

    # Emit SHA256SUMS for artifacts directory
    sha_lines = []
    for fname in ("license_audit_494.json", "eriksson_mit_nonvacuous_pure_init.jsonl", "harvest_summary.json"):
        fp = artifacts_dir / fname
        sha_lines.append(f"{sha256_bytes(fp.read_bytes())}  {fname}")
    (artifacts_dir / "SHA256SUMS").write_text("\n".join(sha_lines) + "\n", encoding="utf-8")

    print(
        json.dumps(
            {
                "status": "HARVEST_COMPLETE",
                "stage3_verified_yield": total_stage3_verified,
                "stage2_rejected": total_stage2_reject,
                "stage3_compile_fail": total_stage3_compile_fail,
                "zero_axioms": total_zero_axioms,
                "zero_classical_choice": total_zero_classical_choice,
                "test_pure_init_overlap": leak_counts["test_pure_init"],
                "val_overlap": leak_counts["val"],
                "orphan_lean_count": len(final_orphans),
                "jsonl_sha256": summary["jsonl_artifact"]["sha256"],
                "summary_sha256": sha256_bytes(summary_bytes),
            },
            indent=2,
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
