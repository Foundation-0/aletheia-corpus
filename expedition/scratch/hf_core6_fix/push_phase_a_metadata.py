#!/usr/bin/env python3
"""Phase A ($0, WEIGHTS=0): stage & commit canonical LICENSE, NOTICE_UPSTREAM_LICENSE.txt, cleaned config.json, and synced SHA256SUMS across all 6 private Core-8F HF repos."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import urllib.request
from huggingface_hub import CommitOperationAdd, HfApi

BASE_DIR = Path.home() / "Projects/expedition/scratch/hf_core6_fix"
CUR_DIR = BASE_DIR / "current_hf"
UP_DIR = BASE_DIR / "upstream_licenses"
STAGED_DIR = BASE_DIR / "phase_a_staged"

REPOS = [
    {
        "slug": "siligptoss_20b_v2",
        "repo_id": "ahrazzle/siligptoss-20b-v2",
        "base_model": "openai/gpt-oss-20b",
        "base_sha": "6cee5e81ee83917806bbde320786a8fb61efebee",
        "license": "apache-2.0",
        "license_name": None,
        "license_link": "https://huggingface.co/openai/gpt-oss-20b/blob/6cee5e81ee83917806bbde320786a8fb61efebee/LICENSE",
        "license_source": "upstream_file",
        "strip_quant_config": True,
        "quant_note": "Packed into .slqw v5 lattice/MXFP8/FP32 format (replaces upstream mxfp4); see stage2_sqnr_receipt.json for exact per-tensor codec histogram.",
        "stripped_tensors": 0,
        "stripped_modalities": [],
        "set_language_model_only": False,
        "extra_notice_lines": [],
    },
    {
        "slug": "silimistral_24b_v2",
        "repo_id": "ahrazzle/silimistral-24b-v2",
        "base_model": "mistralai/Devstral-Small-2-24B-Instruct-2512",
        "base_sha": "d9ff3a2e073c5593f4d4fef4513eb067e862839f",
        "license": "apache-2.0",
        "license_name": None,
        "license_link": "https://www.apache.org/licenses/LICENSE-2.0.txt",
        "license_source": "apache_canonical",
        "strip_quant_config": True,
        "quant_note": "Packed into .slqw v5 lattice/MXFP8/FP32 format (replaces upstream fp8); see stage2_sqnr_receipt.json for exact per-tensor codec histogram.",
        "stripped_tensors": 222,
        "stripped_modalities": ["vision", "multimodal_projector"],
        "set_language_model_only": False,
        "extra_notice_lines": [],
    },
    {
        "slug": "silinemotron35_30b_v2",
        "repo_id": "ahrazzle/silinemotron35-30b-v2",
        "base_model": "nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16",
        "base_sha": "a9904d24bcc1d289a1950fa9d2b978c47cf903b9",
        "license": "other",
        "license_name": "openmdw-1.1",
        "license_link": "https://huggingface.co/nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16/blob/a9904d24bcc1d289a1950fa9d2b978c47cf903b9/LICENSE",
        "license_source": "upstream_file",
        "strip_quant_config": False,
        "quant_note": None,
        "stripped_tensors": 270,
        "stripped_modalities": ["mtp"],
        "set_language_model_only": False,
        "extra_notice_lines": [
            "Upstream copyright notice: Copyright (c) 2026 NVIDIA CORPORATION & AFFILIATES. All rights reserved.",
            "OpenMDW-1.1 canonical URL: https://openmdw.ai/license/1-1/",
        ],
    },
    {
        "slug": "silimuse_30b_v2",
        "repo_id": "ahrazzle/silimuse-30b-v2",
        "base_model": "meta-models/Muse-Glimmer-30B",
        "base_sha": "1297fd7dfeac4598948a5d15886968435c81c2b7",
        "license": "apache-2.0",
        "license_name": None,
        "license_link": "https://huggingface.co/meta-models/Muse-Glimmer-30B/blob/1297fd7dfeac4598948a5d15886968435c81c2b7/LICENSE",
        "license_source": "upstream_file",
        "strip_quant_config": False,
        "quant_note": None,
        "stripped_tensors": 809,
        "stripped_modalities": ["vision", "multimodal_projector"],
        "set_language_model_only": False,
        "extra_notice_lines": [],
    },
    {
        "slug": "siligemma4_31b_v2",
        "repo_id": "ahrazzle/siligemma4-31b-v2",
        "base_model": "google/gemma-4-31B-it",
        "base_sha": "842da3794eaa0b77d5f08bae87a17459d91ff475",
        "license": "apache-2.0",
        "license_name": None,
        "license_link": "https://ai.google.dev/gemma/docs/gemma_4_license",
        "license_source": "apache_canonical",
        "strip_quant_config": False,
        "quant_note": None,
        "stripped_tensors": 356,
        "stripped_modalities": ["vision", "multimodal_projector"],
        "set_language_model_only": False,
        "extra_notice_lines": [
            "Gemma 4 license redirect (Apache-2.0): https://gemma.ai/resources/apache-2/",
            "Apache-2.0 canonical text URL: https://www.apache.org/licenses/LICENSE-2.0.txt",
        ],
    },
    {
        "slug": "siliqwen4_v2_b2pro",
        "repo_id": "ahrazzle/siliqwen4-v2-b2pro",
        "base_model": "Qwen/Qwen4-35B-A3B",
        "base_sha": "849378c8db0d4537b7c6731738147378729d8920",
        "license": "apache-2.0",
        "license_name": None,
        "license_link": "https://huggingface.co/Qwen/Qwen4-35B-A3B/blob/849378c8db0d4537b7c6731738147378729d8920/LICENSE",
        "license_source": "upstream_file",
        "strip_quant_config": False,
        "quant_note": None,
        "stripped_tensors": 364,
        "stripped_modalities": ["vision", "mtp"],
        "set_language_model_only": True,
        "extra_notice_lines": [
            "Upstream copyright notice: Copyright 2026 Alibaba Cloud",
        ],
    },
]


def _sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def _normalize_lf(raw: bytes) -> bytes:
    txt = raw.decode("utf-8").replace("\r\n", "\n").replace("\r", "\n")
    if not txt.endswith("\n"):
        txt += "\n"
    return txt.encode("utf-8")


def main() -> None:
    req = urllib.request.Request("https://www.apache.org/licenses/LICENSE-2.0.txt", headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=20) as resp:
        if resp.status != 200:
            raise RuntimeError(f"Unexpected HTTP {resp.status} fetching Apache-2.0 text")
        apache_canon = _normalize_lf(resp.read())

    api = HfApi()
    results = {}
    STAGED_DIR.mkdir(parents=True, exist_ok=True)

    for r in REPOS:
        slug = r["slug"]
        repo_id = r["repo_id"]
        info = api.model_info(repo_id=repo_id)
        if info.private is not True:
            raise RuntimeError(f"REFUSING non-private repo {repo_id}")
        parent_sha = info.sha

        cur = CUR_DIR / slug
        stg = STAGED_DIR / slug
        stg.mkdir(parents=True, exist_ok=True)

        # 1. Canonical LICENSE (LF-only)
        if r["license_source"] == "upstream_file":
            lic_bytes = _normalize_lf((UP_DIR / slug / "LICENSE").read_bytes())
        else:
            lic_bytes = apache_canon
        (stg / "LICENSE").write_bytes(lic_bytes)

        # 2. Updated NOTICE_UPSTREAM_LICENSE.txt
        lic_disp = f"{r['license']} ({r['license_name']})" if r["license_name"] else r["license"]
        notice_lines = [
            f"Upstream base model: {r['base_model']} (pinned commit {r['base_sha']})",
            f"Upstream license: {lic_disp}",
            f"Upstream license URL: {r['license_link']}",
            "Full license text: bundled in LICENSE in this repository.",
            *r["extra_notice_lines"],
        ]
        notice_bytes = ("\n".join(notice_lines) + "\n").encode("utf-8")
        (stg / "NOTICE_UPSTREAM_LICENSE.txt").write_bytes(notice_bytes)

        # 3. Cleaned config.json
        cfg = json.loads((cur / "config.json").read_text("utf-8"))
        if r["strip_quant_config"]:
            cfg.pop("quantization_config", None)
        if isinstance(cfg.get("text_config"), dict):
            cfg["text_config"].pop("quantization_config", None)
        if "quantization_config" in cfg:
            raise RuntimeError(f"quantization_config still present in {slug}")
        if r["quant_note"]:
            cfg["sili_vertical_quantization_note"] = r["quant_note"]
        if r["set_language_model_only"]:
            cfg["language_model_only"] = True
        cfg["sili_vertical_text_only"] = True
        cfg["sili_vertical_stripped_tensors"] = int(r["stripped_tensors"])
        if r["stripped_modalities"]:
            cfg["sili_vertical_stripped_modalities"] = list(r["stripped_modalities"])
        cfg_bytes = (json.dumps(cfg, indent=2, sort_keys=True) + "\n").encode("utf-8")
        (stg / "config.json").write_bytes(cfg_bytes)

        # 4. Recompute SHA256SUMS over all current repo files + LICENSE + updated NOTICE + updated config.json
        old_sums = {}
        for line in (cur / "SHA256SUMS").read_text("utf-8").splitlines():
            if line.strip():
                h, fn = line.split("  ", 1)
                old_sums[fn] = h
        new_sums_map = dict(old_sums)
        new_sums_map["LICENSE"] = _sha256_bytes(lic_bytes)
        new_sums_map["NOTICE_UPSTREAM_LICENSE.txt"] = _sha256_bytes(notice_bytes)
        new_sums_map["config.json"] = _sha256_bytes(cfg_bytes)
        sums_bytes = "".join(f"{new_sums_map[fn]}  {fn}\n" for fn in sorted(new_sums_map.keys())).encode("utf-8")
        (stg / "SHA256SUMS").write_bytes(sums_bytes)

        # Commit ONLY metadata files (0 weights touched, strictly private)
        ops = [
            CommitOperationAdd(path_in_repo="LICENSE", path_or_fileobj=lic_bytes),
            CommitOperationAdd(path_in_repo="NOTICE_UPSTREAM_LICENSE.txt", path_or_fileobj=notice_bytes),
            CommitOperationAdd(path_in_repo="config.json", path_or_fileobj=cfg_bytes),
            CommitOperationAdd(path_in_repo="SHA256SUMS", path_or_fileobj=sums_bytes),
        ]
        cr = api.create_commit(
            repo_id=repo_id,
            repo_type="model",
            operations=ops,
            commit_message=f"Add canonical upstream LICENSE, valid license_link notice, and cleaned text-only config.json for {slug}",
            parent_commit=parent_sha,
        )
        post_info = api.model_info(repo_id=repo_id)
        if post_info.private is not True:
            raise RuntimeError(f"POST-COMMIT privacy violation on {repo_id}")
        results[slug] = {
            "repo_id": repo_id,
            "private": bool(post_info.private),
            "parent_sha": parent_sha,
            "phase_a_sha": post_info.sha,
            "license_bytes": len(lic_bytes),
            "license_sha256": _sha256_bytes(lic_bytes),
            "config_sha256": _sha256_bytes(cfg_bytes),
            "sha256sums_entries": len(new_sums_map),
        }
        print(f"[PHASE-A PASS] {repo_id}: {parent_sha[:8]} -> {post_info.sha[:8]} (private={post_info.private}, LICENSE={len(lic_bytes)}B, sums={len(new_sums_map)})")

    (BASE_DIR / "phase_a_commits.json").write_text(json.dumps(results, indent=2, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
