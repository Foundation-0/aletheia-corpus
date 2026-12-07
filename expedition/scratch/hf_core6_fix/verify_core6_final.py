#!/usr/bin/env python3
"""Read-only final verification (WEIGHTS=0) of all 6 private Core-8F HF repos after R1 SOP-13 closure."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import sys
import urllib.error
import urllib.request
from huggingface_hub import HfApi, hf_hub_download

sys.path.insert(0, str(Path.home() / "Projects/expedition/scratch/track2b_v2"))
import stage2_certify as s2  # noqa: E402

BASE_DIR = Path.home() / "Projects/expedition/scratch/hf_core6_fix"
FINAL_DIR = BASE_DIR / "final_hf_verified"

EXPECTED_REPOS = [
    ("siligptoss_20b_v2", "ahrazzle/siligptoss-20b-v2", 0, True, "84fb35ec4fb46713753d17d647dd3bfdaf6839bc99843d910f0661dd58b89497"),
    ("silimistral_24b_v2", "ahrazzle/silimistral-24b-v2", 222, False, "375b70de84575539143c5a628be92010ff007b725e19d5ee76bfe9898bf7688f"),
    ("silinemotron35_30b_v2", "ahrazzle/silinemotron35-30b-v2", 270, True, "2d0beb8688abfe9beef598209b29632ab045340c260fea59300caffb50b1cae1"),
    ("silimuse_30b_v2", "ahrazzle/silimuse-30b-v2", 809, False, "be0e2308bce5406a3a451621dbb0b843387515702237ce28081a2ffa147a3555"),
    ("siligemma4_31b_v2", "ahrazzle/siligemma4-31b-v2", 356, False, "5eec973a7000f96d4eec74c536089ef2a26d8f73de8083fa1cb936254ef6d433"),
    ("siliqwen4_v2_b2pro", "ahrazzle/siliqwen4-v2-b2pro", 364, True, "077a4097771946291ca4b302064dc0557d40c4cf3626b0faf898c1468614dd8b"),
]

BINARY_EXTS = {".slqw", ".slqi", ".slgb", ".slhs", ".safetensors", ".bin", ".pt", ".pth", ".gguf"}


def _req(cond: bool, msg: str) -> None:
    if cond is not True:
        raise RuntimeError(f"VERIFY_FAIL: {msg}")


def _http_status(url: str) -> int:
    req = urllib.request.Request(url, method="HEAD", headers={"User-Agent": "Mozilla/5.0"})
    try:
        with urllib.request.urlopen(req, timeout=15) as r:
            return int(r.status)
    except urllib.error.HTTPError as e:
        if e.code == 405:
            req2 = urllib.request.Request(url, method="GET", headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(req2, timeout=15) as r2:
                return int(r2.status)
        return int(e.code)


def main() -> None:
    api = HfApi()
    FINAL_DIR.mkdir(parents=True, exist_ok=True)
    report: dict[str, dict] = {}

    for slug, repo_id, exp_stripped, is_moe, exp_slqw_sha in EXPECTED_REPOS:
        spec = s2.SLUG_TO_SPEC[slug]
        info = api.model_info(repo_id=repo_id)
        _req(info.private is True, f"{repo_id} is NOT private!")
        siblings = sorted(s.rfilename for s in (info.siblings or []))
        _req("stage2_verify_receipt.json" not in siblings, f"{repo_id} still has legacy stage2_verify_receipt.json")
        for req_f in ("LICENSE", "NOTICE_UPSTREAM_LICENSE.txt", "README.md", "SHA256SUMS", "config.json", "stage2_sqnr_receipt.json", "verification_receipt.json", f"{slug}.slqw"):
            _req(req_f in siblings, f"{repo_id} missing {req_f}")

        rdir = FINAL_DIR / slug
        if rdir.exists():
            for p in rdir.iterdir():
                if p.is_file():
                    p.unlink()
        rdir.mkdir(parents=True, exist_ok=True)
        for fn in siblings:
            if any(fn.lower().endswith(ext) for ext in BINARY_EXTS):
                continue
            p = hf_hub_download(repo_id=repo_id, filename=fn, revision=info.sha)
            (rdir / fn).write_bytes(Path(p).read_bytes())

        # Check tags (no mxfp4/fp8, has base_model:quantized)
        tags = list(info.tags or [])
        _req("mxfp4" not in tags and "fp8" not in tags, f"{repo_id} stale quant tags: {tags}")
        _req(f"base_model:quantized:{spec.repo_id}" in tags, f"{repo_id} missing base_model:quantized tag: {tags}")

        # Check SHA256SUMS (all 7 entries)
        sums_lines = [ln for ln in (rdir / "SHA256SUMS").read_text("utf-8").splitlines() if ln.strip()]
        _req(len(sums_lines) == 7, f"{repo_id} SHA256SUMS expected 7 entries, got {len(sums_lines)}")
        sums_map = {}
        for ln in sums_lines:
            h, fn = ln.split("  ", 1)
            sums_map[fn] = h
            if fn == f"{slug}.slqw":
                _req(h == exp_slqw_sha, f"{repo_id} .slqw sha mismatch")
            else:
                got = hashlib.sha256((rdir / fn).read_bytes()).hexdigest()
                _req(got == h, f"{repo_id} SHA256SUMS mismatch on {fn}")

        # Check LICENSE + HTTP 200 license_link
        lic_txt = (rdir / "LICENSE").read_text("utf-8")
        _req(len(lic_txt) > 1000 and "\r" not in lic_txt, f"{repo_id} bad LICENSE")
        if slug == "silinemotron35_30b_v2":
            _req("OpenMDW-1.1" in lic_txt and "NVIDIA CORPORATION" in lic_txt, "nemotron LICENSE missing OpenMDW-1.1 or NVIDIA copyright")
        else:
            _req("Apache License" in lic_txt and "Version 2.0" in lic_txt, f"{repo_id} LICENSE missing Apache-2.0 text")
        if slug == "siliqwen4_v2_b2pro":
            _req("Copyright 2026 Alibaba Cloud" in lic_txt, "qwen4 LICENSE missing Alibaba Cloud copyright")
        lic_http = _http_status(spec.license_link)
        _req(lic_http == 200, f"{repo_id} license_link {spec.license_link} returned HTTP {lic_http}")

        # Check config.json
        cfg = json.loads((rdir / "config.json").read_text("utf-8"))
        _req("quantization_config" not in cfg, f"{repo_id} config.json still has quantization_config")
        _req(cfg.get("sili_vertical_text_only") is True, f"{repo_id} config missing sili_vertical_text_only")
        _req(cfg.get("sili_vertical_stripped_tensors") == exp_stripped, f"{repo_id} config stripped_tensors mismatch")
        if slug == "siliqwen4_v2_b2pro":
            _req(cfg.get("language_model_only") is True, "qwen4 config language_model_only != True")

        # Check stage2_sqnr_receipt.json
        s2_bytes = (rdir / "stage2_sqnr_receipt.json").read_bytes()
        s2_sha = hashlib.sha256(s2_bytes).hexdigest()
        s2_obj = json.loads(s2_bytes.decode("utf-8"))
        _req(s2_obj["schema"] == "siliquant.slqw5_stage2_receipt.v1", f"{repo_id} bad s2 schema")
        _req(s2_obj["status"] == "PASS", f"{repo_id} s2 status != PASS")
        _req(s2_obj["verified_sha256sums_entries"] == 7, f"{repo_id} verified_sha256sums_entries != 7")
        per_t = s2_obj["zeroshot_dequant_sqnr"]["per_tensor"]
        for t in per_t:
            sh = t.get("full_shape", t["shape"])
            nel = 1
            for d in sh:
                nel *= int(d)
            _req(nel >= 256, f"{repo_id} trivial tensor checked: {t['name']} shape={sh}")
            if t["codec"] != "FP32_RAW":
                _req(len(sh) >= 2 and min(sh) >= 2, f"{repo_id} non-2D quantized tensor checked: {t['name']} shape={sh}")
            _req("sampled_elems" in t and "total_elems" in t, f"{repo_id} missing sampled_elems/total_elems in {t['name']}")
        if is_moe:
            _req(any((".expert_" in t["name"].lower() or ".experts." in t["name"].lower()) for t in per_t), f"{repo_id} MoE missing routed expert SQNR")

        # Check verification_receipt.json
        vr = json.loads((rdir / "verification_receipt.json").read_text("utf-8"))
        _req(vr["stage2_standalone_verify_status"] == "PASS", f"{repo_id} vr status != PASS")
        _req(vr["stage2_sqnr_receipt_sha256"] == s2_sha, f"{repo_id} vr receipt sha mismatch")
        for bad_k in ("apros_external_writing_gate", "budget_usd_exact", "delivery_mode", "pulled_from_staging_repo", "staging_revision"):
            _req(bad_k not in vr, f"{repo_id} vr leaks {bad_k}")

        # Check README.md
        rm = (rdir / "README.md").read_text("utf-8")
        _req(s2_sha in rm, f"{repo_id} README missing s2 receipt sha")
        _req(spec.license_link in rm, f"{repo_id} README missing license_link")
        _req("base_model_relation: quantized" in rm, f"{repo_id} README missing base_model_relation")
        _req(s2.ENERGY_DISCLAIMER_VERBATIM in rm, f"{repo_id} README missing NVML disclaimer")
        _req("NOT_RUN_IN_STAGE2" in rm, f"{repo_id} README missing NOT_RUN_IN_STAGE2")
        _req(f"hf download {repo_id} --local-dir" in rm, f"{repo_id} README missing full-repo hf download")
        if exp_stripped > 0:
            _req(str(exp_stripped) in rm, f"{repo_id} README missing stripped tensor count {exp_stripped}")
        if slug == "siligemma4_31b_v2":
            _req("tied to `embed_tokens` (`MXFP8_G32`)" in rm, "gemma4 README missing tied LM head")
            _req("E8_H64" not in rm.split("Block storage rates")[0], "gemma4 README still has phantom E8_H64")
        if not is_moe:
            _req("N/A (dense)" in rm, f"{repo_id} dense README missing N/A (dense)")

        # Run hardened leak/internal-ID scanner
        hyg = s2.scan_dir_no_internal_ids_or_leaks(rdir)
        _req(hyg["leaks"] == 0 and hyg["internal_ids"] == 0 and hyg["apros_prose_clean"] is True, f"{repo_id} leak scan failed")

        report[slug] = {
            "repo_id": repo_id,
            "private": True,
            "commit_sha": info.sha,
            "license_http": lic_http,
            "license_link": spec.license_link,
            "sha256sums_entries": len(sums_lines),
            "stage2_sqnr_receipt_sha256": s2_sha,
            "readme_sha256": sums_map["README.md"],
            "verification_receipt_sha256": sums_map["verification_receipt.json"],
            "config_sha256": sums_map["config.json"],
            "license_sha256": sums_map["LICENSE"],
            "sqnr_gate": s2_obj["sqnr_gate"],
            "per_tensor": [
                {
                    "codec": t["codec"],
                    "name": t["name"],
                    "full_shape": t["full_shape"],
                    "sampling_mode": t["sampling_mode"],
                    "sampled_elems": t["sampled_elems"],
                    "total_elems": t["total_elems"],
                    "sqnr_db": t["sqnr_db"],
                }
                for t in per_t
            ],
            "hygiene": hyg,
            "tags": tags,
        }
        print(f"[VERIFIED PASS] {repo_id}@{info.sha[:8]} private=True sums=7/7 min={s2_obj['sqnr_gate']['min_sqnr_db']:.4f}dB qmean={s2_obj['sqnr_gate']['quantized_mean_sqnr_db']:.4f}dB tensors={len(per_t)} leaks=0")

    (BASE_DIR / "final_verification_report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("\nALL 6/6 PRIVATE REPOS VERIFIED PASS!")


if __name__ == "__main__":
    main()
