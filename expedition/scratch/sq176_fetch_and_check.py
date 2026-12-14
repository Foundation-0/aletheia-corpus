#!/usr/bin/env python3
"""Fetch PR #176 + live HF metadata/files into snapshot and run full offline verification."""
import ast
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import urllib.request
from pathlib import Path

PR_SHA = "76a98972497c5a267cfb8b8f271954f538102e2a"
HF_REV = "020dcc236658bccea66688d305d66fcbd333c849"
PARENT_REV = "ef8dafdd2f8dc7b6ce12b1b98b99c26da94f708c"

PR_FILES = [
    "studies/siligoedel-v31-pcwsc-schmitt/SHA256SUMS",
    "studies/siligoedel-v31-pcwsc-schmitt/STUDY.md",
    "studies/siligoedel-v31-pcwsc-schmitt/check.sh",
    "studies/siligoedel-v31-pcwsc-schmitt/grade_v31_receipts.py",
    "studies/siligoedel-v31-pcwsc-schmitt/receipts/STAGE1_VERDICT.json",
    "studies/siligoedel-v31-pcwsc-schmitt/receipts/a100_head_to_head_telemetry.json",
    "studies/siligoedel-v31-pcwsc-schmitt/receipts/lean_eval_80_report.json",
    "studies/siligoedel-v31-pcwsc-schmitt/receipts/track2_pcwsc_cloud_log_summary.json",
    "studies/siligoedel-v31-pcwsc-schmitt/run_job_a_v3_baseline_and_track1.py",
    "studies/siligoedel-v31-pcwsc-schmitt/run_job_b_track2_pcwsc_drq_build.py",
    "studies/siligoedel-v31-pcwsc-schmitt/siligoedel_v31_core.py",
    "studies/siligoedel-v31-pcwsc-schmitt/verify_study_cpu.py",
]

HF_SMALL_TEXT_FILES = [
    "LICENSE",
    "NOTICE_UPSTREAM_LICENSE.txt",
    "README.md",
    "SHA256SUMS",
    "STAGE1_VERDICT.json",
    "a100_head_to_head_telemetry.json",
    "chat_template.jinja",
    "cloud_build_telemetry.json",
    "config.json",
    "generation_config.json",
    "lean_eval_80_report.json",
    "rtx3080_8gb_3pass_nvml.json",
    "tokenizer_config.json",
    "verify_siligoedel_v3_1.py",
]

HF_STREAM_HASH_ONLY = [
    "merges.txt",
    "vocab.json",
]

HF_LFS_API_ONLY = [
    "siligoedel_v3.slqw",
    "lora_k1_recovery.safetensors",
    "tokenizer.json",
]


def http_get_bytes(url: str) -> bytes:
    req = urllib.request.Request(url, headers={"User-Agent": "aletheia-audit/1.0"})
    with urllib.request.urlopen(req, timeout=60) as resp:
        return resp.read()


def http_stream_sha256(url: str) -> tuple[str, int]:
    req = urllib.request.Request(url, headers={"User-Agent": "aletheia-audit/1.0"})
    h = hashlib.sha256()
    n = 0
    with urllib.request.urlopen(req, timeout=120) as resp:
        while True:
            chunk = resp.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
            n += len(chunk)
    return h.hexdigest(), n


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def main() -> None:
    snap = Path.home() / ".cache" / "aletheia-snaps" / "sq176_audit"
    if snap.exists():
        subprocess.run(["chmod", "-R", "u+w", str(snap)], check=True)
        shutil.rmtree(snap)
    snap.mkdir(parents=True, exist_ok=True)

    # 1. Fetch all 12 PR files
    pr_hashes = {}
    for rel in PR_FILES:
        url = f"https://raw.githubusercontent.com/Moissanite-Labs/siliquant/{PR_SHA}/{rel}"
        data = http_get_bytes(url)
        dest = snap / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        pr_hashes[rel] = (sha256_bytes(data), len(data))
    (snap / "studies/siligoedel-v31-pcwsc-schmitt/check.sh").chmod(0o755)
    print(f"[PR] Fetched {len(PR_FILES)} files at {PR_SHA}")

    # 2. Fetch PR body
    pr_body = subprocess.check_output(
        ["gh", "pr", "view", "176", "--repo", "Moissanite-Labs/siliquant", "--json", "body", "--jq", ".body"],
        text=True,
    )
    (snap / "PR_176_BODY.md").write_text(pr_body, encoding="utf-8")
    print(f"[PR] Saved PR_176_BODY.md ({len(pr_body)} bytes)")

    # 3. Fetch HF tree metadata for LFS verification
    tree_url = f"https://huggingface.co/api/models/ahrazzle/SiliGoedel-V3.1/tree/{HF_REV}"
    tree_data = json.loads(http_get_bytes(tree_url).decode("utf-8"))
    tree_map = {item["path"]: item for item in tree_data}

    parent_tree_url = f"https://huggingface.co/api/models/ahrazzle/SiliGoedel-V3/tree/{PARENT_REV}"
    parent_tree = {item["path"]: item for item in json.loads(http_get_bytes(parent_tree_url).decode("utf-8"))}

    # Fetch HF small files into temp dict first so we can verify SHA256SUMS and compare overlaps
    hf_fetched: dict[str, bytes] = {}
    hf_hashes: dict[str, tuple[str, int]] = {}
    for fname in HF_SMALL_TEXT_FILES:
        url = f"https://huggingface.co/ahrazzle/SiliGoedel-V3.1/raw/{HF_REV}/{fname}"
        data = http_get_bytes(url)
        hf_fetched[fname] = data
        hf_hashes[fname] = (sha256_bytes(data), len(data))

    for fname in HF_STREAM_HASH_ONLY:
        url = f"https://huggingface.co/ahrazzle/SiliGoedel-V3.1/raw/{HF_REV}/{fname}"
        h, n = http_stream_sha256(url)
        hf_hashes[fname] = (h, n)

    for fname in HF_LFS_API_ONLY:
        item = tree_map[fname]
        hf_hashes[fname] = (item["lfs"]["oid"], item["size"])

    # Verify HF SHA256SUMS (all 18 entries)
    hf_sums_lines = [l.strip() for l in hf_fetched["SHA256SUMS"].decode("utf-8").splitlines() if l.strip()]
    hf_sum_ok = 0
    hf_sum_mismatches = []
    for line in hf_sums_lines:
        expected_h, fname = line.split(None, 1)
        fname = fname.strip()
        actual_h, size = hf_hashes.get(fname, (None, None))
        if actual_h == expected_h:
            hf_sum_ok += 1
        else:
            hf_sum_mismatches.append((fname, expected_h, actual_h))
    print(f"[HF] SHA256SUMS verified: {hf_sum_ok}/{len(hf_sums_lines)} OK, mismatches={hf_sum_mismatches}")

    # Verify parent link bit-exactness
    for wfile in ["siligoedel_v3.slqw", "lora_k1_recovery.safetensors"]:
        v31_lfs = tree_map[wfile]["lfs"]["oid"]
        v31_sz = tree_map[wfile]["size"]
        v3_lfs = parent_tree[wfile]["lfs"]["oid"]
        v3_sz = parent_tree[wfile]["size"]
        print(
            f"[HF-PARENT] {wfile}: match={v31_lfs == v3_lfs and v31_sz == v3_sz} "
            f"size={v31_sz} sha256={v31_lfs}"
        )

    # Compare overlapping files between HF and PR #176
    overlap_pairs = [
        ("STAGE1_VERDICT.json", "studies/siligoedel-v31-pcwsc-schmitt/receipts/STAGE1_VERDICT.json"),
        ("a100_head_to_head_telemetry.json", "studies/siligoedel-v31-pcwsc-schmitt/receipts/a100_head_to_head_telemetry.json"),
        ("lean_eval_80_report.json", "studies/siligoedel-v31-pcwsc-schmitt/receipts/lean_eval_80_report.json"),
        ("verify_siligoedel_v3_1.py", "studies/siligoedel-v31-pcwsc-schmitt/siligoedel_v31_core.py"),
    ]
    differing_overlaps = []
    for hf_name, pr_rel in overlap_pairs:
        h_hf, s_hf = hf_hashes[hf_name]
        h_pr, s_pr = pr_hashes[pr_rel]
        ident = (h_hf == h_pr)
        print(f"[OVERLAP] HF:{hf_name} ({s_hf} B, {h_hf[:16]}) vs PR:{pr_rel} ({s_pr} B, {h_pr[:16]}) -> identical={ident}")
        if not ident:
            differing_overlaps.append(hf_name)

    # Write live HF snapshot files into snap/hf_live/
    hf_snap_files = [
        "README.md",
        "NOTICE_UPSTREAM_LICENSE.txt",
        "SHA256SUMS",
        "LICENSE",
        "config.json",
        "generation_config.json",
        "cloud_build_telemetry.json",
        "rtx3080_8gb_3pass_nvml.json",
    ] + differing_overlaps
    hf_dir = snap / "hf_live"
    hf_dir.mkdir(parents=True, exist_ok=True)
    for fname in hf_snap_files:
        (hf_dir / fname).write_bytes(hf_fetched[fname])
    print(f"[SNAP] Wrote {len(hf_snap_files)} HF files into {hf_dir}: {hf_snap_files}")

    # List all files in snap and total size
    all_snap_files = sorted(p for p in snap.rglob("*") if p.is_file())
    total_bytes = sum(p.stat().st_size for p in all_snap_files)
    print(f"[SNAP] Total files: {len(all_snap_files)}, total bytes: {total_bytes:,}")
    for p in all_snap_files:
        print(f"  - {p.relative_to(snap)} ({p.stat().st_size:,} B)")


if __name__ == "__main__":
    main()
