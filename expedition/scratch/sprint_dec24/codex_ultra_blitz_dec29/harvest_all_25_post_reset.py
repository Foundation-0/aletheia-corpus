#!/usr/bin/env python3
"""Unified 00:01Z Post-Reset Cloud ULTRA Harvester (single --effort low pass, 0 tool calls)."""
import argparse
import concurrent.futures
import glob
import json
import os
import pathlib
import subprocess
import time

BASE = pathlib.Path.home() / "Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29"

WAVE1 = [
    ("U1",  "6b33d88b-6560-83ea-8175-671fa6e57140", "cloud_u1_open_conjectures/CLOUD_U1_REPORT.md"),
    ("U3",  "6b33d8a7-74cc-83e9-8921-713d17a0b17d", "cloud_u3_qldpc_records/CLOUD_U3_REPORT.md"),
    ("U4",  "6b33d8a1-8280-83e8-acc9-aa130da7f174", "cloud_u4_shtuka_langlands/CLOUD_U4_REPORT.md"),
    ("U6",  "6b33d895-63d4-83e8-9645-969597f71154", "cloud_u6_pqc_zk_stark/CLOUD_U6_REPORT.md"),
    ("U8",  "6b33d8ad-b738-83e8-83ae-10e4585bb16b", "cloud_u8_equilibrium_physics/CLOUD_U8_REPORT.md"),
    ("U9B", "6b33d9eb-a190-83e9-b261-a63a1c91a15f", "cloud_u9b_symplectic_pde/CLOUD_U9B_REPORT.md"),
    ("U10", "6b33d977-4008-83e8-9ff6-5a15b7ec3178", "cloud_u10_complexity_barriers/CLOUD_U10_REPORT.md"),
    ("U11", "6b33d979-42fc-83e8-b86b-cfb4a8f58166", "cloud_u11_explicit_number_theory/CLOUD_U11_REPORT.md"),
    ("U12", "6b33d97a-4e38-83ea-9e95-43e0240f2164", "cloud_u12_bio_toric_diffusion/CLOUD_U12_REPORT.md"),
    ("U13", "6b33d9e4-1b5c-83e8-8056-26de282d7145", "cloud_u13_laver_self_distributive/CLOUD_U13_REPORT.md"),
]

PRIORITY_ORDER = [
    "C01", "C02", "C03", "C04", "C10", "C14", "C15",
    "C05", "C06", "C07", "C08", "C16", "C18", "C19", "C20",
    "U1", "U3", "U4", "U6", "U8", "U9B", "U10", "U11", "U12", "U13",
]

PROMPT = (
    "CRITICAL: Do NOT run any shell commands, Python scripts, web fetches, or tools. "
    "Output ONLY your complete final report text from your completed work in this thread, "
    "including headline findings, exact numbers/certificates, prior-art status, and verbatim Python/Lean code."
)


def collect_targets():
    by_tag = {}
    for f in sorted(BASE.glob("cloud_wave2_summary_*.json")):
        for r in json.loads(f.read_text()):
            out_md = pathlib.Path(r["out_md"])
            sz = out_md.stat().st_size if out_md.exists() else 0
            if sz < 2048:
                by_tag[r["tag"]] = (r["tag"], r["thread_id"], out_md)
    for tag, uid, rel in WAVE1:
        out_md = BASE / rel
        sz = out_md.stat().st_size if out_md.exists() else 0
        if sz < 2048:
            by_tag[tag] = (tag, uid, out_md)
    ordered = [by_tag[t] for t in PRIORITY_ORDER if t in by_tag]
    for t in sorted(by_tag):
        if t not in PRIORITY_ORDER:
            ordered.append(by_tag[t])
    return ordered


def harvest_one(item):
    tag, uid, out_md = item
    out_md.parent.mkdir(parents=True, exist_ok=True)
    if out_md.exists() and out_md.stat().st_size >= 2048:
        return {"tag": tag, "status": "ALREADY_HARVESTED", "bytes": out_md.stat().st_size, "out_md": str(out_md)}
    log_path = out_md.parent / f"harvest_{tag.lower()}_post_reset.log"
    t0 = time.monotonic()
    cmd = [
        "codex", "exec", "resume", "--cloud", "--skip-git-repo-check",
        "--effort", "low", "-o", str(out_md), uid, PROMPT,
    ]
    try:
        with open(log_path, "wb") as lf:
            proc = subprocess.run(cmd, stdout=lf, stderr=subprocess.STDOUT, timeout=360)
        sz = out_md.stat().st_size if out_md.exists() else 0
        return {
            "tag": tag, "uid": uid, "rc": proc.returncode, "bytes": sz,
            "elapsed_s": round(time.monotonic() - t0, 1),
            "status": "OK" if sz >= 2048 else "SHORT_OR_ERR",
            "out_md": str(out_md),
        }
    except subprocess.TimeoutExpired:
        sz = out_md.stat().st_size if out_md.exists() else 0
        return {
            "tag": tag, "uid": uid, "rc": 124, "bytes": sz,
            "elapsed_s": round(time.monotonic() - t0, 1),
            "status": "TIMEOUT", "out_md": str(out_md),
        }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--list-only", action="store_true")
    ap.add_argument("--max-workers", type=int, default=6)
    ap.add_argument("--tags", nargs="*", default=None)
    args = ap.parse_args()

    targets = collect_targets()
    if args.tags:
        want = set(args.tags)
        targets = [t for t in targets if t[0] in want]

    if args.list_only:
        print(f"targets={len(targets)}")
        for tag, uid, out_md in targets:
            print(f"  {tag:4s} {uid} -> {out_md.name}")
        return

    summary_path = BASE / "harvest_all_25_post_reset_summary.json"
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.max_workers) as ex:
        futs = [ex.submit(harvest_one, t) for t in targets]
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            results.append(r)
            print(f"[{r['tag']}] {r['status']} bytes={r['bytes']} rc={r.get('rc')} t={r.get('elapsed_s')}s", flush=True)
            summary_path.write_text(json.dumps(sorted(results, key=lambda x: x["tag"]), indent=2))
    ok = sum(1 for r in results if r["status"] in ("OK", "ALREADY_HARVESTED"))
    print(f"DONE ok={ok}/{len(results)} summary={summary_path}")


if __name__ == "__main__":
    main()
