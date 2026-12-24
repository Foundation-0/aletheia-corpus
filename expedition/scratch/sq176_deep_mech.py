#!/usr/bin/env python3
"""Deep mechanical verification: selftests (55/55?), numerical parity, NVML & PUE disclaimer, hygiene double-check."""
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

SNAP = Path.home() / ".cache" / "aletheia-snaps" / "sq176_audit"
STUDY = SNAP / "studies" / "siligoedel-v31-pcwsc-schmitt"
HF_LIVE = SNAP / "hf_live"


def run_selftests() -> None:
    print("=== 1. CPU SELFTESTS (PR core & HF verify_siligoedel_v3_1.py) ===")
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = ""
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["HF_HUB_OFFLINE"] = "1"

    with tempfile.TemporaryDirectory(prefix="sq176_st_") as td:
        work = Path(td) / "study"
        shutil.copytree(STUDY, work)
        hf_copy = Path(td) / "hf"
        shutil.copytree(HF_LIVE, hf_copy)

        # 1a. PR siligoedel_v31_core.py --cpu-selftest (3-mode)
        core_outs = []
        for mode in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
            p = subprocess.run(
                ["python3", *mode, str(work / "siligoedel_v31_core.py"), "--cpu-selftest"],
                cwd=str(work), env=env, capture_output=True, text=True, timeout=120
            )
            print(f"PR siligoedel_v31_core.py --cpu-selftest {' '.join(mode)}: RC={p.returncode}, out={len(p.stdout)}B, err={len(p.stderr)}B")
            if p.stderr:
                print("  STDERR:", p.stderr[:400])
            core_outs.append(p.stdout)
        print(f"PR core --cpu-selftest 3-mode identical: {core_outs[0] == core_outs[1] == core_outs[2]}")
        print("PR core --cpu-selftest output:\n" + core_outs[0].strip())

        # 1b. HF verify_siligoedel_v3_1.py selftest (3-mode)
        hf_outs = []
        for mode in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
            p = subprocess.run(
                ["python3", *mode, str(hf_copy / "verify_siligoedel_v3_1.py"), "selftest"],
                cwd=str(hf_copy), env=env, capture_output=True, text=True, timeout=120
            )
            print(f"\nHF verify_siligoedel_v3_1.py selftest {' '.join(mode)}: RC={p.returncode}, out={len(p.stdout)}B, err={len(p.stderr)}B")
            if p.stderr:
                print("  STDERR:", p.stderr[:400])
            hf_outs.append(p.stdout)
        print(f"HF verify selftest 3-mode identical: {hf_outs[0] == hf_outs[1] == hf_outs[2]}")
        print("HF verify selftest output:\n" + hf_outs[0].strip())

        # 1c. Check grade_v31_receipts.py --help
        p = subprocess.run(
            ["python3", "-I", "-B", str(work / "grade_v31_receipts.py"), "--help"],
            cwd=str(work), env=env, capture_output=True, text=True, timeout=30
        )
        print(f"\ngrade_v31_receipts.py --help: RC={p.returncode}\n" + p.stdout.strip()[:600])


def dump_key_receipt_numbers() -> None:
    print("\n=== 2. KEY RECEIPT NUMBERS & NVML VERBATIM CHECK ===")
    s1 = json.loads((STUDY / "receipts" / "STAGE1_VERDICT.json").read_text())
    a100 = json.loads((STUDY / "receipts" / "a100_head_to_head_telemetry.json").read_text())
    lean = json.loads((STUDY / "receipts" / "lean_eval_80_report.json").read_text())
    t2 = json.loads((STUDY / "receipts" / "track2_pcwsc_cloud_log_summary.json").read_text())
    rtx = json.loads((HF_LIVE / "rtx3080_8gb_3pass_nvml.json").read_text())
    cb = json.loads((HF_LIVE / "cloud_build_telemetry.json").read_text())

    print("[STAGE1_VERDICT]")
    print(json.dumps({
        "release": s1.get("release"),
        "parent_release": s1.get("parent_release"),
        "archive": s1.get("archive"),
        "a100_parity_eval": s1.get("a100_parity_eval"),
        "schmitt_loop_stabilizer": s1.get("schmitt_loop_stabilizer"),
        "nvml_a100_10hz_uncontrolled": s1.get("nvml_a100_10hz_uncontrolled"),
    }, indent=2))

    print("\n[a100_head_to_head_telemetry]")
    print(json.dumps({
        "ancestry": a100.get("ancestry"),
        "eval_parity": a100.get("eval_parity"),
        "energy_disclaimer": a100.get("energy_disclaimer"),
        "arms_summary": {
            k: {sk: v[sk] for sk in v if sk not in ("per_problem", "candidates", "samples")}
            for k, v in a100.get("arms", {}).items()
        }
    }, indent=2))

    print("\n[lean_eval_80_report]")
    print(json.dumps({
        "oracle": lean.get("oracle"),
        "benchmark": lean.get("benchmark"),
        "head_to_head_gates": lean.get("head_to_head_gates"),
        "summary_by_arm": lean.get("summary_by_arm"),
        "total_axiom_violations": lean.get("total_axiom_violations"),
        "unique_candidates_verified": lean.get("unique_candidates_verified"),
        "p6_leanchecker_fresh": lean.get("p6_leanchecker_fresh"),
    }, indent=2))

    print("\n[track2_pcwsc_cloud_log_summary]")
    print(json.dumps(t2, indent=2))

    # Check PUE substring across README.md, STUDY.md, PR_176_BODY.md, and all JSONs
    print("\n=== 3. PUE / UNCONTROLLED ENERGY DISCLAIMER AUDIT ===")
    for p in [
        HF_LIVE / "README.md",
        STUDY / "STUDY.md",
        SNAP / "PR_176_BODY.md",
        STUDY / "receipts" / "STAGE1_VERDICT.json",
        STUDY / "receipts" / "a100_head_to_head_telemetry.json",
        HF_LIVE / "cloud_build_telemetry.json",
        HF_LIVE / "rtx3080_8gb_3pass_nvml.json",
    ]:
        txt = p.read_text(encoding="utf-8")
        lines_with_disc = [
            (i, l.strip())
            for i, l in enumerate(txt.splitlines(), 1)
            if any(w in l.lower() for w in ("uncontrollable", "pue", "energy readings", "ambient temperature", "disclaimer"))
        ]
        print(f"  {p.relative_to(SNAP)}: {len(lines_with_disc)} lines")
        for ln, content in lines_with_disc[:6]:
            print(f"    L{ln}: {content[:180]}")

    # Check if '55' appears anywhere in README/STUDY/verify/core
    print("\n=== 4. SEARCH FOR '55' (SELFTEST COUNT) ACROSS SNAPSHOT ===")
    for p in sorted(SNAP.rglob("*")):
        if p.is_file() and p.suffix in (".md", ".py", ".json", ".sh"):
            txt = p.read_text(encoding="utf-8", errors="replace")
            for i, line in enumerate(txt.splitlines(), 1):
                if re.search(r"\b55\b|55/55|selftest|self.test", line, re.I):
                    if "55" in line:
                        print(f"  {p.relative_to(SNAP)}:L{i}: {line.strip()[:160]}")


def double_check_hygiene_broad() -> None:
    print("\n=== 5. BROAD HYGIENE CHECK (INCLUDING S-TRACKS, #NUMS, NAMES) ===")
    broad_pats = {
        "S_id": re.compile(r"\bS\d{2,3}[a-z]?\b"),
        "hash_num": re.compile(r"#\d{3,5}\b"),
        "email_or_user": re.compile(r"\b(?:shahid|raz)\b", re.I),
        "internal_words": re.compile(r"\b(?:aletheia|kaizen|poolboy|epistemic_rag|expedition|chabi)\b", re.I),
    }
    for p in sorted(SNAP.rglob("*")):
        if p.is_file():
            txt = p.read_text(encoding="utf-8", errors="replace")
            for k, pat in broad_pats.items():
                hits = []
                for i, l in enumerate(txt.splitlines(), 1):
                    for m in pat.finditer(l):
                        hits.append((i, m.group(0), l.strip()[:120]))
                if hits:
                    print(f"  [{k}] {p.relative_to(SNAP)}: {len(hits)} hits")
                    for ln, tok, snip in hits[:8]:
                        print(f"    L{ln}: {tok!r} | {snip}")


if __name__ == "__main__":
    run_selftests()
    dump_key_receipt_numbers()
    double_check_hygiene_broad()
