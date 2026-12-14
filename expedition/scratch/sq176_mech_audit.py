#!/usr/bin/env python3
"""Independent mechanical verification of PR #176 + live HF SiliGoedel-V3.1 snapshot."""
import ast
import difflib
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


def run_check_sh_isolated() -> None:
    print("=== 1. ISOLATED check.sh + 3-MODE R4 PARITY ===")
    with tempfile.TemporaryDirectory(prefix="sq176_test_") as td:
        work = Path(td) / "studies" / "siligoedel-v31-pcwsc-schmitt"
        shutil.copytree(STUDY, work)
        env = os.environ.copy()
        env["CUDA_VISIBLE_DEVICES"] = ""
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        env["HF_HUB_OFFLINE"] = "1"
        proc = subprocess.run(
            ["bash", "check.sh"],
            cwd=str(work),
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        print(f"check.sh RC={proc.returncode}")
        print("--- stdout ---")
        print(proc.stdout.strip())
        if proc.stderr.strip():
            print("--- stderr ---")
            print(proc.stderr.strip())
        pycaches = list(work.rglob("__pycache__"))
        print(f"__pycache__ dirs after check.sh: {len(pycaches)}")

        # Also run verify_study_cpu.py directly in 3 modes and check byte-exact stdout + 0 stderr
        outs = []
        for mode in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
            p = subprocess.run(
                ["python3", *mode, "verify_study_cpu.py"],
                cwd=str(work),
                env=env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            print(f"verify_study_cpu.py {' '.join(mode)}: RC={p.returncode}, stdout={len(p.stdout)}B, stderr={len(p.stderr)}B")
            if p.stderr:
                print("  STDERR:", p.stderr[:400])
            outs.append(p.stdout)
        print(f"3-mode byte-identical stdout: {outs[0] == outs[1] == outs[2]}")
        print("--- verify_study_cpu.py stdout ---")
        print(outs[0].strip())

        # Check siligoedel_v31_core.py --self-test (if supported) and hf_live/verify_siligoedel_v3_1.py --self-test
        for label, script_path in [
            ("PR siligoedel_v31_core.py", work / "siligoedel_v31_core.py"),
            ("HF verify_siligoedel_v3_1.py", HF_LIVE / "verify_siligoedel_v3_1.py"),
        ]:
            # copy HF script to work tmp to avoid writing anything in SNAP
            run_p = script_path
            if script_path.parent == HF_LIVE:
                run_p = Path(td) / "verify_siligoedel_v3_1.py"
                shutil.copy2(script_path, run_p)
            p = subprocess.run(
                ["python3", "-I", "-B", str(run_p), "--help"],
                cwd=str(work),
                env=env,
                capture_output=True,
                text=True,
                timeout=30,
            )
            print(f"{label} --help: RC={p.returncode}")
            for line in p.stdout.splitlines():
                if any(k in line.lower() for k in ("self-test", "selftest", "test", "schmitt", "verify", "cpu")):
                    print("  ", line)

        # Try running selftest if mentioned
        for flag in ("--self-test", "--selftest", "--cpu-selftest"):
            p = subprocess.run(
                ["python3", "-I", "-B", str(work / "siligoedel_v31_core.py"), flag],
                cwd=str(work),
                env=env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            if p.returncode == 0:
                print(f"siligoedel_v31_core.py {flag}: RC=0")
                print(p.stdout.strip()[-1200:])
                break


def check_ast_and_weights() -> None:
    print("\n=== 2. AST BARE ASSERT & WEIGHTS=0 AUDIT ===")
    weight_exts = {".safetensors", ".slqw", ".bin", ".pt", ".pth", ".gguf", ".onnx", ".ckpt", ".npz", ".npy"}
    weight_hits = [str(p.relative_to(STUDY)) for p in STUDY.rglob("*") if p.is_file() and p.suffix.lower() in weight_exts]
    print(f"PR WEIGHTS hits: {weight_hits} (count={len(weight_hits)})")

    py_files = sorted(list(STUDY.rglob("*.py")) + list(HF_LIVE.rglob("*.py")))
    for pf in py_files:
        src = pf.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(pf))
        asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        rel = pf.relative_to(SNAP)
        print(f"  AST {rel}: lines={len(src.splitlines())}, bare_asserts={len(asserts)} {asserts[:10]}")


def check_hygiene() -> None:
    print("\n=== 3. HYGIENE & LEAK SCAN (ALL 22 SNAPSHOT FILES) ===")
    patterns = {
        "internal_id": re.compile(
            r"\b(?:Track\s+S\d+|EXP-[A-Z0-9_-]+|LPI-\d+|SOP-\d+|CS-\d+|AUDIT-[A-Z0-9_-]+|KG-\d+|#45\d\d|#7\d\d\d)\b"
        ),
        "host_path": re.compile(r"/home/[A-Za-z0-9_.-]+|/Users/[A-Za-z0-9_.-]+|\bshahid\b|Projects/expedition|aletheia-snaps"),
        "secret": re.compile(r"\b(?:ghp_[A-Za-z0-9]{20,}|hf_[A-Za-z0-9]{20,}|sk-[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16})\b|BEGIN [A-Z ]*PRIVATE KEY|\bchabi\b"),
        "wc_priv": re.compile(r"WC_PRIV|HOLD_PRIVATE_TOS|HOLD_PRIVATE", re.I),
        "ai_vendor_cli": re.compile(
            r"\b(?:anthropic|claude|openai|gpt-[0-9]|gemini-[0-9]|mistral|vibe|codex|devin|hermes|opencode|qwen4-max|muse-ember|muse-wonder|commandcode|swarm_wait|kaizen-core|council-router|aletheia)\b",
            re.I,
        ),
        "todo_marker": re.compile(r"\b(?:TODO|FIXME|XXX|HACK)\b"),
    }
    for fpath in sorted(p for p in SNAP.rglob("*") if p.is_file()):
        rel = str(fpath.relative_to(SNAP))
        text = fpath.read_text(encoding="utf-8", errors="replace")
        for pname, pat in patterns.items():
            hits = []
            for idx, line in enumerate(text.splitlines(), 1):
                for m in pat.finditer(line):
                    hits.append((idx, m.group(0), line.strip()[:140]))
            if hits:
                print(f"  [{pname}] {rel}: {len(hits)} hits")
                for ln, tok, snip in hits[:8]:
                    print(f"    L{ln}: {tok!r} | {snip}")


def check_diff_core_vs_hf() -> None:
    print("\n=== 4. DIFF: PR siligoedel_v31_core.py vs HF verify_siligoedel_v3_1.py ===")
    a = (STUDY / "siligoedel_v31_core.py").read_text(encoding="utf-8").splitlines()
    b = (HF_LIVE / "verify_siligoedel_v3_1.py").read_text(encoding="utf-8").splitlines()
    diff = list(difflib.unified_diff(a, b, fromfile="PR/siligoedel_v31_core.py", tofile="HF/verify_siligoedel_v3_1.py", n=2))
    print(f"Unified diff lines: {len(diff)}")
    for line in diff[:120]:
        print(" ", line)
    if len(diff) > 120:
        print(f"  ... ({len(diff) - 120} more diff lines)")


def check_receipts_and_nvml() -> None:
    print("\n=== 5. SEALED RECEIPTS & NVML TELEMETRY SUMMARY ===")
    for name, path in [
        ("STAGE1_VERDICT", STUDY / "receipts" / "STAGE1_VERDICT.json"),
        ("a100_head_to_head", STUDY / "receipts" / "a100_head_to_head_telemetry.json"),
        ("lean_eval_80", STUDY / "receipts" / "lean_eval_80_report.json"),
        ("track2_summary", STUDY / "receipts" / "track2_pcwsc_cloud_log_summary.json"),
        ("hf_cloud_build", HF_LIVE / "cloud_build_telemetry.json"),
        ("hf_rtx3080_3pass", HF_LIVE / "rtx3080_8gb_3pass_nvml.json"),
    ]:
        data = json.loads(path.read_text(encoding="utf-8"))
        print(f"\n--- {name} ({path.name}) top-level keys: {list(data.keys())} ---")
        raw = path.read_text(encoding="utf-8")
        # Check PUE / uncontrolled variable disclaimer presence
        disc_phrases = [
            "Energy readings are not guaranteed to be consistent due to uncontrollable variables",
            "thermal state",
            "ambient temperature",
            "fan curve",
            "dynamic power limits",
            "PUE",
        ]
        found = [p for p in disc_phrases if p.lower() in raw.lower()]
        print(f"  Disclaimer substrings found: {found}")


if __name__ == "__main__":
    run_check_sh_isolated()
    check_ast_and_weights()
    check_hygiene()
    check_diff_core_vs_hf()
    check_receipts_and_nvml()
