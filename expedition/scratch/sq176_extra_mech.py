#!/usr/bin/env python3
"""Check Schmitt PR-vs-HF diff, RTX3080 receipt parity, Track2 OOM fix presence, and upstream HF links."""
import ast
import difflib
import json
import urllib.request
from pathlib import Path

SNAP = Path.home() / ".cache" / "aletheia-snaps" / "sq176_audit"
STUDY = SNAP / "studies" / "siligoedel-v31-pcwsc-schmitt"
HF = SNAP / "hf_live"

def extract_class(path: Path, name: str) -> list[str]:
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src)
    lines = src.splitlines()
    for node in tree.body:
        if isinstance(node, ast.ClassDef) and node.name == name:
            return lines[node.lineno - 1 : node.end_lineno]
    return []

print("=== 1. DIFF SchmittConfig & SchmittProofLoopStabilizer (PR vs HF) ===")
for cls in ("SchmittConfig", "SchmittProofLoopStabilizer"):
    a = extract_class(STUDY / "siligoedel_v31_core.py", cls)
    b = extract_class(HF / "verify_siligoedel_v3_1.py", cls)
    print(f"--- {cls} ---")
    for line in difflib.unified_diff(a, b, fromfile=f"PR:{cls}", tofile=f"HF:{cls}", n=2):
        print(" ", line)

print("\n=== 2. RTX 3080 3-pass receipt exact values ===")
rtx = json.loads((HF / "rtx3080_8gb_3pass_nvml.json").read_text())
print("pass1_cold:", {k: rtx["pass1_cold"][k] for k in ("load_s", "peak_vram_alloc_gib", "peak_vram_reserved_gib", "rss", "gen") if k in rtx["pass1_cold"]})
print("pass2_warm:", {k: rtx["pass2_warm"][k] for k in ("peak_vram_alloc_gib", "rss") if k in rtx["pass2_warm"]})
print("pass3_soaked:", {k: rtx["pass3_soaked"][k] for k in ("peak_vram_alloc_gib", "rss", "gen") if k in rtx["pass3_soaked"]})
print("teardown:", rtx.get("teardown"))

print("\n=== 3. Check Track 2 OOM fix in run_job_b_track2_pcwsc_drq_build.py ===")
jb = (STUDY / "run_job_b_track2_pcwsc_drq_build.py").read_text(encoding="utf-8")
for i, line in enumerate(jb.splitlines(), 1):
    if any(k in line for k in ("decode_eval_bs", "keep_d4_packed", "teacher_top64", "del opt", "empty_cache", "gc.collect")):
        print(f"  L{i}: {line.strip()[:140]}")

print("\n=== 4. Check upstream HF repos live ===")
for repo in ("PrincetonPLI/Goedel-Prover-V3", "Qwen/Qwen3.8-27B"):
    try:
        req = urllib.request.Request(f"https://huggingface.co/api/models/{repo}", headers={"User-Agent": "aletheia-audit/1.0"})
        with urllib.request.urlopen(req, timeout=20) as r:
            d = json.loads(r.read().decode())
            print(f"  {repo}: sha={d.get('sha')}, private={d.get('private')}, card_base={d.get('cardData', {}).get('base_model')}")
    except Exception as exc:
        print(f"  {repo}: ERROR {exc}")

print("\n=== 5. Check verify_study_cpu.py dead code / sha256_file usage ===")
vsrc = (STUDY / "verify_study_cpu.py").read_text(encoding="utf-8")
print("  sha256_file occurrences:", [i for i, l in enumerate(vsrc.splitlines(), 1) if "sha256_file" in l])

print("\n=== 6. Check PR SHA256SUMS entries ===")
print((STUDY / "SHA256SUMS").read_text(encoding="utf-8"))
