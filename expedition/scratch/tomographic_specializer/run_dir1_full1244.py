#!/usr/bin/env python3
import hashlib
import json
import os
import subprocess
import sys
import time
from pathlib import Path

BASE_ST = "[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--thinkingmachines--Inkling-2-Mini-Base/snapshots/b733a3f3232b24bf3f8015d80ca16705d972d40a/model-00001-of-00001.safetensors"
POST_ST = "[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--thinkingmachines--Inkling-2-Mini/snapshots/c9d028302cd0f035fdf8e7e91f089a4ce94d2195/model-00001-of-00001.safetensors"
TOK = "[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--thinkingmachines--Inkling-2-Mini-Base/snapshots/b733a3f3232b24bf3f8015d80ca16705d972d40a/tokenizer.json"
ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer")
OUT = ROOT / "full_run"
OUT.mkdir(parents=True, exist_ok=True)
PY = "[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3"
ENV = {**os.environ, "CUDA_VISIBLE_DEVICES": "", "PYTHONDONTWRITEBYTECODE": "1", "HF_HUB_OFFLINE": "1"}

t0 = time.monotonic()
r1 = subprocess.run(
    [PY, "-I", "-B", str(ROOT / "tomographic_specializer_engine.py"),
     "--base", BASE_ST, "--post", POST_ST, "--tokenizer", TOK, "--out-dir", str(OUT)],
    env=ENV, capture_output=True, text=True,
)
(OUT / "engine.log").write_text(r1.stdout + "\n---STDERR---\n" + r1.stderr)
t1 = time.monotonic()
print(f"ENGINE rc={r1.returncode} elapsed={t1-t0:.1f}s")
if r1.returncode != 0:
    print("ENGINE_TAIL:", "\n".join((r1.stderr or r1.stdout).splitlines()[-12:]))
    sys.exit(r1.returncode)

report = OUT / "TOMOGRAPHY_DISCOVERY_REPORT.json"
r2 = subprocess.run(
    [PY, "-I", "-B", str(ROOT / "deterministic_auditor.py"),
     "--report", str(report), "--out-dir", str(OUT)],
    env=ENV, capture_output=True, text=True,
)
(OUT / "auditor.log").write_text(r2.stdout + "\n---STDERR---\n" + r2.stderr)
t2 = time.monotonic()
print(f"AUDITOR rc={r2.returncode} elapsed={t2-t1:.1f}s")
for name in ["TOMOGRAPHY_DISCOVERY_REPORT.json", "AUDIT_RESULT.json", "INKLING2_SPECIALIZATION_BLUEPRINT.json"]:
    p = OUT / name
    if p.exists():
        h = hashlib.sha256(p.read_bytes()).hexdigest()[:16]
        print(f"FILE {name} bytes={p.stat().st_size} sha256={h}")
if (OUT / "AUDIT_RESULT.json").exists():
    ar = json.loads((OUT / "AUDIT_RESULT.json").read_text())
    print("VERDICT:", ar.get("overall_verdict"), "GATES:", {k: v.get("passed") for k, v in ar.get("gates", {}).items()})
sys.exit(r2.returncode)
