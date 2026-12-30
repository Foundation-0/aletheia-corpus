#!/usr/bin/env python3
"""Seal zero-leak read-only blinded snapshot for Huang-Rao #3519 all-ranks proof."""
import hashlib
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

SRC = Path.home() / "Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra57_hr3519_all_ranks"
SNAP = Path.home() / ".cache/aletheia-snaps/hr3519_all_ranks_blinded_r1"

if SNAP.exists():
    for root, dirs, files in os.walk(SNAP):
        os.chmod(root, 0o700)
        for f in files:
            os.chmod(Path(root) / f, 0o600)
    shutil.rmtree(SNAP)
SNAP.mkdir(parents=True, exist_ok=True)

COPY_MAP = {
    "ASTRA57_HR3519_REPORT.md": "HR3519_ALL_RANKS_REPORT.md",
    "CLAIMS_SPEC.md": "CLAIMS_SPEC.md",
    "PRIOR_ART_HR3519.md": "PRIOR_ART_HR3519.md",
    "claims.json": "claims.json",
    "verify_hr3519.py": "verify_hr3519.py",
    "independent_recheck.py": "independent_recheck.py",
    "mutate_hr3519.py": "mutate_hr3519.py",
    "run_r4.py": "run_r4.py",
    "R4.json": "R4.json",
}

for src_name, dst_name in COPY_MAP.items():
    data = (SRC / src_name).read_text(encoding="utf-8")
    data = data.replace("ASTRA57_HR3519_REPORT.md", "HR3519_ALL_RANKS_REPORT.md")
    if dst_name == "PRIOR_ART_HR3519.md":
        data = data.replace("OpenAI Codex and Cinna Davis", "prior contributors to #3494")
    (SNAP / dst_name).write_text(data, encoding="utf-8")

def sha_of(name: str) -> str:
    return hashlib.sha256((SNAP / name).read_bytes()).hexdigest()

def write_shasums():
    names = sorted(COPY_MAP.values())
    lines = [f"{sha_of(n)}  {n}\n" for n in names]
    (SNAP / "SHA256SUMS").write_text("".join(lines), encoding="utf-8")

def repin_all():
    # Update pins in verify_hr3519.py
    v_path = SNAP / "verify_hr3519.py"
    v_txt = v_path.read_text(encoding="utf-8")
    for fname in ["claims.json", "CLAIMS_SPEC.md", "HR3519_ALL_RANKS_REPORT.md",
                  "PRIOR_ART_HR3519.md", "mutate_hr3519.py", "run_r4.py", "R4.json"]:
        h = sha_of(fname)
        v_txt = re.sub(
            rf'("{re.escape(fname)}"\s*:\s*")[0-9a-f]{{64}}(")',
            rf"\g<1>{h}\g<2>",
            v_txt,
        )
    v_path.write_text(v_txt, encoding="utf-8")

    # Update auxiliary digest in independent_recheck.py
    ir_path = SNAP / "independent_recheck.py"
    ir_txt = ir_path.read_text(encoding="utf-8")
    aux_names = sorted(["HR3519_ALL_RANKS_REPORT.md", "PRIOR_ART_HR3519.md",
                        "R4.json", "mutate_hr3519.py", "run_r4.py"])
    dig = hashlib.sha256()
    for n in aux_names:
        dig.update((SNAP / n).read_bytes())
    aux_hex = dig.hexdigest()
    ir_txt = re.sub(
        r'digest\.hexdigest\(\)=="[0-9a-f]{64}"',
        f'digest.hexdigest()=="{aux_hex}"',
        ir_txt,
    )
    ir_path.write_text(ir_txt, encoding="utf-8")
    write_shasums()

# Pass 1: repin, run run_r4.py to regenerate R4.json cleanly, then Pass 2 repin!
repin_all()
env = dict(os.environ, CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE="1")
# Run verify and independent_recheck first to verify pins before regenerating R4.json
for script in ["verify_hr3519.py", "independent_recheck.py"]:
    r = subprocess.run([sys.executable, "-I", "-B", script], cwd=SNAP, env=env, capture_output=True, text=True)
    if r.returncode != 0:
        print(f"PRE-R4 FAIL {script}: rc={r.returncode}\n{r.stdout}\n{r.stderr}", file=sys.stderr)
        sys.exit(1)

r4 = subprocess.run([sys.executable, "-I", "-B", "run_r4.py"], cwd=SNAP, env=env, capture_output=True, text=True)
if r4.returncode != 0:
    print(f"R4 GEN FAIL: rc={r4.returncode}\n{r4.stdout}\n{r4.stderr}", file=sys.stderr)
    sys.exit(1)

# Re-pin after fresh R4.json (and re-run R4 once more if needed? Wait: verify_hr3519 pins R4.json,
# while run_r4.py only checks stdout parity, and stdout of verify/recheck doesn't depend on R4.json hash!)
repin_all()

# Final verification pass inside snapshot
for cmd in [
    ["sha256sum", "-c", "SHA256SUMS"],
    [sys.executable, "-I", "-B", "verify_hr3519.py"],
    [sys.executable, "-I", "-B", "independent_recheck.py"],
    [sys.executable, "-I", "-B", "mutate_hr3519.py"],
    [sys.executable, "-I", "-B", "run_r4.py"],
]:
    r = subprocess.run(cmd, cwd=SNAP, env=env, capture_output=True, text=True)
    print(f"CMD {' '.join(cmd[-2:])}: rc={r.returncode} stderr_b={len(r.stderr)}")
    if r.returncode != 0:
        print(r.stdout[:500])
        print(r.stderr[:500], file=sys.stderr)
        sys.exit(1)

# Re-pin after run_r4.py rewrote R4.json (identical content? Check sha256sum -c!)
r_sha = subprocess.run(["sha256sum", "-c", "SHA256SUMS"], cwd=SNAP, env=env, capture_output=True, text=True)
if r_sha.returncode != 0:
    repin_all()
    r_sha = subprocess.run(["sha256sum", "-c", "SHA256SUMS"], cwd=SNAP, env=env, capture_output=True, text=True)
    if r_sha.returncode != 0:
        print("SHA256SUMS mismatch after final repin!", file=sys.stderr)
        sys.exit(1)

# Strict leak scan
LEAK_RE = re.compile(r"(astra|codex|openai|gpt-|claude|opus|anthropic|gemini|vibe|mistral|aletheia|lpi-|sop-|shahid)", re.I)
leaks = []
for p in sorted(SNAP.iterdir()):
    if p.is_file():
        for lineno, line in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
            m = LEAK_RE.search(line)
            if m:
                leaks.append(f"{p.name}:{lineno}:{m.group(0)}")
print(f"SNAP_LEAK_SCAN={len(leaks)}")
if leaks:
    for l in leaks[:20]:
        print("LEAK:", l)
    sys.exit(2)

# Seal read-only
for p in SNAP.iterdir():
    os.chmod(p, 0o444)
os.chmod(SNAP, 0o555)
print(f"SEALED_RO_OK: {SNAP}")
