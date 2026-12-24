import ast
import hashlib
import json
import os
import re
import resource
import subprocess
import sys
from pathlib import Path

SNAP = Path.home() / ".cache" / "aletheia-snaps" / "tubeguard_pr182_audit"
STUDY = SNAP / "siliquant" / "studies" / "wilkinson-tubeguard-unification"
BENCH = STUDY / "brev_sm120_bench"

env = os.environ.copy()
env["CUDA_VISIBLE_DEVICES"] = ""
env["HF_HUB_OFFLINE"] = "1"
env["PYTHONDONTWRITEBYTECODE"] = "1"
env["WEIGHTS"] = "0"

cmds = [
    ("verify_-I_-B", ["python3", "-I", "-B", str(STUDY / "verify_wilkinson_tubeguard.py"), "--receipts-dir", str(STUDY / "receipts"), "--json"]),
    ("verify_-I_-O_-B", ["python3", "-I", "-O", "-B", str(STUDY / "verify_wilkinson_tubeguard.py"), "--receipts-dir", str(STUDY / "receipts")]),
    ("verify_-I_-B_-W_error", ["python3", "-I", "-B", "-W", "error", str(STUDY / "verify_wilkinson_tubeguard.py"), "--receipts-dir", str(STUDY / "receipts")]),
    ("mutations_-I_-B", ["python3", "-I", "-B", str(STUDY / "test_mutations.py")]),
    ("mutations_-I_-O_-B", ["python3", "-I", "-O", "-B", str(STUDY / "test_mutations.py")]),
    ("mutations_-I_-B_-W_error", ["python3", "-I", "-B", "-W", "error", str(STUDY / "test_mutations.py")]),
    ("golden_-I_-B", ["python3", "-I", "-B", str(BENCH / "golden_cpu_ref.py")]),
    ("golden_-I_-O_-B", ["python3", "-I", "-O", "-B", str(BENCH / "golden_cpu_ref.py")]),
    ("golden_-I_-B_-W_error", ["python3", "-I", "-B", "-W", "error", str(BENCH / "golden_cpu_ref.py")]),
    ("bash_-n_brev", ["bash", "-n", str(BENCH / "run_brev_sm120_bench.sh")]),
]

print("=== 1. 3-MODE PYTHON PARITY & MUTATION SUITE (ON READ-ONLY SNAPSHOT) ===")
results = {}
for label, cmd in cmds:
    proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
    results[label] = {
        "rc": proc.returncode,
        "stdout_len": len(proc.stdout),
        "stderr_len": len(proc.stderr),
        "stdout_tail": proc.stdout.strip().splitlines()[-3:] if proc.stdout.strip() else [],
        "stderr": proc.stderr.strip()[:300],
    }
    print(f"[{label}] rc={proc.returncode} stdout={len(proc.stdout)}B stderr={len(proc.stderr)}B")
    if proc.returncode != 0 or proc.stderr.strip():
        print("  ERR:", proc.stderr.strip()[:300])
    if label == "verify_-I_-B":
        Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vibe_e40_verifier_out.json").write_text(proc.stdout, encoding="utf-8")
    elif label == "mutations_-I_-B":
        print("  MUTATIONS:", " | ".join(proc.stdout.strip().splitlines()[-5:]))
    elif label == "golden_-I_-B":
        print("  GOLDEN:", " | ".join(proc.stdout.strip().splitlines()[-3:]))

ru = resource.getrusage(resource.RUSAGE_CHILDREN)
peak_mib = ru.ru_maxrss / 1024.0
print(f"Peak child RSS across all subprocesses: {peak_mib:.2f} MiB")

# Check syntax compile of all 5 Python files
py_files = sorted(SNAP.rglob("*.py"))
print(f"\n=== 2. AST BARE-ASSERT & SYNTAX CHECK ({len(py_files)} Python files) ===")
for pf in py_files:
    src = pf.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(pf))
    compile(src, str(pf), "exec")
    asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    rel = pf.relative_to(SNAP)
    print(f"  {rel}: syntax=OK bare_asserts={len(asserts)} lines={asserts[:10]}")

# Check __pycache__ / .pyc
pyc_found = list(SNAP.rglob("*.pyc")) + list(SNAP.rglob("__pycache__"))
print(f"\n=== 3. PYCACHE CHECK: {len(pyc_found)} artifacts ===")

# Public-repo hygiene scan across all 16 staged files
print("\n=== 4. PUBLIC-REPO HYGIENE SCAN (ALL 16 STAGED FILES) ===")
patterns = {
    "unix_home_path": re.compile(r"/home/[A-Za-z0-9_.-]+|/Users/[A-Za-z0-9_.-]+"),
    "internal_id": re.compile(r"\b(EXP-[A-Z0-9_-]+|LPI-[0-9]+[a-z]?|SOP-[0-9]+[a-z]?|VIBE-E[0-9]+|Track\s+S[0-9]+|CS-[0-9]+|AUDIT-[A-Z0-9-]+|KG-[0-9]+)\b"),
    "ai_vendor_or_cli": re.compile(r"\b(claude|anthropic|gemini|deepmind|openai|chatgpt|gpt-[456]|mistral|codex|devin|opencode|hermes|commandcode|cursor|copilot|windsurf|vibe\s+cli|aletheia)\b", re.I),
    "secret_like": re.compile(r"(sk-[A-Za-z0-9]{20,}|hf_[A-Za-z0-9]{20,}|ghp_[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16}|BEGIN\s+(RSA|OPENSSH|EC)\s+PRIVATE\s+KEY)"),
}
all_files = sorted(p for p in SNAP.rglob("*") if p.is_file())
print(f"Scanning {len(all_files)} files...")
hits_total = 0
for f in all_files:
    rel = f.relative_to(SNAP)
    txt = f.read_text(encoding="utf-8", errors="replace")
    for pname, pat in patterns.items():
        for i, line in enumerate(txt.splitlines(), 1):
            for m in pat.finditer(line):
                hits_total += 1
                print(f"  HIT [{pname}] {rel}:{i}: {m.group(0)!r}  || {line.strip()[:140]}")
print(f"Total hygiene regex hits: {hits_total}")
