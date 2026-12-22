import hashlib, pathlib, re, subprocess, json

d = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/collatz")
lean_f = d / "CollatzCycleObstructions.lean"
py_f = d / "verify_collatz_cycles.py"
log_f = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/lpi272e_v2_opus56.jsonl")

# Check claude models used in log
models = {}
first_switch = None
idx = 0
for ln in log_f.read_text(encoding="utf-8", errors="ignore").splitlines():
    if not ln.startswith("{"):
        continue
    try:
        obj = json.loads(ln)
    except Exception:
        continue
    if obj.get("type") == "assistant":
        m = (obj.get("message") or {}).get("model")
        if m:
            idx += 1
            models[m] = models.get(m, 0) + 1
            if first_switch is None and "5-6" not in m:
                first_switch = (idx, m)

lean_src = lean_f.read_text(encoding="utf-8")
py_src = py_f.read_text(encoding="utf-8")
stripped = re.sub(r"/-[\s\S]*?-/", "", lean_src)
stripped = re.sub(r"--.*", "", stripped)
sorry_hits = len(re.findall(r"\bsorry\b|\badmit\b", stripped))
axiom_decls = len(re.findall(r"(?m)^\s*axiom\b", stripped))
guards = len(re.findall(r"#guard_msgs", lean_src))
p_lean = subprocess.run([str(pathlib.Path.home() / ".elan/bin/lean"), str(lean_f)], capture_output=True, text=True, timeout=60)

modes = [
    ["python3", "-I", "-B", str(py_f)],
    ["python3", "-I", "-O", "-B", str(py_f)],
    ["python3", "-I", "-B", "-W", "error", str(py_f)],
]
rcs, hashes = [], []
out0 = ""
for i, cmd in enumerate(modes):
    r = subprocess.run(cmd, capture_output=True, text=True, cwd=str(d), timeout=60)
    rcs.append(r.returncode)
    hashes.append(hashlib.sha256(r.stdout.encode()).hexdigest()[:16])
    if i == 0:
        out0 = r.stdout

print(f"MODELS: {models} first_switch={first_switch}")
print(f"LEAN: rc={p_lean.returncode} bytes={lean_f.stat().st_size} sorry={sorry_hits} axiom_decl={axiom_decls} guards={guards}")
if p_lean.returncode != 0:
    print("LEAN_ERR:", (p_lean.stdout + p_lean.stderr)[:300])
print(f"R4: rcs={rcs} parity={len(set(hashes))==1} hash={hashes[0]} bare_assert={len(re.findall(r'(?m)^\\s*assert\\b', py_src))}")
for ln in out0.strip().splitlines()[-5:]:
    print("PY_TAIL:", ln[:140])
