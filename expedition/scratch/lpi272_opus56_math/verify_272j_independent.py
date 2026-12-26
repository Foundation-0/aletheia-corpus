import hashlib, json, pathlib, re, subprocess

d = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/kirchhoff")
lean_f = d / "KirchhoffSchurFoster.lean"
py_f = d / "verify_kirchhoff_foster.py"
rep_f = d / "REPORT_LPI272J_KIRCHHOFF.md"
log_f = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/lpi272j_opus56.jsonl")

models = {}
first_sw = None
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
            if first_sw is None and "5-6" not in m:
                first_sw = (idx, m)

lean_src = lean_f.read_text(encoding="utf-8")
py_src = py_f.read_text(encoding="utf-8")
rep_src = rep_f.read_text(encoding="utf-8")

stripped = re.sub(r"/-[\s\S]*?-/", "", lean_src)
stripped = re.sub(r"--.*", "", stripped)
sorry_hits = len(re.findall(r"\bsorry\b|\badmit\b", stripped))
axiom_decls = len(re.findall(r"(?m)^\s*axiom\b", stripped))
imports = re.findall(r"(?m)^\s*import\s+.*", stripped)
guards = len(re.findall(r"#guard_msgs", lean_src))
zero_ax = len(re.findall(r"does not depend on any axioms", lean_src))
propext_ax = len(re.findall(r"depends on axioms:", lean_src))

p_lean = subprocess.run([str(pathlib.Path.home() / ".elan/bin/lean"), str(lean_f)], capture_output=True, text=True, timeout=120)

modes = [
    ["python3", "-I", "-B", str(py_f)],
    ["python3", "-I", "-O", "-B", str(py_f)],
    ["python3", "-I", "-B", "-W", "error", str(py_f)],
]
rcs, hashes, stderrs = [], [], []
out0 = ""
for i, cmd in enumerate(modes):
    r = subprocess.run(cmd, capture_output=True, text=True, cwd=str(d), timeout=120)
    rcs.append(r.returncode)
    hashes.append(hashlib.sha256(r.stdout.encode()).hexdigest()[:16])
    stderrs.append(len(r.stderr))
    if i == 0:
        out0 = r.stdout

bare_assert = len(re.findall(r"(?m)^\s*assert\b", py_src))
floats = len(re.findall(r"\bfloat\s*\(", py_src))
dashes = sum(s.count("\u2014") + s.count("\u2013") for s in (lean_src, py_src, rep_src))

print(f"MODELS: {models} first_switch={first_sw}")
print(f"LEAN: rc={p_lean.returncode} bytes={lean_f.stat().st_size} imports={len(imports)} sorry={sorry_hits} axiom_decl={axiom_decls} guards={guards} zero_ax={zero_ax} other_ax={propext_ax}")
if p_lean.stdout.strip() or p_lean.stderr.strip():
    print("LEAN_OUT:", (p_lean.stdout + p_lean.stderr)[:250])
print(f"R4: rcs={rcs} stderr_lens={stderrs} parity={len(set(hashes))==1} hash={hashes[0]} bare_assert={bare_assert} floats={floats} dashes={dashes}")
for ln in out0.strip().splitlines()[-6:]:
    print("PY_TAIL:", ln[:140])
