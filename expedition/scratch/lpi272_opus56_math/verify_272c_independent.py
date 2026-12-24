import hashlib, pathlib, re, subprocess, sys

d = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/matmul")
lean_f = d / "MatmulRankBounds.lean"
py_f = d / "verify_matmul_schemes.py"
rep_f = d / "REPORT_LPI272C_MATMUL.md"

lean_src = lean_f.read_text(encoding="utf-8")
py_src = py_f.read_text(encoding="utf-8")
rep_src = rep_f.read_text(encoding="utf-8")

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()[:12]

# 1. Lean compile
p_lean = subprocess.run([str(pathlib.Path.home() / ".elan/bin/lean"), str(lean_f)], capture_output=True, text=True)
# Check sorry outside comments
stripped = re.sub(r"/-[\s\S]*?-/", "", lean_src)
stripped = re.sub(r"--.*", "", stripped)
sorry_hits = len(re.findall(r"\bsorry\b|\badmit\b", stripped))
axiom_decls = len(re.findall(r"(?m)^\s*axiom\b", stripped))
guard_msgs = len(re.findall(r"#guard_msgs", lean_src))
imports = re.findall(r"(?m)^\s*import\s+.*", stripped)
# Count [] vs [propext] in guard_msgs comments
empty_ax = len(re.findall(r"does not depend on any axioms", lean_src))
propext_ax = len(re.findall(r"depends on axioms: \[propext\]", lean_src))

# 2. Python 3-mode R4 parity
modes = [
    ["python3", "-I", "-B", str(py_f)],
    ["python3", "-I", "-O", "-B", str(py_f)],
    ["python3", "-I", "-B", "-W", "error", str(py_f)],
]
hashes = []
rcs = []
out0 = ""
for i, cmd in enumerate(modes):
    r = subprocess.run(cmd, capture_output=True, text=True, cwd=str(d))
    rcs.append(r.returncode)
    hashes.append(hashlib.sha256(r.stdout.encode()).hexdigest()[:16])
    if i == 0:
        out0 = r.stdout
bare_asserts = len(re.findall(r"(?m)^\s*assert\b", py_src))
floats = len(re.findall(r"\bfloat\s*\(", py_src))
dashes = sum(s.count("\u2014") + s.count("\u2013") for s in (lean_src, py_src, rep_src))

print(f"FILES: lean={sha(lean_f)}({lean_f.stat().st_size}B) py={sha(py_f)}({py_f.stat().st_size}B) rep={sha(rep_f)}({rep_f.stat().st_size}B)")
print(f"LEAN: rc={p_lean.returncode} sorry={sorry_hits} axiom_decl={axiom_decls} imports={len(imports)} guards={guard_msgs} zero_ax={empty_ax} propext_only={propext_ax}")
if p_lean.stderr.strip() or p_lean.stdout.strip():
    print("LEAN_OUT:", (p_lean.stdout + p_lean.stderr)[:200])
print(f"R4: rcs={rcs} parity={len(set(hashes))==1} hash={hashes[0]} bare_asserts={bare_asserts} float_calls={floats} dashes={dashes}")
for ln in out0.strip().splitlines()[-8:]:
    print("PY_TAIL:", ln[:140])
