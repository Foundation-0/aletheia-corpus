import hashlib, re, subprocess, sys
from pathlib import Path

d = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/frankl")
lean_file = d / "FranklUnionClosed.lean"
py_file = d / "probe_frankl_open.py"

ltxt = lean_file.read_text(encoding="utf-8")
imports = sum(1 for l in ltxt.splitlines() if l.strip().startswith("import "))
sorry = len(re.findall(r"\bsorry\b", ltxt))
ax_decl = len(re.findall(r"^\s*axiom\s", ltxt, re.M))
guard_msgs = len(re.findall(r"#guard_msgs", ltxt))

for tag, binp in [("4.37.1", "[REDACTED_SECRET:unix_home_path]/.elan/bin/lean"), ("4.36.0", "[REDACTED_SECRET:unix_home_path]/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")]:
    if not Path(binp).exists():
        print(f"LEAN_{tag}: SKIP")
        continue
    r = subprocess.run([binp, str(lean_file)], capture_output=True, text=True)
    out = (r.stdout + "\n" + r.stderr).splitlines()
    guards = [l for l in out if "depends on axioms:" in l or "does not depend on any axioms" in l]
    zero_ax = sum(1 for l in guards if "does not depend on any axioms" in l)
    propext = sum(1 for l in guards if "[propext]" in l)
    choice = sum(1 for l in guards if "Classical.choice" in l)
    print(f"LEAN_{tag}: rc={r.returncode} bytes={len(ltxt)} imports={imports} sorry={sorry} ax_decl={ax_decl} guard_msgs={guard_msgs} raw_guards={len(guards)} zero_ax={zero_ax} propext={propext} choice={choice}")

ptxt = py_file.read_text(encoding="utf-8")
bare_assert = len(re.findall(r"^\s*assert\b", ptxt, re.M))
floats = len(re.findall(r"\bfloat\s*\(", ptxt))
dashes = sum(ptxt.count(c) for c in ("\u2014", "\u2013")) + sum(ltxt.count(c) for c in ("\u2014", "\u2013"))

outs, rcs, errs = [], [], []
for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
    r = subprocess.run([sys.executable, *flags, str(py_file)], capture_output=True, text=True)
    rcs.append(r.returncode)
    errs.append(len(r.stderr))
    outs.append(r.stdout)
parity = (outs[0] == outs[1] == outs[2]) and all(rc == 0 for rc in rcs) and all(e == 0 for e in errs)
h = hashlib.sha256(outs[0].encode()).hexdigest()[:16]
print(f"R4: rcs={rcs} stderr_lens={errs} parity={parity} hash={h} bare_assert={bare_assert} floats={floats} dashes={dashes}")
for line in outs[0].splitlines()[-8:]:
    print("PY_TAIL:", line[:140])
