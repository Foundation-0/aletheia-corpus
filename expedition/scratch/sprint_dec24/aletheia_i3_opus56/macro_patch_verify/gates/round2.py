"""round2.py: the auditor's 23 Round-2 vectors, unchanged, on a copy, 5 at a time, against the auditor's own results."""
import json, sys, subprocess; from concurrent.futures import ThreadPoolExecutor; from pathlib import Path
P = Path(sys.argv[1]) / "r2/round2_probes"; A = Path(sys.argv[1]).parent / "reaudit_hy4/round2_probes"
old = {r["case"]: r for b in "12" for r in json.loads((A / f"round2_batch{b}.json").read_text())}
def one(name):
    code = "import sys,json; sys.path.insert(0,sys.argv[1]); import run_round2 as r; f,a,e=r.CASES[sys.argv[2]]; print('ROW'+json.dumps(r.evaluate(sys.argv[2],f,a,e)))"
    r = subprocess.run([sys.executable, "-I", "-B", "-c", code, str(P), name], capture_output=True, text=True)
    return name, next((json.loads(l[3:]) for l in r.stdout.splitlines() if l.startswith("ROW")), {"build": r.stderr[-800:]})
bad = 0
with ThreadPoolExecutor(5) as pool:
    for name, r in pool.map(one, old):
        o = old[name]; new = [r.get("generate"), [f[:2] for f in r.get("i3_findings", [])]]; was = [o["generate"], [f[:2] for f in o["i3_findings"]]]
        same = new == was; want = name != "MacroGeneratedClaim"; ok = same == want and (want or new[0] == {"passed": False, "codes": ["I3_WITNESS_MISSING"]}); bad += not ok
        print("ok " if ok else "BAD", name, r.get("build"), json.dumps(new), "" if same else f"| auditor saw {json.dumps(was)}", flush=True)
sys.exit(bad > 0)
