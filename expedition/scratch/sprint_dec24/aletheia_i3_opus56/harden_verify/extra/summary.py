import json, sys; from pathlib import Path
V, A = Path(sys.argv[1]), Path(sys.argv[2])
load = lambda p: json.loads(p.read_text())
b, a = ({r["case"]: r for r in load(d / "probe_results.json")} for d in (A, V / "auditor_rerun"))
f = lambda r: f"gen {'PASS' if r['generate']['passed'] else r['generate']['codes']}"
for k in b: print(f"{k:20} before {f(b[k]):62} after {f(a[k])}  {[(x[0], x[1]) for x in a[k]['i3_findings']]}")
b, a = load(A / "probe_lock_results.json"), load(V / "auditor_rerun/probe_lock_results.json")
for k in b:
    if k[0] == "A": print(k, "\n   before", json.dumps(b[k]), "\n   after ", json.dumps(a[k]))
    elif k[0] == "B": print(k, f(b[k]), "->", f(a[k]))
    else: [print("  source", n, b[k][n]["codes"], "->", a[k][n]["codes"]) for n in b[k]]
for m in ("source", "lean"):
    r = load(V / f"planted_{m}.log"); print(m, r["status"], r["caught"], "skipped", r["skipped"], "controls", len(r["controls"]), [x["fault"] + ":" + x["outcome"] for x in r["faults"]])
