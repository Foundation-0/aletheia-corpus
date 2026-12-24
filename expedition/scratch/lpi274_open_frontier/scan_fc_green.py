import pathlib, re

roots = [
    pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_formal_conjectures"),
    pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/math0/lean/.lake/packages/formal_conjectures"),
]
for r in roots:
    if r.exists():
        files = list(r.rglob("*.lean"))
        print(f"ROOT {r}: {len(files)} lean files")
        hits = []
        for f in files:
            txt = f.read_text(encoding="utf-8", errors="ignore")
            if "category research open" in txt:
                low = (f.name + " " + txt[:1500]).lower()
                if any(k in low for k in ["graph", "chromatic", "ramsey", "turan", "clique", "triangle", "distance", "planar", "polytope", "sphere", "convex", "hypergraph", "girth", "coloring", "unit distance", "kissing", "heilbronn", "borsuk", "hadwiger"]):
                    if not any(b in low for b in ["prime", "zeta", "riemann", "mod ", "factor", "cipher", "collatz", "goldbach"]):
                        hits.append((str(f.relative_to(r)), len(txt)))
        print(f"  GREEN_OPEN_HITS: {len(hits)}")
        for h in sorted(hits)[:25]:
            print("   ", h[0], f"({h[1]}B)")
    else:
        print(f"MISSING {r}")
