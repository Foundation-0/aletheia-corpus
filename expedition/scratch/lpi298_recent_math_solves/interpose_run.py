import json, subprocess
ITEMS = [
 ("2612.33126","A curvature proof of Vojta's geometric height inequality","We prove the geometric height inequality of Vojta using curvature methods on blowups of abelian varieties, with applications to the GCD conjecture for elliptic divisibility sequences. Diophantine approximation, heights, arithmetic dynamics."),
 ("2612.27652","A Classical Proof of Vojta's Conjecture for Blowups of Abelian Surfaces and Silverman's GCD Conjecture","Classical proof of Vojta's conjecture for blowups of abelian surfaces and Silverman's GCD conjecture for elliptic divisibility sequences. Height bounds, greatest common divisors, elliptic curves."),
 ("2612.32282","A Short Certified Proof of Kalai's 3^d Conjecture in Dimension Five","A short certified proof of Kalai's 3^d conjecture in dimension five. Convex polytopes, centrally symmetric polytopes, combinatorial certification, discrete geometry."),
 ("2612.35433","A simple proof of the fractal uncertainty principle over R^d","A simple proof of the fractal uncertainty principle over Euclidean space. Fractal sets, Fourier decay, uncertainty principle, harmonic analysis, discrete scale invariance."),
 ("2612.33470","A proof of the Borodin-Kostochka conjecture","A proof of the Borodin-Kostochka conjecture on graph coloring. Chromatic number, maximum degree, clique number, greedy coloring, combinatorics."),
]
results = {}
for aid, title, text in ITEMS:
    p = subprocess.run(["python3","-I","-B","[REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py",
                        "--title",title,"--text",text,"--json"], capture_output=True, text=True)
    try:
        d = json.loads(p.stdout)
    except Exception:
        results[aid] = {"error": p.stdout[:200] + p.stderr[:200]}
        continue
    hits = []
    for pm in d.get("pillar_matrix", []):
        if pm.get("hit"):
            hits.append({"pillar": pm["pillar"], "label": pm["label"], "score": pm.get("score"),
                         "primitives": [m["primitive"] for m in pm.get("matched_primitives", [])],
                         "nodes": [n["node_id"] for n in pm.get("archive_nodes", [])][:4],
                         "action": pm.get("required_action")})
    results[aid] = {"title": title, "law5_guard": d.get("law5_guard"), "hits": hits,
                    "top_level_keys": list(d.keys())}
print(json.dumps(results, indent=1))
