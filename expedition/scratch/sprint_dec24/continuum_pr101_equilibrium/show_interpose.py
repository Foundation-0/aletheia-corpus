import json
p = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/interpose_hits.json"
d = json.load(open(p))
print("pillars_hit:", d["pillars_hit"], "/", d["pillars_total"], "rag_available:", d["rag_available"])
for r in d["pillar_matrix"]:
    print(f"[{('HIT' if r['hit'] else 'miss')}] ({r['score']:2d}) {r['pillar']} :: {r['label']}")
    for m in r["matched_primitives"]:
        print("     primitive:", m["primitive"], "terms:", m["terms"])
    for a in r["archive_nodes"]:
        print("     archive:", a["kind"], a["node_id"], a["title"][:100])
print("\n=== RAG HITS ===")
for h in d["rag_hits"]:
    print(h["bucket"], h["kind"], h["node_id"], h["title"][:100], "rrf", h["rrf_score_q"], "ppr", h["ppr_score_q"])
