import json
d = json.load(open('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/interpose_hits.json'))
print('pillars_hit', d['pillars_hit'], '/', d['pillars_total'], 'rag_available', d['rag_available'])
for r in d['pillar_matrix']:
    print(f"  {r['pillar']:30s} score={r['score']:2d} hit={r['hit']} :: " + ', '.join(f"{m['primitive']}({','.join(m['terms'][:4])})" for m in r['matched_primitives']))
    for a in r['archive_nodes']:
        print(f"      -> [{a['kind']}] {a['node_id']}: {a['title']}")
print('RAG HITS:')
for h in d['rag_hits']:
    print(' ', h)
