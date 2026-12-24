"""Read-only snapshot control. FTS ranks are database observations (BM25 uses reals)."""
import json
from pathlib import Path
import runpy
import sqlite3
from collections import Counter
root = Path('../..')
db = root/'cartography/epistemic_rag.sqlite'
live = runpy.run_path(str(root/'tools/epistemic_rag_graph.py'))
bench = runpy.run_path('work/verify_tooling_imprint_cancellation.py')
query = live['query_rag_sqlite']
hubs = set(bench['HOLO_HUBS'])
slugs = {'op:'+x for x in hubs}
conn = sqlite3.connect('file:'+str(db)+'?mode=ro',uri=True)
nodes, adj = live['_load_nodes_and_adj'](conn)
meta = dict(conn.execute('select key,value from meta'))
classify = {k:bool(bench['HOLO_CONTENT_RE'].search((v['title']+' '+v['summary']).lower()))
            for k,v in nodes.items() if v['node_type'] not in ('exact_operator','obstruction')}
stripped = {k:dict(v,operator_tags=[o for o in v['operator_tags'] if o not in hubs])
            for k,v in nodes.items() if k not in slugs}
edges = {k:[e for e in es if e[0] not in slugs] for k,es in adj.items() if k not in slugs}
counts = {k:Counter(bench['tokenize'](nodes[k]['title']+' '+nodes[k]['summary'])) for k in classify}
terms = {k:frozenset(v) for k,v in counts.items()}
params = query.__globals__
out = {'graph':meta['graph_sha256'],'source':meta['source_index_sha256'],'dense':meta['dense_model'],'n':len(classify)}
for group in ('NON_SPHERICAL_QUERIES','GEOMETRIC_QUERIES'):
    rows=[]
    for q in bench[group]:
        base = query(db,q,mode='stage1',verify_operators=False)
        original = [r['id'] for r in base['hits']]
        fts = live['search_fts5'](conn,q)
        cached = {k:params[k] for k in ('_load_nodes_and_adj','extract_rag_fingerprints','search_fts5')}
        def fp(q):
            ops,obs=cached['extract_rag_fingerprints'](q)
            return [x for x in ops if x not in hubs],obs
        try:
            params['_load_nodes_and_adj']=lambda c:(stripped,edges)
            params['extract_rag_fingerprints']=fp
            params['search_fts5']=lambda *a,**kw:[x for x in fts if x not in slugs]
            filtered=query(db,q,mode='stage1',verify_operators=False,top_k=80)
            ranking=[r['id'] for r in filtered['hits']]
            removed=ranking[:12]
        finally:
            params.update(cached)
        toks=bench['tokenize'](q)
        l1=bench['l1_channel'](Counter(toks),counts,stripped)
        jac=bench['jaccard_channel'](toks,terms,stripped)
        ids=bench['fuse_borda_exact']([ranking,l1,jac])
        new=ids[:12]
        if any(len(set(h))!=12 for h in (original,removed,new)): raise ValueError(q)
        rows.append([[sum(classify[k] for k in h),len(set(original)&set(h))] for h in (original,removed,new)])
    out[group]={'rows':rows,'counts':[sum(x[i][0] for x in rows) for i in range(3)],'retained':[sum(x[i][1] for x in rows) for i in range(3)]}
conn.close()
print(json.dumps(out,sort_keys=True))
