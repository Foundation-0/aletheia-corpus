from pathlib import Path as P
import sqlite3,json,hashlib
db=P('../../../../cartography/epistemic_rag.sqlite')
d=sqlite3.connect('file:'+str(db)+'?mode=ro',uri=True);d.row_factory=sqlite3.Row
ids=set()
for k in ['smat','os','b1','b2']:
 j=json.load(open(k+'.rag.json'))
 for r in j['pillar_matrix']:ids.update(a['node_id'] for a in r['archive_nodes'])
 ids.update(a['node_id'] for a in j['rag_hits'])
rows={}
for i in sorted(ids):
 a=dict(d.execute('select * from nodes where id=?',(i,)).fetchone())
 rows[i]=a;print(i.split('-')[1] if i.startswith('track:') else i,a['summary'].replace('\n',' ')[:180])
P('nodes.json').write_text(json.dumps(rows,indent=1))
print(len(rows))
for p in [db,*P('../../../../tools').glob('portal_ingest_interpose.py'),P('../../../../tools/epistemic_rag_graph.py')]:
 print(p,hashlib.sha256(p.read_bytes()).hexdigest())
