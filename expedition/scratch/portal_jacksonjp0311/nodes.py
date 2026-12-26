from pathlib import Path
import os,json,sqlite3
j=json.load(open("INTERPOSE_RAG.json"))
db=sqlite3.connect('file:'+os.environ['E']+'/cartography/epistemic_rag.sqlite?mode=ro',uri=True)
db.row_factory=sqlite3.Row
with open('ARCHIVE_EVIDENCE.jsonl','w') as out:
 for h in j['rag_hits']+[z for p in j['pillar_matrix'] for z in p['archive_nodes']]:
  r=dict(db.execute('select * from nodes where id=?',(h['node_id'],)).fetchone())
  out.write(json.dumps(r,default=str)+'\n')
  print(r['id'].split(':')[1][:22],r['summary'][:175].replace('\n',' '))
