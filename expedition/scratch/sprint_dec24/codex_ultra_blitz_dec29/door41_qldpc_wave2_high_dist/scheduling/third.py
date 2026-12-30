from pathlib import Path
import json,subprocess,networkx as nx,sys
for slug in sys.argv[1:]:
 p=Path('designs',slug+'.json')
 a=json.loads(p.read_text());n=len(a['coordinates'])
 rows=a['X']+a['Z'];edges=[(r,q)for r,row in enumerate(rows) for q in row]
 inp=f"{n+len(rows)} {len(edges)} 0 1\n"+''.join(f'{n+i} {q}\n' for i,q in edges)
 colors=list(map(int,subprocess.check_output(['scheduling/route'],input=inp,text=True).split()))
 parts=[[[r,q] for (r,q),c in zip(edges,colors,strict=True) if c==k]for k in (0,1,-1)]
 for plane in parts:
  if not nx.check_planarity(nx.Graph((n+i,q)for i,q in plane))[0]:raise ValueError('layer')
 print(slug,list(map(len,parts)),flush=True)
 a['edges']=parts
 (Path('scheduling')/Path(a['source']).name).write_text(json.dumps(a,indent=1)+'\n')
