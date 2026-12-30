import json,pathlib
ps=pathlib.Path('../upstream_qldpc_challenge')
a=[]
for p in (ps/'codes').glob('*.json'):
 c=json.load(p.open())
 if c.get('code_type')=='stabilizer':continue
 w=max(len(r) for t in 'XZ' for r in c['checks'][t])
 if w>6:continue
 n,k,d=c['n'],c['k'],c['distance']['d']
 L=c.get('locality') or {}
 rad=L.get('interaction_radius',10000)
 layers=L.get('layers',3)
 if layers==1 and rad<=4: cell=1
 elif layers<=2 and rad<=7: cell=2
 else:cell=3
 a.append((n,k,d,w,cell,(ps/'certs'/p.name).exists(),p.stem,c.get('provenance',{}).get('family'),rad,'c' if c.get('circuit') else '-'))
json.dump(sorted(a),open('board.json','w'))
