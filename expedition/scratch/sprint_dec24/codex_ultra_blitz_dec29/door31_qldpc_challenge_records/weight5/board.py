import json,pathlib
d=[]
for f in pathlib.Path("../upstream_qldpc_challenge/codes").glob("*.json"):
 a=json.loads(f.read_text())
 if 'X' not in a['checks']:continue
 w=max(map(len,a['checks']['X']+a['checks']['Z']))
 if w>5:continue
 r=a.get('locality',{}).get('interaction_radius',999)
 l=a.get('locality',{}).get('layers',999)
 d.append((a['n'],a['k'],a['distance']['d'],w,1 if l==1 and r<=4 else 2 if l<=2 and r<=7 else 3, f.stem,a['provenance'].get('family')))
json.dump(sorted(d),open('board.json','w'))
