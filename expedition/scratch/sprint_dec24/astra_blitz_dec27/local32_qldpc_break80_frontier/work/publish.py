from pre import *
from fractions import Fraction
root=base.parent/'deliverable'
points={}
parents={}
for f in sorted(base.glob('*.sol')):
 lines=f.read_text().splitlines()
 if len(lines)!=3:continue
 name=f.stem
 obj=json.loads(f.with_suffix('.raw').read_text())
 n,k,w,p,d,rx,rz=map(int,lines[0].split())
 dist={'d':d}
 for line in lines[1:]:
  t,dt,_,_,*word=line.split()
  dist[t]={'value':int(dt),'confidence':'exact','witness':list(map(int,word))}
 if min(dist[t]['value'] for t in 'XZ')!=d:continue
 s=obj['source'];parents[s]=templates[s]
 rec={'schema_version':'0.8','code_type':'CSS','name':f'[[{n},{k},{d}]] cyclic CSS code of check weight {w}','n':n,'k':k,'checks':obj.pop('checks'),'distance':dist,'family':'pair-partition-cpm','provenance':{'authors':['Anonymous'],'novelty':'unknown','references':['https://qecchallenge.com/codes/'+s+'.json'],'construction':f'Pair-partition cyclic lift of the incidence pattern in {s} with period {p}. Shift coordinates {obj["coords"]} in the ordered free basis supplied in the study. Maximum row weight {w}.','notes':'Local research export. Anonymous authorship pending attribution by the submitter.'}}
 points[name]={key:obj[key]for key in ('w','period','source','coords','seed','draw','passed')}
 points[name]["fixed_first"]=w==7 or (obj["screen"]=="wide" and obj["source"].startswith("154-"))
 points[name]["limit"]={608:83,616:82,620:300,630:296,640:292,610:300,590:304}.get(n,0) if w>=7 else 0
 text=json.dumps(rec,separators=(',',':')).replace('],[','],\n[')+'\n'
 (root/'data/codes'/(name+'.json')).write_text(text)
 print(name,dist['X']['value'],dist['Z']['value'],Fraction(k*d*d,n))
for fn,o in [('points',points),('templates',parents)]:
 (root/f'data/{fn}.json').write_text('{\n'+',\n'.join(json.dumps(key)+': '+json.dumps(o[key]) for key in sorted(o))+'\n}\n')
