from vee import *
from pathlib import Path
import json
selected=[]
M.update({(13,1,2):[8713,13122],(13,1,3):[1076,2187],(13,1,4):[192,618]})
for (t,b,r),(lo,hi) in M.items():
 z,c=solve(3,t,b,r);v=van(t,b,r)
 if z<=max(lo,v):continue
 k,w,W,U=c; D=2*t+b; C=2*(D-r+k)
 if v<lo:print('stronger source',t,b,r,v,lo)
 selected.append([t,b,r,lo,hi,v,z,k,U,W,C])
d=Path('../deliverable')
def join(row):return '\t'.join(map(str,row))+'\n'
(d/'data/mixed.tsv').write_text(join('t b R table upper classical lower k V W C'.split())+''.join(map(join,selected)))
lean=d/'lean/Covering.lean'
s=lean.read_text().split('theorem mixed_12')[0]
for t,b,r,lo,hi,v,z,k,U,W,C in selected:
 s+=f'''theorem mixed_{t}_{b}_{r} : Bound {t} {b} {r} {z} :=
  lower (box {t} {b}) {r} {k} {z-1} (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_{t}_{b}_{r}

'''
lean.write_text(s+'end Mixed\n')
print('mixed',len(selected))
url='https://old.sztaki.hu/~keri/codes/mixed_tables.pdf'
js={'url':url,'fetched':'2026-12-27','unit':'K(t,b,R) on ternary and binary words','order':['t','b','R','lower','upper'],'intervals':[list(x)+list(y) for x,y in sorted(M.items())]}
assert len(js['intervals'])==260
(d/'evidence/baselines.json').write_text(json.dumps({a:b for a,b in js.items() if a!='intervals'},indent=2,ensure_ascii=False)[:-2]+',\n  "intervals": [\n'+',\n'.join('    '+json.dumps(x) for x in js['intervals'])+'\n  ]\n}\n')
