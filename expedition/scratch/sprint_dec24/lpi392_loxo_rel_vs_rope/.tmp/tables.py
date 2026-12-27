import json, statistics as S, collections, math
from fractions import Fraction as F
d=json.load(open('deliverable/results.json'))
ms=d['config']['models']
labels=['None','Rotary','Bias','YaRN','Pure','Hybrid','Boost']
summary=['|Task|Length|'+'|'.join(labels)+'|','|---|---:|'+'---:|'*7]
pairs=['|Task|Length|Variant|'+'|'.join(labels)+'|','|---|---:|---|'+'---:|'*7]
joint=['|Length|'+'|'.join(labels)+'|','|---:|'+'---:|'*7]
sd=[]
for t in ('offset','needle','joint'):
 rows=d['records'][t]
 for f in (1,2,4,6):
  prefix=f'|{t.title()}|{f*24}|'
  line=prefix
  comp=f'|{f*24}|'
  for m in ms:
   r=[x[m][str(f)] for x in rows]
   a=[x['accuracy']*100 for x in r]
   ce=S.mean(x['loss'] for x in r)
   line+=f'{S.mean(a):.2f} / {ce:.3f}|'
   if t=='joint':
    comp+=' / '.join(f'{S.mean(x["component_hits"][k]*100/512 for x in r):.1f}' for k in (0,1))+'|'
   sd.append([t,f,m,round(S.mean(a),6),round(S.stdev(a),3),int(sum(x['hits'] for x in r)),round(ce,6)])
  summary.append(line)
  if t=='joint':joint.append(comp)
  for i in (4,5):
   line=prefix+labels[i]+'|'
   for m in ms:
    if ms[i]==m:
     line+='.|'
     continue
    r,=[r for r in d['comparisons'] if r['task']==t and r['factor']==f and {r['a'],r['b']}=={ms[i],m}]
    k=(1 if r['a']==ms[i] else -1)
    v=k*float(F(r['mean_diff']))*100
    ph=float(F(r['p_holm']))
    tag='†' if ph<=.05 else ''
    line+=('0' if v==0 else f'{v:+.2f}')+tag+'|'
    if (t=='joint' and m==ms[2]) or (t=='offset' and f==6 and m==ms[1]) or (t=='needle' and f==6 and m==ms[1]):
     print(t,f,ms[i],m,v,(r['wins'],r['losses'],r['ties'])[::1],r['p_sign'],r['p_holm'],ph)
   pairs.append(line)
for name,s in [('summary',summary),('pairs',pairs),('joint',joint)]:
 open('.tmp/'+name+'.md','w').write('\n'.join(s)+'\n')
for r in sd:
 if r[1]==6 or (r[0]=='needle' and r[1]==1): print(*r)
print(collections.Counter(x['p_holm'] for x in d['comparisons'] if F(x['p_holm'])<=.05))
print('exp',math.exp(200), math.exp(-143/32),math.exp(-23/32))
