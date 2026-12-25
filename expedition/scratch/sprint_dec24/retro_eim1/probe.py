from collections import Counter
from pathlib import Path
from math import comb
import re,json,struct,base64
from fractions import Fraction as F
from itertools import combinations,product
df=Path('../daughter_forensics')
js=(df/'script_1.js').read_text()
buf=base64.b64decode(js.split("'")[1])
meta=json.loads((df/'meta.json').read_text())
w=meta['page']
a=struct.unpack('<49152I',buf[:49152*4])
rows=[a[384*i:384*(i+1)] for i in range(128)]
col=list(zip(*rows))
cols=[sum((v>>31==0 and v!=0)<<i for i,v in enumerate(c[:96])) for c in col]
print('tags',Counter(c.bit_count() for c in cols),len(set(cols)))
for lo,hi in [(0,96),(96,128),(0,128)]:
 d=Counter(c[lo:hi] for c in col);print(len(d),Counter(d.values()))
 if lo==0 and hi==128: print([''.join(w[i] for i,x in enumerate(col) if x==c) for c,v in d.items() if v>1])
def rank(A,p):
 a=[list(row) for row in A];r=0
 for c in range(len(a[0])):
  q=next((j for j in range(r,len(a)) if a[j][c]%p),None)
  if q is None: continue
  a[q],a[r]=a[r],a[q]
  inv=pow(a[r][c],-1,p)
  for j in range(r+1,len(a)):
   m=inv*a[j][c]%p
   if m:a[j]=[(x-m*y)%p for x,y in zip(a[j],a[r])]
  r+=1
 return r
print('inc ranks',[rank([[c>>j&1 for c in cols] for j in range(96)],p) for p in (2,3,101)])
def scaled(v):
 return (-1)**(v>>31)*((1<<23)+(v%2**23) if v else 0)<<((v>>23)&255)
print('scaled',[rank([[scaled(x) for x in r] for r in rows[lo:hi]],101) for lo,hi in [(0,96),(96,128),(0,128)]])
print('empty', [j for j in range(96) if not any(c>>j&1 for c in cols)])
print('basis',[j for j in range(96) if 1<<j in cols])
print('logps',[(i['tc'],len(i['text'])) for i in json.loads((df/'node_ref.json').read_text())])
r=json.load(open('../eim1_opus56_analysis/eim1_page_payload_extract.json'))['ring_pairs']
print('pairs',r[:3],Counter((a>0,b>0) for i,j,a,b in r),[t for t in r if 'Voice' in t])
for n in [None,'Voice']:
 s=[x for x in r if n not in x];N=len(s);K=sum(x[2]>0 for x in s);S=sum(x[3]>0 for x in s);j=sum(x[2]*x[3]>0 for x in s)
 print(N,K,S,j,F(sum(comb(K,k)*comb(N-K,S-k) for k in range(j,S+1)),comb(N,S)))
N=28**6
o=422106915
def bad(n,j):
 f=7**j
 return sum(n+(k-(n//f%7))*f>=N for k in range(7))
print('actual', [bad(o,j) for j in range(11)])
s=[]
for j in range(11):
 f=7**j
 m,r=divmod(N,7*f); a,b=divmod(r,f);s.append(b*(a+1)*(6-a)+(f-b)*a*(7-a))
print('all',s, F(N*11+sum(s),77*N),F(11+sum(bad(o,j) for j in range(11)),77))
rr=Path('../eim1_portal_raw.md').read_text().splitlines()
a,b=[dict((k,int(v.replace(',',''))) for k,v in re.findall('([A-Za-z ]+)[0-9]+[.][0-9]+%([0-9,]+)',s.split('30%')[1].replace('Passages','').replace('Rollouts',''))) for s in rr if s.startswith('Main theme0%')]
print('theme',a,b)
t={k:1689*b[k]-2**20*a.get(k,0) for k in b}
print(t,sum(max(0,c) for c in t.values()),F(sum(max(0,c) for c in t.values()),1689*2**20),F(sum(max(0,977486*a.get(k,0)-1689*b[k]) for k in a),1689*977486))
print(F(1)-F(2*(N-7**10),7*N))
print('real', F(1)-F(2*(N-7**10),7*N)>F(2185,9856))
print('zero aliases',[j for j in range(384) if w[j]=='~'])
print('match markers',[(i['tc']['prompt'],i['text'].count('~')) for i in json.loads((df/'node_ref.json').read_text())])
