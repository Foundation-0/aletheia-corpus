from fractions import Fraction as F
from pathlib import Path as P
from math import comb
from itertools import product,combinations_with_replacement
from collections import Counter
import hashlib,subprocess as sp,sys,json,copy
def check(test):
 if not test:raise ValueError('identity failed')
def read(p):return json.loads(P(p).read_text())
tr=read('main.json');check(tr['truncated']==False and tr['sha']==read('branches.json')[0]['commit']['sha'])
count=0
for d in tr['tree']:
 if d['type']=='blob':
  b=P('os',d['path']).read_bytes()
  check(hashlib.sha1(b'blob %d\0'%len(b)+b).hexdigest()==d['sha'])
  count+=1
print('Git blobs match',count,'tree',tr['sha'])
D=P('os/examples/worked_lp_dual_certificate')
base=read(D/'certificate.json')
def checkver(t):
 p=P('case-'+t[0]+'.json');p.write_text(t[1]+'\n')
 args=[sys.executable,'-B','-I']+(['-O'] if sys.flags.optimize else [])+(['-Werror'] if sys.warnoptions else [])
 a=sp.run([*args,str(D/'verify_dual.py'),str(p)],capture_output=True,text=True)
 print(p,a.returncode,(a.stdout+a.stderr).strip());return a.returncode
for name,s,rc in [('positive', '"31/2"',0),('string','"15.5000000000000001"',1),('decimal','15.5000000000000001',0)]:
 check(checkver((name,json.dumps({**base,'claimed_optimum':None}).replace('null',s)))==rc)
b=copy.deepcopy(base);b['dual_y'][0]='13/2';b['c']=['8','5','6','5','9'];b['claimed_optimum']='33/2'
check(checkver(('other_objective',json.dumps(b)))==0)
print('Decimal exact difference',F('15.5000000000000001')-F('31/2'))
c=[7,5,6,5,8]
def dual(c):return [sum((-1)**j*c[(i+j)%5] for j in range(5))*F(1,2) for i in range(5)]
y=dual(c);check(y==list(map(F,base['dual_y'])) and sum(y)==F(31,2))
for e in [F(59,100),F(3,5),F(61,100)]:
 vals=[]
 for signs in product([-1,1],repeat=5):
  cc=[a+e*b for a,b in zip(c,signs)]
  yy=dual(cc);check([yy[i]+yy[(i+1)%5] for i in range(5)]==cc)
  vals.append(min(yy))
 check(min(vals)==F(3,2)-5*e/2)
 print('C5 radius',e,'32 corners min y',min(vals),'best edge pair excess at critical direction',-min(vals))
for n in [3,5,7,9]:
 for c0 in product(range(1,4),repeat=n):
  y0=[F(sum((-1)**j*c0[(i+j)%n] for j in range(n)),2) for i in range(n)]
  check(all(y0[i]+y0[(i+1)%n]==c0[i] for i in range(n)))
  check(all(sum(c0[(i+2*j+1)%n] for j in range(n//2))==F(sum(c0),2)-y0[i] for i in range(n)))
 print('odd cycle',n,3**n,'cases')
def triples(mean,sd):
 for a in combinations_with_replacement(range(57),3):
  mu=F(sum(a)*100,168)
  if abs(mu-mean)>=F(1,200):continue
  v=sum((F(x*100,56)-mu)**2 for x in a)/2
  if (sd-F(1,200))**2<=v<(sd+F(1,200))**2:yield a
for target in ['68.45','65.48']:
 print('Terminal',target,list(triples(F(target),F('1.03'))))
def tail(n,d):return min(F(1),F(2*sum(comb(n,k) for k in range((n-d)//2+1)),2**n))
ps=[tail(i,5) for i in range(5,112,2)]
check(ps==sorted(ps))
print('two-sided exact McNemar sensitivity',len(ps),min(ps),max(ps),float(max(ps)))
for n in [16,20]:
 for k in range(1,n+1):
  for r in range(n+1):
   check(sum(comb(r,j)*comb(n-r,k-j) for j in range(1,min(k,r)+1))==comb(n,k)-comb(n-r,k))
 print('hypergeometric cases',n,n*(n+1))
print('ProgramBench 3h / within vs Union, pp excluding FFmpeg')
for dif in [[648,1104,49,3364,-162],[648,644,49,2999,-162]]:
 print(F(sum(dif),500),F(sum(dif)-dif[3],400))
print('SMT full set',45821+27728+19094+400+10725,'matched set',45821+27728+19094+52+10725)
a=read('catalog.json');m=read('os/data/december_2026_metrics.json');q=m['catalog'];h=[r for r in a if r['impact']=='major']
print('Catalog',len(a),len(h),sum(bool(x.get('selectedHighlight')) for x in a),sum(bool(x.get('doi')) for x in a),len({x.get('doi') for x in a if x.get('doi')}))
for k,f in zip(['domain','impact','outcome','source','verification','published_at'],['domains','impact_tiers','outcomes','sources','verification_levels','daily_publications']):
 for rows,stats in [(a,q.get(f)),(h,q['majors_breakdown'].get('by_'+('date' if k=='published_at' else k)))]:
  if stats is None:continue
  ct=Counter((x[k][:10] if k=='published_at' else x[k]) for x in rows)
  print(len(rows),k,dict(ct),'diff',[(s,v,stats.get(s)) for s,v in ct.items() if v!=stats.get(s)])
print('by era')
for e in m['attempts_and_cvr']['eras']:
 lo,hi=e['date_range'].split(' to ')
 print(e['era'],Counter(x['impact'] for x in a if lo<=x['published_at'][:10]<=hi))
for cutoff in ['2026-12-03','2026-12-11']:
 print('through',cutoff,Counter(x['impact'] for x in a if x['published_at'][:10]<=cutoff))
print('all problems with publication sum',sum(e['unique_problems_with_publication'] for e in m['attempts_and_cvr']['eras']))
for n in [4316,2357]:
 for v in [783,857]:print(v,n,round(100*v/n,4))
print('majors',len(set(x['doi'] for x in h)),'unique DOI')
print('PASS')
