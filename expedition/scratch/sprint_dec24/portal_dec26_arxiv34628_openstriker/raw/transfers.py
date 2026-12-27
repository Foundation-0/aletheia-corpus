from fractions import Fraction as Q
from itertools import product, permutations,combinations
from pathlib import Path
import json
def require(b):
 if not b:raise RuntimeError('failed')
# Bounded summary scan, 8 blocks of width 4, population 4.
hist={}
for occupied in combinations(range(32),4):
 k=len({i//4 for i in occupied});cost=8+4*k
 hist[cost]=hist.get(cost,0)+1
 require(cost<32)
print('Sparse occupancy work histogram',hist,'dense cost',8+4*8)
# Union, keyed mutation failures, deduplication versus summing partitions
count=0
for a,b in product(range(256),repeat=2):
 require(a|b==a|(b&~a))
 require((a|b).bit_count()==a.bit_count()+b.bit_count()-(a&b).bit_count())
 count+=1
print('8-bit union pairs',count)
# Count positive support, incremental Z-set
d=lambda x:int(x>0)
n=0
for x in product(range(4),repeat=3):
 for y in product(range(4),repeat=3):
  dif=sum(d(b)-d(a) for a,b in zip(x,y))
  require(sum(map(d,x))+dif==sum(map(d,y)));n+=1
print('count deltas',n,'multiplicity vs distinct',sum([1,1]),d(2))
# Distribution sensitivity to incidence row permutations
z=json.loads(Path('os/examples/worked_lp_dual_certificate/certificate.json').read_text())
A=[[int(e) for e in row] for row in z['A']];x=list(map(Q,z['primal_x']));y=list(map(Q,z['dual_y']));c=list(map(Q,z['c']))
def defect(B,w):return sum(abs(sum(a*b for a,b in zip(col,w))-v) for col,v in zip(zip(*B),c))
null=[]
for p in permutations(range(5)):
 B=[A[i] for i in p]
 require(defect(B,[y[i] for i in p])==0)
 null.append(defect(B,y))
print('C5 paired relabels',len(null),'unpaired zero',null.count(0),'max L1',max(null))
# Inject independent +-1 errors at each hierarchy level
m=json.loads(Path('os/data/december_2026_metrics.json').read_text())['attempts_and_cvr']
v=[x['published_discovery_cohort'] for x in m['eras']]
require(sum(v)==857)
single=double=0
for i in range(5):
 for s in [-1,1]:
  w=v[:];w[i]+=s;single+=int(sum(w)!=857)
  for j in range(5):
   if i!=j:
    u=w[:];u[j]-=s;double+=int(sum(u)==857)
print('tree checksum single detected',single,'offsetting ordered pairs missed',double)
# Unknown-state hidden outcome and stale editors, matched schedule controls
n=0
for events in permutations('RWC'):
 if events.index('R')>events.index('C'):continue
 stale=events.index('R')<events.index('W')<events.index('C')
 cached=0;version=0
 for action in events:
  if action=='R':cached=version
  elif action=='W':version+=1
  else:require(stale==(cached!=version))
 n+=1;print('schedule',''.join(events),'would commit stale',stale,'compare version rejects',cached!=version if events[-1]=='C' else False)
require(n==3)
# Positive / null geometry with identical L-infinity norm
for p in [(Q(4,5),Q(4,5)),(Q(4,5),Q(0))]:
 print('corner',*p,'L2 squared',sum(t*t for t in p),'Linf',max(p))
print('PASS')
