"""ReLU fixtures, exact sampler recomputation, and the threshold control."""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter,defaultdict
import csv,json
from itertools import product

src=Path(__file__).with_name('src')
def dot(a,b):
    return sum(u*v for u,v in zip(a,b,strict=True))
def mul(A,B):
    return [[dot(r,c) for c in zip(*B)] for r in A]
def T(A):
    return list(map(list,zip(*A)))
def outputs(A,C,W,D,t):
    Z=[[max(0,dot(w,a)+t*dot(d,a)) for w,d in zip(W,D)] for a in A]
    return mul(Z,T(C))

nchecks=0
for file in ['antipodal','certified']:
    for host in json.loads((src/f'weft_d1_{file}_hosts.json').read_bytes())['hosts']:
        h=host['N']+1
        A=host.get('anchors',[[1],[-1]])
        C,W,D=map(host.get,('C','W','D'))
        if file=='antipodal':
            W,D=([[x] for x in X] for X in [W,D])
            C=[[dict(row).get(i,0) for i in range(len(W))] for row in C]
            assert (len(W),len(C))==(4*h+6,3*h+4)
        Y=[outputs(A,C,W,D,i) for i in range(h+1)]
        assert all(y==Y[0] for y in Y[:h]) and Y[h]!=Y[0]
        for b in range(1,h+1):
            blocks=[1]*(b-1)+[h-b+1]
            for s in product((0,1),repeat=b):
                assert (Y[dot(blocks,s)]!=Y[0])==all(s)
                nchecks+=1
        if file=='certified':
            print(host['name'], 'first failure at copy',h)
print('12 antipodal and 6 other hosts, grouped subsets incl empty/full',nchecks)
# Preserving top label alone can fail for disjoint edits. Drift has degree 1.
Z=outputs([[1]],[[1,1,0],[0,0,1]],[[3],[3],[3]],[[-2],[-2],[0]],0)
assert Z==[[6,3]]
print('disjoint, each reduces score 6 by 2, constant competitor 3: wins', [6-2*t>3 for t in (0,1,1,2)])
# Verify exact projection and tensor frame examples.
A=[[Q(3,2),1],[0,Q(1,2)]]
B=[[Q(1,2),0],[-1,Q(3,2)]]
P=mul(B,A)
H=[[3,1],[1,1]]
assert mul(mul(T(P),H),P)==[[Q(9,16)*x for x in r] for r in H]
print('switch product',P,'energy ratio 9/16')
for a in (Q(19,20),Q(99,100)):
    n=0
    while 10*a**(n+1)>1: n+=1
    assert 10*a**n>1>=10*a**(n+1)
    print('10 q^L > 1',a,n)
def vec(x): return list(map(Q,x.split('|')))
records=defaultdict(dict)
with (src/'pr76_samplers.csv').open() as fh:
    for row in csv.DictReader(fh):
        pi=vec(row['pi'])
        n=len(pi)
        v=vec(row['kernel'])
        P=[v[i:i+n] for i in range(0,n*n,n)]
        assert min(v)>=0 and all(sum(r)==1 for r in P) and sum(pi)==1 and mul([pi],P)==[pi]
        F=[[w*x for x in r] for w,r in zip(pi,P)]
        traffic=[[a+b for a,b in zip(r,s)] for r,s in zip(F,T(F))]
        mean=dot(pi,range(n))
        f=[i-mean for i in range(n)]
        g=vec(row['solution'])
        assert dot(pi,g)==0 and all(y-dot(r,g)==x for x,y,r in zip(f,g,P))
        pf=[a*b for a,b in zip(pi,f)]
        norm=2*dot(pf,g)/dot(pf,f)-1
        lag=dot(pf,[dot(r,f) for r in P])/dot(pf,f)
        assert lag==Q(row['lag']) and norm==Q(row['normalised'])
        R=[[int(i==j) for j in range(n)] for i in range(n)]
        steps=0
        def tv(M):
            return max(sum(abs(a-b) for a,b in zip(r,pi))/2 for r in M)
        while tv(R)>Q(1,4):
            prev=tv(R)
            R=mul(R,P)
            steps+=1
            assert steps<100
        assert (steps,prev,tv(R))==(int(row['mixing']),Q(row['tv_prev']),Q(row['tv']))
        records[row['seed'],row['graph']][row['method']]=(pi,traffic,lag,norm,steps,P)
result=Counter()
byseed=Counter()
for (seed,graph),group in records.items():
    b,d=group['balanced'],group['driven']
    assert b[:3]==d[:3]
    if graph=='tree':
        assert b==d
        result['tree']+=1
    else:
        assert d[3]<b[3]
        result['lower variance']+=1
        dt=d[4]-b[4]
        byseed[seed]+=dt
        result['slower' if dt>0 else 'faster' if dt<0 else 'tie']+=1
        if graph=='square' and seed=='101':
            print('101 square lag',b[2],'normalised variance',b[3],d[3],'TV steps',b[4],d[4])
print('samplers',dict(result),'seed signs',dict(Counter((x>0)-(x<0) for x in byseed.values())))
