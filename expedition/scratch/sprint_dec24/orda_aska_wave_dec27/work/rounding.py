"""Integer RNE, alphabet predicates, and independent binary32 witness replay."""
from pathlib import Path
import json, re, math, hashlib
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

root=Path(__file__).resolve().parent
def data(name):
    return json.loads((root/'src'/('kernels_k2_'+name+'.json')).read_bytes())

def forbidden(S,up):
    z,u,e,d=([x for x in S if x%4==i] for i in range(4))
    o=u+d
    def congruent(L,M):
        return any((a-b)%m==0 for a,b in combinations(L,2) for m in M)
    if up:
        return (len(z)>1 or congruent(o+e,z) or (z and o and (e or (u and d)))
          or ((len(u)>1 and (d or e)) or (len(d)>1 and (u or e)))
          or any(2*a in S for a in o)
          or any((c-2*a)%(a+b)==0 or (c-2*b)%(a+b)==0 for a,b,c in product(u,d,e))
          or congruent(e,[a+b for a,b in product(u,d)])
          or (d and (1 in S or 2 in S)) or (1 in S and len(e)>1)
          or (2 in S and u and len(e)>1))
    return (len(z+e)>1 or congruent(o,z+e) or (3 in S and z and u)
      or (3 in S and e) or (1 in S and 2 in S) or (3 in S and len(u)>1)
      or (3 in S and congruent(d,[a+3 for a in u])))

def rounded_step(y):
    return y if y<=0 or y%2==0 else y+(1 if y%4==3 else -1)
def output(w,x):
    for t in w:
        x=rounded_step(x+t)
    return x
def window(*ws):
    n=max(sum(abs(t)+1 for t in w) for w in ws)
    return [x for x in range(-n,n+4) if x<=0 or x%2==0]
def mask(S):
    return sum(1<<(a-1) for a in S)
def classes(A,n):
    grid=window([max(A,key=abs)]*n)
    return Counter(tuple(output(w,x) for x in grid) for w in product(A,repeat=n))

def census(up):
    tag='up' if up else 'down'
    src=data('classification')[tag]
    minimal={}
    for r in [2,3,4]:
        for S in combinations(range(1,21),r):
            b=mask(S)
            if forbidden(S,up) and not any(b&q==q for q in minimal):
                minimal[b]=S
    assert {tuple(z['set']) for z in src['minimal_obstructions']}==set(minimal.values())
    for case in src['minimal_obstructions']:
        w,v=case['left'],case['right']
        assert w!=v and {abs(t) for t in w+v}==set(case['set'])
        assert all(output(w,x)==output(v,x) for x in window(w,v))
    # Upward closure in the Boolean lattice of subsets.
    bad=bytearray(1<<20)
    for b in minimal:
        bad[b]=1
    for j in range(20):
        h=1<<j
        for b in range(1<<20):
            if b&h and bad[b^h]:
                bad[b]=1
    assert bad.count(0)==1+src['free']
    print(tag, 'free incl empty',bad.count(0),'minimal by size',dict(Counter(map(len,minimal.values()))))
    return bad
pos,neg=census(True),census(False)
for m in [7,8,15]:
    small=range(1<<m)
    both=[s for s in small if not pos[s] and not neg[s]]
    size=max(s.bit_count() for s in both)
    print('1..',m,'free incl empty up/down/both',pos[:1<<m].count(0),neg[:1<<m].count(0),len(both),
          'both max size',size,'maximisers',[[j+1 for j in range(m) if s>>j&1] for s in both if s.bit_count()==size][:8])
# Read only decimal literals. Never load the GPU code.
source=(root.parents[1]/'dory2_4b_lut4_rtx3080'/'dory_lut4.py').read_text()
levels=list(map(Fraction,re.search(r'GAUSSIAN = \(([^)]*)\)',source).group(1).split(',')))
scale=math.lcm(*(v.denominator for v in levels))
M=[int(scale*v) for v in levels if v>0]
assert levels==[-v for v in reversed(levels)] and len(M)==8 and 0 not in levels
print('Gaussian primitive denominator',scale,'magnitudes',M)
for up in (True,False):
    choices=[S for n in range(9) for S in combinations(M,n) if not forbidden(S,up)]
    print('up' if up else 'down', 'free by size',dict(Counter(map(len,choices))),'one largest',choices[-1])
    assert forbidden(M,up)
    a,b=[x for x in M if x%4==0][:2]
    if not up: a,b=-a,-b
    # Two letters divisible by four can still round upon crossing from the fine side.
    assert all(output([a,b],x)==output([b,a],x) for x in window([a,b],[b,a]))
    print('commuting pair',a,b)
for a in (1,3,5,7,-1):
    c=classes((a,2*a),10)
    print('double',a,'maps',len(c),'multiplicities',dict(sorted(Counter(c.values()).items())))
    assert len(c)==858 and set(c.values())=={math.comb(s,k) for s in range(11) for k in range(s+1) if 1+3*s<=10+k}
def err(t):
    return [0,-1,0,1][t%4]
drift=Counter()
for a,b in product(range(1,33),repeat=2):
    d=2*(b*err(a)+a*err(-b))//math.gcd(a,b)
    drift[(d>0)-(d<0)]+=1
print('mixed drift',dict(sorted(drift.items())))
for w,v in [([3,-3],[-3,3]),([3,5],[5,3]),([-3,-3,3,3],[-3,3,-3,3])]:
    print(w,v, 'first nonnegative difference',next(((x,output(w,x),output(v,x)) for x in window(w,v)
          if x>=0 and output(w,x)!=output(v,x)),None))
# General correctly rounded positive integer sums, including the second boundary.
def r32(y):
    assert y>0
    h=1<<max(y.bit_length()-24,0)
    q,r=divmod(y,h)
    return (q+int(2*r>h or (2*r==h and q%2)))*h
def bits(y):
    assert y==r32(y) and y>0
    e=y.bit_length()-1
    return '%08x'%(((e+127)<<23)+((y<<23)>>e)-(1<<23))
def row(w,seeds):
    out=[]
    for x in seeds:
        for t in w:
            assert abs(t)<2**24
            x=r32(x+t)
        out.append(bits(x))
    return ''.join(out)
f=data('m1max_fp32_witness')
arms=[k for k,v in f['arms'].items() if v=='executed']
assert len(arms)==4
np=nt=0
for p in f['pairs']:
    seeds=p['seeds']
    assert ''.join(map(bits,seeds))==p['seed_bits'] and sum(p['left'])==sum(p['right'])
    out={key:row(terms,seeds) for key,terms in [('left',p['left']),('right',p['right']),('sum_first',[sum(p['left'])])]}
    assert all(p[k]==out for k in arms)
    np+=3*len(seeds)
    nt+=3*((len(seeds)+31)//32)
nv=0
for p in f['word_panels']:
    seeds=p['seeds']
    rows=[row(w,seeds) for w in product(p['letters'],repeat=p['length'])]
    sha=hashlib.sha256(''.join(rows).encode('ascii')).hexdigest()
    assert all(sha==p['sha256'][k] and len(set(rows))==p['distinct_rows'][k] for k in arms)
    assert p['arm64_scalar_fadd']==p['apple7_metal_add']==rows
    nv+=len(rows)*len(seeds)
    nt+=len(rows)*((len(seeds)+31)//32)
    print('panel',p['letters'],len(seeds),'starts',len(set(rows)),'rows',end='')
    if p['letters']==[-1,-2]:
        step4=set(rows)
        step4={tuple(r[i*8:i*8+8] for i,x in enumerate(seeds) if x%4==0) for r in step4}
        assert len(step4)==757
        print(', step4',len(step4),end='')
    print()
assert np+nv==245936
print('pair outputs',np,'panel outputs',nv,'per arm',np+nv,'tiles per serial arm',nt,
      'all four arms match (two via panel digests)')
mutual=[S for n in range(9) for S in combinations(M,n) if not forbidden(S,True) and not forbidden(S,False)]
assert (len(mutual),max(map(len,mutual)))==(16,2)
print('Gaussian unsigned subsets free for each separate orientation incl empty',len(mutual))
