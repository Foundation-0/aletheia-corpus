#!/usr/bin/env python3
# check_levels.py -- checks for Theorem 14.15 (first values above 1/n). Standard library, exact arithmetic.
# Reads the output of lrlevel (tree*.out) and of brutelevel (brute*.txt) in the same folder, recomputes every
# value by the corner lemma, writes level4.txt, level5.txt, level6.txt and checks the counts of the theorem.
from fractions import Fraction as F
import sys
def ML(v):
    best=F(0); k=len(v)
    for i in range(k):
        for j in range(i,k):
            q=v[i]+v[j]
            for m in range(1,q//2+1):
                d=min(min((x*m)%q,q-(x*m)%q) for x in v)
                if d*best.denominator>best.numerator*q: best=F(d,q)
    return best
def on_product(v,us):
    v=sorted(v)
    for u in us:
        for skip in range(len(v)):
            r=[x for i,x in enumerate(v) if i!=skip]
            if all(r[i]==r[0]*u[i] for i in range(len(u))): return True
    return False
def on_param(v,forms):
    S=sorted(v); E=[s*e for e in v for s in (1,-1)]
    return any(sorted(abs(f(x,y)) for f in forms)==S for x in E for y in E)
U2=[lambda x,y:x, lambda x,y:y, lambda x,y:x+y, lambda x,y:x+2*y]
UC=[lambda A,B:A, lambda A,B:B, lambda A,B:A+B, lambda A,B:2*A+B, lambda A,B:3*A+B, lambda A,B:3*A+2*B]
def critical(v):
    n=len(v)
    if n==4: return on_product(v,[(1,2,3)]) or on_param(v,U2)
    if n==5: return on_product(v,[(1,2,3,4),(1,3,4,7)])
    return on_product(v,[(1,2,3,4,5),(1,3,4,5,9)]) or on_param(v,UC)
CASES=[(4,F(7,25),'tree4_7_25.out','brute4_260.txt',260,(1269,62,213,F(11,43),5,29,33,1)),
       (5,F(3,14),'tree5_3_14.out','brute5_200.txt',200,(267,35,180,F(18,89),1,64,52,12)),
       (6,F(7,40),'tree6_7_40.out','brute6_150.txt',150,(98,15,145,F(10,59),4,54,55,9))]
ok=True
for n,lam,tf,bf,M,exp in CASES:
    lines=[l.split() for l in open(tf)]
    crit=sorted({l[1] for l in lines if l[0]=='CRIT'}); unres=[l for l in lines if l[0] not in ('FOUND','CRIT')]
    tree={tuple(map(int,l[1:])):None for l in lines if l[0]=='FOUND'}
    for v in tree: tree[v]=ML(list(v))
    q=F(1,n)
    above={v:x for v,x in tree.items() if x>q}
    equal=sorted(v for v,x in tree.items() if x==q and not critical(v))
    below=sorted(v for v,x in tree.items() if x<q and not critical(v))
    vals=sorted(set(above.values()))
    got=(len(above),len(vals),max(max(v) for v in above),vals[0],sum(1 for x in above.values() if x==vals[0]),len(equal),max(max(v) for v in equal),len(below))
    good=(got==exp) and not unres and all(x<lam for x in tree.values())
    print('n=%d level %s: critical leaves %s, unresolved %d'%(n,lam,crit,len(unres)))
    print('   sets above 1/n: %d, values %d, largest element %d, least value %s (%d sets); ML = 1/n off the critical subtori: %d (largest element %d); below 1/n off them: %d   %s'%(got+('OK' if good else 'MISMATCH',)))
    ok&=good
    # Proposition 20.3: among the sets with ML = 1/n off the critical subtori, only {1,2,6,11} has no a, b, a+b
    nos=[v for v in equal if not any(a+b in set(v) for i,a in enumerate(v) for b in v[i+1:])]
    good3=(nos==([(1,2,6,11)] if n==4 else []))
    print('   sets with ML = 1/n off the critical subtori and without a,b,a+b: %s   %s'%(nos if nos else 'none','OK' if good3 else 'MISMATCH'))
    ok&=good3
    with open('level%d.txt'%n,'w') as f:
        for v,x in sorted(tree.items(),key=lambda t:(t[1],t[0])):
            if x>q or not critical(v): f.write(' '.join(map(str,v))+'  ML %d/%d\n'%(x.numerator,x.denominator))
    try: bl=[l.split() for l in open(bf)]
    except OSError: print('   (no brute-force file)'); continue
    brute={tuple(map(int,l[1:1+n])):F(*map(int,l[2+n].split('/'))) for l in bl}
    b_above={v:x for v,x in brute.items() if x>q}
    b_equal=sorted(v for v,x in brute.items() if x==q and not critical(v))
    b_rest=[v for v,x in brute.items() if x<=q and v not in tree and not critical(v)]
    good=(b_above==above) and (b_equal==equal) and not b_rest and all(x<lam for x in brute.values())
    print('   exhaustive search up to %d: %d primitive sets below the level, same sets above 1/n and at 1/n: %s'%(M,len(brute),'OK' if good else 'MISMATCH'))
    ok&=good
print('ALL OK' if ok else 'FAILED'); sys.exit(0 if ok else 1)
