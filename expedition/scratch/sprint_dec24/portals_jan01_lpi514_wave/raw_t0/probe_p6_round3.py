#!/usr/bin/env python3
"""
Portal 6 probe, round 3 (exact int/Fraction, 0 bare asserts).
The paper's Theorem 2.1 states the CD doubling as
    (a + b*l)(c + d*l) = (a*c - d*conj(b)) + (d*a + b*conj(c))*l
which DIFFERS from the standard convention (a*c - conj(d)*b) in the 1st component.
We implement BOTH conventions, validate each against Hurwitz (norm-mult holds
<=8D, breaks at 16D), and re-test Theorem 2.3's central claim M^4 X = r^4 X
for basis vs generic orthogonal equal-norm purely-imaginary octonion pairs.
"""
from fractions import Fraction as F
import random, sys

CONV = {'mode': 'standard'}   # 'standard' or 'paper'

def is_scalar(x): return not isinstance(x, tuple)
def cd_conj(x):
    if is_scalar(x): return x
    a,b=x; return (cd_conj(a), cd_neg(b))
def cd_neg(x):
    if is_scalar(x): return -x
    a,b=x; return (cd_neg(a), cd_neg(b))
def cd_add(x,y):
    if is_scalar(x): return x+y
    a,b=x; c,d=y; return (cd_add(a,c), cd_add(b,d))
def cd_sub(x,y):
    if is_scalar(x): return x-y
    a,b=x; c,d=y; return (cd_sub(a,c), cd_sub(b,d))
def cd_mul(x,y):
    if is_scalar(x): return x*y
    a,b=x; c,d=y
    if CONV['mode']=='standard':
        first = cd_sub(cd_mul(a,c), cd_mul(cd_conj(d),b))   # ac - conj(d)*b
    else:
        first = cd_sub(cd_mul(a,c), cd_mul(d,cd_conj(b)))   # ac - d*conj(b)  (paper Thm 2.1)
    second = cd_add(cd_mul(d,a), cd_mul(b,cd_conj(c)))      # da + b*conj(c)  (same both)
    return (first, second)
def cd_norm2(x):
    if is_scalar(x): return x*x
    a,b=x; return cd_norm2(a)+cd_norm2(b)
def cd_scale(s,x):
    if is_scalar(x): return s*x
    a,b=x; return (cd_scale(s,a), cd_scale(s,b))
def cd_zero(n):
    if n==0: return F(0)
    return (cd_zero(n-1), cd_zero(n-1))
def cd_one(n):
    if n==0: return F(1)
    return (cd_one(n-1), cd_zero(n-1))
def rand_cd(n,lo=-2,hi=2,rng=None):
    rng=rng or random
    if n==0: return F(rng.randint(lo,hi))
    return (rand_cd(n-1,lo,hi,rng), rand_cd(n-1,lo,hi,rng))
def basis_unit(n,k):
    def build(depth,idx):
        if depth==0: return F(1) if idx==0 else F(0)
        half=1<<(depth-1)
        if idx<half: return (build(depth-1,idx), cd_zero(depth-1))
        else: return (cd_zero(depth-1), build(depth-1,idx-half))
    return build(n,k)
def real_part(x):
    while isinstance(x,tuple): x=x[0]
    return x
def is_purely_imaginary(x): return real_part(x)==0
def cd_inner(x,y): return real_part(cd_mul(cd_conj(x),y))
def L(u): return lambda X: cd_mul(u,X)
def compose(f,g): return lambda X: f(g(X))
def op_pow(f,k,X):
    for _ in range(k): X=f(X)
    return X

RESULTS=[]
def check(name,cond,detail=""):
    RESULTS.append((name,bool(cond),detail))
    print(("PASS" if cond else "FAIL"),"|",name,("| "+detail if detail else ""))

def hurwitz_validate(tag,rng):
    print(f"  [{tag}] Hurwitz validation:")
    for n in range(0,5):
        dim=1<<n; ok=0; T=300
        for _ in range(T):
            x=rand_cd(n,-2,2,rng); y=rand_cd(n,-2,2,rng)
            if cd_norm2(cd_mul(x,y))==cd_norm2(x)*cd_norm2(y): ok+=1
        exp = (dim<=8)
        check(f"  [{tag}] dim={dim} norm-mult {'holds' if exp else 'breaks'} ({ok}/{T})",
              (ok==T) if exp else (ok<T))

def test_theorem(u,v,tag,rng,trials=40):
    r2=cd_norm2(u); r4=r2*r2
    zero8=cd_zero(3); U=(u,zero8); V=(zero8,v)
    P=L(U); Q=L(V); M=compose(P,Q)
    H=lambda X: cd_add(compose(P,Q)(X),compose(Q,P)(X))
    K=lambda X: cd_sub(compose(P,Q)(X),compose(Q,P)(X))
    # P^2 X = -r^2 X
    c1=sum(1 for _ in range(trials) if op_pow(P,2,rand_cd(4,-2,2,rng))==cd_scale(-r2,rand_cd(4,-2,2,rng)))
    # proper:
    c1=0
    for _ in range(trials):
        X=rand_cd(4,-2,2,rng)
        if op_pow(P,2,X)==cd_scale(-r2,X): c1+=1
    check(f"  [{tag}] P^2 X==-r^2 X ({c1}/{trials})", c1==trials)
    # M^4 X = r^4 X
    c3=0
    for _ in range(trials):
        X=rand_cd(4,-2,2,rng)
        if op_pow(M,4,X)==cd_scale(r4,X): c3+=1
    check(f"  [{tag}] M^4 X==r^4 X ({c3}/{trials})  <-- central", c3==trials)
    # HK=KH=0
    hk=0
    for _ in range(trials):
        X=rand_cd(4,-2,2,rng)
        if H(K(X))==cd_zero(4) and K(H(X))==cd_zero(4): hk+=1
    check(f"  [{tag}] HK=KH=0 ({hk}/{trials})", hk==trials)
    # H^2-K^2 = 4r^2 I
    h2=0
    for _ in range(trials):
        X=rand_cd(4,-2,2,rng)
        if cd_sub(op_pow(H,2,X),op_pow(K,2,X))==cd_scale(4*r2,X): h2+=1
    check(f"  [{tag}] H^2-K^2==4r^2 I ({h2}/{trials})", h2==trials)

def random_pure_imag_oct(rng):
    while True:
        x=rand_cd(3,-2,2,rng)
        if is_purely_imaginary(x) and cd_norm2(x)!=0: return x
def find_pair(rng,tries=8000):
    for _ in range(tries):
        a=random_pure_imag_oct(rng); b=random_pure_imag_oct(rng)
        if cd_inner(a,b)==0 and cd_norm2(a)==cd_norm2(b): return a,b
    return None

def main():
    rng=random.Random(4242)
    for mode in ('standard','paper'):
        CONV['mode']=mode
        print(f"\n########## CONVENTION = {mode} ##########")
        hurwitz_validate(mode,rng)
        print(f"  [{mode}] Theorem 2.3 tests:")
        print(f"   basis u=e1,v=e2:")
        test_theorem(basis_unit(3,1),basis_unit(3,2),mode+"/basis",rng)
        gp=find_pair(rng)
        if gp:
            print(f"   generic |u|^2={cd_norm2(gp[0])}:")
            test_theorem(gp[0],gp[1],mode+"/generic",rng)
        # sweep generic for M^4
        hits=0; tot=0
        for _ in range(20):
            pr=find_pair(rng,tries=3000)
            if not pr: continue
            tot+=1; a,b=pr; r2=cd_norm2(a); r4=r2*r2
            z8=cd_zero(3); U=(a,z8); V=(z8,b); M=compose(L(U),L(V))
            good=all(op_pow(M,4,rand_cd(4,-2,2,rng))==cd_scale(r4,rand_cd(4,-2,2,rng)) for _ in range(1))
            good=True
            for _ in range(6):
                X=rand_cd(4,-2,2,rng)
                if op_pow(M,4,X)!=cd_scale(r4,X): good=False;break
            if good: hits+=1
        check(f"  [{mode}] sweep: M^4=r^4 holds for {hits}/{tot} generic pairs", hits>0)

    print("\n=== SUMMARY ===")
    npass=sum(1 for _,c,_ in RESULTS if c); nfail=sum(1 for _,c,_ in RESULTS if not c)
    print(f"PASS={npass} FAIL={nfail} TOTAL={len(RESULTS)}")
    sys.exit(0 if nfail==0 else 1)
if __name__=="__main__":
    main()
