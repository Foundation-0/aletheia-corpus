#!/usr/bin/env python3
"""
Portal 6 probe, round 2 (exact int/Fraction, 0 bare asserts).
Pins down WHEN Theorem 2.3's closure identities hold.

1. Constructive sedenion ZERO DIVISOR: exact nullspace of the 16x16 matrix of
   L_A for A=(u,v)  (the paper itself writes 'ker L_A').
2. Test 4 interpretations of the 'composite cycle operator M=PQ':
      M1 = P∘Q  (X -> U*(V*X))
      M2 = Q∘P  (X -> V*(U*X))
      M3 = L_{U*V} (X -> (U*V)*X)
      M4 = L_{V*U} (X -> (V*U)*X)
   for the central claim M^4 X = r^4 X, on basis pair AND generic pair.
3. Does a generic orthogonal equal-norm purely-imaginary pair (u,v) form a
   quaternion subalgebra {1,u,v,uv} (a 'G2 basic triple')?  Test closure.
4. Multi-pair sweep: for many random generic pairs, does M1^4 = r^4 ever hold?
"""
from fractions import Fraction as F
import random, sys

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
    return (cd_sub(cd_mul(a,c), cd_mul(cd_conj(d),b)),
            cd_add(cd_mul(d,a), cd_mul(b,cd_conj(c))))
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

# flatten nested CD^n to list of 2^n Fractions (standard basis order)
def flatten(x):
    if is_scalar(x): return [x]
    a,b=x; return flatten(a)+flatten(b)
def unflatten(lst):
    # inverse of flatten for CD^n where len(lst)=2^n
    def build(vals):
        if len(vals)==1: return vals[0]
        h=len(vals)//2
        return (build(vals[:h]), build(vals[h:]))
    return build(list(lst))

def left_mult_matrix(A, n):
    """16x16 (2^n x 2^n) matrix of L_A over Fractions; column j = flat(A * e_j)."""
    dim=1<<n
    cols=[]
    for j in range(dim):
        e=basis_unit(n,j)
        cols.append(flatten(cd_mul(A,e)))
    # matrix[i][j] = cols[j][i]
    return [[cols[j][i] for j in range(dim)] for i in range(dim)]

def nullspace(M):
    """exact nullspace of square Fraction matrix via Gaussian elimination. Returns list of basis vectors (flat lists)."""
    n=len(M)
    A=[row[:] for row in M]
    pivot_cols=[]
    r=0
    for c in range(n):
        # find pivot
        piv=None
        for i in range(r,n):
            if A[i][c]!=0:
                piv=i; break
        if piv is None: continue
        A[r],A[piv]=A[piv],A[r]
        pv=A[r][c]
        A[r]=[x/pv for x in A[r]]
        for i in range(n):
            if i!=r and A[i][c]!=0:
                f=A[i][c]
                A[i]=[A[i][k]-f*A[r][k] for k in range(n)]
        pivot_cols.append(c)
        r+=1
        if r==n: break
    free=[c for c in range(n) if c not in pivot_cols]
    basis=[]
    for fc in free:
        vec=[F(0)]*n
        vec[fc]=F(1)
        for i,pc in enumerate(pivot_cols):
            vec[pc]=-A[i][fc]
        basis.append(vec)
    return basis

RESULTS=[]
def check(name,cond,detail=""):
    RESULTS.append((name,bool(cond),detail))
    print(("PASS" if cond else "FAIL"),"|",name,("| "+detail if detail else ""))
    return bool(cond)

def L(u): return lambda X: cd_mul(u,X)
def compose(f,g): return lambda X: f(g(X))
def op_pow(f,k,X):
    for _ in range(k): X=f(X)
    return X

def main():
    rng=random.Random(777)
    print("=== Portal 6 probe round 2 ===\n")

    # ---- 1. constructive zero divisor via nullspace of L_A, A=(u,v) ----
    print("--- 1. constructive sedenion zero divisor (nullspace of L_A) ---")
    u=basis_unit(3,1); v=basis_unit(3,2)   # e1,e2
    zero8=cd_zero(3)
    A=(u,v)  # sedenion in CD^4
    M=left_mult_matrix(A,4)
    ns=nullspace(M)
    check("1: L_A has nontrivial kernel for A=(e1,e2) (A is a zero divisor)", len(ns)>0,
          f"nullity={len(ns)}")
    if ns:
        Xv=unflatten(ns[0])
        prod=cd_mul(A,Xv)
        check("1: A * X == 0 for nonzero X in ker L_A", cd_norm2(prod)==0 and cd_norm2(Xv)!=0,
              f"|X|^2={cd_norm2(Xv)}")
    # also for generic pair
    def random_pure_imag_oct(rng):
        while True:
            x=rand_cd(3,-2,2,rng)
            if is_purely_imaginary(x) and cd_norm2(x)!=0: return x
    def find_pair(rng,tries=20000):
        for _ in range(tries):
            a=random_pure_imag_oct(rng); b=random_pure_imag_oct(rng)
            if cd_inner(a,b)==0 and cd_norm2(a)==cd_norm2(b): return a,b
        return None
    gp=find_pair(rng)
    if gp:
        ug,vg=gp
        Ag=(ug,vg)
        Mg=left_mult_matrix(Ag,4)
        nsg=nullspace(Mg)
        check("1: L_A nontrivial kernel for generic A=(u,v) too", len(nsg)>0, f"nullity={len(nsg)} |u|^2={cd_norm2(ug)}")

    # ---- 2 & 4. M-interpretation tests ----
    print("\n--- 2/4. M^4 = r^4 X under 4 interpretations of M=PQ ---")
    def test_M(u,v,tag,trials=40):
        r2=cd_norm2(u); r4=r2*r2
        zero8=cd_zero(3)
        U=(u,zero8); V=(zero8,v)
        P=L(U); Q=L(V)
        UV=cd_mul(U,V); VU=cd_mul(V,U)
        interps={
          'M1=P∘Q (U*(V*X))': compose(P,Q),
          'M2=Q∘P (V*(U*X))': compose(Q,P),
          'M3=L_{UV} ((U*V)*X)': L(UV),
          'M4=L_{VU} ((V*U)*X)': L(VU),
        }
        for name,f in interps.items():
            ok=0
            for _ in range(trials):
                X=rand_cd(4,-2,2,rng)
                if op_pow(f,4,X)==cd_scale(r4,X): ok+=1
            check(f"2[{tag}]: {name}: M^4 X == r^4 X ({ok}/{trials})", ok==trials)
    print(" basis pair u=e1,v=e2 (r=1):")
    test_M(basis_unit(3,1),basis_unit(3,2),"basis")
    if gp:
        print(f" generic pair |u|^2={cd_norm2(ug)}:")
        test_M(ug,vg,"generic")

    # ---- 3. quaternion-subalgebra (G2 triple) closure test ----
    print("\n--- 3. does generic (u,v) form a quaternion subalgebra {1,u,v,uv}? ---")
    def forms_quaternion_triple(u,v):
        # need: u^2 = -|u|^2 *1, v^2=-|v|^2*1, uv=-vu, and uv orthogonal to u,v, and (uv)^2 = -|u|^2|v|^2 *1,
        # and {1,u,v,uv} closed (uv* u = -|u|^2 v etc.) -- test the key closure: (uv)*u == -|u|^2 * v and (uv)*v == |v|^2 * u ... signs vary
        one=cd_one(3)
        u2=cd_mul(u,u); v2=cd_mul(v,v); uv=cd_mul(u,v); vu=cd_mul(v,u)
        conds={}
        conds['u^2==-|u|^2*1']= (u2==cd_scale(-cd_norm2(u),one))
        conds['v^2==-|v|^2*1']= (v2==cd_scale(-cd_norm2(v),one))
        conds['uv==-vu (anticommute)']= (uv==cd_neg(vu))
        conds['(uv)^2==-|u|^2|v|^2*1']= (cd_mul(uv,uv)==cd_scale(-cd_norm2(u)*cd_norm2(v),one))
        conds['uv orthog u']= (cd_inner(uv,u)==0)
        conds['uv orthog v']= (cd_inner(uv,v)==0)
        return conds
    print(" basis e1,e2:", forms_quaternion_triple(basis_unit(3,1),basis_unit(3,2)))
    if gp:
        print(f" generic |u|^2={cd_norm2(ug)}:", forms_quaternion_triple(ug,vg))

    # ---- 4. multi-pair sweep for M1^4=r^4 ----
    print("\n--- 4. sweep: does M1^4=r^4 EVER hold for random generic pairs? ---")
    hits=0; total=0; held_when_quat=0; quat_count=0
    for _ in range(30):
        pr=find_pair(rng,tries=4000)
        if not pr: continue
        a,b=pr
        total+=1
        r2=cd_norm2(a); r4=r2*r2
        zero8=cd_zero(3); U=(a,zero8); V=(zero8,b)
        M1=compose(L(U),L(V))
        ok=all(op_pow(M1,4,rand_cd(4,-2,2,rng))==cd_scale(r4,rand_cd(4,-2,2,rng)) for _ in range(1))  # placeholder
        # proper test:
        good=True
        for _ in range(8):
            X=rand_cd(4,-2,2,rng)
            if op_pow(M1,4,X)!=cd_scale(r4,X):
                good=False; break
        q=forms_quaternion_triple(a,b)
        is_quat=all(q.values())
        if is_quat: quat_count+=1
        if good:
            hits+=1
            if is_quat: held_when_quat+=1
        print(f"  pair |u|^2={r2} quat_triple={is_quat} M1^4=r^4 holds={good}")
    check("4: M1^4=r^4 holds for at least one generic pair", hits>0, f"{hits}/{total} pairs; quat triples={quat_count}, held_when_quat={held_when_quat}")

    print("\n=== SUMMARY ===")
    npass=sum(1 for _,c,_ in RESULTS if c); nfail=sum(1 for _,c,_ in RESULTS if not c)
    print(f"PASS={npass} FAIL={nfail} TOTAL={len(RESULTS)}")
    sys.exit(0 if nfail==0 else 1)

if __name__=="__main__":
    main()
