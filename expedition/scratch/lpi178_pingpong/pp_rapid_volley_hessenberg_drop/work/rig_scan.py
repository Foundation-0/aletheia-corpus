import sys, time
sys.path.insert(0, ".")
import test_v2_claims as T

def in_lattice(H, v):
    d1,a,b = H[0]; d2,c = H[1][1], H[1][2]; d3 = H[2][2]
    v0,v1,v2 = v
    if v2 % d3 != 0: return False
    z = v2 // d3
    r1 = v1 - z*c
    if r1 % d2 != 0: return False
    y = r1 // d2
    r0 = v0 - y*a - z*b
    if r0 % d1 != 0: return False
    return True

def scan(m):
    t0=time.time()
    n=m**3+1; t=m*m; N=n*n
    M=T.build_M(2,m); Mhnf=T.hnf_canonical(M)
    total=0; surv=[]; surv_torus=[]
    for H in T.hnf_lattices(N):
        total+=1
        if T.lambda_lt_witness(H,t) is None:
            Ht=tuple(tuple(r) for r in H)
            surv.append(Ht)
            # n Z^3 subset L ?
            if all(in_lattice(H, (n if i==0 else 0, n if i==1 else 0, n if i==2 else 0)) for i in range(3)):
                surv_torus.append(Ht)
    print(f"m={m} n={n} t={t} total_hnf={total} survivors={len(surv)} torus_sublattice_survivors={len(surv_torus)} Mhnf={Mhnf} in_surv={Mhnf in surv} time={round(time.time()-t0,2)}", flush=True)
    if surv_torus:
        print("  TORUS SURVIVORS:", surv_torus[:5], flush=True)
    nonsym = [H for H in surv if H != Mhnf]
    print("  first_nonsym:", nonsym[0] if nonsym else None)
    print("  first_survivors:", surv[:3])

if __name__ == "__main__":
    for arg in sys.argv[1:]:
        scan(int(arg))
