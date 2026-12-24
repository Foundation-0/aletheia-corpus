import sys, time
sys.path.insert(0, ".")
import test_v2_claims as T
m = int(sys.argv[1])
t0=time.time()
n=m**3+1; t=m*m; N=n*n
M=T.build_M(2,m); Mhnf=T.hnf_canonical(M)
print("Mhnf", Mhnf, flush=True)
# verify Mhnf is in generated enumeration and same lattice det
print("det hnf", T.det_bareiss(Mhnf), "target", T.det_bareiss(M), flush=True)
from itertools import permutations, product
orbit=set()
for perm in permutations(range(3)):
    for signs in product((1,-1), repeat=3):
        B=[[M[i][perm[j]]*signs[j] for j in range(3)] for i in range(3)]
        orbit.add(T.hnf_canonical(B))
total=0; survivors=[]
for H in T.hnf_lattices(N):
    total+=1
    if T.lambda_lt_witness(H,t) is None:
        survivors.append(tuple(tuple(r) for r in H))
print(f"m={m} total={total} survivors={len(survivors)} orbit={len(orbit)} Mhnf_in={Mhnf in survivors} orbit_subset_surv={all(x in survivors for x in orbit)} time={round(time.time()-t0,1)}")
print("survivors sample:", survivors[:10])
print("orbit sample:", sorted(orbit)[:5])
