import sys, random, time
sys.path.insert(0, '.')
from fastsnf import snf_invariants
from verify_kromemint_n2_seam import smith_normal_form_diag
random.seed(1)
bad = 0
for t in range(400):
    nr = random.randint(1, 9); nc = random.randint(1, 9)
    rk = random.randint(0, min(nr, nc))
    A = [[random.randint(-3, 3) for _ in range(rk)] for _ in range(nr)]
    B = [[random.randint(-3, 3) for _ in range(nc)] for _ in range(rk)]
    M = [[sum(A[i][t]*B[t][j] for t in range(rk)) * random.choice([1,1,2,3,4,6,9]) for j in range(nc)] for i in range(nr)] if rk else [[0]*nc for _ in range(nr)]
    if random.random() < .3:
        M = [[random.randint(-20, 20) for _ in range(nc)] for _ in range(nr)]
    x = smith_normal_form_diag(M); y = snf_invariants(M)
    if x != y:
        bad += 1; print("MISMATCH", M, x, y)
print("random mismatches:", bad)
