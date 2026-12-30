"""Exact primal/dual Chebyshev oracle for a prescribed family of Seed dictionaries."""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
from math import isqrt


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def chi(s, x):
    return 1 - 2 * ((s & x).bit_count() % 2)


def dictionary(n, b):
    """Rows are z=x xor y. Omit all characters s with s mod b = 1."""
    m = n*n
    check(2 <= b <= m and not b & (b-1), "block size")
    keep = [s for s in range(m) if s % b != 1]
    atoms = [[(1+chi(s, z))//2 for z in range(m)] for s in keep]
    for s, row in zip(keep, atoms):
        # Explicit ab=bc=cd=2 chain. For each input, exactly one possible
        # internal triple before the final D test. da=ac=bd=1.
        for a, c in product(range(n), repeat=2):
            for d, e in product(range(n), repeat=2):
                i = int(chi(s//n, a) == -1)
                j = i ^ int(chi(s, c) == -1)
                l = j ^ int(chi(s//n, d) == -1)
                check(row[(n*a+c) ^ (n*d+e)] == (l == int(chi(s, e) == -1)), "IsSquare")
        for t in range(0, m, b):
            check(sum(chi(1, z)*row[z] for z in range(t, t+b)) == 0, "annihilation")
    check(len(keep) == m-m//b and keep[0] == 0, "dimension")
    # The retained Walsh vectors are orthogonal, lie in span(atoms), and
    # their count equals the dimension of the block-balance equations.
    for s in range(m):
        check(sum(chi(s, z) for z in range(m)) == m*(s == 0), "Walsh orthogonality")
    return keep, atoms


def certify_span(v, keep, atoms):
    m = len(v)
    coeff = [sum(chi(s, z)*v[z] for z in range(m))/Q(m) for s in keep]
    weights = [coeff[0]-sum(coeff[1:])] + [2*a for a in coeff[1:]]
    check(all(sum(w*f[z] for w, f in zip(weights, atoms)) == v[z]
              for z in range(m)), "primal expansion in Boolean atoms")


def near_lp(target, b, eps):
    """min d s.t. |target_ij - U_ij| <= d, U in rational nearSpan(eps).
    Eliminate U by XOR classes, then solve disjoint signed interval sums.
    Return the optimal value and a primal profile (None for full space).
    """
    m = len(target)
    check(eps >= 0 and all(len(row) == m for row in target), "LP input")
    if eps >= Q(1, 2):  # every unit matrix is within 1/2 of J/2
        return Q(0), None
    lo, hi = [], []
    for z in range(m):
        vals = [chi(1, z)*Q(target[i][i ^ z]) for i in range(m)]
        lo.append(min(vals))
        hi.append(max(vals))
    # Dual bounds from two cells in a class, or one signed cell per class.
    bounds = [(h-l)/2 for l, h in zip(lo, hi)]
    balanced = b*eps < 1
    if balanced:
        for t in range(0, m, b):
            bounds.extend([sum(hi[t:t+b])/b, -sum(lo[t:t+b])/b])
    d = max(bounds)
    v = [h-d for h in hi]
    if balanced:
        for t in range(0, m, b):
            rem = -sum(v[t:t+b])
            for z in range(t, t+b):
                add = min(rem, lo[z]+d-v[z])
                v[z] += add
                rem -= add
            check(rem == 0 and sum(v[t:t+b]) == 0, "balance feasibility")
    profile = [u*chi(1, z) for z, u in enumerate(v)]
    check(max(abs(target[i][j]-profile[i ^ j]) for i in range(m) for j in range(m)) == d,
          "primal vs dual Chebyshev gap")
    return d, profile


def permutation(p):
    check(sorted(p) == list(range(len(p))), "permutation rank")
    return [[int(j == x) for j in range(len(p))] for x in p]


def grid_witness(m, D):
    # Integer factors U,V with global scale 1/D, U=A[:,1:], V_j=e_j-e_0.
    v = [D//m + int(i < D % m) for i in range(m)]
    A = [[D*int(i == j)-v[j] for j in range(m)] for i in range(m)]
    U = [row[1:] for row in A]
    V = [[int(i == j)-int(j == 0) for j in range(m)] for i in range(1, m)]
    check(max(abs(x) for row in U+V for x in row) <= D, "code range")
    for i, j in product(range(m), repeat=2):
        check(sum(U[i][k]*V[k][j] for k in range(m-1)) == A[i][j], "grid factorization")
    # A = D I - 1 v^T annihilates 1; Av'=Dv' on ker(v^T).
    check(sum(v) == D and all(sum(row) == 0 for row in A), "null vector")
    t = max(abs(D*int(i == j)-A[i][j]) for i, j in product(range(m), repeat=2))
    check(m*(t-1) < D <= m*t, "sharp integral rounding")
    return Q(t, D)


def rank_floor(m, r, D):
    # Trace-Frobenius after row rescaling. Test without square roots.
    return Q(next(t for t in range(D+1)
                  if (m-r)*(D-t)**2 <= r*(m-1)*t*t), D)


def router_optimum(m, grids):
    """Exact max-min diagonal with row-stochastic encoder and quantized decoder."""
    # Each row is a distribution with integer counts of total D_j.
    levels = sorted({Q(i,D) for D in grids for i in range(D+1)},reverse=True)
    def capacity(D,p):
        return D // ((p.numerator*D+p.denominator-1)//p.denominator) if p else m
    def seats(p):
        return sum(capacity(D,p) for D in grids)
    p = next(p for p in levels if seats(p)>=m)
    check(all(seats(t)<m for t in levels if t>p), "router converse")
    rows, assignment = [], []
    for j,D in enumerate(grids):
        count = min(m-len(assignment),capacity(D,p))
        row = [0]*m
        for _ in range(count):
            row[len(assignment)] = (p.numerator*D+p.denominator-1)//p.denominator
            assignment.append(j)
        row[0] += D-sum(row)
        check(min(row)>=0 and sum(row)==D, "decoder grid")
        rows.append([Q(x,D) for x in row])
    check(len(assignment)==m, "encoder total")
    err = max(abs(rows[j][k]-int(k==i)) for i,j in enumerate(assignment) for k in range(m))
    check(err==1-p, "router matching construction")
    return err


def transport_check():
    # Unit quaternions, including non-coordinate frames.  A block from token
    # j to token i is p_ij R_i^T R_j for the frozen value mixer.
    quats = [(1,0,0,0),(0,1,0,0),(Q(1,2),)*4,(Q(3,5),0,0,Q(4,5))]
    frames = [((a,-b,-c,-d),(b,a,-d,c),(c,d,a,-b),(d,-c,b,a)) for a,b,c,d in quats]
    def block(i,j,u,v):
        return sum(frames[i][k][u]*frames[j][k][v] for k in range(4))
    for i,u,v in product(range(4),repeat=3):
        check(block(i,i,u,v)==int(u==v), "orthogonal frame")
    tests = [
        [[Q(4,7),Q(3,7),0,0]]*2+[[0,0,Q(4,7),Q(3,7)]]*2,
        [[Q(int(j<=i),i+1) for j in range(4)] for i in range(4)],
        [[1,0,0,0],[1,0,0,0],[0,0,1,0],[0,0,0,1]],
    ]
    out = []
    for P in tests:
        check(all(min(row)>=0 and sum(row)==1 for row in P), "stochastic")
        err = max(abs(P[i][j]*block(i,j,u,v)-int(i==j and u==v))
                  for i,j,u,v in product(range(4),repeat=4))
        check(err==max(1-P[i][i] for i in range(4)), "transport invariance")
        out.append(err)
    check(out==[Q(4,7),Q(3,4),1], "frame controls")
    print("transport errors INT4_router=4/7 causal_uniform=3/4 causal_singular=1")


def singleton_budget(n):
    # Fixed delta=1/8 for k<=3. Integer bounds use nested square roots.
    check(n<2**8, "one atom and both diagonals at most one")
    pair = isqrt(isqrt(n**5))
    bond = isqrt(pair)
    r = bond**2
    m = n*n
    check(1<=r<m and (n==2 or 2*pair**2<n**3), "integer minors rigid")
    # A finite exact rational corollary of the squared trace inequality.
    # Test the strongest multiple of 1/1000 proved by strict comparison.
    low = max(i for i in range(1001) if (m-r)*(1000-i)**2 > r*(m-1)*i*i)
    check(n!=2 or r==1, "two-point duplicate rows case")
    print(f"all Seed families delta=1/8 C=3 n={n} cut_rank<={r} "
          f"distance>{Q(low,1000)} best_family_upper=1/2")


def brute_router():
    # Enumerate all pairs of decoder rows. For a fixed pair, optimal
    # encoding maximizes each diagonal independently (a linear objective).
    def counts(m,D):
        if m==1:
            yield (D,)
        else:
            for x in range(D+1):
                for tail in counts(m-1,D-x):
                    yield (x,)+tail
    tested = 0
    for d,e in product(range(1,5),repeat=2):
        best = max(min(max(Q(a[i],d),Q(b[i],e)) for i in range(4))
                   for a,b in product(counts(4,d),counts(4,e)))
        check(1-best==router_optimum(4,[d,e]), "exhaustive router")
        tested += 1
    return tested


def reduce_rows(rows):
    """Exact pivot basis of the row space, for the independent tiny oracle."""
    piv = {}
    for data in rows:
        v = list(map(Q,data))
        for i,row in piv.items():
            if v[i]:
                v = [a-v[i]*b for a,b in zip(v,row)]
        i = next((i for i,x in enumerate(v) if x),None)
        if i is not None:
            v = [x/v[i] for x in v]
            for j,row in piv.items():
                if row[i]:
                    piv[j] = [a-row[i]*b for a,b in zip(row,v)]
            piv[i] = v
    return piv


def dual_distance(atoms, target):
    """Enumerate extreme signed dual directions of the Chebyshev LP.
    Only for small dimensions. Duplicate coordinate constraints are merged.
    """
    cells = list(dict.fromkeys(zip(target,*atoms)))
    r = len(atoms)
    best = Q(0)
    for size in range(1,min(r+1,len(cells))+1):
        for cols in combinations(cells,size):
            rows = list(zip(*cols))
            piv = reduce_rows(rows[1:])
            if len(piv)!=size-1:
                continue
            free = next(i for i in range(size) if i not in piv)
            y = [-piv[i][free] if i in piv else Q(1) for i in range(size)]
            check(all(sum(a*b for a,b in zip(y,row))==0 for row in rows[1:]), "dual direction")
            best = max(best,abs(sum(a*b for a,b in zip(rows[0],y)))/sum(map(abs,y)))
    return best


def tiny_near(atoms, target, eps):
    """Generic integer generators. Reduce modulo the generator lattice.
    Modding out by each original integer generator uses coefficients in
    [-1/2,1/2], so a complete integer search fits in a finite box.
    Coordinates with equal generator columns coincide for eps<1/2.
    """
    check(Q(0)<=eps<Q(1,2), "tiny radius")
    cols = list(zip(*atoms))
    patterns = list(dict.fromkeys(cols))
    compressed = list(zip(*patterns))
    box = []
    for col in patterns:
        t = (sum(map(abs,col))*Q(1,2)+eps)//1
        box.append(range(-t,t+1))
    generators = list(compressed)
    for z in product(*box):
        if dual_distance(compressed,z)<=eps:
            generators.append(z)
    reduced = reduce_rows(generators)
    lifted = [[row[patterns.index(col)] for col in cols] for row in reduced.values()]
    return len(reduced),dual_distance(lifted,target)


def crosscheck():
    # Independent of the signed block formula. Test rank and distance on
    # actual 4^2 coordinates for k=1 and two different subspaces.
    for b in (2,4):
        _,atoms = dictionary(2,b)
        lifted = [[row[i^j] for i,j in product(range(4),repeat=2)] for row in atoms]
        for p in ([0,1,2,3],[0,1,3,2]):
            mat = permutation(p)
            for eps in (Q(1,8),Q(1,4)):
                dim,dist = tiny_near(lifted,sum(mat,[]),eps)
                check(dim==(4 if b*eps>=1 else len(atoms)) and dist==near_lp(mat,b,eps)[0],
                      "independent nearSpan enumeration")
    # Non-Boolean generator with no XOR symmetry: normal vector (2,-1).
    check(tiny_near([[1,2]],[1,0],Q(1,4))==(1,Q(2,3)) and
          tiny_near([[1,2]],[1,0],Q(1,3))==(2,Q(0)), "non-Boolean control")


def run():
    print("3A exact XOR nearSpan LP; seed=30129, 16 permutation controls per size")
    crosscheck()
    transport_check()
    print(f"tiny integer-box LP=10/10; heterogeneous grid pairs checked={brute_router()}")
    for k in (1, 2, 3):
        n, m = 2**k, 4**k
        singleton_budget(n)
        identity = permutation(list(range(m)))
        check(all(identity[a*n+c][d*n+e] == int(a == d and c == e)
                  for a, c, d, e in product(range(n), repeat=4)), "crossing")
        rng = Random(30129+k)
        controls = []
        for _ in range(16):
            p = list(range(m))
            rng.shuffle(p)
            controls.append(permutation(p))
        for b in (m, m//2):
            keep, atoms = dictionary(n, b)
            # Integer translations live exactly at the first enlarged radius.
            for a in range(m):
                v = [Q(int(z == a))-Q(chi(1, a ^ z)*int(a//b == z//b), b)
                     for z in range(m)]
                check(max(abs(val-int(z == a)) for z, val in enumerate(v)) == Q(1,b),
                      "all translations enter")
                if a == 0:
                    certify_span(v, keep, atoms)
            eps = Q(1, n**3)
            before, fit = near_lp(identity, b, eps)
            certify_span(fit, keep, atoms)
            at = near_lp(identity, b, Q(1,b))[0]
            check(before == Q(1,b) and at == 0, "Seed threshold incl equality")
            null = []
            for matrix in controls:
                d0, _ = near_lp(matrix, b, eps)
                d1, _ = near_lp(matrix, b, Q(1,b))
                translated = all(row[i ^ matrix[0].index(1)] for i, row in enumerate(matrix))
                check(d0 == (before if translated else Q(1,2)) and
                      d1 == (0 if translated or b == 2 else Q(1,2)), "rank-matched null")
                check(near_lp(matrix, b, Q(1,2))[0] == 0, "full lattice")
                null.append(d0)
            print(f"k={k} n={n} b={b} atoms={len(atoms)} eps={eps} dist={before} "
                  f"threshold={Q(1,b)} dist_at={at} null_mean={sum(null)/len(null)} "
                  f"strict_wins={sum(d>before for d in null)}/16")
        # One admissible atom J, including the cardinality constraint. For
        # eps<1/2 integer entries must be constant, at 1/2 all units enter.
        check(tiny_near([[1]*(m*m)],sum(identity,[]),eps)==(1,Q(1,2)), "constant fit LP")
        print(f"m={m} J_only=1/2 singular_Q={Q(1,m)} "
              f"INT4={grid_witness(m,7)} INT8={grid_witness(m,127)} "
              f"half_rank_floors={rank_floor(m,m//2,7)},{rank_floor(m,m//2,127)}")
        for r in sorted({1,m//2,m-1,m}):
            for D in (7,127):
                group = (m+r-1)//r
                check(router_optimum(m,[D]*r)==1-Q(D//group,D), "homogeneous router")
        print(f"r={m//2} stochastic INT4={router_optimum(m,[7]*(m//2))} "
              f"INT8={router_optimum(m,[127]*(m//2))} "
              f"mixed={router_optimum(m,[7,127]*(m//4))}")
    # nearSpan can contain a target still far from the real span.
    # For b=4 the XOR translation of 0 has distance 1/4. Doubling
    # that integer tensor preserves membership but doubles Near error.
    twice = [[2*x for x in row] for row in permutation(list(range(4)))]
    check(near_lp(twice, 4, Q(0))[0] == Q(1,2) and near_lp(twice, 4, Q(1,4))[0] == 0,
          "Near is not membership")
    print("PASS 3A; doubled target Near distance=1/2, nearSpan(1/4) distance=0")


if __name__ == "__main__":
    run()
