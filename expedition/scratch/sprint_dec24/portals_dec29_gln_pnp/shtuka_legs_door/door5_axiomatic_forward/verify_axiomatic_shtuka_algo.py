"""Door 5B. Rational LogDet minimizers, transported gauges and tensor tests."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from exact import (check, condition, congr, det, dot, eye, inv, kron, ldl, maxabs,
                   mul, nullspace, rref, scale, sub, tr)


def diagonal(d):
    return tuple(tuple(v*int(i==j) for j in range(len(d))) for i,v in enumerate(d))


def sym(n):
    return tuple(combinations_with_replacement(range(n), 2))


def expand(v, n):
    table = dict(zip(sym(n), v, strict=True))
    return tuple(tuple(table[min(i,j),max(i,j)] for i in range(n)) for j in range(n))


def fixed_equations(fs):
    """Rows for f^t X f - X, in upper triangular coordinates."""
    n = len(fs[0])
    pairs = sym(n)
    for f in fs:
        check(len(f) == n and all(len(row)==n for row in f), "operator shape")
        for i,j in pairs:
            yield tuple(f[k][i]*f[l][j]+(f[l][i]*f[k][j] if k!=l else 0)
                        - int((k,l)==(i,j)) for k,l in pairs)


def optimize(fs, prior=None):
    """Minimize tr(R H) - log det(R H) - n for isometric generators.
    Solve in fixed symmetric spaces only. No enumeration, no logarithm.
    """
    n = len(fs[0])
    pairs = sym(n)
    prior = eye(n) if prior is None else prior
    ldl(prior)
    basis = nullspace(fixed_equations(fs), len(pairs))
    check(basis, "no fixed forms")
    # Solve f M f^t=M, tr(X M)=tr(X R) for every invariant form X.
    equations = [a+(0,) for a in fixed_equations(tuple(map(tr,fs)))]
    for x in basis:
        row = tuple(v*(1 if i==j else 2) for v,(i,j) in zip(x,pairs,strict=True))
        equations.append(row+(dot(row, tuple(prior[i][j] for i,j in pairs)),))
    a, piv = rref(equations, len(pairs))
    check(len(piv)==len(pairs) and not any(r[-1] for r in a[len(piv):]), "dual projection")
    m = expand(tuple(row[-1] for row in a[:len(piv)]), n)
    ldl(m)
    h = inv(m)
    check(all(congr(h,f)==h for f in fs), "shortness")
    return h, len(basis)


def change(fs,g):
    gi = inv(g)
    return tuple(mul(mul(g,f),gi) for f in fs)


def power_root(q,n):
    """Positive rational nth root or explicit failure."""
    def root(a):
        lo,hi = 0,1
        while hi**n < a:
            hi *= 2
        while lo+1 < hi:
            mid = (hi+lo)//2
            if mid**n < a:
                lo = mid
            else:
                hi = mid
        check(hi**n == a, "irrational normalization")
        return hi
    return Q(root(q.numerator),root(q.denominator))


def normalize(h, volume_squared):
    return scale(power_root(Q(volume_squared)/det(h), len(h)), h)


def closure(fs, limit):
    seen = {eye(len(fs[0]))}
    queue = list(seen)
    for x in queue:
        for g in fs:
            y = mul(x,g)
            if y not in seen:
                seen.add(y)
                queue.append(y)
                check(len(seen) <= limit, "unexpected closure")
    check(len(seen)==limit, "wrong group order")
    return queue


def reynolds(group):
    rows = [mul(x,tr(x)) for x in group]
    return inv(tuple(tuple(Q(sum(col),len(group)) for col in zip(*block,strict=True))
                     for block in zip(*rows,strict=True)))


def quaternion(a,b,c,d):
    return ((a,-b,-c,-d),(b,a,-d,c),(c,d,a,-b),(d,-c,b,a))


def sl2_certificate(group):
    # i,j anticommute, both square to -1 over F3. Read coefficients off column 0.
    i, j = ((0,1),(-1,0)), ((1,1),(1,-1))
    basis = eye(2),i,j,mul(i,j)
    def mod3(a):
        return tuple(tuple(x % 3 for x in row) for row in a)
    def rep(g):
        coeff = [row[0] for row in g]
        check(quaternion(*coeff)==g, "left regular form")
        c = [(x.numerator*pow(x.denominator,-1,3))%3 for x in coeff]
        return mod3(tuple(tuple(dot(c,tuple(b[u][v] for b in basis)) for v in range(2))
                          for u in range(2)))
    table = {g:rep(g) for g in group}
    check(len(set(table.values())) == 24 and all(det(x)%3==1 for x in table.values()), "SL2 image")
    for a,b in product(group, repeat=2):
        check(table[mul(a,b)]==mod3(mul(table[a],table[b])), "SL2 product")


def examples():
    r = scale(Q(1,2), ((-1,-3),(1,-1)))
    cycle = ((0,1,0),(0,0,1),(1,0,0))
    flip = diagonal((1,-1,-1))
    swap = ((0,1,0),(1,0,0),(0,0,1))
    i,j = quaternion(0,1,0,0), quaternion(0,0,1,0)
    q = scale(Q(1,2), quaternion(1,1,1,1))
    return {"S3": ((r,diagonal((1,-1))),6,(1,3)),
            "S4": ((cycle,flip,swap),24,(1,1,1)),
            "A4": ((cycle,flip),12,(1,1,1)),
            "Q8": ((i,j),8,(1,1,1,1)),
            "SL2(F3)": ((i,j,q),24,(1,1,1,1))}


def shear(n, seed):
    return tuple(tuple(int(i==j) if i>=j else ((seed+2*i+3*j)%5-2)
                       for j in range(n)) for i in range(n))


def defect(h,fs):
    return max(maxabs(sub(congr(h,f),h)) for f in fs)


def orbit_test():
    saved = {}
    for name,(fs,size,d) in examples().items():
        n, base = len(d),diagonal(d)
        group = closure(fs,size)
        if name == "SL2(F3)":
            sl2_certificate(group)
        check(defect(base,group)==0, "reference metric")
        # Test conjugation of a prior as well as recovery with no transported prior.
        h0,dim = optimize(fs)
        check(dim==1 and h0==reynolds(group), "reference projection")
        for seed in (1,2,3):
            g = shear(n,seed)
            check(g != eye(n) and det(g)==1, "scramble")
            scrambled = change(fs,g)
            h,dim = optimize(scrambled)
            check(dim==1 and h==reynolds(change(group,g)), "projection oracle")
            transported,_ = optimize(scrambled,mul(g,tr(g)))
            check(transported == congr(h0,inv(g)), "prior transport")
            target = congr(base,inv(g))
            recovered = normalize(h,det(base))
            diag, undo = ldl(recovered)
            error = maxabs(sub(recovered,target))
            check(error==0 and diag==d and congr(base,mul(undo,g))==base, "gauge recovery")
            check(change(scrambled,undo)==fs, "unitriangular decoding")
            # Null uses a coordinate permutation, preserving infinity condition number.
            null = congr(recovered,eye(n)[::-1])
            null_error = maxabs(sub(null,target))
            miss = defect(null,scrambled)
            check(miss>0 and null_error>0 and condition(null)==condition(recovered), "matched null")
            print(name,seed,"dim",dim,"kappa_inf(g,H)",condition(g),condition(recovered),
                  "H_error",error,"null_error",null_error,"null_defect",miss)
            if seed==1:
                saved[name]=(scrambled,h)
        # Nontriangular test. A symbolic square root of D suffices for the real gauge.
        g = mul(shear(n,1),tr(shear(n,2)))
        hidden = change(fs,g)
        h,_ = optimize(hidden)
        calibrated = normalize(h,det(base))
        diag, undo = ldl(calibrated)
        check(congr(diagonal(diag),mul(undo,g))==base and defect(diagonal(diag),change(hidden,undo))==0,
              "dense congruence")
        print(name,"dense kappa_inf(g,H)",condition(g),condition(calibrated),
              "H_error",maxabs(sub(calibrated,congr(base,inv(g)))))
        # Independently change one generator. Seek a zero fixed space or a non-SPD ray.
        rejected = False
        for idx,gen in enumerate(fs):
            for seed in range(5):
                bad = fs[:idx]+change((gen,),shear(n,seed))+fs[idx+1:]
                try:
                    optimize(bad)
                except ValueError as e:
                    check(str(e) in ("no fixed forms","not positive definite","dual projection"), "unexpected exception")
                    rejected = True
                    break
            if rejected:
                break
        check(rejected, "independent scramble false acceptance")
        print(name,"order",size,"independent-generator null rejected",idx,seed)
    return saved


def contains(b,c):
    """Lattice with column basis b contains the columns of c."""
    return all(x.denominator==1 for row in mul(inv(b),c) for x in row)


def lattice_basis(blocks):
    """Euclidean row operations on transposed generators over a common denominator."""
    rows = [v for block in blocks for v in tr(block)]
    d = lcm(*(x.denominator for row in rows for x in row))
    r = [[int(x*d) for x in row] for row in rows]
    n = len(r[0])
    for j in range(n):
        for k in range(j+1,len(r)):
            while r[k][j]:
                q = r[j][j]//r[k][j]
                r[j],r[k] = r[k], [x-q*y for x,y in zip(r[j],r[k],strict=True)]
        check(r[j][j], "rank-deficient lattice")
        if r[j][j]<0:
            r[j] = [-x for x in r[j]]
        for k in range(j):
            q = r[k][j]//r[j][j]
            r[k] = [x-q*y for x,y in zip(r[k],r[j],strict=True)]
    check(not any(map(any,r[n:])), "basis reduction")
    return scale(Q(1,d),tr(r[:n]))


def stable_lattice(fs):
    """Start from the fixed seed Z^n. Finite group promise ensures termination."""
    b = eye(len(fs[0]))
    while True:
        images = [mul(f,b) for f in fs]
        if all(contains(b,c) for c in images):
            check(contains(b,eye(len(b))), "lost seed")
            return b,1/abs(det(b))
        c = lattice_basis([b]+images)
        check(contains(c,b) and abs(det(c))<abs(det(b)), "non-strict enlargement")
        b = c


def tensor_test(saved):
    for left,right in [("S3","A4"),("S4","S3"),("Q8","SL2(F3)")]:
        fs,h = saved[left]
        gs,k = saved[right]
        ext = tuple(kron(f,eye(len(k))) for f in fs)+tuple(kron(eye(len(h)),g) for g in gs)
        result,dim = optimize(ext)
        check(result==kron(h,k), "external tensor mismatch")
        print("tensor",left,right,"rank",len(result),"fixed dim",dim,"exact error",maxabs(sub(result,kron(h,k))))
    # Also compare actual Z-lattices, independently of metric minimization.
    fs,gs = saved["S3"][0],saved["SL2(F3)"][0]
    left,i = stable_lattice(fs)
    right,j = stable_lattice(gs)
    ext = tuple(kron(f,eye(4)) for f in fs)+tuple(kron(eye(2),g) for g in gs)
    joint,k = stable_lattice(ext)
    expected = kron(left,right)
    check(i==j==2 and k==i**4*j**2 and contains(joint,expected)
          and contains(expected,joint), "lattice tensor mismatch")
    print("PASS stable lattice S3 x SL2(F3) indices",i,j,k,"mutual integral containment")
    # Paired involution only, in the very same LogDet model.
    f = ((1,2),(0,-1))
    h,_ = optimize((f,))
    paired,_ = optimize((kron(f,f),))
    check(paired != kron(h,h) and defect(kron(h,h),(kron(f,f),))==0, "diagonal action")
    print("COUNTEREXAMPLE paired vs external LogDet",paired[0][0],kron(h,h)[0][0])


def obstructions():
    # Strictly convex coupled quadratic, short square-zero generators N=2E12.
    # KKT witnesses in diagonal coordinates, extended by averaging signs.
    def height(x):
        return sum((v-1)**2 for v in x)+sum(v-1 for v in x)**2
    def gradient_half(x):
        return tuple(v-1+sum(w-1 for w in x) for v in x)
    a,b = Q(5,14),Q(125,914)
    p = (a,4*a)
    r = (b,4*b,4*b,16*b)
    t = tuple(x*y for x in p for y in p)
    u,v = gradient_half(p)
    check(v>0 and u+4*v==0, "factor KKT")
    u,v,w,z = gradient_half(r)
    check(v==w and z>0 and v+2*z>0 and u+8*(v+2*z)==0, "product KKT")
    check(t!=r and height(t)>height(r), "tensor obstruction")
    print("COUNTEREXAMPLE external nilpotent: H11 tensor",t[0],"optimal",b,"height gap",height(t)-height(r))
    # A shear has no invariant positive definite form.
    f = ((1,1),(0,1))
    space = nullspace(fixed_equations((f,)),3)
    check(space and all(x[0]==0 for x in space), "shear obstruction")
    # Reducible finite action, same observed representation, different hidden frames.
    gs = (diagonal((1,-1)),)
    g = diagonal((2,Q(1,2)))
    h,dim = optimize(gs)
    check(dim==2 and h==eye(2) and change(gs,g)==gs and congr(h,g)!=h, "commutant ambiguity")
    # Unique minimizer is not invariant under raw polarity on this ray.
    f = ((1,2),(0,-1))
    h,_ = optimize((f,))
    check(inv(h)!=h and defect(inv(h),(f,))>0, "unjustified self-duality")
    print("COUNTEREXAMPLE shear infeasible, reducible hidden frame, polarity without preservation")


def main():
    saved = orbit_test()
    tensor_test(saved)
    obstructions()
    print("5B PASS")


if __name__ == "__main__":
    main()
