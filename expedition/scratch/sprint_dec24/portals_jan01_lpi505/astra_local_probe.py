"""Exact local data for 176c2. Run python3 astra_local_probe.py > astra_local_probe.json.

No external packages. Coefficients are ascending and Euler polynomials are
reciprocal local factors, det(1 - F X). At p = ell the mod-ell polynomial
is only a reduction of the motivic Euler polynomial. It is not the
characteristic polynomial of an unramified residual representation.
"""
from fractions import Fraction as Q
from math import comb, isqrt
from collections import Counter
import json

ELLS = (5, 7, 29)
PRIMES = (2, 3, 5, 7, 11, 13, 23, 29, 31, 37, 71, 83, 97, 103, 181, 233, 653,
          971, 1567, 1741, 15139)


def valuation(a, p):
    assert a
    if isinstance(a, Q):
        return valuation(a.numerator, p) - valuation(a.denominator, p)
    r = 0
    while a % p == 0:
        r += 1
        a //= p
    return r


def f(x):
    return x**3 - x**2 - 77*x + 289


def point_count(p):
    assert p >= 2 and all(p % d for d in range(2, isqrt(p)+1))
    squares = Counter(y*y % p for y in range(p))
    count = 1 + sum(squares[f(x) % p] for x in range(p))
    if p != 2:
        alt = sum(pow(f(x), (p-1)//2, p) for x in range(p))
        assert (count - 1 - alt) % p == 0
    return count


def convolution(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def traces(a, p, n):
    t = [2, a]
    for _ in range(2,n+1):
        t.append(a*t[-1] - p*t[-2])
    return t


def sym5_euler(a, p):
    # Pair alpha^(5-i) beta^i with its partner of index 5-i.
    t = traces(a, p, 5)
    poly = [1]
    for i in range(3):
        poly = convolution(poly, [1, -(p**i)*t[5-2*i], p**5])
    # Independent check using Newton sums and the symmetric-power recurrence.
    u = traces(a, p, 6)
    power = [6]
    for j in range(1,7):
        h, k = 1, u[j]
        for _ in range(2,6):
            h, k = k, u[j]*k - p**j*h
        power.append(k)
        assert j*poly[j] + sum(poly[j-i]*power[i] for i in range(1,j+1)) == 0
    return poly


def modular_rank(mat, p):
    a = [[v % p for v in row] for row in mat]
    r = 0
    for j in range(len(a[0])):
        k = next((i for i in range(r, len(a)) if a[i][j]), None)
        if k is None:
            continue
        a[k], a[r] = a[r], a[k]
        inv = pow(a[r][j], -1, p)
        for i in range(r+1, len(a)):
            if a[i][j]:
                b = a[i][j]*inv % p
                a[i] = [(x-b*y) % p for x,y in zip(a[i], a[r])]
        r += 1
    return r


def width(a, q, n, square=False):
    # F companion [[0,-q],[1,a]], column j of Sym^n is Y^(n-j)(-qX+aY)^j.
    # Valid for distinct roots or nonscalar Jordan. Handle scalar cases separately.
    t = pow(q, (1-n)//2, 29)
    mat = [[0]*(n+1) for _ in range(n+1)]
    for j in range(n+1):
        for k in range(j+1):
            mat[n-k][j] = t*comb(j,k)*(-q)**k*a**(j-k) % 29
    if square:
        mat = [[sum(x*y for x,y in zip(row,col)) % 29 for col in zip(*mat)]
               for row in mat]
    for i in range(n+1):
        mat[i][i] -= 1
    return n+1 - modular_rank(mat,29)


def frobenius_records():
    out = {}
    for p in PRIMES:
        count = point_count(p)
        a = p+1-count
        assert a*a <= 4*p
        poly = ([1] if p == 2 else [1,-1] if p == 11 else sym5_euler(a,p))
        data = dict(points_projective_model=count, a=a, P5=poly,
                    P5_mod={ell:[x % ell for x in poly] for ell in ELLS})
        if p not in (2,11):
            det = sum(Q(x,p**(2*i)) for i,x in enumerate(poly))
            data["P5_at_p_inverse_square"] = str(det)
            if p == 5:
                assert det == Q(10044,125)
            if p != 29 and (a*a-4*p) % 29:
                data["dim_M1_M3_M5_fixed_mod29"] = [width(a,p,n) for n in (1,3,5)]
                assert (data["dim_M1_M3_M5_fixed_mod29"][2]>0) == (det.numerator % 29 == 0)
        out[p] = data
    for p, a in {2:0, 3:-1, 5:-3, 7:-2, 11:1, 13:-4, 23:3, 29:0, 83:-6,
                 181:-13, 233:-24}.items():
        assert out[p]['a'] == a
    assert out[29]["P5"] == [1,0,3*29**5,0,3*29**10,0,29**15]
    return out


def elementary_exponents(rows, p):
    # Eliminate over Z_(p) using an entry of globally minimal valuation.
    # All row/column operations are unimodular over Z_(p).
    a = [[Q(x) for x in row] for row in rows]
    exponents = []
    while a and a[0]:
        v,i,j = min((valuation(x,p), i,j) for i,row in enumerate(a)
                    for j,x in enumerate(row) if x)
        exponents.append(v)
        a[0],a[i] = a[i],a[0]
        for row in a:
            row[0],row[j] = row[j],row[0]
        a = [[x-row[0]*y/a[0][0] for x,y in zip(row[1:], a[0][1:])]
             for row in a[1:]]
    assert exponents == sorted(exponents) and min(exponents) >= 0
    return exponents


def tame_11(divided):
    # Basis w_j=b_j e1^(5-j)e2^j(-2). Choose F diagonal by multiplying by inertia.
    # The Frobenius choice is integral since v_11(q_E)=3 is an ell-adic unit.
    b = [comb(5,j) if divided else 1 for j in range(6)]
    rows = [[Q(comb(j,i)*3**(j-i)*b[j],b[i]) if i<j else 0
             for j in range(6)] for i in range(6)]
    rows += [[Q(11)**(3-i)-1 if i==j else 0 for j in range(6)] for i in range(6)]
    result = {}
    for ell in ELLS:
        exps = elementary_exponents(rows,ell)
        f_ord = ell**sum(exps)
        ur_ord = ell**valuation(11**3-1,ell)
        result[ell] = dict(elementary_exponents=exps, Hf_order=f_ord,
                           Hur_order=ur_ord, c=f_ord//ur_ord)
    assert [v["Hf_order"] for v in result.values()] == [25,7,1]
    assert [v["c"] for v in result.values()] == [5,1,1]
    return result


def local_data():
    b2,b4,b6 = -4,-154,4*289
    c4,c6 = b2*b2-24*b4, -b2**3+36*b2*b4-216*b6
    delta = (c4**3-c6**2)//1728
    assert c4**3-c6**2 == 1728*delta and delta == -2**8*11**3
    # Minimal at all places since the positive discriminant valuations are <12.
    # Translate x=X+1, y=Y+2 at 2 for the I0* step of Tate's algorithm.
    model = [0,3-1,4,3-2-77,f(1)-4]
    assert model == [0,2,4,-76,208]
    _,a2,a3,a4,a6 = model
    assert a2%2 == a3%4 == a4%4 == a6%8 == 0
    b,c,d = a2//2,a4//4,a6//8
    disc = b*b*c*c-4*c**3-4*b**3*d-27*d*d+18*b*c*d
    roots = [x for x in (0,1) if (x**3+b*x*x+c*x+d)%2==0]
    assert disc%2 and roots == [0]
    e2 = valuation(delta,2) + 1 - 5  # five geometric components
    # Node at 11 with two rational tangent slopes.
    u = 8
    assert f(u)%11 == (3*u*u-2*u-77)%11 == 0 and c4%11
    slopes = [x for x in range(11) if (x*x-(3*u-1))%11==0]
    assert slopes == [1,10]
    e11 = valuation(delta,11)
    # Sym^5 conductor calculation uses the wild scalar of break 1 at 2
    # and one monodromy block at 11 (Fano Lemma 7.1). At 2 the -1 twist
    # has good reduction after lambda^3=2, x=1+lambda^4 X, y=2+lambda^6 Y.
    twist_vals = [3*valuation(n,2)-k for n,k in [(4,4),(-72,8),(-368,12)]]
    assert twist_vals == [2,1,0]
    assert 11**4%29 == 25 and 11**3%29 != 1 and 11**2%29 != 1
    t,u = tame_11(False),tame_11(True)
    assert t == u
    return dict(c4=c4,c6=c6,Delta=delta,j=str(Q(c4**3,delta)),N=2**e2*11,
                at_2=dict(shift=model,Tate_cubic_mod2=[d%2,c%2,b%2,1],
                          roots=roots,type='I0*',f=e2,c=1+len(roots),
                          twist_scaled_valuations=twist_vals),
                at_11=dict(slopes_mod11=slopes,type='split I3',c=e11,f=1),
                N5_from_break_and_monodromy=2**(6*(1+1))*11**(6-1),
                at_11_Sym5_both_lattices=t)


def central_weights(records):
    ordinary = {}
    for p in (5,7):
        a = records[p]['a'] % p
        chars = [[i-2, pow(a,5-2*i,p)] for i in range(6)]
        assert a and all(k%(p-1) or u!=1 for k,u in chars)
        ordinary[p] = chars
    exps = {n:[i*29+(n-i) + (1-n)//2*30 for i in range(n+1)] for n in (3,5)}
    assert all(e%840 for v in exps.values() for e in v)
    assert exps[5] == [-55,-27,1,29,57,85]
    return dict(ordinary_pairs_cyclo_power_unramified_value=ordinary,
                at_29_inertia_exponents_mod840=exps)


def separation_certificate():
    # Enumerate all 28*29 companion classes plus 28 scalar classes in GL2(F29).
    splits = {}
    non_splits = []
    counts = Counter()
    for q in range(1,29):
        order = next(i for i in range(1,29) if pow(q,i,29)==1)
        for a in range(29):
            dims = tuple(width(a,q,n) for n in (1,3,5))
            counts[dims] += 1
            test1 = order in (7,14,28) and a == (q**6+pow(q,-5,29))%29
            test2 = q==1 and a in (5,23)
            assert (dims[1]==0 and dims[2]>0) == (test1 or test2)
            if test1:
                assert dims==(0,0,1)
                splits[q] = a
            if test2:
                assert dims==(0,0,2)
                non_splits.append(a)
            if q==28:
                assert (a*a-4*q)%29 or width(a,q,5,True) != 2
                assert width(a,q,5,True) == (6 if a==0 else 0)
    for s in range(1,29):
        # Scalar acts as itself on all centrally twisted odd powers.
        counts[(2,4,6) if s==1 else (0,0,0)] += 1
    assert sum(counts.values())==840
    return dict(GL2_classes_by_M1_M3_M5_fixed_dims={str(k):v for k,v in sorted(counts.items())},
                M5_only_split_trace_by_determinant=splits,
                M5_only_nonsplit_traces_det1=non_splits,
                M5_fixed_by_square_det_minus1='6 for trace 0, else 0')


def degree_one_terms(records):
    # Extra residue terms in the §15.3 height estimate on A' over F.
    # A fixed line contributes 7 degree-one places when its ratio has
    # fourth power one. At 103 a scalar is excluded by the discriminant.
    result = {}
    for p in (97,103):
        a = records[p]["a"]
        roots = [x for x in range(29) if (x*x-a*x+p)%29==0]
        assert len(roots)==(2 if p==97 else 1)
        assert (a*a-4*p)%29**2
        assert all(pow(x*x*pow(p,-1,29),4,29)==1 for x in roots)
        squares = Counter(y*y%p for y in range(p))
        count = 1+sum(squares[(x**3-29*x*x+3*29**2*x+29**3)%p] for x in range(p))
        assert count==(91 if p==97 else 112)
        weight = Q(7*len(roots),210)
        result[p] = dict(roots_mod29=roots, degree_one_places=7*len(roots),
                         points_twisted_quotient=count, c_logp_weight=str(weight/count),
                         C0_logp_weight=str(weight))
    return result


def isogeny():
    # J1 at w equals J3 at 729/w by direct substitution.
    def j3(z):
        return (z+27)*(z+3)**3/z
    z = Q(-729,11)
    w = 729/z
    assert j3(z) == Q(-199794688,1331)
    assert j3(w) == Q(8192,11)
    assert (w+27)*(w+243)**3/w**3 == j3(z)
    return dict(z=str(z),T=str(w),product=str(w*z),J3_z=str(j3(z)),J3_T=str(j3(w)))


if __name__ == '__main__':
    assert __debug__, 'run with assertions enabled'
    rec = frobenius_records()
    print(json.dumps(dict(local=local_data(),weights=central_weights(rec),
                          separation=separation_certificate(),isogeny=isogeny(),
                          degree_one_terms=degree_one_terms(rec),frobenius=rec),indent=2))
