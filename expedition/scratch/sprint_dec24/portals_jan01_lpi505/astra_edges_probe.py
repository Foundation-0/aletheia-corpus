"""Exact small models for edge control versus AME leakage. Python 3 stdlib only.

The column codewords are unnormalized, real, nonzero and mutually orthogonal.
Complexifying the real space of sums of local Hermitian generators gives all
sums of local matrix units. Preserving the code means both off-diagonal blocks
vanish. Projective Lie dimension is the rank gained by testing the compressed
operator modulo scalars. Rational ranks equal complex ranks here.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
import json


def rank(cols):
    pivots = {}
    for col in cols:
        v = [Q(x) for x in col]
        for j in range(len(v)):
            x = v[j]
            if x:
                if j not in pivots:
                    pivots[j] = [y/x for y in v]
                    break
                v = [a-x*b for a, b in zip(v, pivots[j])]
    return len(pivots)


def dimensions(q, words):
    n = len(next(iter(words[0])))
    basis = list(product(range(q), repeat=n))
    k = len(words)
    assert all(len(s) == n and s in basis for w in words for s in w)
    assert all(not w.keys() & u.keys() for w, u in combinations(words, 2))
    norms = [sum(a*a for a in v.values()) for v in words]
    assert all(norms)

    def blocks(j, a, b):
        off, diag = [], []
        for m, col in enumerate(words):
            image = {s[:j]+(a,)+s[j+1:]: c for s, c in col.items() if s[j] == b}
            for row, norm in zip(words, norms):
                d = Q(sum(x*image.get(s, 0) for s, x in row.items()), norm)
                diag.append(d)
                for s, x in row.items():
                    image[s] = image.get(s, 0) - d*x
            off.extend(image.get(s, 0) for s in basis)
        d0 = diag[0]
        for m in range(k):
            diag[m*(k+1)] -= d0
        return off, diag

    cross, aug = [], []
    for j, a, b in product(range(n), range(q), range(q)):
        off, diag = blocks(j, a, b)
        reverse, _ = blocks(j, b, a)
        cross.append(off + reverse)
        aug.append(off + reverse + diag)
    physical = n*(q*q-1)
    return dict(blocks=n, logical_levels=k, ambient_projective=physical,
                preserving_projective=physical-rank(cross),
                logical_projective=rank(aug)-rank(cross))


def ame_code():
    raw = [(x, y, (x+y) % 3, (x-y) % 3) for x, y in product(range(3), repeat=2)]
    # Each half and its complement are bijections, giving all six mixed marginals.
    for i, j in combinations(range(4), 2):
        assert len({(s[i], s[j]) for s in raw}) == 9
    words = [{s[1:]: 1 for s in raw if s[0] == x} for x in range(3)]
    # Invert the last qutrit. The basis now consists of normalized orbit
    # sums for X⊗3 in the +1 eigenspace of Z⊗3. This verifies the projector
    # P = (1/9) sum_v W_v⊗3 used in the improved unrestricted path bound.
    rows = [{(a, b, -c % 3) for a,b,c in row} for row in words]
    for s in product(range(3), repeat=3):
        orbit = {tuple((x+k) % 3 for x in s) for k in range(3)}
        code = next((row for row in rows if s in row), set())
        assert code == (orbit if sum(s) % 3 == 0 else set())
    return words


def unrestricted_barrier():
    """Verify the rational enclosures in the analytic qutrit argument."""
    # Any even and odd permutations of three letters have one common entry.
    classes = [[s for s in permutations(range(3)) if (s[1]-s[0])%3 == k]
               for k in (1,2)]
    assert all(sum(a == b for a,b in zip(u,v)) == 1
               for u,v in product(*classes))
    # Polarization on a spanning pair proves the cyclic-orbit frame identity
    # for arbitrary zero-sum real vectors. The frame operator has eigenvalue
    # (3/2)||v||² on that plane and kills (1,1,1).
    for group in classes:
        for v in [(1,-1,0), (0,1,-1), (1,0,-1)]:
            for i,j in product(range(3),repeat=2):
                assert 2*sum(v[s[i]]*v[s[j]] for s in group) == (
                    3*(i == j)-1)*sum(x*x for x in v)
    p = Q(1,5)
    # At mean trace defect 1/5, bound the sum of the three relative
    # Hermitian norms by H, then |Re S|/sqrt(p_1 p_2 p_3) by k.
    H, k = Q(581,1000), Q(42,100)
    assert 3*p*(2 + 1/(1-3*p))/8 < H**2
    assert (H + (H/3)**3)**2 < 2*k**2
    D = Q(303,400)
    assert ((1-p)*p)**3 == Q(8,125)**2
    assert (1-p)**3 + p**3 + 2*k*Q(8,125) < D**2
    r, A = Q(8,3), Q(339,500)
    assert (1-r**-3)**2*(1-p)**3 < A**2
    B2 = r**-4*(1-p+r*r*p)**3
    assert B2 == Q(125,576)
    assert A < D < A/(1-r**-2)
    lower = 1-D**2-B2+r*r*(D-A)**2
    assert Q(1,4) < Q(127,500) < lower < Q(8,27)
    return dict(mean_trace_defect=str(p), scalar_cap=str(D),
                radius=str(r), strict_peak_lower_bound=str(lower))


def diagonal_path(words, a=1):
    # Work in the Laurent variable z=exp(i t/3), 0 <= t <= 2 pi/3.
    f = (1, 1, -2)
    exponents = [[f[y]+f[(u-a) % 3]+f[(a-v) % 3] for y,u,v in row] for row in words]
    assert exponents == [[3*h if x == a else 0 for h in f] for x in range(3)]
    # Endpoint z is a primitive ninth root, so z^3 is a primitive cube root.
    assert all(len(set(h % 9 for h in row)) == 1 for row in exponents)
    endpoints = [row[0] % 9 for row in exponents]
    assert endpoints == [0,3,0]
    # Average survival is the sum of the squared row moduli divided by 27.
    counts = Counter(i-j for row in exponents for i in row for j in row)
    assert counts == {0:23, 9:2, -9:2}
    # z^9=-1 at t=pi/3 simultaneously minimizes both nonconstant terms.
    peak = 1-Q(sum(c*(-1 if h else 1) for h,c in counts.items()),27)
    assert peak == Q(8,27) > Q(1,4)
    # The traceless rows can be programmed separately. The nine local phase
    # parameters have rank 7, exactly the subspace of arrays of equal row sums.
    cols = [[int(s[j] == r) for w in words for s in w]
            for j,r in product(range(3), repeat=2)]
    assert rank(cols) == 7
    return dict(phase_rank=7, exponent_rows=exponents,
                endpoint_exponents_mod9=endpoints, numerator_survival=dict(counts),
                denominator=27, peak_leakage=str(peak))


def main():
    words = ame_code()
    models = {
        "two_free_qubits": (2, [{s:1} for s in product(range(2), repeat=2)], 6),
        "two_qubit_subcode": (2, [{(0,0):1, (1,1):2}, {(0,1):1, (1,0):3}], 0),
        "four_free_qubits": (2, [{s:1} for s in product(range(2), repeat=4)], 12),
        "four_repetition_pairs": (2, [{(a,a,b,b):1} for a,b in product(range(2),repeat=2)], 2),
        "four_422": (2, [{s:1, tuple(1-i for i in s):1}
                         for s in product(range(2), repeat=4) if s[0]==0 and sum(s)%2==0], 0),
        "AME_4_3_three_outputs": (3, words, 0)
    }
    out = {}
    for name, (q, code, expected) in models.items():
        out[name] = dimensions(q, code)
        assert out[name]["logical_projective"] == expected
    out["AME_4_3_diagonal"] = diagonal_path(words)
    out["AME_4_3_unrestricted"] = unrestricted_barrier()
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
