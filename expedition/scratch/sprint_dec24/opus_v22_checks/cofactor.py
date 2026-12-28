"""Cofactor (Cramer) cycle bound for quasi-cyclic CSS codes.

For each code: recover the protograph (row block r, column block j) -> shift,
then for (m+1)-subsets J of columns build the cofactor vector of H (H u = 0
over F2[t]/(t^p-1)), and test whether it is a nontrivial logical (outside the
row space of the other check matrix). Reports the smallest nontrivial weight.
Exact integer/bitset arithmetic only.
"""
import itertools
import json
import sys

D = sys.argv[1]
NAME = sys.argv[2]
NCOL = int(sys.argv[3])
MAXJ = int(sys.argv[4]) if len(sys.argv) > 4 else 10**9

c = json.load(open(D + NAME + ".json"))
n, k = c["n"], c["k"]
p = n // NCOL
assert p * NCOL == n


def proto(rows):
    blocks = []
    for b in range(len(rows) // p):
        r0 = rows[b * p]
        ent = {}
        for col in r0:
            j, s = divmod(col, p)
            ent[j] = s  # row i=0 -> column j*p + s
        blocks.append(ent)
    # sanity: row i of block b is translate
    for b, ent in enumerate(blocks):
        for i in range(p):
            exp = sorted(j * p + (i + s) % p for j, s in ent.items())
            if sorted(rows[b * p + i]) != exp:
                raise SystemExit("not quasi-cyclic in assumed layout")
    return blocks


PX = proto(c["checks"]["X"])
PZ = proto(c["checks"]["Z"])


def rowspace_basis(rows):
    basis = {}
    for r in rows:
        v = 0
        for col in r:
            v ^= 1 << col
        while v:
            h = v.bit_length() - 1
            if h in basis:
                v ^= basis[h]
            else:
                basis[h] = v
                break
    return basis


def reduce(v, basis):
    while v:
        h = v.bit_length() - 1
        if h in basis:
            v ^= basis[h]
        else:
            return v
    return 0


BX = rowspace_basis(c["checks"]["X"])
BZ = rowspace_basis(c["checks"]["Z"])
print(NAME, "p=", p, "rank X", len(BX), "rank Z", len(BZ), "k=", n - len(BX) - len(BZ), "claimed", k)


def det_poly(P, rows, cols):
    """determinant over F2[Z_p] of monomial submatrix: dict exponent->coef mod 2"""
    acc = {}

    def rec(i, used, e):
        if i == len(rows):
            acc[(-e) % p] = acc.get((-e) % p, 0) ^ 1
            return
        ent = P[rows[i]]
        for cc in cols:
            if cc in used or cc not in ent:
                continue
            used.add(cc)
            rec(i + 1, used, e + ent[cc])
            used.discard(cc)

    rec(0, set(), 0)
    return [e for e, v in acc.items() if v]


def perm01(P, rows, cols):
    cnt = 0

    def rec(i, used):
        nonlocal cnt
        if i == len(rows):
            cnt += 1
            return
        ent = P[rows[i]]
        for cc in cols:
            if cc in used or cc not in ent:
                continue
            used.add(cc)
            rec(i + 1, used)
            used.discard(cc)

    rec(0, set())
    return cnt


def scan(P, Bother, label):
    m = len(P)
    rows = list(range(m))
    best = None
    best_sv = None
    tested = 0
    for J in itertools.combinations(range(NCOL), m + 1):
        tested += 1
        if tested > MAXJ:
            break
        sv = sum(perm01(P, rows, [x for x in J if x != j]) for j in J)
        if sv == 0:
            continue
        if best_sv is None or sv < best_sv[0]:
            best_sv = (sv, J)
        vec = 0
        w = 0
        for j in J:
            exps = det_poly(P, rows, [x for x in J if x != j])
            for e in exps:
                vec ^= 1 << (j * p + e)
            w += len(exps)
        if w == 0:
            continue
        for rr in SAME[label[0]]:
            rv = 0
            for col in rr:
                rv ^= 1 << col
            if bin(rv & vec).count('1') % 2:
                raise SystemExit('cofactor is not a cycle: convention bug')
        # u is a cycle for P's matrix by Laplace; nontrivial iff outside rowspace of other type
        if reduce(vec, Bother):
            if best is None or w < best[0]:
                best = (w, J)
    print(label, "min SV permanent bound", best_sv, "| min nontrivial cofactor logical weight", best, "| subsets", min(tested, MAXJ))


SAME={'X': c['checks']['Z'], 'Z': c['checks']['X']}
# X-logicals: in ker H_Z, outside rowspace(H_X)
scan(PZ, BX, "X-sector (cofactors of H_Z):")
scan(PX, BZ, "Z-sector (cofactors of H_X):")
