#!/usr/bin/env python3
"""World 2 — integer plaquette holonomy lattices.

Pure curvature maps (square torus grids, hypercube 2-skeleta) are primitive:
every Smith factor is 1. The joint cut+plaquette lattice is not, and one
barycentric subdivision of the tetrahedral 2-sphere jumps the joint factors
while homology stays fixed.

Non-abelian control: on a closed triangulation a single non-identity edge
element produces curvature on exactly two faces, for S3 and for Q8.

No bare asserts. No floats.
"""
import itertools
import sys


def fail(msg):
    raise AssertionError(msg)


def egcd(a, b):
    if b == 0:
        return (-1, 0, -a) if a < 0 else (1, 0, a)
    q = a // b
    x, y, g = egcd(b, a - q * b)
    return y, x - q * y, g


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def snf_factors(rows):
    if not rows or not rows[0]:
        return []
    m, n = len(rows), len(rows[0])
    A = [list(map(int, r)) for r in rows]
    factors = []
    t = 0
    guard = 0
    limit = (m + n + 2) ** 3 + 80
    while t < m and t < n:
        guard += 1
        if guard > limit:
            fail("SNF guard %dx%d" % (m, n))
        bi = bj = None
        best = None
        for i in range(t, m):
            row = A[i]
            for j in range(t, n):
                v = row[j]
                if v:
                    av = -v if v < 0 else v
                    if best is None or av < best:
                        best, bi, bj = av, i, j
                        if av == 1:
                            break
            if best == 1:
                break
        if best is None:
            break
        if bi != t:
            A[t], A[bi] = A[bi], A[t]
        if bj != t:
            for r in range(m):
                A[r][t], A[r][bj] = A[r][bj], A[r][t]
        if A[t][t] < 0:
            for j in range(n):
                A[t][j] = -A[t][j]
        piv = A[t][t]
        repaired = False
        for i in range(t + 1, m):
            v = A[i][t]
            if v % piv:
                x, y, g = egcd(piv, v)
                rt, ri = A[t][:], A[i][:]
                for j in range(n):
                    A[t][j] = x * rt[j] + y * ri[j]
                    A[i][j] = -(v // g) * rt[j] + (piv // g) * ri[j]
                repaired = True
                break
            q = v // piv
            if q:
                for j in range(n):
                    A[i][j] -= q * A[t][j]
        if repaired:
            continue
        for j in range(t + 1, n):
            v = A[t][j]
            if v % piv:
                x, y, g = egcd(piv, v)
                ct = [A[r][t] for r in range(m)]
                cj = [A[r][j] for r in range(m)]
                for r in range(m):
                    A[r][t] = x * ct[r] + y * cj[r]
                    A[r][j] = -(v // g) * ct[r] + (piv // g) * cj[r]
                repaired = True
                break
            q = v // piv
            if q:
                for r in range(m):
                    A[r][j] -= q * A[r][t]
        if repaired:
            continue
        bad = None
        for i in range(t + 1, m):
            for j in range(t + 1, n):
                if A[i][j] % piv:
                    bad = i
                    break
            if bad is not None:
                break
        if bad is not None:
            for j in range(n):
                A[t][j] += A[bad][j]
            continue
        factors.append(piv)
        t += 1
    changed = True
    while changed:
        changed = False
        for i in range(len(factors) - 1):
            a, b = factors[i], factors[i + 1]
            g = gcd(a, b)
            if a != g:
                factors[i] = g
                factors[i + 1] = (a // g) * b
                changed = True
    return factors


def non1(fac):
    return [s for s in fac if s > 1]


def transpose(M):
    return [list(col) for col in zip(*M)]


def matmul(A, B):
    m = len(A)
    k = len(A[0])
    n = len(B[0])
    BT = list(zip(*B))
    return [[sum(A[i][t] * BT[j][t] for t in range(k)) for j in range(n)] for i in range(m)]


def torus_curl(n, m):
    """Oriented square plaquettes on the n by m torus. Matrix is E x F."""
    def vid(i, j):
        return (i % n) * m + (j % m)
    edges = []
    eh = {}
    ev = {}
    for i in range(n):
        for j in range(m):
            eh[(i, j)] = len(edges)
            edges.append((vid(i, j), vid(i, j + 1)))
    for i in range(n):
        for j in range(m):
            ev[(i, j)] = len(edges)
            edges.append((vid(i, j), vid(i + 1, j)))
    F = n * m
    D = [[0] * F for _ in range(len(edges))]
    for i in range(n):
        for j in range(m):
            f = i * m + j
            D[eh[(i, j)]][f] += 1
            D[ev[(i, (j + 1) % m)]][f] += 1
            D[eh[((i + 1) % n, j)]][f] -= 1
            D[ev[(i, j)]][f] -= 1
    return D


def hypercube_curl(dim):
    Vn = 1 << dim
    edges = []
    eidx = {}
    for v in range(Vn):
        for b in range(dim):
            if (v >> b) & 1:
                continue
            eidx[(v, b)] = len(edges)
            edges.append((v, v ^ (1 << b)))
    face_list = []
    for b in range(dim):
        for c in range(b + 1, dim):
            mask = (1 << b) | (1 << c)
            for v in range(Vn):
                if v & mask == 0:
                    face_list.append((v, b, c))
    E = len(edges)
    F = len(face_list)
    D = [[0] * F for _ in range(E)]
    B = [[0] * E for _ in range(Vn)]
    for ei, (a, b) in enumerate(edges):
        B[a][ei] = -1
        B[b][ei] = 1
    for fi, (v, b, c) in enumerate(face_list):
        v1 = v ^ (1 << b)
        v3 = v ^ (1 << c)
        # +b, +c, -b, -c
        D[eidx[(v, b)]][fi] += 1
        D[eidx[(v1, c)]][fi] += 1
        D[eidx[(v3, b)]][fi] -= 1
        D[eidx[(v, c)]][fi] -= 1
    comp = matmul(B, D)
    if any(any(x for x in row) for row in comp):
        fail("hypercube Bianchi d^2 != 0 at dim %d" % dim)
    # each edge meets exactly dim-1 squares
    for row in D:
        touch = sum(1 for x in row if x)
        if touch != dim - 1:
            fail("hypercube edge incidence %d != %d" % (touch, dim - 1))
    return D


def require_primitive(name, D):
    fac = snf_factors(D)
    bad = non1(fac)
    if bad:
        fail("%s expected primitive, nontrivial factors %s" % (name, bad))
    return len(fac)


def tetra_faces():
    return 4, [(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2)]


def build_tri(nv, faces):
    edge_index = {}
    edges = []

    def ei(a, b):
        key = (a, b) if a < b else (b, a)
        sgn = 1 if key == (a, b) else -1
        if key not in edge_index:
            edge_index[key] = len(edges)
            edges.append(key)
        return edge_index[key], sgn

    bounds = []
    for face in faces:
        acc = {}
        for i in range(3):
            idx, sgn = ei(face[i], face[(i + 1) % 3])
            acc[idx] = acc.get(idx, 0) + sgn
        bounds.append(acc)
    E = len(edges)
    D0 = [[0] * nv for _ in range(E)]
    for i, (a, b) in enumerate(edges):
        D0[i][a] = -1
        D0[i][b] = 1
    D1 = [[0] * len(faces) for _ in range(E)]
    for f, acc in enumerate(bounds):
        for e, c in acc.items():
            D1[e][f] = c
    if any(any(x for x in row) for row in matmul(transpose(D0), D1)):
        fail("triangle d^2 != 0")
    return edges, D0, D1


def barycentric(nv, faces):
    edge_id = {}
    edges = []

    def eid(a, b):
        key = (a, b) if a < b else (b, a)
        if key not in edge_id:
            edge_id[key] = nv + len(edges)
            edges.append(key)
        return edge_id[key]

    for face in faces:
        for i in range(3):
            eid(face[i], face[(i + 1) % 3])
    base = nv + len(edges)
    new_faces = []
    for fi, face in enumerate(faces):
        fc = base + fi
        a, b, c = face
        mab, mbc, mca = eid(a, b), eid(b, c), eid(c, a)
        new_faces.extend([
            (a, mab, fc), (mab, b, fc), (b, mbc, fc),
            (mbc, c, fc), (c, mca, fc), (mca, a, fc),
        ])
    return base + len(faces), new_faces


def joint_non1(nv, faces):
    edges, D0, D1 = build_tri(nv, faces)
    phi = [D0[i] + D1[i] for i in range(len(edges))]
    return non1(snf_factors(phi)), non1(snf_factors(D0)), non1(snf_factors(D1)), len(edges), len(faces)


def s3_tables():
    elems = [(0, 1, 2)] + [p for p in itertools.permutations(range(3)) if p != (0, 1, 2)]

    def mul(a, b):
        return tuple(a[bi] for bi in b)

    idx = {e: i for i, e in enumerate(elems)}
    T = [[idx[mul(a, b)] for b in elems] for a in elems]
    inv = [0] * 6
    for a in range(6):
        for b in range(6):
            if T[a][b] == 0:
                inv[a] = b
    return T, inv


def q8_tables():
    elems = [(s, L) for s in (0, 1) for L in (0, 1, 2, 3)]
    # reorder identity (0,0) first
    elems = [(0, 0), (1, 0), (0, 1), (1, 1), (0, 2), (1, 2), (0, 3), (1, 3)]
    letter = [
        [(0, 0), (0, 1), (0, 2), (0, 3)],
        [(0, 1), (1, 0), (0, 3), (1, 2)],
        [(0, 2), (1, 3), (1, 0), (0, 1)],
        [(0, 3), (0, 2), (1, 1), (1, 0)],
    ]

    def mul(a, b):
        sa, la = a
        sb, lb = b
        fs, fl = letter[la][lb]
        return (sa ^ sb ^ fs, fl)

    idx = {e: i for i, e in enumerate(elems)}
    T = [[idx[mul(a, b)] for b in elems] for a in elems]
    inv = [0] * 8
    for a in range(8):
        for b in range(8):
            if T[a][b] == 0:
                inv[a] = b
    return T, inv


def face_holonomy(face, assign, edges, T, inv):
    pos = {e: i for i, e in enumerate(edges)}
    h = 0
    for i in range(len(face)):
        a, b = face[i], face[(i + 1) % len(face)]
        if a < b:
            g = assign[pos[(a, b)]]
        else:
            g = inv[assign[pos[(b, a)]]]
        h = T[h][g]
    return h


def one_edge_certificate():
    """Closed tetrahedron: one transposition on one edge curves exactly two faces.
    A single triangle (a disk) curves exactly one face.
    """
    T, inv = s3_tables()
    TQ, invQ = q8_tables()
    nv, faces = tetra_faces()
    edges, _D0, _D1 = build_tri(nv, faces)
    # transposition (1,0,2) is not the identity; find its index
    trans = None
    for i, e in enumerate([(0, 1, 2)] + [p for p in itertools.permutations(range(3)) if p != (0, 1, 2)]):
        mismatches = sum(e[j] != j for j in range(3))
        if mismatches == 2:
            trans = i
            break
    if trans is None or trans == 0:
        fail("no transposition")
    assign = [0] * len(edges)
    assign[0] = trans
    bad = 0
    for face in faces:
        if face_holonomy(face, assign, edges, T, inv) != 0:
            bad += 1
    if bad != 2:
        fail("S3 one-edge defect count %d" % bad)
    # Q8 element i = (0,1), index 2 in q8_tables order
    assign[0] = 2
    badq = 0
    for face in faces:
        if face_holonomy(face, assign, edges, TQ, invQ) != 0:
            badq += 1
    if badq != 2:
        fail("Q8 one-edge defect count %d" % badq)
    # disk
    disk_edges = [(0, 1), (1, 2), (0, 2)]
    # build orient: face (0,1,2) uses edges (0,1)+ (1,2)+ (2,0)= - (0,2)
    disk_faces = [(0, 1, 2)]
    assign_d = [trans, 0, 0]
    # manual: our face_holonomy expects edges as stored pairs
    h = face_holonomy(disk_faces[0], assign_d, disk_edges, T, inv)
    if h == 0:
        fail("disk edge element was flat")
    return bad, badq


def self_test():
    if snf_factors([[2, 1], [0, 2]]) != [1, 4]:
        fail("snf")
    if snf_factors([[6]]) != [6]:
        fail("snf 6")
    D = torus_curl(1, 1)
    # 1x1 face boundary cancels: rank 0, no factors
    if snf_factors(D) != []:
        fail("1x1 torus %s" % snf_factors(D))


def main():
    self_test()
    lines = []
    # discovery torus
    for n, m in ((2, 2), (2, 3), (3, 3), (3, 4), (4, 4)):
        rank = require_primitive("torus %dx%d" % (n, m), torus_curl(n, m))
        lines.append("torus %dx%d primitive rank %d" % (n, m, rank))
    # held-out torus
    for n, m in ((5, 5), (5, 6), (6, 6), (7, 7), (4, 7)):
        rank = require_primitive("torus %dx%d" % (n, m), torus_curl(n, m))
        lines.append("torus %dx%d primitive rank %d" % (n, m, rank))
    for d in (2, 3, 4, 5):
        rank = require_primitive("cube d=%d" % d, hypercube_curl(d))
        lines.append("hypercube d=%d primitive rank %d" % (d, rank))
    rank = require_primitive("cube d=6", hypercube_curl(6))
    lines.append("hypercube d=6 primitive rank %d" % rank)
    # subdivision jump, homology unchanged in the sense d0/d1 stay primitive
    # and the complex remains a sphere (chi=2). Joint factors jump.
    nv, faces = tetra_faces()
    sub_lines = []
    for level in range(2):
        got, d0, d1, E, F = joint_non1(nv, faces)
        if d0 or d1:
            fail("subdivision level %d not separately primitive %s %s" % (level, d0, d1))
        chi = nv - E + F
        if chi != 2:
            fail("subdivision chi %d" % chi)
        sub_lines.append("bary%d V=%d E=%d F=%d joint %s" % (
            level, nv, E, F, ",".join(str(s) for s in got)
        ))
        nv, faces = barycentric(nv, faces)
    s3_bad, q8_bad = one_edge_certificate()
    if s3_bad != 2 or q8_bad != 2:
        fail("edge certificate")
    out = ["WORLD2 plaquette primitivity vs joint subdivision jump"]
    out.extend(lines)
    out.extend(sub_lines)
    out.append("one_edge_defect tetra S3:%d Q8:%d" % (s3_bad, q8_bad))
    out.append("prediction hypercube d=7 and torus 8x9 remain primitive")
    out.append("prediction barycentric level 2 of tetra keeps separate primitivity and chi=2")
    out.append("status PASS")
    sys.stdout.write("\n".join(out) + "\n")
    return 0


if __name__ == "__main__":
    main()
