#!/usr/bin/env python3
r"""Independent adversarial audit of the 34-point line-all-even deliverable.

Zero shared code with deliverable/: no imports from it, no copied routines.
Pure standard library. Exact integers and Fraction only -- no floats anywhere.
No bare `assert` statements: every test raises AuditError explicitly, so the
script behaves identically under -O.

Target definition (upstream FormalConjectures/Arxiv/2612.11566/LineAllEvenSets.lean):
    lineCount S u   = ((Submodule.span R {u}).mkQ '' S).ncard
    IsLineAllEven S = S.Finite /\ S.Nonempty /\ forall u != 0, Even (lineCount S u)
i.e. the number of OCCUPIED PARALLEL LINES is even.  It is NOT the statement
that every individual line meets S in an even number of points.  Both readings
are computed below and are shown to differ on this witness.
"""

import itertools
import json
import re
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
DEL = ROOT / "deliverable"
MINUS = "\u2212"


class AuditError(Exception):
    pass


ROWS = []
NCHK = 0
IN_CONTROL = False


def check(tag, ok, detail=""):
    global NCHK
    NCHK += 1
    if not IN_CONTROL:
        ROWS.append((tag, bool(ok), detail))
    if not ok:
        raise AuditError(tag + ": " + detail)


def note(msg):
    print(msg, flush=True)


def head(msg):
    print("", flush=True)
    print("== " + msg + " ==", flush=True)


def num(s):
    return int(s.strip().replace(MINUS, "-"))


# --------------------------------------------------------------------------
# exact arithmetic primitives (written here, not imported from the deliverable)
# --------------------------------------------------------------------------


def igcd(a, b):
    a = -a if a < 0 else a
    b = -b if b < 0 else b
    while b:
        a, b = b, a % b
    return a


def primitive(v):
    """Canonical unoriented primitive integer representative of a rational line."""
    if all(type(c) is int for c in v):
        ints = list(v)
    else:
        fr = [Fraction(c) for c in v]
        den = 1
        for c in fr:
            den = den * c.denominator // igcd(den, c.denominator)
        ints = [int(c * den) for c in fr]
    g = 0
    for c in ints:
        g = igcd(g, c)
    if g == 0:
        raise AuditError("primitive() of the zero vector")
    ints = [c // g for c in ints]
    for c in ints:
        if c != 0:
            if c < 0:
                ints = [-t for t in ints]
            break
    return tuple(ints)


def det_fraction(mat):
    """Determinant by exact fraction Gaussian elimination."""
    n = len(mat)
    m = [[Fraction(x) for x in row] for row in mat]
    out = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if m[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            out = -out
        out *= m[col][col]
        inv = m[col][col]
        for r in range(col + 1, n):
            if m[r][col] != 0:
                f = m[r][col] / inv
                for c in range(col, n):
                    m[r][c] -= f * m[col][c]
    return out


def det_bareiss(mat):
    """Determinant by fraction-free Bareiss elimination (exact integers)."""
    n = len(mat)
    m = [list(row) for row in mat]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if m[k][k] == 0:
            swap = None
            for r in range(k + 1, n):
                if m[r][k] != 0:
                    swap = r
                    break
            if swap is None:
                return 0
            m[k], m[swap] = m[swap], m[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                q, r = divmod(m[i][j] * m[k][k] - m[i][k] * m[k][j], prev)
                if r != 0:
                    raise AuditError("Bareiss division not exact")
                m[i][j] = q
            m[i][k] = 0
        prev = m[k][k]
    return sign * m[n - 1][n - 1]


def affine_rank(pts):
    """Rank of the difference matrix over Q, by exact row reduction."""
    if len(pts) < 2:
        return 0
    base = pts[0]
    rows = [[Fraction(a - b) for a, b in zip(p, base)] for p in pts[1:]]
    rank = 0
    for col in range(len(base)):
        piv = None
        for r in range(rank, len(rows)):
            if rows[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        pv = rows[rank][col]
        rows[rank] = [x / pv for x in rows[rank]]
        for r in range(len(rows)):
            if r != rank and rows[r][col] != 0:
                f = rows[r][col]
                rows[r] = [a - f * b for a, b in zip(rows[r], rows[rank])]
        rank += 1
        if rank == len(rows):
            break
    return rank


def rank2_fraction(u, v):
    """Rank of the 2 x d matrix [u; v] over Q by explicit elimination."""
    a = [Fraction(x) for x in u]
    b = [Fraction(x) for x in v]
    j = None
    for i, x in enumerate(a):
        if x != 0:
            j = i
            break
    if j is None:
        return 0 if all(x == 0 for x in b) else 1
    f = b[j] / a[j]
    return 1 if all(bi - f * ai == 0 for bi, ai in zip(b, a)) else 2


# --------------------------------------------------------------------------
# the independent line-count algorithms
# --------------------------------------------------------------------------


def line_count_projection(pts, u):
    """Method A: rational intercept on {x_j = 0}, j = first nonzero coordinate of u.

    The line p + R*u meets {x_j = 0} at p - (p_j/u_j)*u.  Two points share an
    occupied line exactly when these rational intercepts coincide.
    """
    uf = [Fraction(c) for c in u]
    j = None
    for i, c in enumerate(uf):
        if c != 0:
            j = i
            break
    if j is None:
        raise AuditError("zero direction")
    seen = set()
    for p in pts:
        t = Fraction(p[j]) / uf[j]
        seen.add(tuple(Fraction(p[i]) - t * uf[i] for i in range(len(p))))
    return len(seen)


def components(n, edges):
    """Connected components of the graph of pairs parallel to a fixed direction.

    Parallelism to a fixed 1-dimensional subspace is an equivalence relation on
    points, so components are exactly the occupied lines (singletons included).
    """
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for a, b in edges:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb
    sizes = Counter(find(i) for i in range(n))
    return len(sizes), sizes


def secant_map(pts):
    groups = defaultdict(list)
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            d = tuple(a - b for a, b in zip(pts[j], pts[i]))
            groups[primitive(d)].append((i, j))
    return groups


def verify_cloud(pts, dim, tag):
    """Full line-all-even + spanning verification of an explicit point cloud."""
    n = len(pts)
    check(tag + "/distinct", len(set(pts)) == n, "%d points, %d distinct" % (n, len(set(pts))))
    check(tag + "/arity", all(len(p) == dim for p in pts), "all points in Z^%d" % dim)
    check(tag + "/integral", all(type(c) is int for p in pts for c in p), "integer coordinates")
    check(tag + "/even-card", n % 2 == 0, "n=%d" % n)
    rk = affine_rank(pts)
    check(tag + "/spanning", rk == dim, "affine rank %d, ambient %d" % (rk, dim))
    groups = secant_map(pts)
    total_pairs = n * (n - 1) // 2
    check(
        tag + "/pair-coverage",
        sum(len(v) for v in groups.values()) == total_pairs,
        "%d pairs in %d directions" % (total_pairs, len(groups)),
    )
    hist = Counter()
    odd_fibers = []
    for u in sorted(groups):
        edges = groups[u]
        ca = line_count_projection(pts, u)
        cb, sizes = components(n, edges)
        check(tag + "/methods-agree", ca == cb, "direction %s: %d vs %d" % (u, ca, cb))
        check(tag + "/even", ca % 2 == 0, "direction %s gives %d occupied lines" % (u, ca))
        check(
            tag + "/fiber-pairs",
            sum(t * (t - 1) // 2 for t in sizes.values()) == len(edges),
            "direction %s" % (u,),
        )
        if any(t % 2 for t in sizes.values()):
            odd_fibers.append((u, sorted(t for t in sizes.values() if t % 2)))
        # Observation 2.3 of arXiv:2612.11566: for even |X|, the direction is even
        # iff an even number of the occupied lines carry an even number of points.
        n_even_fibers = sum(1 for t in sizes.values() if t % 2 == 0)
        check(
            tag + "/obs23",
            (ca % 2 == 0) == (n_even_fibers % 2 == 0),
            "direction %s: %d lines, %d even fibers" % (u, ca, n_even_fibers),
        )
        check(
            tag + "/odd-fiber-parity",
            sum(1 for t in sizes.values() if t % 2) % 2 == n % 2,
            "direction %s: odd-fiber count must match |S| mod 2" % (u,),
        )
        hist[ca] += 1
    return {
        "n": n,
        "dim": dim,
        "rank": rk,
        "directions": len(groups),
        "pairs": total_pairs,
        "hist": dict(sorted(hist.items())),
        "odd_fiber_dirs": odd_fibers,
        "groups": groups,
    }


# --------------------------------------------------------------------------
# A. provenance / manifest
# --------------------------------------------------------------------------


def section_manifest():
    head("A. manifest and provenance")
    entries = [ln for ln in (DEL / "SHA256SUMS").read_text().splitlines() if ln.strip()]
    check("A/count", len(entries) == 26, "%d entries" % len(entries))
    names = []
    for ln in entries:
        digest, name = ln.split("  ", 1)
        names.append(name)
        check("A/sha " + name, sha256((DEL / name).read_bytes()).hexdigest() == digest, digest[:16])
    check("A/distinct-names", len(set(names)) == 26, "no duplicate manifest rows")
    check("A/no-self-hash", "./SHA256SUMS" not in names, "manifest excludes itself")
    covered = {str(p.relative_to(DEL)) for p in DEL.rglob("*") if p.is_file()}
    listed = {n[2:] if n.startswith("./") else n for n in names}
    check("A/coverage", covered - listed == {"SHA256SUMS"}, "uncovered: %s" % sorted(covered - listed))
    note("26/26 SHA-256 digests verified; manifest covers every deliverable file but itself")

    lean = (DEL / "LineEven34.lean").read_text()
    audit_txt = (DEL / "LEAN_AUDIT.txt").read_text()
    check(
        "A/lean-source-hash",
        sha256(lean.encode()).hexdigest() in audit_txt,
        "LEAN_AUDIT.txt records the hash of the shipped source",
    )
    up = (DEL / "upstream" / "LineAllEvenSets.lean.txt").read_text()
    bp = (DEL / "LEAN4_BLUEPRINT.md").read_text()
    check(
        "A/upstream-verbatim",
        up[up.index("namespace Arxiv") :].strip() in bp,
        "blueprint quotes the upstream namespace verbatim",
    )
    return lean, up, audit_txt


# --------------------------------------------------------------------------
# B. four independent readings of the witness
# --------------------------------------------------------------------------


def parse_lean_data(lean):
    body = lean.split("def data : List P :=", 1)[1].split("def delta", 1)[0]
    return [tuple(int(c) for c in t) for t in re.findall(r"\(\s*(-?\d+)\s*,\s*(-?\d+)\s*,\s*(-?\d+)\s*\)", body)]


def seed_points(seed, d):
    out = [tuple(p) + (0,) * (d - 2) for p in seed["B"]]
    for i in range(d - 2):
        for s in (-1, 1):
            for p in seed["A"]:
                h = [0] * (d - 2)
                h[i] = s
                out.append(tuple(p) + tuple(h))
    return out


def parse_prose_tables(md):
    sec = md.split("| $y$ | $A_y$ | $B_y$ |", 1)[1].split("Set", 1)[0]
    a, b = {}, {}
    for line in sec.splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) != 3 or not re.fullmatch(r"\d+", cells[0]):
            continue
        y = int(cells[0])
        for cell, dest in ((cells[1], a), (cells[2], b)):
            dest[y] = [] if cell == "empty" else [num(t) for t in cell.split(",")]
    return a, b


def parse_readme_panels(md):
    block = md.split("```text", 1)[1].split("```", 1)[0]
    cols = [set(), set(), set()]
    for line in block.strip().splitlines()[1:]:
        parts = line.split()
        y = int(parts[0].split("=")[1])
        for dest, row in zip(cols, parts[1:]):
            for x, ch in enumerate(row, -1):
                if ch == "\u25cf":
                    dest.add((x, y))
    return cols


def parse_b38_table(md):
    sec = md.split("| $x$ | allowed $y$ in $B'$ |", 1)[1].split("For this seed", 1)[0]
    rows = {}
    for line in sec.splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) != 2 or not re.fullmatch(r"[" + MINUS + r"-]?\d+", cells[0]):
            continue
        rows[num(cells[0])] = [num(t) for t in cells[1].split(",")]
    return rows


def section_witness(lean):
    head("B. witness coordinates from four independent sources")
    seeds = json.loads((DEL / "seeds.json").read_text())
    md = (DEL / "PROOF_AND_THEOREM.md").read_text()
    readme = (DEL / "README.md").read_text()

    lean_pts = parse_lean_data(lean)
    check("B/lean-34", len(lean_pts) == 34, "%d triples parsed from LineEven34.lean" % len(lean_pts))
    check("B/lean-distinct", len(set(lean_pts)) == 34, "Lean list has no repeats")

    seed_pts = seed_points(seeds["new"], 3)
    check("B/seed-34", len(seed_pts) == 34, "%d points from seeds.json" % len(seed_pts))
    check(
        "B/lean==seed+1",
        sorted(lean_pts) == sorted((x, y, z + 1) for x, y, z in seed_pts),
        "Lean data is the seed translated by z+1",
    )
    check("B/lean-heights", sorted({p[2] for p in lean_pts}) == [0, 1, 2], "Lean heights {0,1,2}")
    check("B/seed-heights", sorted({p[2] for p in seed_pts}) == [-1, 0, 1], "seed heights {-1,0,1}")
    check(
        "B/layer-sizes",
        Counter(p[2] for p in seed_pts) == {-1: 8, 0: 18, 1: 8},
        "8 + 18 + 8 = 34",
    )

    ta, tb = parse_prose_tables(md)
    pa = sorted((x, y) for y, xs in ta.items() for x in xs)
    pb = sorted((x, y) for y, xs in tb.items() for x in xs)
    check("B/prose-A", pa == sorted(map(tuple, seeds["new"]["A"])), "A rows: %s" % pa)
    check("B/prose-B", pb == sorted(map(tuple, seeds["new"]["B"])), "B rows: %s" % pb)

    panels = parse_readme_panels(readme)
    check(
        "B/readme-panels",
        panels[0] == set(map(tuple, seeds["new"]["A"]))
        and panels[1] == set(map(tuple, seeds["new"]["B"]))
        and panels[2] == panels[0],
        "README z=-1,0,1 panels equal A,B,A",
    )

    b38 = parse_b38_table(md)
    got = sorted((x, y) for x, ys in b38.items() for y in ys)
    check("B/b38-table", got == sorted(map(tuple, seeds["published38"]["B"])), "%d B' points" % len(got))
    check(
        "B/b38-caps",
        sorted(map(tuple, seeds["published38"]["A"])) == [(-2, -2), (0, 0), (0, 2), (2, 0)],
        "A' matches the printed cap",
    )
    note("Lean list, seeds.json, prose A_y/B_y table, README panels and B' table all agree")
    return seeds, sorted(seed_pts)


# --------------------------------------------------------------------------
# C. distinctness / nonplanarity
# --------------------------------------------------------------------------


def section_nonplanar(pts):
    head("C. distinctness and strict nonplanarity")
    check("C/distinct", len(set(pts)) == 34, "34 distinct integer points")
    best = None
    for quad in itertools.combinations(pts, 4):
        v = det_bareiss([[1] + list(p) for p in quad])
        if v != 0:
            best = (quad, v)
            break
    check("C/tetrahedron", best is not None, "no nondegenerate tetrahedron found")
    quad, v = best
    check("C/det-agree", Fraction(v) == det_fraction([[1] + list(p) for p in quad]), "Bareiss == Fraction")
    m3 = [[a - b for a, b in zip(p, quad[0])] for p in quad[1:]]
    check("C/det3==det4", det_bareiss(m3) == v, "3x3 difference determinant equals the 4x4")
    check("C/affine-rank", affine_rank(pts) == 3, "affine rank 3 over Q")
    note("nonplanar witness %s, tetrahedral determinant %d (two algorithms agree)" % (quad, v))

    printed = [(0, 0, -1), (2, 0, -1), (0, 4, -1), (0, 0, 1)]
    check("C/prose-quad", all(p in pts for p in printed), "the prose quadruple is in S")
    dm = [[a - b for a, b in zip(p, printed[0])] for p in printed[1:]]
    check("C/prose-det16", det_bareiss(dm) == 16, "prose determinant 16")
    return v


# --------------------------------------------------------------------------
# D. exact upstream definition, all directions
# --------------------------------------------------------------------------


def section_definition(pts, lean, up):
    head("D. exact upstream predicate and all-direction parity")

    def body(src, marker):
        return src[src.index(marker) :].split("\n\n", 1)[0].rstrip()

    for marker in ("noncomputable def lineCount", "def IsLineAllEven"):
        check(
            "D/def-identical " + marker.split()[-1],
            body(up, marker) == body(lean, marker),
            "mirror is character-identical to upstream",
        )
    check(
        "D/quotient-not-fiber",
        "((Submodule.span \u211d {u}).mkQ '' S).ncard" in lean,
        "count is of quotient images (occupied lines), not fiber sizes",
    )

    res = verify_cloud(pts, 3, "D34")
    check("D/145-directions", res["directions"] == 145, "%d unoriented secant directions" % res["directions"])
    check("D/561-pairs", res["pairs"] == 561, "C(34,2)=561")
    expected = {10: 1, 16: 1, 20: 1, 22: 2, 24: 2, 26: 2, 28: 6, 30: 46, 32: 84}
    check("D/histogram", res["hist"] == expected, "%s" % res["hist"])
    note("all 145 secant directions even; histogram %s" % res["hist"])

    groups = res["groups"]
    secants = set(groups)

    for u in sorted(secants):
        base = line_count_projection(pts, u)
        for sc in (Fraction(2, 3), Fraction(-5, 7), Fraction(4), Fraction(1, 9)):
            v = tuple(Fraction(c) * sc for c in u)
            check("D/scale-invariance", line_count_projection(pts, v) == base, "%s scaled by %s" % (u, sc))

    maxsec = max(max(abs(c) for c in u) for u in secants)
    lim = maxsec + 1
    check("D/secant-box", maxsec < lim, "largest secant coordinate %d < sweep radius %d" % (maxsec, lim))
    swept = 0
    nonsec = 0
    seen_dirs = set()
    for a in range(-lim, lim + 1):
        for b in range(-lim, lim + 1):
            for c in range(-lim, lim + 1):
                if (a, b, c) == (0, 0, 0):
                    continue
                u = primitive((a, b, c))
                if u in seen_dirs:
                    continue
                seen_dirs.add(u)
                cnt = line_count_projection(pts, u)
                swept += 1
                check("D/sweep-even", cnt % 2 == 0, "direction %s gives %d" % (u, cnt))
                if u in secants:
                    check("D/sweep-secant", cnt == line_count_projection(pts, u), "secant %s" % (u,))
                else:
                    nonsec += 1
                    check("D/sweep-nonsecant", cnt == 34, "nonsecant %s gave %d lines" % (u, cnt))
    check("D/sweep-covers-secants", secants <= seen_dirs, "every secant appears in the sweep")
    note("primitive sweep |coords|<=%d: %d unoriented directions, %d nonsecant all give 34 lines" % (lim, swept, nonsec))

    rats = [
        (Fraction(1, 2), Fraction(1, 3), Fraction(1, 5)),
        (Fraction(0), Fraction(2, 7), Fraction(-3, 11)),
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(-7, 13), Fraction(5, 17), Fraction(0)),
        (Fraction(1, 1000), Fraction(1, 1001), Fraction(1, 1002)),
    ]
    for u in rats:
        cnt = line_count_projection(pts, u)
        check("D/rational-even", cnt % 2 == 0, "%s -> %d" % (u, cnt))
        check("D/rational-class", (cnt < 34) == (primitive(u) in secants), "%s" % (u,))

    sampled = 0
    keys = sorted(groups)
    for k in range(0, len(keys), 7):
        u = keys[k]
        edges = set(groups[u])
        for i in range(len(pts)):
            for j in range(i + 1, len(pts)):
                d = tuple(a - b for a, b in zip(pts[j], pts[i]))
                r = rank2_fraction(u, d)
                check("D/rank-method", (r <= 1) == ((i, j) in edges), "rank test at %s %d %d" % (u, i, j))
                sampled += 1
    note("third method (exact Q-rank of [u; p-q]) agrees on %d sampled pair tests" % sampled)

    check(
        "D/reduction",
        all(line_count_projection(pts, u) < 34 for u in sorted(secants)),
        "every secant direction identifies at least two points",
    )
    note(
        "coverage: for real u != 0 the quotient is either injective on S (34 images, even) "
        "or identifies two points, forcing u parallel to one of the 145 tested secants"
    )

    odd_dirs = res["odd_fiber_dirs"]
    check("D/fiber-reading-differs", len(odd_dirs) > 0, "expected some direction with an odd-sized fiber")
    worst = max(odd_dirs, key=lambda t: len(t[1]))
    note(
        "definition control: %d of 145 directions have an odd-sized fiber (e.g. %s, odd fiber sizes %s). "
        "'every line meets S evenly' is FALSE here; upstream counts occupied lines."
        % (len(odd_dirs), worst[0], worst[1][:8])
    )

    heights = {p[2] for p in pts}
    check("D/not-all-even", len(heights) % 2 == 1, "%d occupied heights, odd" % len(heights))
    note("vertical normal gives %d occupied parallel planes (odd): IsAllEven fails, as stated" % len(heights))
    return res


# --------------------------------------------------------------------------
# E. directions.tsv
# --------------------------------------------------------------------------


def section_tsv(pts, res):
    head("E. direction certificate directions.tsv")
    lines = (DEL / "directions.tsv").read_text().splitlines()
    check("E/header", lines[0] == "dx\tdy\tdz\tpairs\tloss\toccupied", lines[0])
    rows = {}
    for ln in lines[1:]:
        f = ln.split("\t")
        check("E/width", len(f) == 6, ln)
        rows[tuple(int(x) for x in f[:3])] = (int(f[3]), int(f[4]), int(f[5]))
    check("E/rows", len(rows) == 145, "%d rows" % len(rows))
    check("E/same-directions", set(rows) == set(res["groups"]), "row keys equal the secant set")
    tp = 0
    for u in sorted(rows):
        pairs, loss, occ = rows[u]
        tp += pairs
        check("E/pairs", pairs == len(res["groups"][u]), "direction %s pair count" % (u,))
        check("E/occupied", occ == 34 - loss, "direction %s" % (u,))
        check("E/even", occ % 2 == 0, "direction %s occupied %d" % (u, occ))
        check("E/matches-method-A", occ == line_count_projection(pts, u), "direction %s" % (u,))
        check("E/primitive", primitive(u) == u, "direction %s canonical" % (u,))
    check("E/total-pairs", tp == 561, "%d pairs summed" % tp)
    check("E/hist", dict(sorted(Counter(v[2] for v in rows.values()).items())) == res["hist"], "tsv histogram")
    note("145 rows, 561 pairs, every occupied count even and equal to the independent count")


# --------------------------------------------------------------------------
# F. higher dimensions
# --------------------------------------------------------------------------


def section_higher(seeds):
    head("F. higher-dimensional construction m_d <= min(16d-14, 8d+14)")
    out = {}
    for key, slope, inter in (("new", 16, -14), ("published38", 8, 14)):
        for d in (3, 4, 5, 6):
            pts = seed_points(seeds[key], d)
            want = slope * d + inter
            check("F/size %s d%d" % (key, d), len(pts) == want, "%d points, want %d" % (len(pts), want))
            r = verify_cloud(pts, d, "F/%s/d%d" % (key, d))
            out[(key, d)] = r
            note("%s d=%d: %d points, %d directions, histogram %s" % (key, d, r["n"], r["directions"], r["hist"]))
    for d in (3, 4, 5, 6):
        check("F/min-formula d%d" % d, min(16 * d - 14, 8 * d + 14) == (34 if d == 3 else 8 * d + 14), "min branch")
    check("F/d4-46", min(16 * 4 - 14, 8 * 4 + 14) == 46, "dimension four gives 46")
    check("F/arith-16", all(18 + 16 * (d - 2) == 16 * d - 14 for d in range(3, 60)), "18+16(d-2)")
    check("F/arith-8", all(30 + 8 * (d - 2) == 8 * d + 14 for d in range(3, 60)), "30+8(d-2)")
    check("F/upstream-40", 8 * 5 ** (3 - 2) == 40, "upstream 8*5^(d-2) gives 40 at d=3")
    for key, want in (("new", 16), ("published38", 8)):
        a = sorted(map(tuple, seeds[key]["A"]))
        base = (a[0][0], a[0][1], -1)
        cand = [(p[0], p[1], -1) for p in a[1:]] + [(a[0][0], a[0][1], 1)]
        found = None
        for trio in itertools.combinations(cand, 3):
            v = det_bareiss([[x - y for x, y in zip(p, base)] for p in trio])
            if abs(v) == want:
                found = v
                break
        check("F/det %s" % key, found is not None, "no tetrahedron of determinant +-%d" % want)
    return out


# --------------------------------------------------------------------------
# G. independent grid minimality search, derived from equation (1)
# --------------------------------------------------------------------------


def section_grid(seeds):
    head("G. independent exhaustive grid search (third implementation)")
    cap_sites = [(x, y) for x in (0, 2, 4, 6) for y in (0, 2, 4)]
    sites = [(x, y) for x in range(-1, 8) for y in range(-1, 6)]
    check("G/grid-size", len(cap_sites) == 12 and len(sites) == 63, "12 cap sites, 63 middle sites")
    idx = {p: i + 1 for i, p in enumerate(sites)}  # variable bits 1..63; bit 0 is the constant
    VARS = ((1 << 64) - 1) ^ 1

    def canon(w):
        return w if w > (0, 0) else (-w[0], -w[1])

    def planar_ok(B):
        if len(B) % 2:
            return False
        dirs = set()
        for p, q in itertools.combinations(sorted(B), 2):
            dirs.add(primitive((q[0] - p[0], q[1] - p[1])))
        for r, t in sorted(dirs):
            if len({t * x - r * y for x, y in B}) % 2:
                return False
        return True

    dims = Counter()
    total_solutions = 0
    best = None
    hits = []
    for mask in range(1, 1 << 12):
        A = [cap_sites[i] for i in range(12) if mask >> i & 1]
        fcnt = defaultdict(Counter)
        for b in sites:
            for a in A:
                w = canon((b[0] - a[0], b[1] - a[1]))
                if w != (0, 0):
                    fcnt[w][idx[b]] += 1
        gcnt = defaultdict(Counter)
        gconst = Counter()
        for a, c in itertools.combinations(A, 2):
            if (a[0] - c[0]) % 2 or (a[1] - c[1]) % 2:
                raise AuditError("cap half-difference not integral")
            w = canon(((a[0] - c[0]) // 2, (a[1] - c[1]) // 2))
            gconst[w] += 1
            gcnt[w][idx[((a[0] + c[0]) // 2, (a[1] + c[1]) // 2)]] += 1
        rows = []
        for w in sorted(set(fcnt) | set(gcnt)):
            r = gconst[w] % 2
            for i, c in fcnt[w].items():
                if c % 2:
                    r ^= 1 << i
            for i, c in gcnt[w].items():
                if c % 2:
                    r ^= 1 << i
            rows.append(r)
        r = len(A) % 2
        for a in A:
            r ^= 1 << idx[a]
        rows.append(r)
        rows.append(VARS)

        piv = {}
        bad = False
        for r in rows:
            while r > 1:
                i = r.bit_length() - 1
                if i in piv:
                    r ^= piv[i]
                else:
                    piv[i] = r
                    break
            if r == 1:
                bad = True
                break
        if bad:
            continue
        free = [i for i in range(1, 64) if i not in piv]
        dims[len(free)] += 1
        order = sorted(piv)
        part = 0
        for i in order:
            if (piv[i] & (part | 1)).bit_count() % 2:
                part |= 1 << i
        basis = []
        for j in free:
            v = 1 << j
            for i in order:
                if (piv[i] & v).bit_count() % 2:
                    v |= 1 << i
            basis.append(v & VARS)
        for combo in range(1 << len(free)):
            sol = part
            for k in range(len(free)):
                if combo >> k & 1:
                    sol ^= basis[k]
            sol &= VARS
            total_solutions += 1
            cost = 2 * len(A) + sol.bit_count()
            if cost > 34 or (best is not None and cost > best):
                continue
            B = [sites[i - 1] for i in range(1, 64) if sol >> i & 1]
            if not planar_ok(B):
                continue
            cloud = sorted([(x, y, 0) for x, y in B] + [(x, y, z) for x, y in A for z in (-1, 1)])
            if affine_rank(cloud) != 3:
                continue
            if best is None or cost < best:
                best = cost
                hits = []
            hits.append((tuple(sorted(A)), tuple(sorted(B))))
    check(
        "G/dimension-table",
        dict(sorted(dims.items())) == {2: 10, 3: 28, 4: 20, 5: 6, 6: 8, 8: 2, 11: 4},
        "%s" % dict(sorted(dims.items())),
    )
    check("G/consistent", sum(dims.values()) == 78, "%d consistent cap systems" % sum(dims.values()))
    check("G/solutions", total_solutions == 9992, "%d middle layers counted with caps" % total_solutions)
    check("G/minimum", best == 34, "grid minimum %s" % best)
    check("G/two-minimizers", len(hits) == 2, "%d minimizers" % len(hits))
    want = tuple(tuple(sorted(map(tuple, seeds["new"][k]))) for k in ("A", "B"))
    mirror = tuple(tuple(sorted((x, 4 - y) for x, y in plane)) for plane in want)
    check("G/identity-of-minimizers", set(hits) == {want, mirror}, "witness and its y->4-y reflection")
    note("4095 caps, 78 consistent systems, 9992 middle layers, minimum 34, exactly 2 minimizers")
    return best


# --------------------------------------------------------------------------
# H. DIMENSION_LOWER_BOUND.md, every step
# --------------------------------------------------------------------------


def binom(n, k):
    if k < 0 or k > n:
        return 0
    num, den = 1, 1
    for i in range(k):
        num *= n - i
        den *= i + 1
    return num // den


def section_lower_bound():
    head("H. DIMENSION_LOWER_BOUND.md step-by-step exact audit")
    F = Fraction

    for D in range(2, 400):
        lhs = binom(D, 2)
        rhs = lambda M: 2 * M + binom(M, 2)
        check("H1/shortfall", lhs - rhs(D - 2) == 1, "D=%d: M=D-2 falls short by exactly 1" % D)
        check("H1/feasible", lhs <= rhs(D - 1), "D=%d: M=D-1 satisfies the inequality" % D)
        check("H2/monotone", all(rhs(M + 1) > rhs(M) for M in range(0, D + 3)), "D=%d" % D)
    note("H1-H2: C(D,2) <= 2M + C(M,2) fails by exactly 1 at M=D-2 for D=2..399 => M >= D-1")

    for D in range(2, 200):
        check("H3/parity", (D + D - 1) % 2 == 1, "D=%d: M=D-1 forces odd n, excluded" % D)
    note("H3: n even excludes M=D-1, so M >= D and n >= 2D = 2d+2 (also supplies D <= M later)")

    # support lemma, coefficients on the half-integer lattice (w scaled by 2)
    D = 6
    tested = 0
    for k in range(1, 5):
        for supp in itertools.combinations(range(D), k):
            for coeffs in itertools.product(range(-6, 7), repeat=k):
                if sum(coeffs) != 2:
                    continue
                w = [0] * D
                for i, c in zip(supp, coeffs):
                    w[i] = c
                if any(w[i] == 2 and sum(1 for t in w if t) == 1 for i in range(D)):
                    continue  # a basis point, not an extra
                nd = 0
                for i in range(D):
                    v = list(w)
                    v[i] -= 2
                    if sum(1 for t in v if t) == 2:
                        nd += 1
                check("H4/support", nd <= 2, "w=%s realizes %d basis directions" % (w, nd))
                tested += 1
    note("H4: support lemma brute-checked on %d barycentric extras in D=6 (max 2 directions)" % tested)

    for D in range(2, 60):
        for M in range(D, 3 * D):
            check("H5/edge", binom(D, 2) - 2 * M <= binom(M, 2), "D=%d M=%d" % (D, M))
    note("H5: E >= C(D,2) - 2M is compatible with E <= C(M,2) throughout the used range")

    for n in range(2, 400, 2):
        for k in range(0, n // 2 + 1):
            r = n - 2 * k
            check("H6/equiv", (k <= 3 * r + 4) == (7 * k <= 3 * n + 4), "n=%d k=%d" % (n, k))
    note("H6: k <= 3r+4 <=> 7k <= 3n+4 with r=n-2k, all even n<400")

    for r in range(0, 200, 2):
        s = 4 if r == 0 else 3
        check("H7/s", 3 * r + 5 > s * (r + 1), "r=%d: k >= 3r+5 > s(r+1)" % r)
    note("H7: negating (3) gives k > s(r+1) for s=3 (r>0) and s=4 (r=0); r=n-2k is even")

    # triangle / common-neighbour classification, half-integer lattice
    D = 5
    tris = 0
    for scale in (2, 3):
      for i, j in ((0, 1), (1, 3), (2, 4)):
        eij = [scale * (int(t == i) - int(t == j)) for t in range(D)]
        for k in range(1, 5):
            for supp in itertools.combinations(range(D), k):
                for coeffs in itertools.product(range(-2 * scale, 2 * scale + 1), repeat=k):
                    if sum(coeffs) != scale:
                        continue
                    w = [0] * D
                    for t, c in zip(supp, coeffs):
                        w[t] = c
                    if w == [scale * int(t == i) for t in range(D)] or w == [scale * int(t == j) for t in range(D)]:
                        continue
                    a = [w[t] - scale * int(t == i) for t in range(D)]
                    b = [w[t] - scale * int(t == j) for t in range(D)]
                    sa = tuple(t for t in range(D) if a[t])
                    sb = tuple(t for t in range(D) if b[t])
                    if len(sa) != 2 or len(sb) != 2:
                        continue
                    if primitive(a) == primitive(eij) or primitive(b) == primitive(eij) or primitive(a) == primitive(b):
                        continue
                    fam1 = any(w == [scale * int(t == l) for t in range(D)] for l in range(D) if l not in (i, j))
                    fam2 = any(
                        w == [scale * (int(t == i) + int(t == j) - int(t == l)) for t in range(D)]
                        for l in range(D)
                        if l not in (i, j)
                    )
                    check("H9/triangle", fam1 or fam2, "w=%s outside both homothetic families" % (w,))
                    check("H9/shared-coord", len(set(sa) & {i, j}) == 1, "supports share exactly one of i,j")
                    tris += 1
    note("H9: common-neighbour classification brute-checked on %d admissible triangles in D=5 (halves and thirds)" % tris)

    for R in range(1, 40):
        for h in range(0, 20):
            for e in range(0, R * (R - 1) // 2 + 1):
                if 4 * e * e <= e * R * (R + 2 * h):
                    check("H10/cs", 4 * e <= R * (R + 2 * h), "R=%d h=%d e=%d" % (R, h, e))
    note("H10: 4e^2/R <= sum deg^2 <= e(R+2h) => e <= R^2/4 + Rh/2, exact integer check")

    for M in range(1, 200):
        for R in range(0, M + 1):
            check("H11/budget", 8 * M * (M - R) + 8 * R * R + R * M <= 9 * M * M, "M=%d R=%d" % (M, R))
        check("H11/endpoint", 8 * M * 0 + 8 * M * M + M * M == 9 * M * M, "maximum at R=M")
    note("H11: E <= 32M + (M-R)M/4 + R^2/4 + RM/32 <= 32M + 9M^2/32 for all 0<=R<=M")

    check("H12/const", F(625, 1922) == F(25, 31) ** 2 / 2, "625/1922 = (25/31)^2/2")
    for M in range(1001, 4000, 7):
        Dmin = F(25 * M, 31)
        check("H12/E-lower", Dmin * (Dmin - 1) / 2 - 2 * M >= F(625 * M * M, 1922) - F(5 * M, 2), "M=%d" % M)
        check(
            "H13/contradiction",
            F(625 * M * M, 1922) - F(5 * M, 2) > 32 * M + F(9 * M * M, 32),
            "M=%d" % M,
        )
    check("H13/threshold", (F(625, 1922) - F(9, 32)) * 1001 > 32 + F(5, 2), "strict at M=1001")
    gap = F(625, 1922) - F(9, 32)
    check("H13/gap-exact", gap == F(1351, 30752), "625/1922 - 9/32 = 1351/30752")
    thresh = (32 + F(5, 2)) / gap
    check("H13/true-threshold", thresh == F(1060944, 1351), "contradiction is strict for M > 1060944/1351")
    check("H13/conservative", 786 > thresh > 785, "already strict from M=786; the text's M>=1001 is sufficient")
    note("H12-H13: E >= 625M^2/1922 - 5M/2 > 32M + 9M^2/32 for M >= 1001 => k > M/2")
    note("H13 note: the strict inequality in fact holds from M=786 (threshold 1060944/1351 ~ 785.3);")
    note("           the text's M >= 1001 is a valid but conservative sufficient condition.")

    for D in range(3, 80):
        for M in range(D, 3 * D):
            n = M + D
            K = F(3 * n, 7)
            check("H14/K-range", F(M, 2) <= K <= M, "D=%d M=%d" % (D, M))
            check("H15/identity", 98 * (F(M * M - D * D, 2) - K * (M - K)) == n * (25 * M - 31 * D), "D=%d M=%d" % (D, M))
            check("H15/K-form", K * (M - K) == F(3 * n * (4 * M - 3 * D), 49), "D=%d M=%d" % (D, M))
    for D in range(1001, 1200):
        for numr in range(25, 32):
            M = F(numr * D, 25)
            n = M + D
            K = F(3 * n, 7)
            check("H14/K-lo", K >= F(M, 2), "K >= M/2")
            check("H14/K-hi", K <= M, "K <= M")
            check("H14/Mn", F(M) / n <= F(31, 56), "M/n <= 31/56")
            check("H14/sign", 25 * M - 31 * D <= 0, "25M-31D <= 0")
    note("H14-H15: K=3n/7 in [M/2,M]; 98((M^2-D^2)/2 - K(M-K)) = n(25M-31D) exactly")

    for M in range(2, 45):
        for n in range(M + 1, 2 * M + 1):
            if not (6 * n >= 7 * M and 3 * n <= 7 * M):
                continue
            for k7 in range(7 * M // 2 + 1, min(7 * M, 3 * n + 4) + 1):
                check(
                    "H14b/lipschitz",
                    k7 * (7 * M - k7) >= 3 * n * (7 * M - 3 * n) - 49 * M,
                    "M=%d n=%d k=%d/7" % (M, n, k7),
                )
    note("H14b: k(M-k) >= K(M-K) - M verified exactly on the admissible rational grid")

    check("H16/const", F(490 * 31, 25 * 56) < 11, "490*31/(25*56) = %s < 11" % F(490 * 31, 25 * 56))
    check("H16/const-val", F(490 * 31, 25 * 56) == F(217, 20), "exact value 217/20 = 10.85")
    bad = 0
    for D in range(1001, 1400, 3):
        for numr in range(2500, 3101, 7):
            M = F(numr * D, 2500)
            if M < D or M > F(31 * D, 25):
                continue
            n = M + D
            if n * (25 * M - 31 * D) >= -490 * M and not n >= F(56 * D, 25) - 11:
                bad += 1
    check("H17/final-implication", bad == 0, "%d counterexamples to the final step" % bad)
    for D in range(1001, 1400, 3):
        check("H17/stronger", F(56 * D, 25) - 11 > 2 * D, "second bound beats 2d+2")
    check("H17/56", 56 == 25 + 31, "56 = 25+31")
    note("H16-H17: n(25M-31D) >= -490M with M/n <= 31/56 forces n >= 56D/25 - 11; no counterexample")

    for D in range(1001, 1100):
        check("H18/escape", F(31 * D, 25) + 1 + D > F(56 * D, 25) - 11, "M>31D/25 already gives the bound")
    note("H18: the excluded branch M > 31D/25 gives n > 56D/25 directly")
    return True


# --------------------------------------------------------------------------
# I. section 5: cap size >= 4 (F4 obstruction), independent F4 arithmetic
# --------------------------------------------------------------------------


def f4_mul(a, b):
    """F4 = F2[t]/(t^2+t+1); elements are bitmasks of degree<2 polynomials."""
    r = 0
    for i in range(2):
        if a >> i & 1:
            for j in range(2):
                if b >> j & 1:
                    r ^= 1 << (i + j)
    if r >> 2 & 1:
        r ^= 0b111
    return r


def f4_pow(base, e):
    r = 1
    for _ in range(e % 3):
        r = f4_mul(r, base)
    return r


def section_cap_four():
    head("I. cap size >= 4: independent F4 obstruction")
    t = 2
    check("I/field", f4_mul(t, t) == t ^ 1, "t^2 = t+1 in F4")
    check("I/order", f4_pow(t, 3) == 1, "t has order 3")
    check("I/sum", 1 ^ t ^ f4_mul(t, t) == 0, "1+t+t^2 = 0")

    def chi(w):
        return f4_pow(t, (w[0] + 2 * w[1]) % 3)

    A = [(0, 0), (2, 0), (0, 2)]
    sp = 0
    sm = 0
    for a in A:
        sp ^= chi(a)
        sm ^= chi((-a[0], -a[1]))
    check("I/cap-sum", sp == 0 and sm == 0, "both cap character sums vanish")

    halves = [((a[0] - b[0]) // 2, (a[1] - b[1]) // 2) for a, b in itertools.combinations(A, 2)]
    check(
        "I/half-diffs",
        sorted(primitive(h) for h in halves) == [(0, 1), (1, -1), (1, 0)],
        "half-differences up to sign are (1,0),(0,1),(1,-1)",
    )
    for h in halves:
        check("I/pair-weight", chi(h) ^ chi((-h[0], -h[1])) == 1, "chi(w)+chi(-w)=1 at %s" % (h,))
    for pattern in range(8):
        missing = 0
        for k, h in enumerate(halves):
            if pattern >> k & 1:
                missing ^= chi(h) ^ chi((-h[0], -h[1]))
        check("I/pattern", missing == pattern.bit_count() % 2, "pattern %d" % pattern)
    note("F4 identity re-derived by polynomial arithmetic: all 8 midpoint patterns give the missing-count parity")

    grid = [(x, y) for x in range(-4, 5) for y in range(-3, 4)]
    for mask in range(1 << 6):
        B = [grid[i] for i in range(6) if mask >> i & 1]
        sp = sm = 0
        sb = 0
        for b in B:
            sb ^= chi(b)
            for a in A:
                w = (b[0] - a[0], b[1] - a[1])
                sp ^= chi(w)
                sm ^= chi((-w[0], -w[1]))
        check("I/f-factor", sp == 0 and sm == 0, "weighted f-sums vanish for B=%s" % B)
        check("I/f-product", sp == f4_mul(sb, sm), "the double sum equals the claimed product")
    note("weighted f-sum and opposite-sign sum vanish for all 64 sampled middle layers, and factor as claimed")

    for A0 in ([0, 2], [0, 2, 6], [-3, 1, 4, 9]):
        w = Fraction(max(A0) - min(A0), 2)
        plus = {Fraction(a) + w for a in A0}
        minus = {Fraction(a) - w for a in A0}
        check("I/collinear-meet", len(plus & minus) == 1, "A+w and A-w meet in one point")
        check("I/collinear-odd", len(plus | minus) % 2 == 1, "union size 2|A|-1 is odd")
    note("collinear-cap branch: |(A+w) union (A-w)| = 2|A|-1 odd, exactly one shared point")


# --------------------------------------------------------------------------
# J. tampered negative controls
# --------------------------------------------------------------------------


def must_reject(tag, fn, why):
    global NCHK, IN_CONTROL
    NCHK += 1
    IN_CONTROL = True
    try:
        fn()
    except AuditError as exc:
        IN_CONTROL = False
        ROWS.append((tag, True, "rejected: " + str(exc)[:110]))
        note("REJECT  %-30s (%s)" % (tag, str(exc)[:78]))
        return
    IN_CONTROL = False
    ROWS.append((tag, False, "tampered input was ACCEPTED"))
    raise AuditError("negative control %s was accepted (%s)" % (tag, why))


def section_controls(pts, seeds):
    head("J. tampered negative controls (each MUST be rejected)")
    P = list(pts)

    def cloud(q, d=3):
        return lambda: verify_cloud(sorted(q), d, "ctrl")

    must_reject("J01 drop-one-point", cloud(P[:-1]), "odd cardinality")
    must_reject("J02 drop-two-points", cloud(P[:-2]), "parity")
    q = list(P)
    q[q.index((-1, 0, 0))] = (-2, 0, 0)
    check("J03/domain", len(set(q)) == 34, "perturbation keeps 34 distinct points")
    must_reject("J03 perturb-middle-x", cloud(q), "middle point moved")
    q = list(P)
    q[q.index((0, 0, 1))] = (0, 1, 1)
    check("J04/domain", len(set(q)) == 34, "cap perturbation keeps 34 distinct points")
    must_reject("J04 perturb-cap-y", cloud(q), "cap point moved")
    must_reject("J05 planarized", cloud(sorted({(x, y, 0) for x, y, z in P})), "heights collapsed")
    q = list(P)
    q[q.index((1, 3, 0))] = (1, 2, 0)
    check("J06/domain", len(set(q)) == 34, "site swap keeps 34 distinct points")
    must_reject("J06 wrong-middle-site", cloud(q), "B point moved to another allowed site")
    must_reject("J07 duplicated-point", cloud(P + [P[0]]), "multiset, not a set")
    must_reject("J08 shifted-top-cap", cloud([(x + 1, y, z) if z == 1 else (x, y, z) for x, y, z in P]), "one cap translated")
    must_reject("J09 stretched-height", cloud([(x, y, 2) if z == 1 else (x, y, z) for x, y, z in P]), "asymmetric heights")
    must_reject("J10 reflected-top-cap", cloud([(x, 4 - y, z) if z == 1 else (x, y, z) for x, y, z in P]), "one cap reflected")
    must_reject("J11 collapsed-caps", cloud([(x, y, -z) if z == -1 else (x, y, z) for x, y, z in P]), "both caps at one height")

    h4 = seed_points(seeds["new"], 4)
    must_reject("J12 d4-drop-one", cloud(h4[:-1], 4), "odd cardinality in d=4")
    q = list(h4)
    q[0] = (q[0][0] - 1,) + q[0][1:]
    check("J13/domain", len(set(q)) == len(h4), "d=4 perturbation keeps distinctness")
    must_reject("J13 d4-perturb", cloud(q, 4), "coordinate perturbed in d=4")
    h38 = seed_points(seeds["published38"], 3)
    must_reject("J14 seed38-drop-one", cloud(h38[:-1]), "odd cardinality in the 38-point seed")
    q = list(h38)
    q[0] = (q[0][0] - 1,) + q[0][1:]
    check("J15/domain", len(set(q)) == len(h38), "38-seed perturbation keeps distinctness")
    must_reject("J15 seed38-perturb", cloud(q), "coordinate perturbed in the 38-point seed")

    def tsv_tamper():
        f = (DEL / "directions.tsv").read_text().splitlines()[1].split("\t")
        u = tuple(int(x) for x in f[:3])
        occ = int(f[5]) + 1
        check("tampered-tsv/even", occ % 2 == 0, "occupied %d" % occ)
        check("tampered-tsv/match", occ == line_count_projection(P, u), "occupied mismatch")

    must_reject("J16 tsv-odd-row", tsv_tamper, "one certificate row made odd")

    def lean_tamper():
        lp = parse_lean_data((DEL / "LineEven34.lean").read_text())
        lp[0] = (lp[0][0] + 1, lp[0][1], lp[0][2])
        want = sorted((x, y, z + 1) for x, y, z in seed_points(seeds["new"], 3))
        check("tampered-lean/match", sorted(lp) == want, "Lean list no longer equals the seed")

    must_reject("J17 lean-coordinate-tamper", lean_tamper, "one Lean triple changed")

    six = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1), (1, 0, 1)]
    fibers = defaultdict(list)
    for p in six:
        fibers[(p[1], p[2])].append(p)
    nlines = line_count_projection(six, (1, 0, 0))
    check("J18/fibers-even", all(len(v) % 2 == 0 for v in fibers.values()), "every fiber has even size")
    check("J18/lines-odd", nlines % 2 == 1, "%d occupied lines" % nlines)
    note(
        "DEFINITION CONTROL J18: 6-point set, direction (1,0,0): every fiber even (size 2) but %d "
        "occupied lines (odd) -- the two readings of 'line-all-even' genuinely differ" % nlines
    )
    must_reject("J19 fiber-reading-control", cloud(six), "passes the fiber reading in one direction, fails upstream")
    return 19


# --------------------------------------------------------------------------
# L. simulate the Lean kernel computation independently
# --------------------------------------------------------------------------


def lean_distinct(xs):
    """Model of LineEven34.distinct: count one last occurrence per label."""
    if not xs:
        return 0
    return lean_distinct(xs[1:]) + (0 if xs[0] in xs[1:] else 1)


def lean_minors(d, a):
    return (d[0] * a[1] - d[1] * a[0], d[0] * a[2] - d[2] * a[0], d[1] * a[2] - d[2] * a[1])


def section_lean_simulation(lean):
    head("L. independent simulation of the Lean kernel computation")
    data = parse_lean_data(lean)
    check("L/length_check", len(set(data)) == 34, "data.toFinset.card = 34")

    def passes(a, b):
        if a == b:
            return True
        d = tuple(x - y for x, y in zip(a, b))
        return lean_distinct([lean_minors(d, p) for p in data]) % 2 == 0

    rows = [(a, b) for a in data for b in data if not passes(a, b)]
    check("L/checked", not rows, "data.all (fun a => data.all (passes a)) = true; %d failing pairs" % len(rows))
    note("simulated all 34x34 = 1156 ordered pairs of `passes`: every one is true")

    pts = sorted(data)
    groups = secant_map(pts)
    for u in sorted(groups):
        a, b = pts[groups[u][0][0]], pts[groups[u][0][1]]
        d = tuple(x - y for x, y in zip(a, b))
        keys = [lean_minors(d, p) for p in data]
        check(
            "L/transfer",
            lean_distinct(keys) == line_count_projection(pts, d),
            "direction %s: distinct keys vs quotient image cardinal" % (u,),
        )
        check("L/secant-even", lean_distinct(keys) % 2 == 0, "direction %s" % (u,))
        # `labels`: quotient equality <=> integer key equality, for every pair
        img = {}
        for p in pts:
            uf = [Fraction(c) for c in d]
            j = next(i for i, c in enumerate(uf) if c != 0)
            t = Fraction(p[j]) / uf[j]
            img[p] = tuple(Fraction(p[i]) - t * uf[i] for i in range(len(p)))
        km = {p: lean_minors(d, p) for p in pts}
        for p, q in itertools.combinations(pts, 2):
            check(
                "L/labels",
                (img[p] == img[q]) == (km[p] == km[q]),
                "labels equivalence fails at %s %s %s" % (u, p, q),
            )
    note("`transfer` and `labels` re-checked numerically on all 145 directions x 561 pairs")


# --------------------------------------------------------------------------
# M. primary-source provenance (files downloaded into audit/primary/)
# --------------------------------------------------------------------------


def section_primary(seeds):
    head("M. primary-source provenance")
    up_local = HERE / "primary" / "LineAllEvenSets.upstream.lean"
    s38 = HERE / "primary" / "LineAllEvenRecord38.Core.lean"
    if not up_local.exists() or not s38.exists():
        note("CAVEAT: audit/primary/ downloads absent; primary-source comparison skipped (offline run)")
        return
    arch = (DEL / "upstream" / "LineAllEvenSets.lean.txt").read_bytes()
    prim = up_local.read_bytes()
    check("M/upstream-bytes", arch == prim, "archived upstream is byte-identical to the pinned-commit primary source")
    note("archived upstream == google-deepmind/formal-conjectures@d3dbc6f0 FormalConjectures/Arxiv/2612.11566/LineAllEvenSets.lean (%d bytes)" % len(prim))

    body = s38.read_text().split("def points : List G :=", 1)[1].split("def diff", 1)[0]
    trip = [tuple(int(c) for c in t) for t in re.findall(r"\((-?\d+),\s*(-?\d+),\s*(-?\d+)\)", body)]
    check("M/seed38-card", len(trip) == 38 and len(set(trip)) == 38, "primary 38-point list")
    mine = seed_points(seeds["published38"], 3)
    check("M/seed38-equal", sorted(trip) == sorted(mine), "seeds.json published38 equals the primary 38-point set")
    note("published38 seed in seeds.json is coordinate-identical to patators-commits/line-all-even-r3-record-38@e006342e")


# --------------------------------------------------------------------------
# K. Lean source static audit
# --------------------------------------------------------------------------


def section_lean_static(lean, up, audit_txt):
    head("K. Lean source static audit")
    banned = ["sorry", "admit", "native_decide", "axiom ", "unsafe", "implemented_by", "extern ",
              "opaque ", "sorryAx", "ofReduceBool", "skipKernelTC", "partial def", "maxHeartbeats 0"]
    for b in banned:
        check("K/no " + b.strip(), b not in lean, "forbidden token absent")
    check("K/kernel-decide", lean.count("decide +kernel") >= 6, "%d kernel-checked decisions" % lean.count("decide +kernel"))
    check("K/no-plain-decide", re.search(r"decide(?!\s*\+kernel)", lean) is None, "every decide is +kernel")
    for name in ("upper_bound", "minimum_le_34"):
        line = [l for l in audit_txt.splitlines() if l.startswith("'LineEven34." + name + "'")]
        check("K/axioms " + name, len(line) == 1, "axiom line present")
        check(
            "K/axiom-set " + name,
            line[0].split("axioms:")[1].strip() == "[propext, Classical.choice, Quot.sound]",
            line[0],
        )
    check("K/fresh-replay", "replaying LineEven34 with --fresh" in audit_txt, "leanchecker --fresh recorded")
    check("K/toolchain", (DEL / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0", "pinned toolchain")
    check("K/mathlib-rev", "fc4f59e577feb1a4956671bc04ac18aaaf8cd842" in (DEL / "lakefile.toml").read_text(), "pinned Mathlib rev")

    up_set = up[up.index("IsLeast {n : \u2115 |") :].split("smallest_non_planar", 1)[0]
    dn_set = lean[lean.index("IsLeast {n : \u2115 |") :].split("m) : m \u2264 34", 1)[0]

    def norm(s):
        s = s.replace("S :", "T :").replace("IsLineAllEven S", "IsLineAllEven T")
        s = s.replace("affineSpan \u211d S", "affineSpan \u211d T").replace("S.ncard", "T.ncard")
        return " ".join(s.split())

    check("K/IsLeast-set", norm(up_set).startswith(norm(dn_set).rstrip()), "the IsLeast index set matches upstream")
    check(
        "K/no-vacuous-hyp",
        "theorem upper_bound" in lean and "\u27e8S, line_even, spanning, card_S\u27e9" in lean,
        "membership proved unconditionally, so the IsLeast hypothesis is not vacuous",
    )
    check("K/no-answer-assignment", "smallest_non_planar_line_all_even.answer" not in lean, "answer placeholder untouched")
    check("K/dimension-3", lean.count("EuclideanSpace \u211d (Fin 3)") >= 2, "ambient is R^3")
    note("no sorry/axiom/native_decide/unsafe; all decisions kernel-checked; axioms exactly {propext, Classical.choice, Quot.sound}")


# --------------------------------------------------------------------------
# N. deliverable harness robustness (informational, never fails the audit)
# --------------------------------------------------------------------------


def section_harness():
    head("N. deliverable harness robustness (informational)")
    guarded, unguarded = [], []
    for name in ("check_minors.py", "check_structure.py", "direction_table.py", "layers.py",
                 "verify_conjecture_result.py", "run_all.py"):
        src = (DEL / name).read_text()
        n_assert = len(re.findall(r"^\s*assert\b", src, re.M))
        has_guard = "__debug__" in src
        (guarded if has_guard else unguarded).append((name, n_assert))
    for name, n in guarded:
        note("guarded   %-28s bare asserts=%d, refuses to run under -O" % (name, n))
    for name, n in unguarded:
        note("UNGUARDED %-28s bare asserts=%d, silently passes under -O" % (name, n))
    runner = (DEL / "run_all.py").read_text()
    check("N/runner-flags", '"-I", "-B"' in runner and '"-O"' not in runner,
          "run_all.py invokes the sub-verifiers without -O, so the documented path is sound")
    note("FINDING P2-1: four sub-verifiers rely solely on bare `assert`; `python3 -O <script>`")
    note("           prints success without checking anything. run_all.py is unaffected.")


# --------------------------------------------------------------------------


def main():
    print("Independent cross-family audit: 34-point line-all-even set (arXiv:2612.11566 Problem 5.1)")
    print("verifier: audit/audit_line_even_34.py -- zero shared code, exact arithmetic, no bare asserts")
    print("python %s" % sys.version.split()[0])
    lean, up, audit_txt = section_manifest()
    seeds, pts = section_witness(lean)
    section_nonplanar(pts)
    res = section_definition(pts, lean, up)
    section_tsv(pts, res)
    section_higher(seeds)
    section_grid(seeds)
    section_lower_bound()
    section_cap_four()
    nctrl = section_controls(pts, seeds)
    section_lean_simulation(lean)
    section_primary(seeds)
    section_lean_static(lean, up, audit_txt)
    section_harness()
    head("SUMMARY")
    failed = [r for r in ROWS if not r[1]]
    print("checks executed: %d" % NCHK)
    print("negative controls rejected: %d" % nctrl)
    print("failures: %d" % len(failed))
    for t, ok, d in failed:
        print("  FAIL %s: %s" % (t, d))
    if failed:
        raise AuditError("audit failed")
    print("VERDICT INPUT: all independent checks passed")


if __name__ == "__main__":
    try:
        main()
    except AuditError as exc:
        print("AUDIT FAILURE: %s" % exc)
        sys.exit(1)
