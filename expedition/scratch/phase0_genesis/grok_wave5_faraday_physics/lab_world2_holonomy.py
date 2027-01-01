#!/usr/bin/env python3
"""World 2 — non-abelian discrete flux on small groups and 2-complexes.

Groups built from scratch: S3, A4, Q8, SL(2, F_p).
No floats. Counts are Python ints.

Probes (brute, no closed form baked in):
  P1. Element-square scale lock counted directly:
        h(2i mod n) == h(i)^2 for all i, n odd.
  P2. Commutator / Klein / inverse-conjugation word counts.
  P3. Tetrahedron (K4) edge labelings up to gauge (spanning tree fixed to id)
      with each triangular face holonomy in the center.
  P4. Signed doubling operator rank vs sign pattern — deferred to world 3,
      but Q8/S3 central-series orders are recorded here.
"""

from __future__ import annotations

import itertools
import json
from collections import Counter


# ---------- permutations ----------

def mul_perm(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    # apply b first, then a: (a∘b)(i) = a(b(i))
    return tuple(a[b[i]] for i in range(len(a)))


def inv_perm(a: tuple[int, ...]) -> tuple[int, ...]:
    out = [0] * len(a)
    for i, x in enumerate(a):
        out[x] = i
    return tuple(out)


def all_perms(k: int) -> list[tuple[int, ...]]:
    return list(itertools.permutations(range(k)))


def is_even(p: tuple[int, ...]) -> bool:
    n = len(p)
    seen = [False] * n
    sign = 0
    for i in range(n):
        if seen[i]:
            continue
        j = i
        L = 0
        while not seen[j]:
            seen[j] = True
            j = p[j]
            L += 1
        if L:
            sign += L - 1
    return sign % 2 == 0


S3 = all_perms(3)
A4 = [p for p in all_perms(4) if is_even(p)]
assert len(S3) == 6 and len(A4) == 12


def group_table(elems: list[tuple[int, ...]]):
    idx = {g: i for i, g in enumerate(elems)}
    n = len(elems)
    mul = [[0] * n for _ in range(n)]
    inv = [0] * n
    for i, a in enumerate(elems):
        inv[i] = idx[inv_perm(a)]
        for j, b in enumerate(elems):
            mul[i][j] = idx[mul_perm(a, b)]
    ident = idx[tuple(range(len(elems[0])))]
    return mul, inv, ident


# ---------- Q8 ----------
# elements 0..7: 1, -1, i, -i, j, -j, k, -k
# index: 0:1, 1:-1, 2:i, 3:-i, 4:j, 5:-j, 6:k, 7:-k

def q8_build():
    # represent as (sign, letter) sign in {0,1} meaning +/-, letter in {0:1, 1:i, 2:j, 3:k}
    # easier hand multiplication of the 8
    names = ["1", "-1", "i", "-i", "j", "-j", "k", "-k"]
    # pairwise products
    # rules: i^2=j^2=k^2=-1, ij=k, ji=-k, jk=i, kj=-i, ki=j, ik=-j
    base = {
        ("i", "i"): "-1",
        ("j", "j"): "-1",
        ("k", "k"): "-1",
        ("i", "j"): "k",
        ("j", "i"): "-k",
        ("j", "k"): "i",
        ("k", "j"): "-i",
        ("k", "i"): "j",
        ("i", "k"): "-j",
    }
    idx = {names[i]: i for i in range(8)}

    def neg(nm: str) -> str:
        return nm[1:] if nm[0] == "-" else ("-1" if nm == "1" else "-" + nm)

    def mul_names(a: str, b: str) -> str:
        sa = a[0] == "-"
        sb = b[0] == "-"
        aa = a[1:] if sa else a
        bb = b[1:] if sb else b
        sign_neg = sa ^ sb
        if aa == "1":
            out = bb
        elif bb == "1":
            out = aa
        else:
            out = base[(aa, bb)]
        if out[0] == "-":
            sign_neg = not sign_neg
            out = out[1:]
        if sign_neg:
            out = neg(out) if out != "1" else "-1"
            if out == "--1":
                out = "1"
        return out

    mul = [[0] * 8 for _ in range(8)]
    for i, a in enumerate(names):
        for j, b in enumerate(names):
            mul[i][j] = idx[mul_names(a, b)]
    # inverses
    inv = [0] * 8
    for i in range(8):
        for j in range(8):
            if mul[i][j] == 0:
                inv[i] = j
                break
    return mul, inv, 0, names


Q8_MUL, Q8_INV, Q8_ID, Q8_NAMES = q8_build()


# ---------- SL(2,p) ----------

def sl2(p: int):
    elems = []
    for a in range(p):
        for b in range(p):
            for c in range(p):
                for d in range(p):
                    if (a * d - b * c) % p == 1:
                        elems.append((a, b, c, d))
    idx = {g: i for i, g in enumerate(elems)}

    def mm(g, h):
        a, b, c, d = g
        e, f, gg, hhh = h
        return (
            (a * e + b * gg) % p,
            (a * f + b * hhh) % p,
            (c * e + d * gg) % p,
            (c * f + d * hhh) % p,
        )

    n = len(elems)
    mul = [[0] * n for _ in range(n)]
    inv = [0] * n
    for i, g in enumerate(elems):
        for j, h in enumerate(elems):
            mul[i][j] = idx[mm(g, h)]
    ident = idx[(1, 0, 0, 1)]
    for i in range(n):
        for j in range(n):
            if mul[i][j] == ident:
                inv[i] = j
                break
    return elems, mul, inv, ident


def center_indices(mul, inv, ident) -> list[int]:
    n = len(mul)
    z = []
    for i in range(n):
        if all(mul[i][j] == mul[j][i] for j in range(n)):
            z.append(i)
    return z


def order_of(mul, ident, i) -> int:
    x = i
    k = 1
    # cap
    for _ in range(len(mul) + 1):
        if x == ident:
            return k
        x = mul[x][i]
        k += 1
    return -1


def count_scale_square(mul, ident, n: int) -> int:
    """Brute count of h in G^{n} with h[2i mod n] = h[i]^2. n small, |G| small."""
    N = len(mul)
    if N ** n > 2_000_000:
        return -1
    # recursive backtrack
    h = [0] * n
    count = [0]

    def ok_partial(i_assigned: int) -> bool:
        # check constraints whose both sides are assigned: all indices < i_assigned
        # constraint for i: h[2i] == h[i]^2, both indices must be < i_assigned
        for i in range(n):
            j = (2 * i) % n
            if i < i_assigned and j < i_assigned:
                if h[j] != mul[h[i]][h[i]]:
                    return False
        return True

    def rec(pos: int) -> None:
        if pos == n:
            # full check
            for i in range(n):
                if h[(2 * i) % n] != mul[h[i]][h[i]]:
                    return
            count[0] += 1
            return
        for g in range(N):
            h[pos] = g
            # incremental: only check constraints fully determined
            good = True
            for i in range(n):
                j = (2 * i) % n
                if i <= pos and j <= pos and (i == pos or j == pos):
                    if h[j] != mul[h[i]][h[i]]:
                        good = False
                        break
            if good:
                rec(pos + 1)

    rec(0)
    return count[0]


def count_word_pairs(mul, inv) -> dict:
    n = len(mul)
    comm = 0
    klein = 0  # a b a^{-1} b = 1 i.e. a b a^{-1} = b^{-1}
    sq = 0
    idemp_like = 0  # g^2 = g impossible in group except if g=e and e=e, wait g^2=g => g=e
    order_hist = Counter()
    ident = None
    # find ident
    for i in range(n):
        if all(mul[i][j] == j for j in range(n)):
            ident = i
            break
    assert ident is not None
    for a in range(n):
        if mul[a][a] == ident:
            sq += 1
        order_hist[order_of(mul, ident, a)] += 1
        for b in range(n):
            if mul[a][b] == mul[b][a]:
                comm += 1
            # a b a^{-1} b == 1
            ab = mul[a][b]
            aba = mul[ab][inv[a]]
            if mul[aba][b] == ident:
                klein += 1
    return {
        "order": n,
        "commuting_pairs": comm,
        "klein_pairs_aba_inv_b_eq_1": klein,
        "solutions_x2_eq_1": sq,
        "order_histogram": dict(sorted(order_hist.items())),
    }


def count_genus2(mul, inv, ident) -> int:
    """|{ (a,b,c,d) : [a,b][c,d] = 1 }|"""
    n = len(mul)
    # too big if n^4 > 5e6 roughly: do smarter
    # for each pair (a,b) compute comm, then count (c,d) with [c,d] = comm^{-1}
    from collections import Counter as C
    comm_hist = C()
    for a in range(n):
        for b in range(n):
            ab = mul[a][b]
            ba = mul[b][a]
            # [a,b] = a b a^{-1} b^{-1}
            aba = mul[ab][inv[a]]
            com = mul[aba][inv[b]]
            comm_hist[com] += 1
    total = 0
    for g, cg in comm_hist.items():
        # need [c,d] = g^{-1}
        target = inv[g]
        total += cg * comm_hist[target]
    return total


def tetra_central_orbits(mul, inv, ident, center: set[int]) -> dict:
    """K4 tetrahedron. Gauge-fix a spanning star at vertex 0:
    vertices 0,1,2,3
    tree edges 01, 02, 03 set to identity.
    cotree edges: 12, 13, 23 free.
    Face holonomy (orientation):
      face 012: e01 * e12 * e20 = 1 * e12 * e02^{-1} = e12   since e02=1, e20=e02^{-1}
      Wait e20 = inv(e02)=1. So hol(012)= e12. That seems too degenerate.

    More careful orientation using head/tail multiplication.
    We store oriented edge labels for i<j as g_{ij} meaning transport from i to j? 
    Standard: holonomy around face (a,b,c) = g_ab * g_bc * g_ca,
    with g_ji = g_ij^{-1}.

    Tree: g01=g02=g03=1.
    Face 012: g01 * g12 * g20 = 1 * g12 * g02^{-1} = g12
    Face 013: g01 * g13 * g30 = g13
    Face 023: g02 * g23 * g30 = g23
    Face 123: g12 * g23 * g31 = g12 * g23 * g13^{-1}

    So central-flux conditions:
      g12 in Z, g13 in Z, g23 in Z, and g12*g23*g13^{-1} in Z.
    If Z is the center, product of centrals is central, and inverse of central is central,
    so the fourth is AUTOMATIC.

    Then number of gauge orbits = |Z|^3.
    That is a real but possibly shallow theorem. We still brute it to confirm,
    AND we add a second complex that does not collapse: the triangular prism
    (two triangles + three quads) OR a torus 1x1 cell.

    Also count a NON-gauge-fixed raw condition on a figure-eight / two-loop complex
    with an extra dilation identification, which is P1.

    To get a non-automatic wall, require holonomy equal to a FIXED central value
    pattern, or require holonomy in a conjugacy class that is not a subgroup.

    Probe: require every face holonomy to lie in a prescribed subset S of G
    (e.g. the set of elements of order dividing 2, or the set of commutators).
    """
    n = len(mul)
    Z = center
    # verify automatic claim by brute of free edges
    count_Z = 0
    count_order_div_2 = 0
    # elements with x^2=1
    ord2 = {i for i in range(n) if mul[i][i] == ident}
    # commutator subset
    comms = set()
    for a in range(n):
        for b in range(n):
            ab = mul[a][b]
            aba = mul[ab][inv[a]]
            com = mul[aba][inv[b]]
            comms.add(com)
    count_comm_face = 0
    # non-automatic complex: SQUARE with one diagonal (two triangles) PLUS a twisted edge condition
    # We'll count prism below separately.
    for g12 in range(n):
        for g13 in range(n):
            for g23 in range(n):
                h012 = g12  # as derived
                h013 = g13
                h023 = g23
                h123 = mul[mul[g12][g23]][inv[g13]]
                hols = (h012, h013, h023, h123)
                if all(h in Z for h in hols):
                    count_Z += 1
                if all(h in ord2 for h in hols):
                    count_order_div_2 += 1
                if all(h in comms for h in hols):
                    count_comm_face += 1
    return {
        "gauge_orbits_hol_in_center": count_Z,
        "center_size": len(Z),
        "center_cubed": len(Z) ** 3,
        "gauge_orbits_hol_order_div_2": count_order_div_2,
        "order_div_2_size": len(ord2),
        "gauge_orbits_hol_in_commutator_subgroup_set": count_comm_face,
        "commutator_set_size": len(comms),
    }


def prism_central(mul, inv, ident, center: set[int]) -> dict:
    """Triangular prism graph.
    Vertices: bottom 0,1,2 and top 3,4,5 (above 0,1,2).
    Edges:
      bottom triangle 01,12,20
      top triangle 34,45,53
      verticals 03,14,25
    Faces (we constrain):
      bottom tri, top tri, and three quads: (0,1,4,3), (1,2,5,4), (2,0,3,5).

    Spanning tree: 01, 12, 03, 14, 25.  V=6, tree has 5 edges.
    Cotree: 20? let's list all edges and pick a tree.

    Edges (12 of a triangular prism? triangular prism has 9 edges):
      bottom: 01,12,20
      top: 34,45,53
      vertical: 03,14,25
    Yes 9 edges. V=6. Cotree dimension E-V+1=4.

    Gauge fix tree: 01,12,03,34,35? Need a tree (connected, 5 edges, no cycle).
    Tree: 01, 12, 03, 14, 25. Connects all: 2-1-0-3, and 4 via 14, 5 via 25. Top edges not in tree.
    Cotree (4): 20, 34, 45, 53.

    Set tree labels to 1:
      g01=g12=g03=g14=g25=1
    Free: g20, g34, g45, g53. But g20 is inverse-related if we only store undirected.
    We'll assign oriented labels for every directed use via inverse.

    Holonomies:
      bottom (0,1,2): g01 * g12 * g20 = 1*1*g20 = g20
      top (3,4,5): g34 * g45 * g53
      quad (0,1,4,3): g01 * g14 * g43 * g30
          g43 = inv(g34)? NO g34 is an edge 3—4, g43=inv(g34)
          g30 = inv(g03)=1
          so g01*g14*g43*g30 = 1*1*inv(g34)*1 = inv(g34)
      quad (1,2,5,4): g12 * g25 * g54 * g41
          g54=inv(g45), g41=inv(g14)=1
          = 1 * 1 * inv(g45) * 1 = inv(g45)
      quad (2,0,3,5): g20 * g03 * g35 * g52
          g35: edge 3-5 is NOT in our edge set! Prism verticals are 03,14,25 only.
          Quad (2,0,3,5) uses edges 20, 03, 35, 52. There is NO edge 35.
          The third quad is (2,0,3,5)? Let's reorient.
          Faces of triangular prism:
            bottom (0,1,2)
            top (3,4,5)
            side (0,1,4,3): edges 01,14,43,30
            side (1,2,5,4): edges 12,25,54,41
            side (2,0,3,5) is WRONG.
            side (2,0,3,? ) adjacent vertices to 2 and 0 on top side are 5 and 3, but the verticals
            from 2 and 0 are 25 and 03, so the side face is (2,0,3,5): edges 20, 03, and then 3 to 5?
            Top edge between the images of 0 and 2.

          Images: vertex i top = i+3.
          Side face opposite edge 20 is vertices 2,0,3,5 i.e. edges: 2→0 (g20), 0→3 (g03), 3→5, 5→2.
          3→5 is a TOP edge. Top edges are 34 (3-4), 45 (4-5), 53 (5-3). So 3→5 = inv(g53) if 53 means 5→3,
          or we should define top edges as 34, 45, 53 so edge 3—5 is g53.
          5→2 = inv(g25).

          So hol(2,0,3,5) = g20 * g03 * g_{3→5} * g_{5→2}
            = g20 * 1 * inv(g53) * inv(g25)
            = g20 * inv(g53) * 1
            = g20 * inv(g53)

    This is computable. Count free assignments (g20, g34, g45, g53) such that all 5 holonomies in center.
    """
    n = len(mul)
    Z = center
    cnt = 0
    # also track whether top/bottom forced
    for g20 in range(n):
        for g34 in range(n):
            for g45 in range(n):
                for g53 in range(n):
                    h_bot = g20
                    h_top = mul[mul[g34][g45]][g53]
                    h_s0 = inv[g34]  # quad 0143
                    h_s1 = inv[g45]  # quad 1254
                    # hol 2035 = g20 * inv(g53)
                    h_s2 = mul[g20][inv[g53]]
                    hols = (h_bot, h_top, h_s0, h_s1, h_s2)
                    if all(h in Z for h in hols):
                        cnt += 1
    return {"prism_gauge_orbits_hol_in_center": cnt, "center_size": len(Z)}


def count_elements_power(mul, ident, exp: int) -> int:
    """|{g : g^exp = e}|"""
    n = len(mul)
    cnt = 0
    for i in range(n):
        x = ident
        for _ in range(exp):
            x = mul[x][i]
        if x == ident:
            cnt += 1
    return cnt


def doubling_cycle_lengths(n: int) -> list[int]:
    seen = [False] * n
    lengths = []
    for i in range(n):
        if seen[i]:
            continue
        L = 0
        j = i
        while not seen[j]:
            seen[j] = True
            L += 1
            j = (2 * j) % n
        lengths.append(L)
    return sorted(lengths)


def main() -> None:
    report = {"groups": {}, "scale_square_brute": {}, "tetra": {}, "prism": {}, "powers": {}}

    print("Building SL(2,p)...", flush=True)
    sl = {}
    for p in (3, 5, 7):
        elems, mul, inv, ident = sl2(p)
        sl[p] = (elems, mul, inv, ident)
        print(f"  SL2({p}) order {len(elems)}", flush=True)

    S3_mul, S3_inv, S3_id = group_table(S3)
    A4_mul, A4_inv, A4_id = group_table(A4)

    groups = {
        "S3": (S3_mul, S3_inv, S3_id),
        "A4": (A4_mul, A4_inv, A4_id),
        "Q8": (Q8_MUL, Q8_INV, Q8_ID),
        "SL2_3": (sl[3][1], sl[3][2], sl[3][3]),
        "SL2_5": (sl[5][1], sl[5][2], sl[5][3]),
        "SL2_7": (sl[7][1], sl[7][2], sl[7][3]),
    }

    # training brute scale-square: small groups, small n. Hold out A4 n>=9, SL2, larger n.
    train_scale = [("S3", n) for n in (1, 3, 5, 7)] + [("Q8", n) for n in (1, 3, 5)] + [("A4", n) for n in (1, 3)]

    for name, (mul, inv, ident) in groups.items():
        print(f"\n== {name} |G|={len(mul)} ==", flush=True)
        words = count_word_pairs(mul, inv)
        Z = center_indices(mul, inv, ident)
        words["center_size"] = len(Z)
        words["center_indices"] = Z
        # genus2 only for |G|<=24 (24^2=576 pair scan is inside count_genus2 which is |G|^2)
        if len(mul) <= 24:
            g2 = count_genus2(mul, inv, ident)
            words["genus2_comm_product_tuples"] = g2
            print(f"  genus2={[g2]}", flush=True)
        report["groups"][name] = words
        print(
            f"  comm_pairs={words['commuting_pairs']} klein={words['klein_pairs_aba_inv_b_eq_1']} "
            f"x2=1:{words['solutions_x2_eq_1']} Z={len(Z)} orders={words['order_histogram']}",
            flush=True,
        )
        if len(mul) <= 24:
            tet = tetra_central_orbits(mul, inv, ident, set(Z))
            report["tetra"][name] = tet
            print(f"  tetra {tet}", flush=True)
        if len(mul) <= 12:
            pr = prism_central(mul, inv, ident, set(Z))
            report["prism"][name] = pr
            print(f"  prism {pr}", flush=True)

        # power counts for exponents 1,2,3,7,15,31 — useful later, cheap
        report["powers"][name] = {}
        for exp in (1, 2, 3, 4, 6, 7, 8, 12, 15, 16, 24, 31, 48, 63):
            report["powers"][name][exp] = count_elements_power(mul, ident, exp)
        print(f"  power_counts {report['powers'][name]}", flush=True)

    print("\n== brute scale-square (training) ==", flush=True)
    for name, n in train_scale:
        mul, inv, ident = groups[name]
        if len(mul) ** n > 500_000:
            print(f"  skip {name} n={n}", flush=True)
            continue
        cyc = doubling_cycle_lengths(n)
        cnt = count_scale_square(mul, ident, n)
        report["scale_square_brute"][f"{name}|n={n}"] = {"count": cnt, "cycle_lengths": cyc}
        print(f"  {name:6} n={n:2} count={cnt} cycles={cyc}", flush=True)

    with open("lab_world2_report.json", "w") as f:
        json.dump(report, f, indent=2)
    print("\nWrote lab_world2_report.json")


if __name__ == "__main__":
    main()
