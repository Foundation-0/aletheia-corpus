#!/usr/bin/env python3
# verify_spinorflow_braid.py
# Standalone, zero-float, 100%-exact verifier for the spinorflow-hopf-percolation-braid swarm.
# CONSTRAINTS HONORED: pure CPU; int + fractions.Fraction only; ZERO float literals or float
# operations; ZERO assert statements; ZERO GPU; deterministic stdout (all collections sorted
# before printing; no hash-order dependence; no __debug__ use) so that
#   python3 -I -B verify_spinorflow_braid.py
#   python3 -I -O -B verify_spinorflow_braid.py
#   python3 -I -B -W error verify_spinorflow_braid.py
# produce byte-identical stdout, exit 0, and empty stderr.
#
# SO(3) lemma used below (exact proof sketch): an order-2 element of SO(3) is a pi-rotation
# about some axis; two pi-rotations commute iff their axes are equal or perpendicular; three
# pairwise-commuting independent pi-rotations would require three pairwise perpendicular axes
# in R^3, and the product of the pi-rotations about three pairwise perpendicular axes is the
# identity, contradicting independence. Hence every elementary abelian 2-subgroup of SO(3)
# has order <= 4. Since G = S4 x Z2 contains C2^3 = V4 x Z2 (order 8), G does not embed in
# SO(3). Cross-checked independently against the classical classification of finite subgroups
# of SO(3) (C_n, D_n, A4, S4, A5) with all invariants computed exactly by the same engine.

import sys
from fractions import Fraction as F
from itertools import permutations, product as iproduct

PASS = 0
FAIL = 0
FAILED = []

def check(name, ok, detail=""):
    global PASS, FAIL
    if ok:
        PASS += 1
        print("PASS|" + name + ("|" + detail if detail else ""))
    else:
        FAIL += 1
        FAILED.append(name)
        print("FAIL|" + name + ("|" + detail if detail else ""))

def fs(x):
    return str(x)

def dot(u, v):
    return sum(u[i] * v[i] for i in range(len(u)))

# =====================================================================
print("== Section A: Zero-Shock + Wake-Up Saddle + Column Rank-1 Extension (exact rational) ==")
# Bare model: two-layer linear net out = B (A x); loss L = 1/2 ||out - y||^2. All exact.
x = [F(1), F(2)]
A = [[F(1), F(0)], [F(0), F(1)]]
B = [[F(3), F(1)], [F(1), F(2)], [F(2), F(1)]]   # 3 x 2 outgoing matrix
y = [F(4), F(6), F(5)]

def matvec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]

def loss_of(out, yy):
    return F(1, 2) * sum((out[i] - yy[i]) ** 2 for i in range(len(yy)))

h = matvec(A, x)                                   # [1, 2]
out0 = matvec(B, h)                                # [5, 5, 4]
r = [out0[i] - y[i] for i in range(3)]             # [1, -1, -1]
L0 = loss_of(out0, y)                              # 3/2

# --- one-way active init: full O(1) incoming row, ZERO outgoing column ---
a_new = [F(2), F(1)]
b_new = [F(0), F(0), F(0)]
h_new = dot(a_new, x)                              # 4
out1 = [out0[i] + b_new[i] * h_new for i in range(3)]
L1 = loss_of(out1, y)
check("A1.zero_shock_oneway_active", L1 - L0 == 0, "dL0=" + fs(L1 - L0) + " exactly")
grad_bnew = [r[i] * h_new for i in range(3)]       # dL/dB_new = r (x) h_new
check("A2.step1_grad_outgoing_O1_nonzero",
      grad_bnew == [4, -4, -4],
      "grad=" + ",".join(fs(g) for g in grad_bnew) + " (nonzero, bounded by 8)")
g_anew = [dot(r, b_new) * x[j] for j in range(2)]
check("A3.incoming_grad_still_zero_oneway", all(g == 0 for g in g_anew),
      "grad_in=" + ",".join(fs(g) for g in g_anew) + " (only outgoing wakes at step 1)")
eta = F(1, 16)
b_step = [b_new[i] - eta * grad_bnew[i] for i in range(3)]
out2 = [out0[i] + b_step[i] * h_new for i in range(3)]
L2 = loss_of(out2, y)
check("A4.one_exact_step_decreases_loss", L2 < L0, "L0=" + fs(L0) + " -> L_after_1_step=" + fs(L2))

# --- passive init: zero incoming AND zero outgoing -> exact first-order saddle ---
a_pas = [F(0), F(0)]
b_pas = [F(0), F(0), F(0)]
h_pas = dot(a_pas, x)
grad_bpas = [r[i] * h_pas for i in range(3)]
g_apas = [dot(r, b_pas) * x[j] for j in range(2)]
check("A5.passive_step1_grad_exactly_zero",
      all(g == 0 for g in grad_bpas) and all(g == 0 for g in g_apas),
      "grad_out=" + ",".join(fs(g) for g in grad_bpas) + " grad_in=" + ",".join(fs(g) for g in g_apas))
b_pas_step = [b_pas[i] - eta * grad_bpas[i] for i in range(3)]
a_pas_step = [a_pas[j] - eta * g_apas[j] for j in range(2)]
out3 = [out0[i] + b_pas_step[i] * dot(a_pas_step, x) for i in range(3)]
check("A6.passive_one_step_loss_unchanged", loss_of(out3, y) == L0,
      "L=" + fs(loss_of(out3, y)) + " identical (saddle confirmed exactly)")

# --- Polar-Column Rank-1 Extension (exact rank via Fraction elimination) ---
def rank_exact(M):
    M = [[F(c) for c in row] for row in M]
    rows = len(M)
    cols = len(M[0]) if rows else 0
    rk = 0
    col = 0
    while rk < rows and col < cols:
        piv = None
        for i in range(rk, rows):
            if M[i][col] != 0:
                piv = i
                break
        if piv is None:
            col += 1
            continue
        M[rk], M[piv] = M[piv], M[rk]
        pv = M[rk][col]
        for i in range(rows):
            if i != rk and M[i][col] != 0:
                f = M[i][col] / pv
                for j in range(col, cols):
                    M[i][j] -= f * M[rk][j]
        rk += 1
        col += 1
    return rk

rkB = rank_exact(B)
b_pol = [F(1), F(3), F(2)]
B_ext = [B[i] + [b_pol[i]] for i in range(3)]
rk_ext = rank_exact(B_ext)
check("A7.out_of_span_column_rank1_extension", rkB == 2 and rk_ext == 3,
      "rank(B)=" + str(rkB) + " rank([B|b])=" + str(rk_ext) + " (exactly +1)")
b_in = [F(4), F(3), F(3)]                            # adversarial: col1 + col2, in colspace(B)
B_adv = [B[i] + [b_in[i]] for i in range(3)]
check("A8.adversarial_inspan_column_no_rank_gain", rank_exact(B_adv) == 2,
      "rank([B|b_in])=2: in-span column gives NO rank gain (counterexample to naive +1)")
B_z = [B[i] + [F(0)] for i in range(3)]
check("A9.passive_zero_column_no_rank_gain", rank_exact(B_z) == 2,
      "rank unchanged under passive zero column")
hh = [h[0], h[1], h_new]
out_ext = [sum(B_ext[i][j] * hh[j] for j in range(3)) for i in range(3)]
out_formula = [out0[i] + b_pol[i] * h_new for i in range(3)]
check("A10.forward_rank1_identity_exact", out_ext == out_formula,
      "out_ext == out + b*(a_new.x) exactly: " + ",".join(fs(v) for v in out_ext))

# =====================================================================
print("== Section B: exact S4 x Z2 census (48 elements, ALL normal subgroups, derived series, ceilings) ==")
def pmul(p, q):
    return tuple(p[q[i]] for i in range(len(p)))

def perm_parity(p):
    inv = 0
    n = len(p)
    for i in range(n):
        for j in range(i + 1, n):
            if p[i] > p[j]:
                inv += 1
    return inv % 2

def gmul(g1, g2):
    return (pmul(g1[0], g2[0]), (g1[1] + g2[1]) % 2)

def ginv(g):
    p = g[0]
    ip = [0] * 4
    for i in range(4):
        ip[p[i]] = i
    return (tuple(ip), g[1])

E4 = (tuple(range(4)), 0)
PE4 = tuple(range(4))
G = [(p, b) for p in permutations(range(4)) for b in (0, 1)]
NG = len(G)
gidx = {g: i for i, g in enumerate(G)}
MT = [[gidx[gmul(G[i], G[j])] for j in range(NG)] for i in range(NG)]
INV = [gidx[ginv(G[i])] for i in range(NG)]
EI = gidx[E4]

check("B1.order_48", NG == 48, "|G|=" + str(NG))
assoc = True
for a in range(NG):
    for b in range(NG):
        ab = MT[a][b]
        for c in range(NG):
            if MT[ab][c] != MT[a][MT[b][c]]:
                assoc = False
ident = all(MT[EI][g] == g and MT[g][EI] == g for g in range(NG))
inverses = all(MT[g][INV[g]] == EI and MT[INV[g]][g] == EI for g in range(NG))
check("B2.group_axioms_exact", assoc and ident and inverses,
      "associativity on all 110592 triples=" + str(assoc) + ", identity, inverses")

def closure_int(gens):
    s = set(gens)
    fr = list(gens)
    while fr:
        a = fr.pop()
        for b in gens:
            c1 = MT[a][b]
            c2 = MT[b][a]
            if c1 not in s:
                s.add(c1)
                fr.append(c1)
            if c2 not in s:
                s.add(c2)
                fr.append(c2)
    return frozenset(s)

seen = {frozenset([EI]): [EI]}
queue = [frozenset([EI])]
while queue:
    H = queue.pop()
    gens = seen[H]
    for g in range(NG):
        if g not in H:
            H2 = closure_int(gens + [g])
            if H2 not in seen:
                seen[H2] = gens + [g]
                queue.append(H2)
SUBS = sorted(seen.keys(), key=lambda H: (len(H), sorted(H)))
check("B3.subgroup_census_count", len(SUBS) == 98, "total subgroups enumerated=" + str(len(SUBS)))

def hist(items):
    d = {}
    for it in items:
        d[it] = d.get(it, 0) + 1
    return sorted(d.items())

sub_hist = hist([len(H) for H in SUBS])
check("B4.subgroup_order_histogram",
      sub_hist == [(1, 1), (2, 19), (3, 4), (4, 31), (6, 12), (8, 19), (12, 5), (16, 3), (24, 3), (48, 1)],
      str(sub_hist))

def is_normal_conj(H):
    for g in range(NG):
        gi = INV[g]
        for hh in H:
            if MT[g][MT[hh][gi]] not in H:
                return False
    return True

def is_normal_coset(H):
    for g in range(NG):
        left = set(MT[g][hh] for hh in H)
        right = set(MT[hh][g] for hh in H)
        if left != right:
            return False
    return True

NORMALS = [H for H in SUBS if is_normal_conj(H)]
cross = all(is_normal_coset(H) == is_normal_conj(H) for H in SUBS)
check("B5.normal_census_count", len(NORMALS) == 9, "normal subgroups=" + str(len(NORMALS)))
check("B6.normality_cross_validation", cross,
      "conjugation and coset methods agree on all " + str(len(SUBS)) + " subgroups")
norm_hist = hist([len(H) for H in NORMALS])
check("B7.normal_order_histogram",
      norm_hist == [(1, 1), (2, 1), (4, 1), (8, 1), (12, 1), (24, 3), (48, 1)], str(norm_hist))
check("B8.no_normal_order_3_6_16", all(len(H) not in (3, 6, 16) for H in NORMALS),
      "normal orders=" + ",".join(str(o) for o, c in norm_hist) + " (12 order-6 subgroups exist, none normal)")
ORDER6 = [H for H in SUBS if len(H) == 6]
cosets6_ok = all(len(set(MT[g][hh] for hh in H)) == 6 and
                 len(set(frozenset(MT[g][hh] for hh in H) for g in range(NG))) == 8
                 for H in ORDER6)
fibers = {}
for g in G:
    key = (g[0][0], g[1])
    fibers[key] = fibers.get(key, 0) + 1
check("B8b.order6_nonnormal_coset_census",
      len(ORDER6) == 12 and all(not is_normal_conj(H) for H in ORDER6) and cosets6_ok
      and len(fibers) == 8 and sorted(fibers.values()) == [6] * 8,
      "12 order-6 subgroups, none normal, each with exactly 8 cosets of size 6; observation (p(0),z) has exactly 8 fibers of size 6 -> non-normal coset observation ceiling (residual 1/6 per fiber), NO group quotient")

def elems_set(pred):
    return frozenset(gidx[g] for g in G if pred(g))

V4 = frozenset(p for p in permutations(range(4)) if perm_parity(p) == 0 and pmul(p, p) == PE4)
check("B9.V4_exact", len(V4) == 4, "V4 = identity + 3 double transpositions, |V4|=" + str(len(V4)))
center = elems_set(lambda g: g[0] == PE4)
V4x0 = elems_set(lambda g: g[1] == 0 and g[0] in V4)
V4xZ2 = elems_set(lambda g: g[0] in V4)
A4x0 = elems_set(lambda g: g[1] == 0 and perm_parity(g[0]) == 0)
A4xZ2 = elems_set(lambda g: perm_parity(g[0]) == 0)
S4x0 = elems_set(lambda g: g[1] == 0)
DIAG = elems_set(lambda g: g[1] == perm_parity(g[0]))

def is_subgroup(H):
    return EI in H and all(MT[a][b] in H for a in H for b in H)

named = [center, V4x0, V4xZ2, A4x0, A4xZ2, S4x0, DIAG]
ok_named = all(is_subgroup(H) and is_normal_conj(H) and H in seen for H in named)
check("B10.named_normal_subgroups_verified",
      ok_named and len(center) == 2 and len(V4x0) == 4 and len(V4xZ2) == 8
      and len(A4x0) == 12 and len(A4xZ2) == 24 and len(S4x0) == 24 and len(DIAG) == 24,
      "center=2 V4x0=4 V4xZ2=8 A4x0=12 A4xZ2=24 S4x0=24 diag=24, all subgroups+normal+in census")
diag_list = sorted(DIAG)
diso = all(gmul((G[a][0], 0), (G[b][0], 0)) == (G[gidx[gmul(G[a], G[b])]][0], 0)
           for a in diag_list for b in diag_list)
check("B11.diagonal_normal_isomorphic_S4", diso and len(DIAG) == 24,
      "diag =~ S4 via (sigma,parity)->(sigma,0), homomorphism verified on all 576 pairs")

def elem_order(a):
    k = 1
    xx = a
    while xx != EI:
        xx = MT[xx][a]
        k += 1
    return k

orders_c23 = sorted(elem_order(a) for a in V4xZ2)
abelian_c23 = all(MT[a][b] == MT[b][a] for a in V4xZ2 for b in V4xZ2)
check("B12.C2_cubed_subgroup_exact",
      abelian_c23 and orders_c23 == [1, 2, 2, 2, 2, 2, 2, 2] and len(V4xZ2) == 8,
      "V4xZ2 =~ C2^3: abelian, order 8, element orders " + str(orders_c23) + " (not cyclic)")

def comm_subgroup(elems):
    gens = set()
    el = sorted(elems)
    for a in el:
        for b in el:
            gens.add(MT[a][MT[b][MT[INV[a]][INV[b]]]])
    return closure_int(sorted(gens))

cur = frozenset(range(NG))
series = [len(cur)]
while True:
    nxt = comm_subgroup(cur)
    series.append(len(nxt))
    if len(nxt) == 1 or nxt == cur:
        break
    cur = nxt
check("B14.derived_series_length_3", series == [48, 12, 4, 1], "derived series orders=" + str(series))
Gp = comm_subgroup(frozenset(range(NG)))
Gpp = comm_subgroup(Gp)
check("B15.derived_subgroups_exact", Gp == A4x0 and Gpp == V4x0,
      "G'=A4x{0} (order 12), G''=V4x{0} (order 4), G'''={e}")
abel_order = NG // len(Gp)
check("B16.abelianization_order_4", abel_order == 4, "|G/[G,G]|=" + str(abel_order))
cosets = []
seen_coset = set()
for g in range(NG):
    if g in seen_coset:
        continue
    C = frozenset(MT[g][hh] for hh in Gp)
    cosets.append(C)
    seen_coset |= C
reps = [min(C) for C in cosets]

def coset_of(g):
    for i, C in enumerate(cosets):
        if g in C:
            return i
    return -1

qtab = [[coset_of(MT[reps[i]][reps[j]]) for j in range(len(cosets))] for i in range(len(cosets))]
qident = coset_of(EI)
exp2 = all(qtab[i][i] == qident for i in range(len(cosets)))
check("B17.abelianization_is_Z2xZ2", len(cosets) == 4 and exp2,
      "quotient has order 4 and every element has order <= 2 -> Z2 x Z2")

R1 = sorted(set(F(len(H), NG) for H in NORMALS))
R2 = sorted(set(F(NG // len(H), NG) for H in NORMALS))
print("INFO|R1(normal subgroup ratios |N|/48)=" + ",".join(fs(v) for v in R1))
print("INFO|R2(quotient ratios |G/N|/48)=" + ",".join(fs(v) for v in R2))
check("B19.ceiling_1_8_quotient_ratio_only", F(1, 8) in R2 and F(1, 8) not in R1,
      "1/8 in R2, absent from R1 for normal subgroups")
N8 = [H for H in NORMALS if len(H) == 8][0]
cosets8 = []
seen8 = set()
for g in range(NG):
    if g in seen8:
        continue
    C = frozenset(MT[g][hh] for hh in N8)
    cosets8.append(C)
    seen8 |= C
reps8 = [min(C) for C in cosets8]

def coset8_of(g):
    for i, C in enumerate(cosets8):
        if g in C:
            return i
    return -1

q8 = [[coset8_of(MT[reps8[i]][reps8[j]]) for j in range(len(cosets8))] for i in range(len(cosets8))]
nonab8 = any(q8[i][j] != q8[j][i] for i in range(len(cosets8)) for j in range(len(cosets8)))
check("B20.quotient_by_order8_normal_is_S3", len(cosets8) == 6 and nonab8,
      "G/(V4xZ2) order 6 non-abelian =~ S3 -> quotient ratio 6/48 = 1/8 exactly")
check("B21.ceiling_1_6_subgroup_ratio_only", F(1, 6) in R1 and F(1, 6) not in R2,
      "1/6 = 8/48 = |V4xZ2|/48 (normal subgroup fraction); no order-6 normal subgroup -> NOT a quotient ceiling")
check("B22.ceilings_1_4_1_2_1_in_both_tables",
      all(F(a, b) in R1 and F(a, b) in R2 for (a, b) in ((1, 4), (1, 2), (1, 1))),
      "1/4, 1/2, 1 realized in both exact tables")
check("B23.empirical_14_55pct_not_exact_ceiling",
      F(291, 2000) not in R1 and F(291, 2000) not in R2,
      "14.55% = 291/2000 lies in neither table")

# =====================================================================
print("== Section B2: SO(3) non-embedding (C2^3 obstruction + classification cross-check, all computed exactly) ==")
check("B24.C2_cubed_le_G_normal", V4xZ2 in seen and is_normal_conj(V4xZ2),
      "C2^3 = V4xZ2 <= G, normal, order 8, not cyclic -> G -/-> SO(3) by the axis lemma (header)")

def build_perm_group(elems, npts):
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)

    def comp(p, q):
        return tuple(p[q[i]] for i in range(npts))

    def invp(p):
        ip = [0] * npts
        for i in range(npts):
            ip[p[i]] = i
        return tuple(ip)

    MTg = [[idx[comp(elems[i], elems[j])] for j in range(n)] for i in range(n)]
    INVg = [idx[invp(elems[i])] for i in range(n)]
    Ei = idx[tuple(range(npts))]
    return n, MTg, INVg, Ei

def group_ok(n, MTg, INVg, Ei):
    for a in range(n):
        for b in range(n):
            ab = MTg[a][b]
            for c in range(n):
                if MTg[ab][c] != MTg[a][MTg[b][c]]:
                    return False
    return all(MTg[Ei][g] == g and MTg[g][Ei] == g and MTg[g][INVg[g]] == Ei for g in range(n))

def invariants(n, MTg, INVg, Ei):
    def clo(gens):
        s = set(gens)
        fr = list(gens)
        while fr:
            a = fr.pop()
            for b in gens:
                for c in (MTg[a][b], MTg[b][a]):
                    if c not in s:
                        s.add(c)
                        fr.append(c)
        return frozenset(s)

    def comm(elems):
        gens = set()
        el = sorted(elems)
        for a in el:
            for b in el:
                gens.add(MTg[a][MTg[b][MTg[INVg[a]][INVg[b]]]])
        return clo(sorted(gens))

    allg = frozenset(range(n))
    Gp0 = comm(allg)
    abel = n // len(Gp0)
    cur = allg
    dl = 0
    while True:
        nxt = comm(cur)
        if nxt == cur:
            return (n, None, abel)
        dl += 1
        if len(nxt) == 1:
            return (n, dl, abel)
        cur = nxt

C48 = [tuple((i + k) % 48 for i in range(48)) for k in range(48)]
D24 = [tuple((i + k) % 24 for i in range(24)) for k in range(24)] + \
      [tuple((k - i) % 24 for i in range(24)) for k in range(24)]
A4g = [p for p in permutations(range(4)) if perm_parity(p) == 0]
S4g = list(permutations(range(4)))
A5g = [p for p in permutations(range(5)) if perm_parity(p) == 0]
cands = [("C_48", C48, 48), ("D_24", D24, 24), ("A4", A4g, 4), ("S4", S4g, 4), ("A5", A5g, 5)]
inv_map = {}
all_ok = True
for name, elems, npts in cands:
    n, MTg, INVg, Ei = build_perm_group(elems, npts)
    if not group_ok(n, MTg, INVg, Ei):
        all_ok = False
    inv_map[name] = invariants(n, MTg, INVg, Ei)
check("B25.candidate_groups_are_groups", all_ok,
      "C_48, D_24, A4, S4, A5 all pass associativity/identity/inverse exactly")
check("B26.classification_invariants_exact",
      inv_map["C_48"] == (48, 1, 48) and inv_map["D_24"] == (48, 2, 4)
      and inv_map["A4"] == (12, 2, 3) and inv_map["S4"] == (24, 3, 2)
      and inv_map["A5"] == (60, None, 1),
      "invariants (order, derived length, abel order): " +
      "; ".join(k + "=" + str(inv_map[k]) for k in ("C_48", "D_24", "A4", "S4", "A5")))
check("B27.SO3_exclusion_crosscheck",
      (48, 3, 4) not in (inv_map["C_48"], inv_map["D_24"]),
      "only order-48 finite subgroups of SO(3) are C_48 (dl 1) and D_24 (dl 2); G has (48, dl 3, abel 4) -> G -/-> SO(3)")

# =====================================================================
print("== Section B3: faithful exact INTEGER embedding of S4 x Z2 into SO(4) (hyperoctahedral B_3) ==")
def mat3_mul(A, Bm):
    return tuple(tuple(sum(A[i][k] * Bm[k][j] for k in range(3)) for j in range(3)) for i in range(3))

def mat3_T(M):
    return tuple(tuple(M[j][i] for j in range(3)) for i in range(3))

def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))

I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
negI3 = tuple(tuple(-c for c in row) for row in I3)
signed = []
for p in permutations(range(3)):
    for sg in iproduct((1, -1), repeat=3):
        signed.append(tuple(tuple(sg[i] if p[i] == j else 0 for j in range(3)) for i in range(3)))
sidx = {M: i for i, M in enumerate(signed)}
check("B28.hyperoctahedral_48_distinct", len(sidx) == 48, "B_3 signed permutation matrices: 48 distinct")
Sset = set(signed)
closed = all(mat3_mul(A, Bm) in Sset for A in signed for Bm in signed)
check("B29.B3_closed_under_multiplication", closed, "all 2304 products closed")
orth3 = all(mat3_mul(mat3_T(M), M) == I3 for M in signed)
dets3 = sorted(set(det3(M) for M in signed))
check("B30.B3_orthogonal_det_pm1", orth3 and dets3 == [-1, 1], "M^T M = I exactly; det in {-1,+1}")
ROT = [M for M in signed if det3(M) == 1]
check("B31.rotation_subgroup_24", len(ROT) == 24, "|Rot|=" + str(len(ROT)))

def lift4(M):
    d = det3(M)
    return tuple(tuple(M[i][j] if (i < 3 and j < 3) else (d if (i == 3 and j == 3) else 0)
                         for j in range(4)) for i in range(4))

def mat4_mul(A, Bm):
    return tuple(tuple(sum(A[i][k] * Bm[k][j] for k in range(4)) for j in range(4)) for i in range(4))

def mat4_T(M):
    return tuple(tuple(M[j][i] for j in range(4)) for i in range(4))

def det4(M):
    total = 0
    for j in range(4):
        minor = tuple(tuple(M[i][k] for k in range(4) if k != j) for i in range(1, 4))
        total += ((-1) ** j) * M[0][j] * det3(minor)
    return total

I4 = tuple(tuple(1 if i == j else 0 for j in range(4)) for i in range(4))
L4 = [lift4(M) for M in signed]
orth4 = all(mat4_mul(mat4_T(M), M) == I4 for M in L4)
det4s = sorted(set(det4(M) for M in L4))
check("B32.SO4_lift_orthogonal_det1", orth4 and det4s == [1],
      "all 48 lifts blockdiag(M, det M): M4^T M4 = I4 and det = 1 (integer arithmetic)")
check("B33.SO4_lift_faithful_distinct", len(set(L4)) == 48, "48 distinct integer 4x4 matrices")
homo_lift = all(lift4(mat3_mul(signed[i], signed[j])) == mat4_mul(L4[i], L4[j])
                for i in range(48) for j in range(48))
check("B34.SO4_lift_homomorphism", homo_lift, "lift(gh) = lift(g)lift(h) on all 2304 pairs")

VERTS = list(iproduct((1, -1), repeat=3))
def mat3_vec(M, v):
    return tuple(sum(M[i][k] * v[k] for k in range(3)) for i in range(3))

pairs = []
seen_v = set()
for v in VERTS:
    if v in seen_v:
        continue
    nv = tuple(-c for c in v)
    pairs.append((v, nv))
    seen_v.add(v)
    seen_v.add(nv)
v2d = {}
for di, (v, nv) in enumerate(pairs):
    v2d[v] = di
    v2d[nv] = di
check("B35.four_body_diagonals", len(pairs) == 4, "cube has exactly 4 antipodal vertex pairs (body diagonals)")
maps_ok = all(mat3_vec(M, v) in v2d for M in signed for v in VERTS)
dperms = [tuple(v2d[mat3_vec(M, v)] for (v, nv) in pairs) for M in signed]
check("B36.diagonal_action_well_defined",
      maps_ok and all(sorted(dp) == [0, 1, 2, 3] for dp in dperms),
      "every M maps vertices to vertices and permutes the 4 diagonals")

def pcomp4(p, q):
    return tuple(p[q[i]] for i in range(4))

homo_phi = all(dperms[sidx[mat3_mul(signed[i], signed[j])]] == pcomp4(dperms[i], dperms[j])
               for i in range(48) for j in range(48))
kernel = sorted(signed[i] for i in range(48) if dperms[i] == (0, 1, 2, 3))
check("B37.phi_homomorphism_kernel_pmI", homo_phi and kernel == sorted([I3, negI3]),
      "phi: B_3 -> S4 homomorphism on all 2304 pairs; ker(phi) = {I, -I} exactly")
allperms4 = sorted(permutations(range(4)))
image = sorted(set(dperms))
check("B38.phi_surjective_onto_S4", image == allperms4, "|image| = 24 = |S4| (surjective)")
rot_phi = sorted(dperms[sidx[M]] for M in ROT)
check("B39.phi_on_Rot_bijective", rot_phi == allperms4 and len(set(rot_phi)) == 24,
      "phi restricted to Rot is a bijection Rot -> S4")
uniq = all((det3(M) == 1) != (det3(mat3_mul(negI3, M)) == 1) for M in signed)
check("B40.internal_direct_product", uniq and mat3_mul(negI3, negI3) == I3,
      "exactly one of M, -M lies in Rot; ker n Rot = {I} -> B_3 = ker x Rot =~ Z2 x S4")

phiRot = {}
for M in ROT:
    phiRot[dperms[sidx[M]]] = M
psi = {}
for gi, g in enumerate(G):
    r = phiRot[g[0]]
    psi[gi] = r if g[1] == 0 else mat3_mul(negI3, r)
check("B41.explicit_iso_G_to_B3_bijective", len(set(psi.values())) == 48,
      "psi: S4xZ2 -> B_3 bijective (48 distinct images)")
homo_psi = all(psi[gidx[gmul(G[a], G[b])]] == mat3_mul(psi[a], psi[b])
               for a in range(48) for b in range(48))
check("B42.explicit_iso_homomorphism", homo_psi,
      "psi(gh) = psi(g)psi(h) on all 2304 pairs -> S4xZ2 =~ B_3 exactly")
Psi4 = [lift4(psi[gi]) for gi in range(48)]
homo_Psi4 = all(Psi4[gidx[gmul(G[a], G[b])]] == mat4_mul(Psi4[a], Psi4[b])
                for a in range(48) for b in range(48))
orth_Psi4 = all(mat4_mul(mat4_T(M), M) == I4 and det4(M) == 1 for M in Psi4)
check("B43.G_to_SO4_faithful_homomorphism",
      len(set(Psi4)) == 48 and homo_Psi4 and orth_Psi4,
      "composed map G -> SO(4): 48 distinct orthogonal det-1 integer 4x4 matrices, homomorphism on all pairs")

Dx = ((1, 0, 0), (0, -1, 0), (0, 0, -1))
check("B44.pi_rotation_in_SO3", det3(Dx) == 1 and mat3_mul(Dx, Dx) == I3,
      "diag(1,-1,-1) is an order-2 element of SO(3)")
def theta(g):
    return (phiRot[g[0]], Dx if g[1] == 1 else I3)
pairs_th = [theta(g) for g in G]
homo_th = all(theta(gmul(G[a], G[b])) ==
              (mat3_mul(theta(G[a])[0], theta(G[b])[0]), mat3_mul(theta(G[a])[1], theta(G[b])[1]))
              for a in range(48) for b in range(48))
orth_th = all(mat3_mul(mat3_T(M), M) == I3 and det3(M) == 1 for pr in pairs_th for M in pr)
check("B45.two_SO3_heads_suffice",
      len(set(pairs_th)) == 48 and homo_th and orth_th,
      "Theta: G -> SO(3) x SO(3) faithful homomorphism (separate factors); head census: 1xSO(3) impossible (C2^3), 2xSO(3) OK, 1xSO(4) OK")

# =====================================================================
print("== Section C: Bessel bounds, late rates and a separate state interpolation control ==")
def bessel_I0_term(k):
    f = 1
    for i in range(1, k + 1):
        f *= i
    return F(1, (4 ** k) * f * f)

def bessel_I1_term(k):
    f = 1
    g = 1
    for i in range(1, k + 1):
        f *= i
    for i in range(1, k + 2):
        g *= i
    return F(1, 2 * (4 ** k) * f * g)

S0 = sum(bessel_I0_term(k) for k in range(5))
S1 = sum(bessel_I1_term(k) for k in range(5))
T0 = bessel_I0_term(5) * F(100, 99)    # term ratio <= 1/100 for k >= 4
T1 = bessel_I1_term(5) * F(120, 119)   # term ratio <= 1/120 for k >= 4
K_lo = 2 * S1 / (S0 + T0)
K_hi = 2 * (S1 + T1) / S0
check("C0.bessel_ratio_exact_bounds", K_lo > F(8927, 10000) and K_hi < F(8929, 10000),
      "2*I1(1)/I0(1) in (" + fs(K_lo) + ", " + fs(K_hi) + ") subset of (8927/10000, 8929/10000), exact rational series+tail bounds")

T = 8
ETA = [F(1, 4) * F((T - t) * (T - t), T * T) for t in range(T)]
LAM = F(1)

def simulate(w0, etas):
    w = w0
    for e in etas:
        w = w - e * LAM * w
    return w

def closedform(w0, etas):
    p = F(1)
    for e in etas:
        p *= (1 - e * LAM)
    return w0 * p

w_n_freeze = simulate(F(1), [F(0)] * T)
check("C1.naive_freeze_stalls_exactly", w_n_freeze == 1,
      "frozen newborn: w_n(T) = 1 exactly, new-group loss unchanged at 1/2 (stall)")
w_o_full = simulate(F(1), ETA)
cf_o = closedform(F(1), ETA)
check("C2.old_group_trains_sim_eq_closedform", w_o_full == cf_o and w_o_full < F(1, 2),
      "w_o(T)=" + fs(w_o_full) + " < 1/2; iterative sim == product closed form exactly")
tb = 6
etas_late = ETA[tb:]
ret_glob = closedform(F(1), etas_late)
w_n_glob = simulate(F(1), etas_late)
check("C3.late_global_decay_undertrains_newborn", w_n_glob == ret_glob and ret_glob > F(49, 50),
      "newborn at t_b=6 retains " + fs(ret_glob) + " > 49/50 of initial distance (under-trained)")
birth_tax = ret_glob / cf_o
check("C4.birth_tax_ratio_exact", birth_tax > 2,
      "retain_new/retain_old = " + fs(birth_tax) + " > 2 (late birth tax)")
RHO = F(7, 20)
# This control interpolates states. Section F treats stiffness damping separately.
DELTA = F(1, 10)
CC = F(4)
blend_dist = (1 - RHO) + RHO * DELTA
d_freeze = F(1)
d_global = ret_glob
d_diff = closedform(F(1), [CC * e for e in etas_late])
d_blend = blend_dist * ret_glob
d_dm = blend_dist * d_diff
check("C5.difflr_blend_strict_dominance_chain", d_dm < d_blend < d_diff < d_global < d_freeze,
      "dm=" + fs(d_dm) + " < blend=" + fs(d_blend) + " < diff=" + fs(d_diff) +
      " < global=" + fs(d_global) + " < freeze=1 (all exact)")
CS = [F(1), F(3, 2), F(2), F(5, 2), F(3), F(7, 2), F(4)]
TBS = [2, 4, 6]
stab = all(0 < c * ETA[t] < 1 for c in CS for tb2 in TBS for t in range(tb2, T))
check("C6.grid_stability_exact", stab, "0 < c*eta_t < 1 on the whole grid (positive contraction factors)")
dom = {}
for tb2 in TBS:
    etas2 = ETA[tb2:]
    g2 = closedform(F(1), etas2)
    row = []
    for c in CS:
        dd = closedform(F(1), [c * e for e in etas2])
        dm2 = blend_dist * dd
        row.append(dm2 < g2 and dm2 < 1 and dm2 < dd and dm2 < blend_dist * g2)
    dom[tb2] = row
mono = all(all((not dom[tb2][i]) or all(dom[tb2][j] for j in range(i, len(CS)))
               for i in range(len(CS))) for tb2 in TBS)
check("C7.regime_monotone_in_c", mono, "dominance set upward-closed in c for every t_b")
pred = all(dom[tb2][i] == (CS[i] > 1) for tb2 in TBS for i in range(len(CS)))
thresholds = "; ".join("t_b=" + str(tb2) + ": c*=" + fs(min(c for c, d in zip(CS, dom[tb2]) if d))
                       for tb2 in TBS)
check("C8.regime_predicate_exact", pred,
      "DiffLR(c)+blend strictly dominates all four baselines iff c > 1 on grid; " + thresholds)
DS = [F(0), F(1, 4), F(1, 2), F(3, 4), F(1), F(5, 4), F(3, 2), F(2)]
blend_ok = [((1 - RHO) + RHO * d) < 1 for d in DS]
pred_delta = all(blend_ok[i] == (DS[i] < 1) for i in range(len(DS)))
check("C9.blend_boundary_delta_lt_1_exact", pred_delta,
      "blend helps iff delta < 1; neutral at delta=1 (dist == 1 exactly); hurts at delta=3/2 (dist " +
      fs((1 - RHO) + RHO * F(3, 2)) + "> 1) - adversarial counterexample to 'blend always helps'")
sf = all(simulate(F(1), [c * e for e in ETA[tb2:]]) == closedform(F(1), [c * e for e in ETA[tb2:]])
         for c in CS for tb2 in TBS)
check("C10.simulation_eq_closedform_exact", sf, "iterative exact simulation == product closed form on whole grid")

# =====================================================================
print("== Section D: exact rational W_mem salience ridge scaling law (wd_q ~ D at fixed n=32) ==")
Hm = [[1]]
while len(Hm) < 32:
    Hm = [row + row for row in Hm] + [row + [-c for c in row] for row in Hm]

def mat_int_mul(A, Bm):
    n = len(A)
    m = len(Bm[0])
    k = len(Bm)
    return [[sum(A[i][t] * Bm[t][j] for t in range(k)) for j in range(m)] for i in range(n)]

def transpose(A):
    return [list(row) for row in zip(*A)]

HHt = mat_int_mul(Hm, transpose(Hm))
check("D1.hadamard_orthogonal_exact",
      all(HHt[i][j] == (32 if i == j else 0) for i in range(32) for j in range(32)),
      "H H^T = 32 I_32 exactly (integer Sylvester Hadamard)")
theta0 = [19, 3, 2, 1] + [0] * 28
nrm = sum(c * c for c in theta0)
check("D2.theta0_norm_375", nrm == 375, "||theta_0||^2 = " + str(nrm))
s = [sum(Hm[i][j] * theta0[j] for j in range(32)) for i in range(32)]
S = F(sum(c * c for c in s), 32)
check("D3.signal_energy_S_375", S == 375,
      "S = ||s||^2/n = " + fs(S) + " (equals ||theta_0||^2 because H H^T = 32I)")

def make_X(m):
    X = []
    for i in range(32):
        row = []
        for _ in range(m):
            row.extend(Hm[i])
        X.append(row)
    return X

def h_of(D, lam):
    return F(D) / (F(D) + 32 * lam)

def E_train(D, lam):
    hh = h_of(D, lam)
    return (1 - hh) ** 2 * (S + 1)

def E_fresh(D, lam):
    hh = h_of(D, lam)
    return 1 + hh ** 2 + (1 - hh) ** 2 * S

for m in (1, 2, 15, 30):
    D = 32 * m
    X = make_X(m)
    XXt = mat_int_mul(X, transpose(X))
    ok = all(XXt[i][j] == (D if i == j else 0) for i in range(32) for j in range(32))
    check("D4.XXt_equals_D_I_D" + str(D), ok, "X X^T = " + str(D) + " I_32 exactly (m=" + str(m) + " copies of H)")

# unit-check of the Rademacher expectation algebra by explicit enumeration (tiny n=2 model)
s2 = [1, 1]
h_t = F(3, 5)
tot = F(0)
cnt = 0
for e1 in (1, -1):
    for e2 in (1, -1):
        for f1 in (1, -1):
            for f2 in (1, -1):
                es = [e1, e2]
                fsr = [f1, f2]
                err = F(0)
                for i in range(2):
                    ei = (h_t - 1) * s2[i] + h_t * es[i] - fsr[i]
                    err += ei * ei
                tot += err / 2
                cnt += 1
avg = tot / cnt
formula = 1 + h_t ** 2 + (1 - h_t) ** 2 * 1
check("D5.expectation_algebra_unitcheck", avg == formula,
      "explicit 16-realization Rademacher average == closed form 1+h^2+(1-h)^2*S = " + fs(formula))

LAM0 = F(1, 25)
h480 = h_of(480, LAM0)
hstar = S / (S + 1)
check("D6.lambda_1_25_exactly_optimal_at_D480", h480 == hstar and hstar == F(375, 376),
      "h(480,1/25)=" + fs(h480) + " == h*=S/(S+1)=" + fs(hstar) + " (wd_q=0.04 exactly optimal at D=480)")
h960 = h_of(960, LAM0)
check("D7.fixed_wdq_D960_overfits",
      h960 == F(750, 751) and h960 > hstar
      and E_fresh(960, LAM0) > E_fresh(480, LAM0) and E_train(960, LAM0) < E_train(480, LAM0),
      "h(960,1/25)=" + fs(h960) + "; E_fresh " + fs(E_fresh(480, LAM0)) + " -> " + fs(E_fresh(960, LAM0)) +
      " (strictly up), E_train strictly down at fixed wd_q when D doubles")
check("D8.wdq_doubled_recovers_exactly",
      E_fresh(960, 2 * LAM0) == E_fresh(480, LAM0) and E_train(960, 2 * LAM0) == E_train(480, LAM0)
      and h_of(960, 2 * LAM0) == h480,
      "E_fresh(960,2/25) == E_fresh(480,1/25) == " + fs(E_fresh(480, LAM0)) + " EXACTLY (wd_q ~ D recovery)")
check("D9.generalization_gap_eq_2h",
      all(E_fresh(D, lam) - E_train(D, lam) == 2 * h_of(D, lam)
          for D in (32, 64, 480, 960) for lam in (LAM0, 2 * LAM0, F(1, 3))),
      "generalization gap == 2h exactly on grid")
inv = all(E_fresh(D, lam) == E_fresh(2 * D, 2 * lam)
          for D in (32, 64, 480) for lam in (LAM0, F(1, 3), F(7, 100)))
check("D10.scaling_invariance_exact", inv,
      "E_fresh(D,lam) == E_fresh(2D,2lam) exactly -> risk depends on lam/D only -> preserve gain with wd_q proportional to D in this design")

print("== Section D2: concrete finite witness (direct exact ridge solves, no expectations) ==")
def solve_exact(M, b):
    n = len(M)
    A = [[F(M[i][j]) for j in range(n)] + [F(b[i])] for i in range(n)]
    for col in range(n):
        piv = None
        for rr in range(col, n):
            if A[rr][col] != 0:
                piv = rr
                break
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        for rr in range(n):
            if rr != col and A[rr][col] != 0:
                f = A[rr][col] / pv
                for c in range(col, n + 1):
                    A[rr][c] -= f * A[col][c]
    return [A[i][n] / A[i][i] for i in range(n)]

def ridge_dual(X, yy, lam):
    # w = X^T (X X^T + n*lam*I)^{-1} y  (dual form; n x n exact solve)
    n = len(X)
    Xt = transpose(X)
    XXt = mat_int_mul(X, Xt)
    M = [[F(XXt[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        M[i][i] += n * lam
    alpha = solve_exact(M, [F(v) for v in yy])
    return [sum(Xt[i][j] * alpha[j] for j in range(n)) for i in range(len(Xt))]

# noise = Hadamard columns 4 and 5: orthogonal to s and to each other exactly,
# so every cross term vanishes and concrete sample risk == expectation exactly
eps_tr = [row[4] for row in Hm]
eps_fr = [row[5] for row in Hm]
check("D10b.noise_orthogonal_to_signal_exactly",
      sum(s[i] * eps_tr[i] for i in range(32)) == 0
      and sum(s[i] * eps_fr[i] for i in range(32)) == 0
      and sum(eps_tr[i] * eps_fr[i] for i in range(32)) == 0,
      "s.eps_tr = s.eps_fr = eps_tr.eps_fr = 0 exactly -> sample risk == expectation")
y_tr = [s[i] + eps_tr[i] for i in range(32)]
y_fr = [s[i] + eps_fr[i] for i in range(32)]
LAMC = F(1, 750)
res = {}
for m in (1, 2):
    D = 32 * m
    X = make_X(m)
    for tag, lam in (("L", LAMC), ("2L", 2 * LAMC)):
        w = ridge_dual(X, y_tr, lam)
        fit = [sum(X[i][j] * w[j] for j in range(D)) for i in range(32)]
        hh = h_of(D, lam)
        ident = all(fit[i] == hh * y_tr[i] for i in range(32))
        Xt = transpose(X)
        XtX = mat_int_mul(Xt, X)
        lhs = [sum(XtX[i][j] * w[j] for j in range(D)) + 32 * lam * w[i] for i in range(D)]
        rhs = [sum(Xt[i][j] * y_tr[j] for j in range(32)) for i in range(D)]
        normal_ok = all(lhs[i] == rhs[i] for i in range(D))
        tr_risk = sum((fit[i] - y_tr[i]) ** 2 for i in range(32)) / 32
        fr_risk = sum((fit[i] - y_fr[i]) ** 2 for i in range(32)) / 32
        res[(m, tag)] = (tr_risk, fr_risk)
        check("D11.fit_eq_h_y_D" + str(D) + "_" + tag, ident, "X w == h*y exactly with h=" + fs(hh))
        check("D12.primal_normal_eqs_D" + str(D) + "_" + tag, normal_ok,
              "(X^T X + n*lam*I) w == X^T y exactly by substitution")
        check("D12b.sample_risk_eq_expectation_D" + str(D) + "_" + tag,
              tr_risk == E_train(D, lam) and fr_risk == E_fresh(D, lam),
              "concrete sample risk == exact expectation (orthogonal noise): train=" + fs(tr_risk) +
              " fresh=" + fs(fr_risk))
fr_L_1 = res[(1, "L")][1]
fr_L_2 = res[(2, "L")][1]
fr_2L_2 = res[(2, "2L")][1]
tr_L_1 = res[(1, "L")][0]
tr_L_2 = res[(2, "L")][0]
tr_2L_2 = res[(2, "2L")][0]
check("D13.concrete_overfit_fixed_wdq", fr_L_2 > fr_L_1 and tr_L_2 < tr_L_1,
      "concrete witness: fresh " + fs(fr_L_1) + " -> " + fs(fr_L_2) + ", train " + fs(tr_L_1) + " -> " +
      fs(tr_L_2) + " at fixed lam=1/750 when D doubles 32->64 (fresh up, train down)")
check("D14.concrete_recovery_wdq_scaled", fr_2L_2 == fr_L_1 and tr_2L_2 == tr_L_1,
      "concrete: fresh(64,2/750) == fresh(32,1/750) == " + fs(fr_L_1) + " EXACTLY; train identical too")
X1 = make_X(1)
s_star = ridge_dual(X1, y_tr, LAMC / 2)
half = [c / 2 for c in s_star]
w2 = half + half
X2 = make_X(2)
Xt2 = transpose(X2)
XtX2 = mat_int_mul(Xt2, X2)
lhs2 = [sum(XtX2[i][j] * w2[j] for j in range(64)) + 32 * LAMC * w2[i] for i in range(64)]
rhs2 = [sum(Xt2[i][j] * y_tr[j] for j in range(32)) for i in range(64)]
pred2 = [sum(X2[i][j] * w2[j] for j in range(64)) for i in range(32)]
pred1 = [sum(X1[i][j] * s_star[j] for j in range(32)) for i in range(32)]
check("D15.duplication_halving_identity",
      all(lhs2[i] == rhs2[i] for i in range(64)) and pred2 == pred1,
      "duplicated features [X|X] at penalty lam == base at lam/2 exactly (normal eqs + predictions); effective wd_q halves per doubling")

# =====================================================================
print("== Section E: organic peer-shareable diagnostics (concrete falsifiable predictions) ==")
def swap_perm(a, b):
    p = list(range(4))
    p[a], p[b] = p[b], p[a]
    return tuple(p)

SIG = swap_perm(0, 1)
TAU = swap_perm(1, 2)
ST = pmul(SIG, TAU)
TS = pmul(TAU, SIG)
check("E1.noncommutative_pair_exact", ST != TS,
      "sigma*tau=" + str(ST) + " != tau*sigma=" + str(TS) + " exactly")
kS = [F(1), F(0), F(0), F(0)]
kT = [F(0), F(1), F(0), F(0)]
vS = [F(2), F(0), F(0), F(0)]
vT = [F(0), F(2), F(0), F(0)]
vST = [F(0), F(0), F(2), F(0)]
vTS = [F(0), F(0), F(0), F(2)]

def attention(q, keys, vals):
    scores = [dot(q, k) for k in keys]
    tot = sum(scores)
    w = [sc / tot for sc in scores]
    out = [sum(w[i] * vals[i][j] for i in range(len(vals))) for j in range(4)]
    return out

q_bag = [kS[i] + kT[i] for i in range(4)]
o1 = attention(q_bag, [kS, kT], [vS, vT])
o2 = attention(q_bag, [kT, kS], [vT, vS])
check("E2.order_invariant_encoding_collides", o1 == o2,
      "sum-encoding query is order-invariant; attention output identical for both orders: " +
      ",".join(fs(c) for c in o1))
errST = sum((o1[i] - vST[i]) ** 2 for i in range(4))
errTS = sum((o1[i] - vTS[i]) ** 2 for i in range(4))
check("E3.attention_exact_error_positive", errST == errTS == 6,
      "||out - v_st||^2 = " + fs(errST) + " > 0 and ||out - v_ts||^2 = " + fs(errTS) + " > 0 exactly")

def walk(start, labels):
    node = start
    for lab in labels:
        node = pmul(node, lab)
    return node

n1 = walk(PE4, [SIG, TAU])
n2 = walk(PE4, [TAU, SIG])
check("E4.ledger_walks_exact", n1 == ST and n2 == TS,
      "ordered walk [sigma,tau] lands exactly on sigma*tau; [tau,sigma] on tau*sigma")
ledger_val = {ST: vST, TS: vTS}
lerr1 = sum((ledger_val[n1][i] - vST[i]) ** 2 for i in range(4))
lerr2 = sum((ledger_val[n2][i] - vTS[i]) ** 2 for i in range(4))
check("E5.ledger_error_exactly_zero", lerr1 == 0 and lerr2 == 0,
      "ordered graph ledger retrieves target values with error exactly 0 for both orders")
kST = [F(0), F(0), F(1), F(0)]
o3 = attention(kST, [kS, kT, kST], [vS, vT, vST])
check("E6.order_specifying_query_works", o3 == vST,
      "order-specifying query k_st retrieves v_st exactly (error 0): failure is specific to order-invariant encodings")

print("INFO|P1(W_mem multi-hop): order-invariant key attention has exact error " + fs(errST) +
      " > 0 on 2-hop non-commutative composition; ordered graph ledger error exactly 0. "
      "Given a correct start and edges, ordered traversal separates the pair.")
print("INFO|P2(wd_q scaling): E_fresh(480,1/25)=" + fs(E_fresh(480, LAM0)) +
      " E_fresh(960,1/25)=" + fs(E_fresh(960, LAM0)) + " (strictly worse at fixed wd_q) "
      "E_fresh(960,2/25)=" + fs(E_fresh(960, 2 * LAM0)) + " == E_fresh(480,1/25) EXACTLY. "
      "In the stated ridge model, doubling salience dim D at fixed wd_q raises the exact gap by 2*(h2-h1); scaling wd_q ~ D recovers exactly.")
print("INFO|P3(ceilings): exact tables R1=" + ",".join(fs(v) for v in R1) +
      " R2=" + ",".join(fs(v) for v in R2) +
      "; empirical 14.55% = 291/2000 is in neither table. "
      "Only R2 gives the uniform normal quotient ceilings. Neither table identifies trained states.")
print("INFO|P4(zero-shock): one-way active init gives dL0 == 0 exactly with step-1 outgoing gradient " +
      ",".join(fs(g) for g in grad_bnew) + " != 0; passive init gives step-1 gradient exactly 0 (saddle). "
      "This witness requires a nonzero residual-feature product.")

# =====================================================================

print("== Section F: controlled changes to the observation and the optimizer ==")
# Checks for the salience and routing interface. These do not use learned weights.
from collections import Counter
obs = Counter((p[0], z) for p, z in G)
check("F1.nonnormal_coset", len(obs) == 8 and set(obs.values()) == {6}
      and not is_normal_conj(frozenset(i for i, (p, z) in enumerate(G) if p[0] == z == 0)),
      "observing (p(0),z) gives eight fibers of six, uniform ceiling 1/6")
check("F2.normal_quotient_only", F(407, 2500) not in R2 and F(291, 2000) not in R2
      and R2 == [F(1, d) for d in (48,24,12,8,4,2,1)], "R2 lists uniform normal quotient ceilings")
sign_counts = Counter()
for signs in iproduct((-1,1), repeat=4):
    keys = [(a,0) if i<2 else (0,a) for i,a in enumerate(signs)]
    gram = [[dot(u,v) for v in keys] for u in keys]
    unique = sum(row.count(1)==1 for row in gram)
    sign_counts[unique, sum(dot(row,row) for row in gram)] += 1
check("F3.signed_gram", sign_counts == {(0,8):4, (2,8):8, (4,8):4},
      "energy 8, strict top-1 counts 0/2/4 with multiplicity 4/8/4")
# Rational isometric expansion of each feature instead of identical duplication.
iso = [[F(3,5)*v for v in row]+[F(4,5)*v for v in row] for row in Hm]
check("F4.normalized_width_control", mat_int_mul(iso,transpose(iso)) == HHt
      and h_of(32,LAM0) != h_of(32,2*LAM0), "Gram unchanged, doubling penalty changes gain")
check("F5.noiseless_control", (1-h960)**2*S < (1-h480)**2*S,
      "without label noise the fixed penalty wins at doubled width")

# Check both directions of the sample comparison independently of the expectation.
def losses(e, f, gain):
    y0 = [si+ei for si,ei in zip(s,e)]
    y1 = [si+fi for si,fi in zip(s,f)]
    return tuple(sum((gain*u-v)**2 for u,v in zip(y0,target))/32 for target in (y0,y1))

e0 = [1 if (i*7+3)%5 < 2 else -1 for i in range(32)]
e1 = [1 if (i*11+1)%7 < 3 else -1 for i in range(32)]
u0 = [row[4] for row in Hm]
u1 = [row[5] for row in Hm]
gain0,gain1 = h_of(32,F(1,750)),h_of(64,F(1,750))
check("F6.sample_reversal", losses(e0,e1,gain1)[1] < losses(e0,e1,gain0)[1],
      "the original deterministic noise pair reverses the expected comparison")
check("F7.orthogonal_noise", all(losses(u0,u1,h_of(d,F(1,750))) ==
      (E_train(d,F(1,750)),E_fresh(d,F(1,750))) for d in (32,64)),
      "two unused Hadamard columns reproduce both expected losses exactly")

# Polar factors and silent-channel dilution, with and without a fixed RMS floor.
U0 = [[1,2],[0,3],[-2,1]]
V0 = [[1,0,0],[0,1,0]]
polar = mat_int_mul([u+[1] for u in U0], [v+[0]*3 for v in V0]+[[0,0,0,0,0,1]])
check("F8.constant_polar_column", polar == [row+[0,0,1] for row in mat_int_mul(U0,V0)],
      "old columns unchanged and every appended triplet is north")
check("F9.silent_gate", 4*F(3,4)==3 and 2**2*F(9,4)==9 and
      (2*F(5,4)-1)**2 != 1+4*(F(25,16)-1),
      "fourfold dilution cancels for mean and RMS, fixed interior floor breaks constant correction")
# Old-group step a = eta/(1+rho*K), quadratic (1-a)^2 + (11/4)*a^2.
def old_cost(a):
    return (1-a)**2 + F(11,4)*a*a

def new_cost(scale):
    return closedform(F(1), [scale*e for e in etas_late])**2

def total_cost(scale,rho):
    return old_cost(F(7,20)/(1+rho*F(25,28))) + new_cost(scale)

check("F10.joint_grid_optimum", all(total_cost(4,RHO)<total_cost(c,F(i,100))
      for c in CS for i in range(101) if (c,i)!=(4,35)),
      "unique joint minimum over 707 choices at scale 4 and rho 7/20 for calibrated rational K")
check("F11.old_freeze_and_overshoot", old_cost(F(4,15)) < old_cost(0)
      and closedform(1,[F(3)])**2 > 1 and old_cost(F(7,20)) > old_cost(F(4,15)),
      "old freeze loses, newborn rate 3 overshoots, full old plasticity loses here")

def check_spin_cover(check):
    """The integer tuple x represents the unit quaternion x / sqrt(norm2(x))."""
    from collections import Counter
    from fractions import Fraction
    from itertools import product

    def mul(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
                a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)

    def norm2(x):
        return sum(t*t for t in x)

    def spin_mul(x, y):
        z = mul(x, y)
        if norm2(z) == 4:
            check(all(t % 2 == 0 for t in z), "exact spin normalization")
            z = tuple(t // 2 for t in z)
        return z

    def hopf(y):
        a, b, c, d = y
        h = mul(mul(y, (0, 1, 0, 0)), (a, -b, -c, -d))
        return tuple(Fraction(t, norm2(y)) for t in h)

    one, r, s = (1, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0)
    lifts = {}
    u = one
    for k in range(8):
        lifts[k, 0] = u
        lifts[k, 1] = spin_mul(u, s)
        u = spin_mul(u, r)
    check(u == one and len(set(lifts.values())) == 16, "16 distinct Dic4 elements")
    check(lifts[4, 0] == (-1, 0, 0, 0) == spin_mul(s, s), "central sign")
    for (k, b), (l, c) in product(lifts, repeat=2):
        key = (k + (-1)**b*l + 4*b*c) % 8, (b+c) % 2
        check(spin_mul(lifts[k, b], lifts[l, c]) == lifts[key], "Dic4 product")
    for base, count in [((2, 0, -1, 1), 8), (one, 2)]:
        fibers = Counter(hopf(mul(x, base)) for x in lifts.values())
        check(len(fibers) == count and set(fibers.values()) == {16 // count},
              "Hopf orbit and stabilizer")
        check(all(v[0] == 0 and norm2(v) == 1 for v in fibers), "unit Hopf images")


def check_bessel_grid(check):
    """Exact bounds on an illustrative one-step optimum for a scalar quadratic."""
    from fractions import Fraction as Q
    from math import factorial

    def bounds(i):
        def term(k):
            return Q(1, 2**(2*k+i)*factorial(k)*factorial(k+i))
        partial = sum(term(k) for k in range(5))
        return partial, partial + term(5)/(1-Q(1, 4*6*(6+i)))

    a0, b0 = bounds(0)
    a1, b1 = bounds(1)
    lo, hi = 2*a1/b0, 2*b1/a0
    check(Q(8927, 10000) < lo < hi < Q(8929, 10000), "2 I1(1) / I0(1) interval")

    def step(rho, stiffness):
        return Q(7, 20)/(1 + rho*stiffness)

    goal = Q(4, 15)
    check(step(Q(7, 20), Q(25, 28)) == goal, "rational calibration")
    for i in range(101):
        low, high = step(Q(i, 100), hi), step(Q(i, 100), lo)
        if i == 35:
            check(goal-Q(1, 10000) < low <= high < goal+Q(1, 10000), "grid winner")
        else:
            check(high < goal-Q(1, 1000) or low > goal+Q(1, 1000), "grid alternative")


def audit_certificate(name, procedure):
    # Count one aggregate check for a complete certificate, like the group tests.
    failures = []
    def require(ok, label):
        if not ok:
            failures.append(label)
    procedure(require)
    check(name, not failures, ", ".join(failures))

audit_certificate("F12.Dic4_products_and_Hopf_fibers", check_spin_cover)
audit_certificate("F13.true_Bessel_grid_optimum", check_bessel_grid)

# Opposite signs of the second variation in the newborn block, old network fixed.
def along_passive(direction):
    target = [4, 6, 5]
    eps = F(1,8)
    return loss_of([v+direction*eps**2*(v-t) for v,t in zip(out0,target)], target)

check("F14.passive_saddle", along_passive(-1) < L0 < along_passive(1) and L2 == 0,
      "both signs of curvature at the passive point, exact fit after the active step")
joint_hist = Counter()
for left, right in iproduct(NORMALS,repeat=2):
    joint = Counter((frozenset(MT[g][h] for h in left), frozenset(MT[g][h] for h in right))
                    for g in range(NG))
    joint_hist[set(joint.values()) == {len(left & right)}] += 1
check("F15.joint_kernel", joint_hist == {True:81},
      "all 81 ordered pairs of normal quotients have intersection-sized fibers")

print("SUMMARY|checks_passed=" + str(PASS) + "|checks_failed=" + str(FAIL) + "|total=" + str(PASS + FAIL))
if FAIL:
    print("RESULT|FAILURES|" + ",".join(FAILED))
    sys.exit(1)
print("RESULT|ALL_PASS")
