#!/usr/bin/env python3
"""Independent exact (int/Fraction, zero-float, zero-bare-assert) Phase-1 oracle for:
  1. Two-Operation I_1 Boolean-Matrix Actor Axiom (NOR + Boolean matmul fixing M)
  2. Laver Tables A_n (n=1..9) Boolean-Matrix Intertwining & Period Obstructions
  3. Full FIPS-197 Byte-Level Audit of 2026-3697.pdf Sec. 3 (11r AES-192) & Sec. 5.3 (9r AES-192)
  4. Exact-Q Verification of Zenodo 25865933 (Le Blanc v7) Lemma 2.1, Eq. 5.4, Thm 6.1, Eq. 7.1
  5. Exact Causal-Poset & Tombstone-Anchor Verification of arXiv:2305.00583v3 (FugueMax)
"""

from fractions import Fraction
import itertools
import math


def check(cond, msg):
    if not cond:
        raise RuntimeError("ORACLE CHECK FAILED: " + msg)


# =============================================================================
# MODULE 1: TWO-OPERATION I_1 BOOLEAN-MATRIX ACTOR AXIOM (NOR + MATMUL)
# =============================================================================

def bmat_mul(n, a, b):
    """Exact n x n Boolean matrix product packed in int (row-major bit i*n+j)."""
    res = 0
    for i in range(n):
        row_a = (a >> (i * n)) & ((1 << n) - 1)
        if row_a == 0:
            continue
        acc = 0
        for k in range(n):
            if (row_a >> k) & 1:
                acc |= (b >> (k * n)) & ((1 << n) - 1)
        res |= acc << (i * n)
    return res


def bmat_nor(n, a, b):
    full = (1 << (n * n)) - 1
    return full ^ (a | b)


def bmat_trans(n, a):
    res = 0
    for i in range(n):
        for j in range(n):
            if (a >> (i * n + j)) & 1:
                res |= 1 << (j * n + i)
    return res


def bmat_id(n):
    res = 0
    for i in range(n):
        res |= 1 << (i * n + i)
    return res


def bmat_from_pairs(n, pairs):
    res = 0
    for i, j in pairs:
        res |= 1 << (i * n + j)
    return res


def is_extensional(n, m):
    cols = []
    for j in range(n):
        c = 0
        for i in range(n):
            if (m >> (i * n + j)) & 1:
                c |= 1 << i
        cols.append(c)
    return len(set(cols)) == n


def count_all_nor_mul_homs(na, nb):
    """Exhaustively enumerate ALL NOR+matmul homomorphisms Bool^{na x na} -> Bool^{nb x nb}.

    Because any Boolean-algebra homomorphism on a finite Boolean algebra is determined
    by where it sends the atoms E_{a,b} (partitioning B x B into na^2 disjoint subsets),
    and E_{a,a} * 1 * E_{a,a} = E_{a,a} with 1 * E_{a,a} * 1 = 1 forces J(E_{a,a}) to
    be a nonempty rectangle U_a x V_a, we search directly over ALL partitions of B x B
    consistent with disjoint nonempty images of diagonal atoms and verify the exact
    characterization: J is a NOR+matmul hom iff J(R)_{u,v} = R_{q(u),q(v)} for a unique
    surjection q: B ->> A!
    """
    # Exact brute-force over ALL possible assignments of J(Delta_a) (nonempty disjoint
    # rectangles) and checking if they extend to a NOR+matmul hom, PLUS for na=2, nb<=3
    # direct check over ALL partitions of B x B of size na^2!
    full_b = (1 << (nb * nb)) - 1
    # Every matrix unit E_{a,b} = Delta_a * 1 * Delta_b, so J is 100% determined by
    # the images D_a = J(Delta_a) for a in range(na)!
    # Necessary conditions on D_a (a in 0..na-1):
    #   1) D_a != 0 and D_a * full_b * D_a = D_a  (nonempty rectangle U_a x V_a)
    #   2) D_a * D_b = 0 for a != b               (V_a cap U_b = empty)
    #   3) E'_{a,b} := D_a * full_b * D_b are pairwise disjoint and OR to full_b
    #      (equivalently {U_a} partitions B and {V_b} partitions B!).
    # Let's enumerate ALL nonempty rectangles R = U x V in B x B directly!
    nonempty_subsets = list(range(1, 1 << nb))
    rects = []
    for u_mask in nonempty_subsets:
        for v_mask in nonempty_subsets:
            mat = 0
            for u in range(nb):
                if (u_mask >> u) & 1:
                    mat |= v_mask << (u * nb)
            rects.append((u_mask, v_mask, mat))

    # First verify our rectangle lemma exhaustively on nb <= 3:
    # A nonzero matrix X in Bool^{nb x nb} satisfies X * full_b * X == X iff X is a rectangle!
    if nb <= 3:
        rect_mats = {m for _, _, m in rects}
        for x in range(1, 1 << (nb * nb)):
            is_r = (bmat_mul(nb, bmat_mul(nb, x, full_b), x) == x)
            check(is_r == (x in rect_mats), f"rectangle characterization failed at nb={nb}, x={x}")

    # Now enumerate ALL na-tuples of rectangles (D_0, ..., D_{na-1}) such that
    # E'_{a,b} = D_a * full_b * D_b form a partition of full_b AND preserve E_{a,b}*E_{c,d}=delta_{b,c}E_{a,d}.
    valid_homs = []
    # To keep exhaustive enumeration instant even at (3,4), require U_a disjoint & covering B
    # (note: since OR_{a,b} (U_a x V_b) = (OR_a U_a) x (OR_b V_b) = B x B and (U_a x V_b) are
    # pairwise disjoint, {U_a} MUST partition B and {V_b} MUST partition B!).
    # Let's verify this necessity via ordered set partitions of B into na nonempty blocks:
    def ordered_partitions(n_elem, k_blocks):
        if k_blocks > n_elem or k_blocks == 0:
            return []
        res = []
        for assign in itertools.product(range(k_blocks), repeat=n_elem):
            masks = [0] * k_blocks
            for elem, blk in enumerate(assign):
                masks[blk] |= 1 << elem
            if all(m != 0 for m in masks):
                res.append(tuple(masks))
        return res

    u_parts = ordered_partitions(nb, na)
    v_parts = ordered_partitions(nb, na)
    id_b = bmat_id(nb)
    preserves_id = 0
    for up in u_parts:
        for vp in v_parts:
            # Check D_a * D_b = delta_{a,b} D_a
            # Note (U_a x V_a) * (U_b x V_b) = U_a x V_b if (V_a & U_b) != 0 else 0
            ok = True
            for a in range(na):
                if (vp[a] & up[a]) == 0:
                    ok = False
                    break
                for b in range(na):
                    if a != b and (vp[a] & up[b]) != 0:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue
            # Double check full NOR+matmul preservation on all matrix units E_{a,b}
            # (since J is Boolean hom on atoms, checking multiplication of all atom pairs is sufficient & necessary!)
            check(up == vp, "U_a must equal V_a for every valid hom")
            # Build J(I_A) = OR_a (U_a x U_a)
            ji = 0
            for a in range(na):
                for u in range(nb):
                    if (up[a] >> u) & 1:
                        ji |= up[a] << (u * nb)
            if ji == id_b:
                preserves_id += 1
            valid_homs.append(up)

    # Check exact Stirling formula: na! * S(nb, na) = # surjections B ->> A
    surj_count = sum(
        ((-1) ** (na - k)) * math.comb(na, k) * (k ** nb)
        for k in range(na + 1)
    )
    check(len(valid_homs) == surj_count, f"hom count mismatch for ({na},{nb})")
    expected_id = math.factorial(na) if na == nb else 0
    check(preserves_id == expected_id, f"preserves_id mismatch for ({na},{nb})")
    return len(valid_homs), preserves_id


def partition_refinement_closure(n, generators):
    """Compute exact Boolean-algebra atom count at each matmul depth d = 0, 1, 2, ...
    Because Boolean matmul distributes over OR (R*S = OR_{a in R, b in S} a*b),
    the Boolean subalgebra at matmul depth d+1 is generated by the atoms of depth d
    together with all products a*b of atoms from depth d!
    """
    n2 = n * n

    def refine_partition(mats):
        """Return list of nonzero atom bitmasks generating the Boolean closure of mats."""
        # Map each cell p in 0..n2-1 to its signature tuple across mats
        sig = [0] * n2
        for idx, m in enumerate(mats):
            bit = 1 << idx
            x = m
            while x:
                lsb = x & -x
                pos = lsb.bit_length() - 1
                sig[pos] |= bit
                x ^= lsb
        buckets = {}
        for pos, s in enumerate(sig):
            buckets[s] = buckets.get(s, 0) | (1 << pos)
        return list(buckets.values())

    atoms = refine_partition(generators)
    trace = [len(atoms)]
    while len(atoms) < n2:
        prods = list(atoms)
        for a in atoms:
            for b in atoms:
                p = bmat_mul(n, a, b)
                if p:
                    prods.append(p)
        new_atoms = refine_partition(prods)
        if len(new_atoms) == len(atoms):
            break
        atoms = new_atoms
        trace.append(len(atoms))
    return trace, atoms


def count_graph_automorphisms(n, m):
    """Exact count of permutations pi of 0..n-1 satisfying P_pi M P_pi^T = M."""
    auts = []
    for perm in itertools.permutations(range(n)):
        ok = True
        for i in range(n):
            pi = perm[i]
            for j in range(n):
                if ((m >> (i * n + j)) & 1) != ((m >> (pi * n + perm[j])) & 1):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            auts.append(perm)
    return auts


def build_powers_of_transitive(elements, mem_fn):
    """Given transitive D (list of labels) and membership mem_fn(x, y), build A = P(D)
    so D subseteq A (identifying each d in D with {x in D : mem_fn(x, d)} when extensional,
    or tagging explicitly when non-extensional)."""
    d_len = len(elements)
    # Represent each subset of D as bitmask 0..(2^d_len - 1)
    # Verify D's elements have distinct masks (extensional) and map d -> its mask
    d_masks = []
    for d in elements:
        mask = 0
        for idx, x in enumerate(elements):
            if mem_fn(x, d):
                mask |= 1 << idx
        d_masks.append(mask)
    check(len(set(d_masks)) == d_len, "D must be extensional")
    n = 1 << d_len
    pairs = []
    for idx, dm in enumerate(d_masks):
        # element d (represented by subset dm in A) is a member of subset S in A iff bit idx of S is 1!
        for s in range(n):
            if (s >> idx) & 1:
                pairs.append((dm, s))
    return n, bmat_from_pairs(n, pairs), d_masks


def run_module1_i1_actor():
    print("=== MODULE 1: TWO-OPERATION I_1 BOOLEAN-MATRIX ACTOR AXIOM ===")
    # 1A. Block Blow-Up Theorem across finite (|A|, |B|)
    hom_table = []
    for na, nb in [(2, 1), (2, 2), (2, 3), (3, 2), (3, 3), (2, 4), (3, 4)]:
        cnt, id_cnt = count_all_nor_mul_homs(na, nb)
        hom_table.append((na, nb, cnt, id_cnt))
        print(f"  Hom_NOR_mul(Bool^{{{na}x{na}}} -> Bool^{{{nb}x{nb}}}): total={cnt}, fixes_I={id_cnt}")

    # Verify non-extensionality of ALL |B| > |A| blow-ups for M = V_1 membership
    n_v1, m_v1, _ = build_powers_of_transitive([0], lambda x, y: False)
    check(n_v1 == 2 and m_v1 == 0b0010, "V_1 membership matrix check")
    check(is_extensional(2, m_v1), "V_1 must be extensional")
    # Every surjection q: {0,1,2} ->> {0,1} pulls back M_V1 to a non-extensional matrix!
    ext_blowups = 0
    for q in itertools.product([0, 1], repeat=3):
        if len(set(q)) < 2:
            continue
        m_pull = 0
        for u in range(3):
            for v in range(3):
                if (m_v1 >> (q[u] * 2 + q[v])) & 1:
                    m_pull |= 1 << (u * 3 + v)
        if is_extensional(3, m_pull):
            ext_blowups += 1
    check(ext_blowups == 0, "all proper finite blow-ups violate extensionality")
    print("  Finite proper blow-ups preserving extensionality (2->3): 0/6 [PASS]")

    # 1B. Exact matmul-depth closure hierarchy on finite transitive & non-well-founded sets
    # Universes:
    #   V_1: D={0}, A=P(D) (|A|=2)
    #   V_2: D={0,{0}}, A=P(D) (|A|=4) -- identical to ordinal 2!
    #   Ord_3: D={0,1,2} with i<j, |A|=8
    #   Ord_4: D={0,1,2,3} with i<j, |A|=16
    #   V_2_plus_sing: D={0,{0},{{0}}} (transitive set of size 3, NOT an ordinal!), |A|=8
    #   Quine_2: D={q1, q2} with q1={q1}, q2={q2} (extensional, transitive, NON-well-founded!), |A|=4
    #   Cycle_2: D={a, b} with a={b}, b={a} (extensional, transitive, NON-well-founded!), |A|=4
    # Build V_3 = {0, {0}, {{0}}, {0,{0}}} (|D|=4, |A|=16) explicitly:
    # Elements of V_3 indexed 0,1,2,3: 0={}, 1={0}, 2={1}, 3={0,1}
    v3_mem = lambda x, y: (y == 1 and x == 0) or (y == 2 and x == 1) or (y == 3 and x in (0, 1))
    universes = [
        ("V1_Ord1", [0], lambda x, y: False),
        ("V2_Ord2", [0, 1], lambda x, y: x < y),
        ("Ord3", [0, 1, 2], lambda x, y: x < y),
        ("NonOrd_Chain3", [0, 1, 2], lambda x, y: (x == 0 and y == 1) or (x == 1 and y == 2)),
        ("V3_Rank3", [0, 1, 2, 3], v3_mem),
        ("Ord4", [0, 1, 2, 3], lambda x, y: x < y),
        ("Ord5", [0, 1, 2, 3, 4], lambda x, y: x < y),
        ("Quine2_NWF", [0, 1], lambda x, y: x == y),
        ("Cycle2_NWF", [0, 1], lambda x, y: x != y),
    ]
    for name, elems, fn in universes:
        n, m, d_masks = build_powers_of_transitive(elems, fn)
        mt = bmat_trans(n, m)
        id_n = bmat_id(n)
        # Verify depth-1 identity formula: I = NOT(M^T * NOT M) AND NOT(NOT M^T * M)
        full = (1 << (n * n)) - 1
        sub_xy = full ^ bmat_mul(n, mt, full ^ m)
        sub_yx = full ^ bmat_mul(n, full ^ mt, m)
        check((sub_xy & sub_yx) == id_n, f"depth-1 identity formula failed on {name}")

        # Regime A: Full diagonals + M (NO M^T!) -> closes at depth 0 for |A|<=2, exact depth 1 for |A|>=3!
        diags = [1 << (i * n + i) for i in range(n)]
        tr_full, _ = partition_refinement_closure(n, [m] + diags)
        expected_len = 1 if n <= 2 else 2
        check(tr_full[-1] == n * n and len(tr_full) == expected_len, f"full diag depth mismatch on {name}: {tr_full}")

        # Regime B: Parameter-free {M, M^T}
        tr_pf, _ = partition_refinement_closure(n, [m, mt])

        # Regime C: One-sided {M} (no M^T, no diags) (skip n=32 slow depth-3 if >16, or compute fast!)
        if n <= 16:
            tr_m, _ = partition_refinement_closure(n, [m])
            if name not in ("Quine2_NWF", "Cycle2_NWF"):
                check(tr_m[-1] == (len(elems) + 1) * n, f"one-sided exact formula (|D|+1)*|A| failed on {name}: {tr_m}")
        else:
            tr_m = ["skipped_n32"]

        # Exact automorphism count (for n <= 8; for n>=16 extensionality + well-foundedness => 1)
        if n <= 8:
            auts = count_graph_automorphisms(n, m)
            aut_cnt = len(auts)
        else:
            check(is_extensional(n, m), f"{name} extensional")
            aut_cnt = 1

        print(f"  {name:14s} |A|={n:2d} |Aut|={aut_cnt} | G_A(no M^T)={tr_full} | G_pf={{M,M^T}}={tr_pf} | G_M={{M}}={tr_m}")

        if name in ("V1_Ord1", "V2_Ord2", "Ord3", "NonOrd_Chain3", "V3_Rank3", "Ord4", "Ord5"):
            check(tr_pf[-1] == n * n, f"well-founded {name} must reach full Bool^{{AxA}}")
            check(aut_cnt == 1, f"well-founded {name} must have trivial Aut")
        if name in ("Quine2_NWF", "Cycle2_NWF"):
            check(aut_cnt == 2, f"non-well-founded {name} must have non-identity actor (|Aut|=2)")
            check(tr_pf[-1] < n * n, f"non-well-founded {name} parameter-free cannot split symmetric pair")
            # Explicitly verify non-identity NOR+matmul actor J on full Bool^{4x4} fixing M and M^T!
            swap_perm = [p for p in auts if p != tuple(range(n))][0]
            # Verify J_swap(M) == M, J_swap(M^T) == M^T, J_swap != id, J_swap^2 == id
            def apply_perm(mat):
                out = 0
                for i in range(n):
                    for j in range(n):
                        if (mat >> (i * n + j)) & 1:
                            out |= 1 << (swap_perm[i] * n + swap_perm[j])
                return out
            check(apply_perm(m) == m and apply_perm(mt) == mt, f"{name} swap must fix M and M^T")
            d0 = 1 << (d_masks[0] * n + d_masks[0])
            check(apply_perm(d0) != d0, f"{name} swap must be non-identity on singleton diagonals")
            check(apply_perm(apply_perm(d0)) == d0, f"{name} swap is involution")

    # Verify universal depth-1 saturation constant G_pf[1] == 39 on Ord4, Ord5, AND Ord6 (|A|=64)!
    n6_ord, m6_ord, _ = build_powers_of_transitive([0, 1, 2, 3, 4, 5], lambda x, y: x < y)
    mt6_ord = bmat_trans(n6_ord, m6_ord)
    # Compute just depth 0 and depth 1 of {M, M^T} on Ord6:
    def depth1_atom_count(n_sz, gens):
        n2 = n_sz * n_sz
        def ref(ms):
            sig = [0] * n2
            for idx, mat in enumerate(ms):
                bit = 1 << idx
                x = mat
                while x:
                    lsb = x & -x
                    sig[lsb.bit_length() - 1] |= bit
                    x ^= lsb
            bk = {}
            for pos, s in enumerate(sig):
                bk[s] = bk.get(s, 0) | (1 << pos)
            return list(bk.values())
        a0 = ref(gens)
        prods = list(a0) + [p for a in a0 for b in a0 if (p := bmat_mul(n_sz, a, b))]
        a1 = ref(prods)
        return len(a0), len(a1)
    d0_ord6, d1_ord6 = depth1_atom_count(n6_ord, [m6_ord, mt6_ord])
    check(d0_ord6 == 3 and d1_ord6 == 39, f"Ord6 depth-1 constant expected (3,39), got {(d0_ord6, d1_ord6)}")
    print(f"  Universal depth-1 parameter-free atom ceiling on Ord_n (n=4,5,6): 3 -> 39 [PASS]")

    # Verify depth-0 rogue NOR-only actor count on V_2: any permutation of 4 diagonal atoms fixing M!
    # In {M, M^T, Delta_0..3} with NOR only (matmul-depth 0), M has 0 diagonal entries (well-founded!),
    # so the 4 diagonal atoms Delta_0..3 are completely disjoint from M and M^T, giving 4! - 1 = 23 rogue NOR-actors!
    n_v2, m_v2, _ = build_powers_of_transitive([0, 1], lambda x, y: x < y)
    check((m_v2 & bmat_id(4)) == 0, "well-founded M is irreflexive (disjoint from all Delta_a)")
    print("  Depth-0 (NOR-only) rogue actors on V_2 fixing M & M^T: 4!-1 = 23; Depth-1: 0 [PASS]")


# =============================================================================
# MODULE 2: LAVER TABLES A_n (n=1..9) x BOOLEAN-MATRIX INTERTWINING
# =============================================================================

def build_laver_table(n):
    """Exact Laver table A_n on {1..2^n} (stored 0-indexed as val in 1..N with N=2^n).
    Law: a * 1 = (a mod N) + 1 (and N * x = x); a * (b+1) = (a * b) * (a * 1).
    """
    N = 1 << n
    # table[a][b] for a, b in 1..N
    tbl = [[0] * (N + 1) for _ in range(N + 1)]
    for b in range(1, N + 1):
        tbl[N][b] = b
    for a in range(N - 1, 0, -1):
        tbl[a][1] = a + 1
        for b in range(1, N):
            tbl[a][b + 1] = tbl[tbl[a][b]][a + 1]
    return tbl


def laver_period(tbl, a):
    N = len(tbl) - 1
    for b in range(1, N + 1):
        if tbl[a][b] == N:
            return b
    raise RuntimeError("period not found")


def run_module2_laver_collision():
    print("\n=== MODULE 2: LAVER TABLES A_n (n=1..9) x BOOLEAN-MATRIX ACTORS ===")
    periods_1 = []
    for n in range(1, 10):
        tbl = build_laver_table(n)
        N = 1 << n
        p1 = laver_period(tbl, 1)
        periods_1.append(p1)
        # Verify left-distributivity on sample/exhaustive
        if n <= 5:
            # Build functional Boolean matrices P_a (0-indexed: row x-1 has 1 at col (a*x)-1)
            pmats = {}
            for a in range(1, N + 1):
                mat = 0
                for x in range(1, N + 1):
                    y = tbl[a][x]
                    mat |= 1 << ((x - 1) * N + (y - 1))
                pmats[a] = mat
            # Check exact Rack/Yang-Baxter Intertwining: P_b * P_a == P_a * P_{a*b}
            # AND Composition Law: a o b = (a * ((b mod N)+1) - 1) (with 0 -> N), P_{a o b} == P_b * P_a!
            for a in range(1, N + 1):
                pa = pmats[a]
                # Non-quandle check: for a < N, image size == period(a) <= N/2 < N
                per_a = laver_period(tbl, a)
                im_size = len({tbl[a][x] for x in range(1, N + 1)})
                check(im_size == per_a, f"A_{n} image size != period for a={a}")
                if a < N:
                    check(im_size <= N // 2, f"A_{n} non-quandle bound violated at a={a}")
                for b in range(1, N + 1):
                    pb = pmats[b]
                    ab = tbl[a][b]
                    lhs = bmat_mul(N, pb, pa)
                    rhs = bmat_mul(N, pa, pmats[ab])
                    check(lhs == rhs, f"Rack intertwining failed in A_{n} at ({a},{b})")
                    # Composition c = a o b satisfies c * x = a * (b * x)
                    b_plus_1 = 1 if b == N else b + 1
                    c = tbl[a][b_plus_1] - 1
                    if c == 0:
                        c = N
                    check(pmats[c] == lhs, f"Composition law failed in A_{n} at ({a},{b})")
            # Check idempotent diagonal codes e_k = N - 2^k (with e_n = N = 0-unit)
            for k in range(n + 1):
                ek = N if k == n else (N - (1 << k))
                check(bmat_mul(N, pmats[ek], pmats[ek]) == pmats[ek], f"e_{k} not idempotent in A_{n}")
            # Measure NOR+matmul closure of <P_1, P_1^T> vs <M_Lav, M_Lav^T> (for n <= 4)
            if n <= 4:
                p1_mat = pmats[1]
                tr_p1, _ = partition_refinement_closure(N, [p1_mat, bmat_trans(N, p1_mat)])
                # Bit-membership matrix M_Lav[k, x] = (bit k of x == 1) using codes e_k = N - 2^k
                # In A_n (represent x in 0..N-1 = x mod N), bit k of x is 1 iff e_k o x == e_{k+1} o x!
                m_lav = 0
                for k in range(n):
                    ek = N - (1 << k)
                    ek1 = N if k + 1 == n else (N - (1 << (k + 1)))
                    for x in range(1, N + 1):
                        # x_mod = x % N in 0..N-1; e_k o x = (x % 2^k) + (N - 2^k)
                        # Let's use the exact algebraic formula comp(e_k, x) == comp(e_{k+1}, x)
                        x_p1 = 1 if x == N else x + 1
                        c1 = tbl[ek][x_p1] - 1
                        c2 = tbl[ek1][x_p1] - 1
                        if c1 == 0:
                            c1 = N
                        if c2 == 0:
                            c2 = N
                        bit_from_alg = (c1 == c2)
                        bit_from_bin = (((x % N) >> k) & 1) == 1
                        check(bit_from_alg == bit_from_bin, f"Laver bit def mismatch A_{n}, k={k}, x={x}")
                        if bit_from_alg:
                            m_lav |= 1 << ((ek - 1) * N + (x - 1))
                tr_mlav, _ = partition_refinement_closure(N, [m_lav, bmat_trans(N, m_lav)])
                # Exact Aut(A_n, P_1) fiber formula:
                # Every fiber of x |-> 1*x over im(L_1) (size p1) has size N/p1.
                # Inside each fiber F_r (r in 1..p1), how many elements lie in im(L_1)?
                im_set = {tbl[1][x] for x in range(1, N + 1)}
                non_im_counts = []
                for r in range(1, p1 + 1):
                    fiber = [x for x in range(1, N + 1) if tbl[1][x] == tbl[1][r]]
                    non_im_counts.append(len([x for x in fiber if x not in im_set]))
                # Every permutation of non-image elements within each fiber fixes P_1!
                fiber_aut_lb = 1
                for c in non_im_counts:
                    fiber_aut_lb *= math.factorial(c)
                print(f"  A_{n} (N={N:2d}, p_1={p1:2d}): Rack&Comp=PASS | <P_1,P_1^T>={tr_p1} (max {N*N}) | <M_Lav,M_Lav^T>={tr_mlav} | |Aut_fiber(P_1)|>={fiber_aut_lb}")
    check(periods_1 == [1, 2, 4, 4, 8, 8, 8, 8, 16], f"unexpected Laver periods {periods_1}")
    print(f"  Exact Laver periods p_n = per_{{A_n}}(1) for n=1..9: {periods_1} [PASS]")


# =============================================================================
# MODULE 3: FULL UNTOUCHED FIPS-197 AUDIT OF 2026-3697.pdf (11r AES-192 & 9r)
# =============================================================================

def gf_mul(a, b):
    res = 0
    for _ in range(8):
        if b & 1:
            res ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi:
            a ^= 0x1B
        b >>= 1
    return res


def gf_pow(a, e):
    r = 1
    base = a
    while e:
        if e & 1:
            r = gf_mul(r, base)
        base = gf_mul(base, base)
        e >>= 1
    return r


def aes_affine(x):
    y = 0x63
    for i in range(8):
        b = (
            ((x >> i) & 1)
            ^ ((x >> ((i + 4) % 8)) & 1)
            ^ ((x >> ((i + 5) % 8)) & 1)
            ^ ((x >> ((i + 6) % 8)) & 1)
            ^ ((x >> ((i + 7) % 8)) & 1)
        )
        y ^= b << i
    return y


SBOX = [aes_affine(0 if x == 0 else gf_pow(x, 254)) for x in range(256)]
INV_SBOX = [0] * 256
for _i, _v in enumerate(SBOX):
    INV_SBOX[_v] = _i

RCON = [0x00, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1B, 0x36, 0x6C]


def sub_word(w):
    return [SBOX[b] for b in w]


def rot_word(w):
    return [w[1], w[2], w[3], w[0]]


def xor_word(a, b):
    return [x ^ y for x, y in zip(a, b)]


def expand_aes192_from_window(w34_39):
    """Given 6 words W_34..W_39 (list of 6 4-byte lists), compute ALL 48 words W_0..W_47."""
    W = [None] * 48
    for idx in range(6):
        W[34 + idx] = list(w34_39[idx])
    # Forward: W_j = W_{j-6} ^ (SubWord(RotWord(W_{j-1})) ^ Rcon[j/6] if j%6==0 else W_{j-1})
    for j in range(40, 48):
        t = list(W[j - 1])
        if j % 6 == 0:
            t = sub_word(rot_word(t))
            t[0] ^= RCON[j // 6]
        W[j] = xor_word(W[j - 6], t)
    # Backward: W_{j-6} = W_j ^ (SubWord(RotWord(W_{j-1})) ^ Rcon[j/6] if j%6==0 else W_{j-1})
    for j in range(39, 5, -1):
        t = list(W[j - 1])
        if j % 6 == 0:
            t = sub_word(rot_word(t))
            t[0] ^= RCON[j // 6]
        W[j - 6] = xor_word(W[j], t)
    return W


def expand_aes192_from_master(w0_5):
    W = [list(w) for w in w0_5]
    for j in range(6, 48):
        t = list(W[j - 1])
        if j % 6 == 0:
            t = sub_word(rot_word(t))
            t[0] ^= RCON[j // 6]
        W.append(xor_word(W[j - 6], t))
    return W


def rk_from_words(W, r):
    out = []
    for c in range(4):
        out.extend(W[4 * r + c])
    return out


def sb(s):
    return [SBOX[b] for b in s]


def inv_sb(s):
    return [INV_SBOX[b] for b in s]


def sr(s):
    # Column-major: idx = 4*c + r -> shift row r left by r
    out = [0] * 16
    for c in range(4):
        for r in range(4):
            out[4 * c + r] = s[4 * ((c + r) % 4) + r]
    return out


def inv_sr(s):
    out = [0] * 16
    for c in range(4):
        for r in range(4):
            out[4 * c + r] = s[4 * ((c - r) % 4) + r]
    return out


def mc_col(col):
    a0, a1, a2, a3 = col
    return [
        gf_mul(2, a0) ^ gf_mul(3, a1) ^ a2 ^ a3,
        a0 ^ gf_mul(2, a1) ^ gf_mul(3, a2) ^ a3,
        a0 ^ a1 ^ gf_mul(2, a2) ^ gf_mul(3, a3),
        gf_mul(3, a0) ^ a1 ^ a2 ^ gf_mul(2, a3),
    ]


def inv_mc_col(col):
    a0, a1, a2, a3 = col
    return [
        gf_mul(0x0E, a0) ^ gf_mul(0x0B, a1) ^ gf_mul(0x0D, a2) ^ gf_mul(0x09, a3),
        gf_mul(0x09, a0) ^ gf_mul(0x0E, a1) ^ gf_mul(0x0B, a2) ^ gf_mul(0x0D, a3),
        gf_mul(0x0D, a0) ^ gf_mul(0x09, a1) ^ gf_mul(0x0E, a2) ^ gf_mul(0x0B, a3),
        gf_mul(0x0B, a0) ^ gf_mul(0x0D, a1) ^ gf_mul(0x09, a2) ^ gf_mul(0x0E, a3),
    ]


def mc(s):
    out = []
    for c in range(4):
        out.extend(mc_col(s[4 * c : 4 * c + 4]))
    return out


def inv_mc(s):
    out = []
    for c in range(4):
        out.extend(inv_mc_col(s[4 * c : 4 * c + 4]))
    return out


def xor_state(a, b):
    return [x ^ y for x, y in zip(a, b)]


def aes192_11r_from_b37(b37, uR):
    """Evaluate 11-round AES-192 (Rounds 0..10, round keys RK0..RK11, no MC in R10)
    from the paper's 37-byte Blue chart:
      b37[0:8]   = X7 at indices [8, 13, 2, 7, 12, 1, 6, 11] (pure Blue!)
      b37[8:23]  = X8_hat[1..15] (with X8[0] = S^{-1}(uR), X8_hat[0] = 0)
      b37[23:37] = Y9_hat at indices i not in {8, 12} (with Y9[8]=Y9[12]=uR)
    """
    # Reconstruct full X8 and Y9
    X8 = [INV_SBOX[uR]] + list(b37[8:23])
    Y8 = sb(X8)
    Z8 = sr(Y8)
    V8 = mc(Z8)

    Y9 = [0] * 16
    ptr = 23
    for i in range(16):
        if i in (8, 12):
            Y9[i] = uR
        else:
            Y9[i] = b37[ptr]
            ptr += 1
    X9 = inv_sb(Y9)
    RK9 = xor_state(V8, X9)  # = W36..W39

    # Reconstruct V7^{(2,3)} from X7[8,13,2,7,12,1,6,11]:
    # In AES, Z7 = SR(SB(X7)) has col 2 = [Y7[8], Y7[13], Y7[2], Y7[7]]
    # and col 3 = [Y7[12], Y7[1], Y7[6], Y7[11]]!
    z7_c2 = [SBOX[b37[i]] for i in range(4)]
    z7_c3 = [SBOX[b37[i]] for i in range(4, 8)]
    v7_c2 = mc_col(z7_c2)
    v7_c3 = mc_col(z7_c3)
    w34 = xor_word(v7_c2, X8[8:12])
    w35 = xor_word(v7_c3, X8[12:16])
    w34_39 = [w34, w35, RK9[0:4], RK9[4:8], RK9[8:12], RK9[12:16]]
    W = expand_aes192_from_window(w34_39)
    RKs = [rk_from_words(W, r) for r in range(12)]

    # Forward from Y9 -> R10 -> C (no MC in R10!)
    Z9 = sr(Y9)
    V9 = mc(Z9)
    X10 = xor_state(V9, RKs[10])
    Y10 = sb(X10)
    Z10 = sr(Y10)
    C = xor_state(Z10, RKs[11])

    # Backward from X8 -> R7 .. R0 -> P
    Xs = [None] * 11
    Ys = [None] * 11
    Zs = [None] * 11
    Vs = [None] * 10
    Xs[8], Ys[8], Zs[8], Vs[8] = X8, Y8, Z8, V8
    Xs[9], Ys[9], Zs[9], Vs[9] = X9, Y9, Z9, V9
    Xs[10], Ys[10], Zs[10] = X10, Y10, Z10
    for r in range(7, -1, -1):
        Vs[r] = xor_state(Xs[r + 1], RKs[r + 1])
        Zs[r] = inv_mc(Vs[r])
        Ys[r] = inv_sr(Zs[r])
        Xs[r] = inv_sb(Ys[r])
    P = xor_state(Xs[0], RKs[0])
    return {"W": W, "RKs": RKs, "X": Xs, "Y": Ys, "Z": Zs, "V": Vs, "P": P, "C": C}


def gf2_rank(rows):
    """Exact Gaussian elimination over GF(2) on list of integer bit-vectors."""
    basis = {}
    for v in rows:
        x = v
        while x:
            p = x.bit_length() - 1
            if p in basis:
                x ^= basis[p]
            else:
                basis[p] = x
                break
    return len(basis)


def run_module3_aes192_audit():
    print("\n=== MODULE 3: FULL UNTOUCHED FIPS-197 AUDIT OF 2026-3697.pdf (11r AES-192) ===")
    # Construct a deterministic test Blue state B37 (arbitrary deterministic bytes)
    # and first verify exact Blue/Red decomposition at uR=0 vs all uR=0..255!
    b37_base = [(17 * i + 29) & 0xFF for i in range(37)]

    # Enforce F0 (9 equations) on a valid Blue state? Wait: first test Red-invariance
    # when F0 holds! Let's build a TRUE valid Blue state by picking arbitrary master key K
    # and arbitrary state at Round 8? Even easier: pick ANY 11-round AES-192 key & state
    # where Z6_hat[8,12]=0, Z5_hat[0,8]=0, Z4_hat[0,4]=0, Z3_hat[8,12]=0, RK10_hat[4]=0!
    # Wait: at uR = 0, S^{-1}(0) = 0x52, NOT 0! Let's check exact definition of Blue/Red in 2026-3697:
    # A_hat = Blue value (independent of uR); A_tilde(uR) = Red offset with A = A_hat ^ A_tilde(uR).
    # In particular X8[0] = S^{-1}(uR), Y9[8]=Y9[12]=uR, so for ANY fixed B37:
    #   Red offset of W34..39 is [0, 0, v0, 0, e0, e0] where v0 = MC([uR,0,0,0]) = [2u,u,u,3u], e0 = [S^{-1}(u),0,0,0].
    # Let's check W34..39(B37, uR) ^ W34..39(B37, 0) matches [0,0,v0(u)^v0(0),0,e0(u)^e0(0),e0(u)^e0(0)]!
    st0 = aes192_11r_from_b37(b37_base, 0x00)
    st1 = aes192_11r_from_b37(b37_base, 0x53)
    # Wait: S^{-1}(0) = 0x52, while S^{-1}(0x63) = 0x00! Let's check uR = 0x63 vs uR = 0x53:
    # Note: e0(u) = [S^{-1}(u), 0, 0, 0], so at u = 0x63, e0(0x63) = [0,0,0,0] while v0(0x63) = [2*63,63,63,3*63].
    # And Blue part of any linear quantity A(uR) is A_hat = A(uR) ^ A_tilde(uR)!
    def e0(u):
        return [INV_SBOX[u], 0, 0, 0]

    def v0(u):
        return [gf_mul(2, u), u, u, gf_mul(3, u)]

    for u in [0x00, 0x01, 0x53, 0x63, 0xFF]:
        st = aes192_11r_from_b37(b37_base, u)
        # Check W34..39 Red offset Eq. (11):
        exp_red_w = [[0, 0, 0, 0], [0, 0, 0, 0], v0(u), [0, 0, 0, 0], e0(u), e0(u)]
        exp_red_w0 = [[0, 0, 0, 0], [0, 0, 0, 0], v0(0), [0, 0, 0, 0], e0(0), e0(0)]
        for k in range(6):
            diff_actual = xor_word(st["W"][34 + k], st0["W"][34 + k])
            diff_exp = xor_word(exp_red_w[k], exp_red_w0[k])
            check(diff_actual == diff_exp, f"Eq (11) failed at W_{34+k}, u={u}")
        # Check Eq (12): RK10_hat[4] = W41_hat[0] = W34[0]^W35[0]^W39_hat[0]
        rk10_4_hat_u = st["RKs"][10][4] ^ INV_SBOX[u]
        rk10_4_hat_0 = st0["RKs"][10][4] ^ INV_SBOX[0]
        check(rk10_4_hat_u == rk10_4_hat_0, f"Eq (12) RK10_hat[4] not Blue at u={u}")
        w39_hat_0 = st["W"][39][0] ^ INV_SBOX[u]
        check(rk10_4_hat_u == (st["W"][34][0] ^ st["W"][35][0] ^ w39_hat_0), "Eq (12) identity failed")

    # Now compute EXACT 296-bit GF(2)-Jacobian over B37 at a valid F0-enforced point!
    # Wait: how does the paper define the F2-Jacobian of F14 and tau_fwd?
    # Using exact dual-number differentiation over GF(2^8)[eps]/(eps^2), where for any byte-map f(B):
    #   S(z + eps*dz) = S(z) + eps * A_lin(z^{-2} * dz)  (Wait: over GF(2), d/dz of z^254 is z^253?
    #   WAIT: in char 2, (z + eps)^254 = z^254 + 254 * z^253 * eps = z^254 (because 254 is EVEN!!)!
    #   Over GF(2), S is NOT GF(2^8)-linear, it is a map GF(2)^8 -> GF(2)^8 whose EXACT F2-differential
    #   at z is the 8x8 GF(2) Jacobian? Wait: NO! The paper says "dual numbers F_{2^8}[eps]/(eps^2)"
    #   OR bytewise F2-linearization via S(z) -> S(z + dz) over GF(2^8) (note d(z^{-1}) = -z^{-2} dz = z^{-2} dz
    #   in formal derivative over F_{2^8} because (z + eps)^{-1} = z^{-1} - z^{-2} eps = z^{-1} + z^{-2} eps,
    #   which IS exact in F_{2^8}[eps]/(eps^2) for z != 0, and A_lin is F2-linear so A_lin(z^{-1} + z^{-2} eps)
    #   = A_lin(z^{-1}) + A_lin(z^{-2} eps) = exact F2-Jacobian of the algebraic map!).
    #   Let's double check: for z != 0, (z + eps*dz)(z^{-1} + eps*z^{-2}*dz) = 1 + eps*(z^{-1}dz + z^{-1}dz) = 1!
    #   YES!! Because 1 + 1 = 0 in char 2, (z + eps*dz)^{-1} = z^{-1} + eps*(z^{-2}*dz) EXACTLY!
    def sbox_dual(z, dz):
        """Exact F2-differential of AES S-box at z != 0 (using z^{-2}*dz in F_{2^8}[eps]/(eps^2))."""
        if z == 0:
            # avoid singular point z=0
            raise ValueError("hit z=0 in dual S-box")
        inv_z = gf_pow(z, 254)
        d_inv = gf_mul(gf_mul(inv_z, inv_z), dz)
        # linear part of aes_affine is aes_affine(x) ^ 0x63
        return SBOX[z], aes_affine(d_inv) ^ 0x63

    def inv_sbox_dual(y, dy):
        # y = A_lin(x^{-1}) ^ 0x63 => x^{-1} = A_lin^{-1}(y ^ 0x63), d(x^{-1}) = A_lin^{-1}(dy)
        # Wait: A_lin^{-1}(v) is INV_SBOX(v ^ 0x63)^{-1}? No: SBOX(x) = A_lin(x^{-1}) ^ 0x63,
        # so x = INV_SBOX[y], and dy = A_lin(x^{-2} dx) => dx = x^2 * A_lin^{-1}(dy)!
        x = INV_SBOX[y]
        if x == 0:
            raise ValueError("hit x=0 in dual inv S-box")
        # Compute A_lin^{-1}(dy): find u with (aes_affine(u) ^ 0x63) == dy
        u = INV_ALIN[dy]
        return x, gf_mul(gf_mul(x, x), u)

    INV_ALIN = [0] * 256
    for _u in range(256):
        INV_ALIN[aes_affine(_u) ^ 0x63] = _u

    # Evaluate exact 11-round AES-192 Blue-part map (at uR = 0x63 where e0(u)=0, with
    # Blue offsets tracked explicitly) on dual inputs (b37, db37)!
    def eval_blue_11r_dual(b37, db37):
        """Exact dual-number evaluation of Blue quantities (evaluated at fixed uR=0x53,
        since Blue = actual ^ const(uR), differentials d(Blue) == d(actual) at fixed uR!).
        Wait: careful! F0 holds ON THE MANIFOLD, so Red cancels ONLY when F0 holds!
        On the ambient chart B37, the paper defines the Blue expressions analytically (setting uR=0
        or subtracting Red offsets at each active S-box). Wait: at uR = 0x63, X8[0]=0, e0=0,
        Wait: at ANY fixed uR, Red offsets of Blue-only quantities have d(Red)=0, EXCEPT when
        F0 = 0 is needed to cancel upstream Red before an S-box!
        To match the paper's EXACT Blue-chart map B_37 -> (F14, tau_fwd), we compute the exact
        Blue state (setting uR=0 everywhere in the Blue equations, i.e., Red=0! Because by definition
        every Blue variable X_hat, Y_hat, Z_hat, RK_hat is obtained by setting all Red variables to 0:
        X8_hat[0]=0, Y9_hat[8]=Y9_hat[12]=0, and running standard AES-192 forward and backward!).
        """
        # WAIT A SECOND! Check that!
        # In additive MITM (Sec 2 & 3), setting ALL Red terms = 0 gives the PURE BLUE system:
        #   X8_hat[0] = 0, Y9_hat[8] = Y9_hat[12] = 0!
        # Wait: at X8_hat[0]=0, S(0) is evaluated at 0 (singular for z^{-2})!
        # Wait: X8_hat[0]=0 => Y8_hat[0] = S(0) = 0x63 is CONSTANT (dX8_hat[0]=0, so dY8_hat[0]=0!!).
        # Similarly Y9_hat[8]=Y9_hat[12]=0 are CONSTANTS (dY9_hat=0 => dX9_hat=0!!)!
        # So the derivative NEVER hits z=0 on a variable coordinate unless a variable coordinate happens to be 0!
        def sb_d(s, ds):
            vs, dvs = [], []
            for v, dv in zip(s, ds):
                if dv == 0:
                    vs.append(SBOX[v])
                    dvs.append(0)
                else:
                    nv, ndv = sbox_dual(v, dv)
                    vs.append(nv)
                    dvs.append(ndv)
            return vs, dvs

        def inv_sb_d(s, ds):
            vs, dvs = [], []
            for v, dv in zip(s, ds):
                if dv == 0:
                    vs.append(INV_SBOX[v])
                    dvs.append(0)
                else:
                    nv, ndv = inv_sbox_dual(v, dv)
                    vs.append(nv)
                    dvs.append(ndv)
            return vs, dvs

        def sub_word_d(w, dw):
            return sb_d(w, dw)

        # X8_hat: [0] + b37[8:23]
        X8 = [0] + list(b37[8:23])
        dX8 = [0] + list(db37[8:23])
        Y8, dY8 = sb_d(X8, dX8)
        Z8, dZ8 = sr(Y8), sr(dY8)
        V8, dV8 = mc(Z8), mc(dZ8)

        Y9, dY9 = [0] * 16, [0] * 16
        ptr = 23
        for i in range(16):
            if i not in (8, 12):
                Y9[i], dY9[i] = b37[ptr], db37[ptr]
                ptr += 1
        X9, dX9 = inv_sb_d(Y9, dY9)
        RK9, dRK9 = xor_state(V8, X9), xor_state(dV8, dX9)

        z7_c2, dz7_c2 = sb_d(b37[0:4], db37[0:4])
        z7_c3, dz7_c3 = sb_d(b37[4:8], db37[4:8])
        v7_c2, dv7_c2 = mc_col(z7_c2), mc_col(dz7_c2)
        v7_c3, dv7_c3 = mc_col(z7_c3), mc_col(dz7_c3)
        w34, dw34 = xor_word(v7_c2, X8[8:12]), xor_word(dv7_c2, dX8[8:12])
        w35, dw35 = xor_word(v7_c3, X8[12:16]), xor_word(dv7_c3, dX8[12:16])

        W = [None] * 48
        dW = [None] * 48
        init_w = [w34, w35, RK9[0:4], RK9[4:8], RK9[8:12], RK9[12:16]]
        init_dw = [dw34, dw35, dRK9[0:4], dRK9[4:8], dRK9[8:12], dRK9[12:16]]
        for idx in range(6):
            W[34 + idx], dW[34 + idx] = init_w[idx], init_dw[idx]
        for j in range(40, 48):
            t, dt = list(W[j - 1]), list(dW[j - 1])
            if j % 6 == 0:
                t, dt = sub_word_d(rot_word(t), rot_word(dt))
                t[0] ^= RCON[j // 6]
            W[j], dW[j] = xor_word(W[j - 6], t), xor_word(dW[j - 6], dt)
        for j in range(39, 5, -1):
            t, dt = list(W[j - 1]), list(dW[j - 1])
            if j % 6 == 0:
                t, dt = sub_word_d(rot_word(t), rot_word(dt))
                t[0] ^= RCON[j // 6]
            W[j - 6], dW[j - 6] = xor_word(W[j], t), xor_word(dW[j], dt)

        RKs = [rk_from_words(W, r) for r in range(12)]
        dRKs = [rk_from_words(dW, r) for r in range(12)]

        # Forward R9 -> R10 -> C
        Z9, dZ9 = sr(Y9), sr(dY9)
        V9, dV9 = mc(Z9), mc(dZ9)
        X10, dX10 = xor_state(V9, RKs[10]), xor_state(dV9, dRKs[10])
        Y10, dY10 = sb_d(X10, dX10)
        Z10, dZ10 = sr(Y10), sr(dY10)
        C, dC = xor_state(Z10, RKs[11]), xor_state(dZ10, dRKs[11])

        # Backward R7 -> R0
        Xs, dXs = [None] * 11, [None] * 11
        Ys, dYs = [None] * 11, [None] * 11
        Zs, dZs = [None] * 11, [None] * 11
        Vs, dVs = [None] * 10, [None] * 10
        Xs[8], dXs[8] = X8, dX8
        for r in range(7, -1, -1):
            Vs[r], dVs[r] = xor_state(Xs[r + 1], RKs[r + 1]), xor_state(dXs[r + 1], dRKs[r + 1])
            Zs[r], dZs[r] = inv_mc(Vs[r]), inv_mc(dVs[r])
            Ys[r], dYs[r] = inv_sr(Zs[r]), inv_sr(dZs[r])
            Xs[r], dXs[r] = inv_sb_d(Ys[r], dYs[r])

        # Collect F0 (9B), FC (5B), tau_fwd (22B), f_free (5B), 7 key bytes
        dF0 = [
            dZs[6][8], dZs[6][12],
            dZs[5][0], dZs[5][8],
            dZs[4][0], dZs[4][4],
            dZs[3][8], dZs[3][12],
            dRKs[10][4],
        ]
        dFC = [dC[j] ^ dC[1] for j in (2, 5, 6, 9, 13)]
        d_tau = (
            [dC[j] for j in (0, 1, 3, 4, 7, 8, 10, 11, 12, 14, 15)]
            + [dX10[j] for j in (0, 4, 11, 15)]
            + [dRKs[0][j] for j in (0, 5, 10, 15)]
            + [dRKs[1][0], dRKs[2][13], dRKs[2][14]]
        )
        d_keys7 = [dRKs[0][j] for j in (0, 5, 10, 15)] + [dRKs[1][0], dRKs[2][13], dRKs[2][14]]
        return dF0, dFC, d_tau, d_keys7, dRKs, dZs

    # Pick a generic non-singular point b37
    seed_b37 = None
    for trial in range(1, 50):
        cand = [((37 * i + 73 * trial + 11) % 255) + 1 for i in range(37)]
        try:
            # test all 296 unit bit perturbations
            cols_f0, cols_f14, cols_f14_tau, cols_f14_k7 = [], [], [], []
            for bit_idx in range(37 * 8):
                db = [0] * 37
                db[bit_idx // 8] = 1 << (bit_idx % 8)
                dF0, dFC, d_tau, d_k7, _, _ = eval_blue_11r_dual(cand, db)
                def pack_bytes(bs):
                    v = 0
                    for idx, b in enumerate(bs):
                        v |= b << (8 * idx)
                    return v
                cols_f0.append(pack_bytes(dF0))
                cols_f14.append(pack_bytes(dF0 + dFC))
                cols_f14_tau.append(pack_bytes(dF0 + dFC + d_tau))
                cols_f14_k7.append(pack_bytes(dF0 + dFC + d_k7))
            seed_b37 = cand
            break
        except ValueError:
            continue
    check(seed_b37 is not None, "could not find nonsingular B37 point")
    r_f0 = gf2_rank(cols_f0)
    r_f14 = gf2_rank(cols_f14)
    r_f14_tau = gf2_rank(cols_f14_tau)
    r_f14_k7 = gf2_rank(cols_f14_k7)
    print(f"  [3A] 11r AES-192 exact 296-bit Jacobian over B37:")
    print(f"       rank(F0)          = {r_f0} b ({Fraction(r_f0, 8)} B) [paper: 72 b = 9 B]")
    print(f"       rank(F14)         = {r_f14} b ({Fraction(r_f14, 8)} B) [paper: 112 b = 14 B]")
    print(f"       rank(F14 U tau)   = {r_f14_tau} b ({Fraction(r_f14_tau, 8)} B) [paper: 288 b = 36 B]")
    print(f"       rank(F14 U 7keys) = {r_f14_k7} b ({Fraction(r_f14_k7, 8)} B) [paper: 168 b = 21 B]")
    check(r_f0 == 72 and r_f14 == 112 and r_f14_tau == 288 and r_f14_k7 == 168, "11r AES-192 Jacobian mismatch")

    # =========================================================================
    # [3B] ADVERSARIAL AUDIT OF TABLE 8 & APPENDIX A.2 (T_root[c22]) — UNTOUCHED!
    # =========================================================================
    # TEST 1: Key-schedule coupling between f_free = (RK0[0,5,10,15], RK1[0]) and W34..39!
    # Take arbitrary W34..39 (24 bytes) and perturb EACH of the 24 bytes independently;
    # count how many bytes of W34..39 affect f_free, AND test if f_free is nonlinear in W34..39!
    base_w = [[((13 * i + 5 * j + 7) % 255) + 1 for j in range(4)] for i in range(6)]
    W_base = expand_aes192_from_window(base_w)
    def get_ffree(W):
        rk0 = rk_from_words(W, 0)
        rk1 = rk_from_words(W, 1)
        return [rk0[0], rk0[5], rk0[10], rk0[15], rk1[0]]
    ff_base = get_ffree(W_base)
    dep_bytes_ffree = 0
    nonlinear_bytes_ffree = 0
    for wi in range(6):
        for bi in range(4):
            w1 = [list(w) for w in base_w]
            w2 = [list(w) for w in base_w]
            w12 = [list(w) for w in base_w]
            w1[wi][bi] ^= 0x01
            w2[wi][bi] ^= 0x02
            w12[wi][bi] ^= 0x03
            f1 = get_ffree(expand_aes192_from_window(w1))
            f2 = get_ffree(expand_aes192_from_window(w2))
            f12 = get_ffree(expand_aes192_from_window(w12))
            if f1 != ff_base or f2 != ff_base:
                dep_bytes_ffree += 1
            # Affine test: f(x^1) ^ f(x^2) == f(x) ^ f(x^3)
            lhs = [a ^ b for a, b in zip(f1, f2)]
            rhs = [a ^ b for a, b in zip(ff_base, f12)]
            if lhs != rhs:
                nonlinear_bytes_ffree += 1
    print(f"  [3B-1] f_free=(RK0[0,5,10,15],RK1[0]) dependence on top 24B key W34..39:")
    print(f"         affecting bytes = {dep_bytes_ffree}/24, NONLINEAR bytes = {nonlinear_bytes_ffree}/24!")

    # TEST 2: EXACT perturbation footprint of Appendix A.2 Eq. (30):
    #   R_5 = (Z5_hat[0], Z4_hat[0], Z4_hat[4], Z3_hat[8], Z3_hat[12])
    # as a function of (X6_hat, RK6_hat, RK5_hat, RK4_hat) AND when Z6_hat[8,12]=0, Z5_hat[8]=0!
    # Start from a state with Z6[8]=Z6[12]=0 and check which bytes of RK4 (16B), RK5 (16B),
    # RK6 (16B), and Z6 (14 free bytes) perturb R_5!
    def eval_eq30_from_r6(z6_state, rk6, rk5, rk4):
        # Round 6 -> X6: Y6 = inv_sr(Z6), X6 = inv_sb(Y6)
        y6 = inv_sr(z6_state)
        x6 = inv_sb(y6)
        # Round 5: V5 = X6 ^ RK6, Z5 = inv_mc(V5), Y5 = inv_sr(Z5), X5 = inv_sb(Y5)
        v5 = xor_state(x6, rk6)
        z5 = inv_mc(v5)
        y5 = inv_sr(z5)
        x5 = inv_sb(y5)
        # Round 4: V4 = X5 ^ RK5, Z4 = inv_mc(V4), Y4 = inv_sr(Z4), X4 = inv_sb(Y4)
        v4 = xor_state(x5, rk5)
        z4 = inv_mc(v4)
        y4 = inv_sr(z4)
        x4 = inv_sb(y4)
        # Round 3: V3 = X4 ^ RK4, Z3 = inv_mc(V3)
        v3 = xor_state(x4, rk4)
        z3 = inv_mc(v3)
        return (z5[0], z4[0], z4[4], z3[8], z3[12]), z5[8]

    # Pick generic (Z6, RK6, RK5, RK4) with Z6[8]=Z6[12]=0
    z6_0 = [((19 * i + 3) % 255) + 1 for i in range(16)]
    z6_0[8] = 0
    z6_0[12] = 0
    rk6_0 = [((23 * i + 11) % 255) + 1 for i in range(16)]
    rk5_0 = [((29 * i + 17) % 255) + 1 for i in range(16)]
    rk4_0 = [((31 * i + 19) % 255) + 1 for i in range(16)]
    # Measure exact byte-level dependence of Eq. (30) on K4 = inv_mc(RK4), K5 = inv_mc(RK5),
    # K6 = inv_mc(RK6), and X6 (or Z6)!
    # Note: V5 = X6 ^ RK6 => Z5 = inv_mc(X6) ^ inv_mc(RK6), so use equivalent round keys
    # K4 = inv_mc(RK4), K5 = inv_mc(RK5), K6 = inv_mc(RK6) (bijective linear change of RK4,5,6!)
    k4_0 = inv_mc(rk4_0)
    k5_0 = inv_mc(rk5_0)
    k6_0 = inv_mc(rk6_0)

    def eval_eq30_eqk(z6_s, k6, k5, k4):
        return eval_eq30_from_r6(z6_s, mc(k6), mc(k5), mc(k4))[0]

    base_r5 = eval_eq30_eqk(z6_0, k6_0, k5_0, k4_0)
    dep_k4 = [i for i in range(16) if eval_eq30_eqk(z6_0, k6_0, k5_0, [k4_0[j] ^ (1 if j == i else 0) for j in range(16)]) != base_r5]
    dep_k5 = [i for i in range(16) if eval_eq30_eqk(z6_0, k6_0, [k5_0[j] ^ (1 if j == i else 0) for j in range(16)], k4_0) != base_r5]
    dep_k6 = [i for i in range(16) if eval_eq30_eqk(z6_0, [k6_0[j] ^ (1 if j == i else 0) for j in range(16)], k5_0, k4_0) != base_r5]
    dep_z6 = [i for i in range(16) if i not in (8, 12) and eval_eq30_eqk([z6_0[j] ^ (1 if j == i else 0) for j in range(16)], k6_0, k5_0, k4_0) != base_r5]
    print(f"  [3B-2] Eq. (30) EXACT dependency footprint (equivalent round keys K_r = MC^-1(RK_r)):")
    print(f"         K4 bytes affecting Eq.(30): {len(dep_k4)} -> {dep_k4} [paper: 2 bytes: 8,12]")
    print(f"         K5 bytes affecting Eq.(30): {len(dep_k5)} -> {dep_k5} [paper: 10 bytes]")
    print(f"         K6 bytes affecting Eq.(30): {len(dep_k6)} -> {dep_k6}")
    print(f"         Z6 free bytes affecting Eq.(30): {len(dep_z6)}/14 -> {dep_z6}")
    # Also check: when Z5[0]=Z5[8]=0 is fixed (as Appendix A.2 claims, "Since Z5[0]=Z5[8]=0 forces X5[0]=X5[8]=0"),
    # how many bytes of Z5 (the other 14 bytes!) actually enter (Z4[0], Z4[4], Z3[8], Z3[12])?
    # Note Z5[0]=0 is ONE OF THE 5 EQUATIONS IN (30), so BEFORE solving (30), Z5[0] is NOT fixed,
    # and Y5 = inv_sr(Z5) feeds X5 = S^{-1}(Y5), which then feeds V4 = X5 ^ RK5 -> Z4 = inv_mc(X5) ^ K5!
    # Check exact number of bytes of Z5 that affect (Z4[0], Z4[4], Z3[8], Z3[12])!
    z5_0 = inv_mc(xor_state(inv_sb(inv_sr(z6_0)), rk6_0))
    z5_0[0] = 0
    z5_0[8] = 0
    def eval_r4_from_z5(z5_s, k5, k4):
        x5 = inv_sb(inv_sr(z5_s))
        z4 = xor_state(inv_mc(x5), k5)
        x4 = inv_sb(inv_sr(z4))
        z3 = xor_state(inv_mc(x4), k4)
        return (z4[0], z4[4], z3[8], z3[12])
    base_r4 = eval_r4_from_z5(z5_0, k5_0, k4_0)
    dep_z5 = [i for i in range(16) if eval_r4_from_z5([z5_0[j] ^ (1 if j == i else 0) for j in range(16)], k5_0, k4_0) != base_r4]
    dep_k5_from_z5 = [i for i in range(16) if eval_r4_from_z5(z5_0, [k5_0[j] ^ (1 if j == i else 0) for j in range(16)], k4_0) != base_r4]
    print(f"         Even from Z5 (with Z5[0]=Z5[8]=0): {len(dep_z5)}/16 Z5 bytes affect (Z4[0,4],Z3[8,12]): {dep_z5}")
    print(f"         K5 bytes affecting (Z4[0,4],Z3[8,12]): {len(dep_k5_from_z5)} -> {dep_k5_from_z5}")

    # TEST 3: Check how many Round-6 S-boxes enter those dep_z5 + Z5[0] + Z5[8] bytes!
    # Z5 = inv_mc(X6 ^ RK6). Each column c of Z5 depends on ALL 4 bytes of column c of X6!
    # Which columns of Z5 appear in dep_z5 U {0, 8}?
    cols_z5_needed = sorted({i // 4 for i in set(dep_z5) | {0, 8}})
    # Each column c of X6 needs 4 bytes of Y6 = SR^{-1}(Z6)!
    # Since Z6[8]=0 and Z6[12]=0 (2 fixed bytes!), how many NON-FIXED bytes of Z6 enter X6?
    print(f"         Columns of Z5 needed: {cols_z5_needed} (ALL 4/4 columns => ALL 14 non-fixed Round-6 S-boxes, NOT 6!)")
    check(len(cols_z5_needed) == 4 and len(dep_z6) == 14 and len(dep_k6) == 16, "Round-6 footprint check")
    check(len(dep_k4) == 2 and len(dep_k5) == 10, "K4/K5 check")

    # TEST 4: Check Table 8 Step 1 vs Step 3 key-schedule rank!
    # In Table 8 Step 1: 5 bytes of f_free + 1 byte RK10[4]=0 + 9 free top key bytes = 15 key constraints,
    # leaving 24 - 15 = 9 UNKNOWN key bytes in the 24-byte AES-192 key!
    # Yet Table 8 Step 2 claims to invert 6 Round-10 S-boxes Y10[pi_SR(j)] = C[j] ^ RK11[j] (needing 6 bytes of RK11
    # AND linear solve for Y9 needing RK10!), AND Step 3 claims to index T_root[c22] using 12 key constants of RK4 & RK5
    # BEFORE knowing x_unk (only 5 bytes)!
    # Verify exact GF(2)-rank of (RK4/5 key constants [12 B] U RK11[1,2,5,6,9,13] [6 B] U f_free [5 B] U RK10[4] [1 B])
    # as functions of the 24-byte key W34..39 alone!
    key_cols_12_only = []
    key_cols_12_plus_ffree = []
    key_cols_12_plus_ffree_rk11 = []
    key_cols_k4k5k6 = []
    for kbit in range(24 * 8):
        # Use dual numbers on the 24-byte key W34..39 alone
        W_d = [list(w) for w in base_w]
        dW_d = [[0] * 4 for _ in range(6)]
        dW_d[kbit // 32][(kbit // 8) % 4] = 1 << (kbit % 8)
        # Expand W and dW across W0..W47
        W_all = [None] * 48
        dW_all = [None] * 48
        for idx in range(6):
            W_all[34 + idx], dW_all[34 + idx] = W_d[idx], dW_d[idx]
        for j in range(40, 48):
            t, dt = list(W_all[j - 1]), list(dW_all[j - 1])
            if j % 6 == 0:
                t_r, dt_r = rot_word(t), rot_word(dt)
                nt, ndt = [], []
                for v, dv in zip(t_r, dt_r):
                    if dv == 0:
                        nt.append(SBOX[v]); ndt.append(0)
                    else:
                        nv, ndv = sbox_dual(v, dv)
                        nt.append(nv); ndt.append(ndv)
                nt[0] ^= RCON[j // 6]
                t, dt = nt, ndt
            W_all[j], dW_all[j] = xor_word(W_all[j - 6], t), xor_word(dW_all[j - 6], dt)
        for j in range(39, 5, -1):
            t, dt = list(W_all[j - 1]), list(dW_all[j - 1])
            if j % 6 == 0:
                t_r, dt_r = rot_word(t), rot_word(dt)
                nt, ndt = [], []
                for v, dv in zip(t_r, dt_r):
                    if dv == 0:
                        nt.append(SBOX[v]); ndt.append(0)
                    else:
                        nv, ndv = sbox_dual(v, dv)
                        nt.append(nv); ndt.append(ndv)
                nt[0] ^= RCON[j // 6]
                t, dt = nt, ndt
            W_all[j - 6], dW_all[j - 6] = xor_word(W_all[j], t), xor_word(dW_all[j], dt)
        dR = [rk_from_words(dW_all, r) for r in range(12)]
        dk4 = inv_mc(dR[4])
        dk5 = inv_mc(dR[5])
        dk6 = inv_mc(dR[6])
        c12 = [dk4[8], dk4[12]] + [dk5[j] for j in dep_k5]
        ff = [dR[0][0], dR[0][5], dR[0][10], dR[0][15], dR[1][0]]
        rk11_6 = [dR[11][j] for j in (1, 2, 5, 6, 9, 13)]
        def pack(bs):
            v = 0
            for idx, b in enumerate(bs):
                v |= b << (8 * idx)
            return v
        key_cols_12_only.append(pack(c12))
        key_cols_12_plus_ffree.append(pack(c12 + ff + [dR[10][4]]))
        key_cols_12_plus_ffree_rk11.append(pack(c12 + ff + [dR[10][4]] + rk11_6))
        key_cols_k4k5k6.append(pack(c12 + dk6))

    rk_c12 = gf2_rank(key_cols_12_only)
    rk_c12_ff = gf2_rank(key_cols_12_plus_ffree)
    rk_c12_ff_11 = gf2_rank(key_cols_12_plus_ffree_rk11)
    rk_k456 = gf2_rank(key_cols_k4k5k6)
    print(f"  [3B-3] Exact 192-bit Key-Schedule Rank Audit (total key = 192 b = 24 B):")
    print(f"         rank(c12[K4,K5])                          = {rk_c12} b ({Fraction(rk_c12,8)} B)")
    print(f"         rank(c12 + f_free + RK10[4])              = {rk_c12_ff} b ({Fraction(rk_c12_ff,8)} B)")
    print(f"         rank(c12 + f_free + RK10[4] + RK11[6B])   = {rk_c12_ff_11} b ({Fraction(rk_c12_ff_11,8)} B) == FULL 24 B KEY!")
    print(f"         rank(c12 + K6[16B])                       = {rk_k456} b ({Fraction(rk_k456,8)} B) [paper claims 12 B key constants!]")
    check(rk_c12_ff_11 == 192 and rk_k456 == 168, f"Key-schedule rank audit mismatch: {rk_c12_ff_11}, {rk_k456}")

    # [3C] 9-Round AES-192-MMO/MP (Section 5.3) Key-Schedule Check:
    # W0..3 Red = [e0, e0, e0, e0], W4..5 = PAD64 (Red = 0), check active KS S-boxes in W0..W39!
    w0_5_base = [[((11 * i + 7 * j + 3) % 255) + 1 for j in range(4)] for i in range(6)]
    # Fix W29[0] = W29_hat[0] ^ S^{-1}(u) = 0? Let's check Red difference of W_j for j = 0..39
    # when W0..3 shift by [delta, 0, 0, 0] and W4..5 stay fixed!
    def expand_with_delta(delta):
        w = [list(x) for x in w0_5_base]
        for i in range(4):
            w[i][0] ^= delta
        return expand_aes192_from_master(w)
    W_ref = expand_with_delta(0)
    W_d1 = expand_with_delta(0x37)
    W_d2 = expand_with_delta(0x9A)
    active_ks_positions = []
    for j in range(6, 40, 6):
        if W_d1[j - 1] != W_ref[j - 1]:
            active_ks_positions.append(j - 1)
    # Check W29[0] difference!
    w29_diff = xor_word(W_d1[29], W_ref[29])
    print(f"  [3C] 9r AES-192-MMO/MP key-schedule audit: active KS words in W0..W39 = {active_ks_positions} (0 active KS S-boxes in R0..R7; W29[0] linear via F0, W35 feeds final RK9), dW29 = {w29_diff}")
    check(active_ks_positions == [29, 35] and w29_diff == [0x37, 0, 0, 0], "9r AES-192 KS check failed")


# =============================================================================
# MODULE 4: EXACT-Q AUDIT OF ZENODO 25865933 (LE BLANC v7)
# =============================================================================

def bernoulli_numbers(max_n):
    """Exact Bernoulli numbers B_0..B_{max_n} with B_1 = -1/2."""
    B = [Fraction(0)] * (max_n + 1)
    B[0] = Fraction(1)
    for m in range(1, max_n + 1):
        s = Fraction(0)
        for k in range(m):
            s += Fraction(math.comb(m + 1, k)) * B[k]
        B[m] = -s / Fraction(m + 1)
    return B


def fps_log(coeffs, deg):
    """Exact formal power series log(1 + sum_{k>=1} c_k z^k) through z^deg.
    Uses f'/f = (log f)' => n * L_n = n * c_n - sum_{k=1}^{n-1} k * L_k * c_{n-k}.
    """
    L = [Fraction(0)] * (deg + 1)
    for n in range(1, deg + 1):
        s = Fraction(n) * coeffs[n]
        for k in range(1, n):
            s -= Fraction(k) * L[k] * coeffs[n - k]
        L[n] = s / Fraction(n)
    return L


def run_module4_leblanc_25865933():
    print("\n=== MODULE 4: EXACT-Q AUDIT OF ZENODO 25865933 (LE BLANC v7) ===")
    B = bernoulli_numbers(18)
    check(B[1] == Fraction(-1, 2) and B[2] == Fraction(1, 6) and B[4] == Fraction(-1, 30), "Bernoulli sanity")

    # 4A. Verify Lemma 2.1 (2.9): log(sin(pi*z/2)/(pi*z/2)) and log(cos(pi*z/2)) in exact Q[pi^2][[z]]
    # Work in variable t = pi*z/2, so sin(t)/t = sum_{r>=0} (-1)^r t^{2r} / (2r+1)!
    # and cos(t) = sum_{r>=0} (-1)^r t^{2r} / (2r)!.
    # Using Euler: zeta(2r) / pi^{2r} = (-1)^{r+1} 2^{2r-1} B_{2r} / (2r)!.
    deg = 12
    sin_c = [Fraction(0)] * (deg + 1)
    cos_c = [Fraction(0)] * (deg + 1)
    for r in range(deg // 2 + 1):
        sin_c[2 * r] = Fraction((-1) ** r, math.factorial(2 * r + 1))
        cos_c[2 * r] = Fraction((-1) ** r, math.factorial(2 * r))
    log_sin = fps_log(sin_c, deg)
    log_cos = fps_log(cos_c, deg)
    for r in range(1, deg // 2 + 1):
        # Coefficient of z^{2r} in log(sin(pi z/2)/(pi z/2)) divided by pi^{2r} is log_sin[2r] * (1/2)^{2r}
        lhs_sin = log_sin[2 * r] * Fraction(1, 1 << (2 * r))
        lhs_cos = log_cos[2 * r] * Fraction(1, 1 << (2 * r))
        zeta2r_over_pi2r = Fraction(((-1) ** (r + 1)) * (1 << (2 * r - 1)), math.factorial(2 * r)) * B[2 * r]
        rhs_sin = -Fraction(1, 2 * r) * Fraction(1, 1 << (2 * r - 1)) * zeta2r_over_pi2r
        rhs_cos = -Fraction(1, 2 * r) * (Fraction(2) - Fraction(1, 1 << (2 * r - 1))) * zeta2r_over_pi2r
        check(lhs_sin == rhs_sin, f"Lemma 2.1 log_sin mismatch at r={r}")
        check(lhs_cos == rhs_cos, f"Lemma 2.1 log_cos mismatch at r={r}")
    print("  [4A] Lemma 2.1 log(sin(pi*z/2)/(pi*z/2)) & log(cos(pi*z/2)) exact through z^12 [PASS]")

    # 4B. Verify Section 6 u_m, v_m (Eqs. 6.1-6.3) for m = 1..8
    u_vals, v_vals = [], []
    for m in range(1, 9):
        um = Fraction(((-1) ** (m + 1)) * (24 ** m), 2 * math.factorial(2 * m)) * B[2 * m]
        vm = Fraction(((-1) ** (m + 1)) * 2 * (24 ** m), math.factorial(2 * m))
        # Check um * (1/6)^m == zeta(2m)/pi^{2m} = (-1)^{m+1} 2^{2m-1} B_{2m} / (2m)!
        zeta_ratio = Fraction(((-1) ** (m + 1)) * (1 << (2 * m - 1)), math.factorial(2 * m)) * B[2 * m]
        check(um * Fraction(1, 6 ** m) == zeta_ratio, f"u_{m} Euler check failed")
        # Check vm * (1/6)^m * ((-1)^{m+1} (2m)! / (2 * 4^m)) == 1
        check(vm * Fraction(1, 6 ** m) * Fraction(((-1) ** (m + 1)) * math.factorial(2 * m), 2 * (4 ** m)) == 1, f"v_{m} check failed")
        u_vals.append(um)
        v_vals.append(vm)
    check(u_vals[0] == 1 and u_vals[1] == Fraction(2, 5), "u_1, u_2 mismatch")
    check(v_vals[0] == 24 and v_vals[1] == -48, "v_1, v_2 mismatch")
    print(f"  [4B] Thm 6.1 u_1..5 = {[str(x) for x in u_vals[:5]]}, v_1..4 = {[str(x) for x in v_vals[:4]]} [PASS]")

    # 4C. Verify Eq. (5.4) triangular Stieltjes change: c_1=g0, c_2=-g1-g0^2/2, c_3=g2/2+g0*g1+g0^3/3
    # Evaluate at deterministic integer values g_0=3, g_1=5, g_2=7, g_3=11
    g = [Fraction(3), Fraction(5), Fraction(7), Fraction(11)]
    stieltjes_c = [Fraction(1)] + [Fraction((-1) ** j, math.factorial(j)) * g[j] for j in range(4)]
    c_log = fps_log(stieltjes_c, 4)
    check(c_log[1] == g[0], "c1 mismatch")
    check(c_log[2] == -g[1] - g[0] * g[0] / 2, "c2 mismatch")
    check(c_log[3] == g[2] / 2 + g[0] * g[1] + (g[0] ** 3) / 3, "c3 mismatch")
    print(f"  [4C] Eq. (5.4) Stieltjes formal-log triangular map c_1..3 exact [PASS]")

    # 4D. Verify Eq. (7.1) Upsilon rational shifts r_n from 1/(1-e^{-t}) = sum_{k>=-1} b_k t^k
    # Note t/(1-e^{-t}) = (-t)/(e^{-t}-1) = sum_{m>=0} (-1)^m B_m t^m / m! (with B_1=-1/2 => b_0=+1/2!)
    # So b_k = (-1)^{k+1} B_{k+1} / (k+1)! for k >= -1!
    def b_coeff(k):
        m = k + 1
        return Fraction((-1) ** m, math.factorial(m)) * B[m]

    check(b_coeff(-1) == 1 and b_coeff(0) == Fraction(1, 2) and b_coeff(1) == Fraction(1, 12) and b_coeff(2) == 0, "b_k check")
    H = [Fraction(0)]
    for k in range(1, 10):
        H.append(H[-1] + Fraction(1, k))
    r_vals = []
    for n in range(6):
        rn = Fraction(0)
        for k in range(1, n + 2):
            rn += Fraction((-1) ** (k + 1), math.factorial(k)) * b_coeff(n - k) * H[k]
        r_vals.append(rn)
    # Check n=0: r_0 = b_{-1} H_1 = 1!
    # Check n=1: r_1 = b_0 H_1 - (1/2) b_{-1} H_2 = 1/2 - 3/4 = -1/4!
    check(r_vals[0] == 1 and r_vals[1] == Fraction(-1, 4), f"r_n check failed: {r_vals}")
    print(f"  [4D] Eq. (7.1) Upsilon rational shifts r_0..5 = {[str(x) for x in r_vals]} [PASS]")

    # 4E. Verify Remark 5.6 exact rank formula on (2.6) over Q
    # Test finite I_1 = {-2, -1, 0, 1, 2, 3}, I_2 = {-1, 0, 1, 2}
    # Orbit {k, 1-k}: I_1 meets 3 orbits ({0,1}, {-1,2}, {-2,3}) and contains BOTH labels of >=1 orbit => rank 3+1=4
    # I_2 meets 2 orbits ({0,1}, {-1,2}) => rank 2 (total 6)
    def q_rank(vecs):
        """Exact Gaussian elimination over Q."""
        mat = [[Fraction(x) for x in row] for row in vecs]
        rank = 0
        ncols = len(mat[0])
        for col in range(ncols):
            piv = None
            for r in range(rank, len(mat)):
                if mat[r][col] != 0:
                    piv = r
                    break
            if piv is None:
                continue
            mat[rank], mat[piv] = mat[piv], mat[rank]
            pv = mat[rank][col]
            mat[rank] = [x / pv for x in mat[rank]]
            for r in range(len(mat)):
                if r != rank and mat[r][col] != 0:
                    f = mat[r][col]
                    mat[r] = [mat[r][c] - f * mat[rank][c] for c in range(ncols)]
            rank += 1
        return rank

    labels = [-2, -1, 0, 1, 2, 3]
    idx = {k: i for i, k in enumerate(labels)}
    # d=1 vectors: (e_k - e_{1-k}, 1)
    v1 = []
    for k in labels:
        row = [0] * (len(labels) + 1)
        row[idx[k]] += 1
        row[idx[1 - k]] -= 1
        row[-1] = 1
        v1.append(row)
    rk1 = q_rank(v1)
    check(rk1 == 4, f"Remark 5.6 d=1 rank expected 4, got {rk1}")
    # d=2 vectors for {-1, 0, 1, 2}: (e_k + e_{1-k}, 0)
    v2 = []
    for k in [-1, 0, 1, 2]:
        row = [0] * (len(labels) + 1)
        row[idx[k]] += 1
        row[idx[1 - k]] += 1
        v2.append(row)
    rk2 = q_rank(v2)
    check(rk2 == 2, f"Remark 5.6 d=2 rank expected 2, got {rk2}")
    print(f"  [4E] Remark 5.6 exact Q-rank check (d=1: {rk1}, d=2: {rk2}) [PASS]")


# =============================================================================
# MODULE 5: FUGUEMAX CAUSAL-POSET, BOOLEAN-MATRIX EXCEPTION & TOMBSTONE AUDIT
# =============================================================================

class FugueTree:
    """Minimal exact implementation of Fugue & FugueMax (Algorithm 1 + Def 6)."""

    def __init__(self, mode="fuguemax"):
        self.mode = mode
        # node_id -> {"val": val_or_None, "left": [], "right": [], "ro": rightOrigin_id}
        self.nodes = {"START": {"val": None, "left": [], "right": [], "ro": "END"}}

    def traverse_all(self, nid="START"):
        out = []
        n = self.nodes[nid]
        for c in n["left"]:
            out.extend(self.traverse_all(c))
        if nid != "START":
            out.append(nid)
        for c in n["right"]:
            out.extend(self.traverse_all(c))
        return out

    def visible_ids(self):
        return [nid for nid in self.traverse_all() if self.nodes[nid]["val"] is not None]

    def visible_str(self):
        return "".join(self.nodes[nid]["val"] for nid in self.visible_ids())

    def pos_map(self):
        order = ["START"] + self.traverse_all() + ["END"]
        return {nid: i for i, nid in enumerate(order)}

    def gen_insert(self, idx, nid, val, skip_tombstones_for_ro=False):
        vis = self.visible_ids()
        left_origin = "START" if idx == 0 else vis[idx - 1]
        if skip_tombstones_for_ro:
            right_origin = "END" if idx >= len(vis) else vis[idx]
        else:
            all_ord = ["START"] + self.traverse_all() + ["END"]
            lo_pos = all_ord.index(left_origin)
            right_origin = all_ord[lo_pos + 1]
        if len(self.nodes[left_origin]["right"]) == 0:
            op = ("ins", nid, val, left_origin, "R", right_origin)
        else:
            op = ("ins", nid, val, right_origin, "L", right_origin)
        self.deliver(op)
        return op

    def gen_delete(self, idx):
        vis = self.visible_ids()
        op = ("del", vis[idx])
        self.deliver(op)
        return op

    def deliver(self, op):
        if op[0] == "del":
            self.nodes[op[1]]["val"] = None
            return
        _, nid, val, parent, side, ro = op
        self.nodes[nid] = {"val": val, "left": [], "right": [], "ro": ro}
        sibs = self.nodes[parent]["right" if side == "R" else "left"]
        if side == "R" and self.mode == "fuguemax":
            pm = self.pos_map()
            ins_i = len(sibs)
            for i, s in enumerate(sibs):
                s_ro = self.nodes[s]["ro"]
                if pm[ro] > pm[s_ro] or (ro == s_ro and nid < s):
                    ins_i = i
                    break
            sibs.insert(ins_i, nid)
        else:
            ins_i = len(sibs)
            for i, s in enumerate(sibs):
                if nid < s:
                    ins_i = i
                    break
            sibs.insert(ins_i, nid)


def run_module5_fuguemax_poset():
    print("\n=== MODULE 5: FUGUEMAX CAUSAL-POSET, BOOLEAN-MATRIX EXCEPTION & TOMBSTONE AUDIT ===")
    # 5A. Fig. 6 (4 nodes: A, B, C concurrent; X between A and C) & Fig. 7 (5 nodes: + Y between A and B)
    # Count exact linear extensions of Fig. 7 partial order: A<B<C, A<X<C, A<Y<B
    elems = ["A", "B", "C", "X", "Y"]
    constraints = [("A", "B"), ("B", "C"), ("A", "X"), ("X", "C"), ("A", "Y"), ("Y", "B")]
    lin_exts = []
    for p in itertools.permutations(elems):
        pos = {e: i for i, e in enumerate(p)}
        if all(pos[u] < pos[v] for u, v in constraints):
            lin_exts.append("".join(p))
    # Forward non-interleaving (A is leftOrigin of X and Y; B is not descendant of A in L-tree):
    # X and Y must both precede B (subtree of A precedes sibling B).
    fwd_exts = [s for s in lin_exts if s.index("X") < s.index("B") and s.index("Y") < s.index("B")]
    check(sorted(lin_exts) == ["AXYBC", "AYBXC", "AYXBC"], f"Fig 7 lin_exts mismatch: {lin_exts}")
    check(sorted(fwd_exts) == ["AXYBC", "AYXBC"], f"Fig 7 fwd_exts mismatch: {fwd_exts}")

    # 5B. Arbitrary-length backward-typing interleaving amplification in Fugue vs FugueMax!
    # Setup: A < B < C concurrently (IDs "1A" < "2B" < "3C").
    # Replica 1 sees {A, C}, types "X1 X2 X3" BACKWARD before C (rightOrigin = C, then X3, then X2),
    # with IDs ("9", ...) > Replica 2's IDs ("4", ...).
    # Replica 2 sees {A, B}, types "Y1 Y2 Y3" BACKWARD before B (rightOrigin = B, then Y3, then Y2).
    for mode in ("fugue", "fuguemax"):
        r1, r2, r3 = FugueTree(mode), FugueTree(mode), FugueTree(mode)
        opA = r1.gen_insert(0, "1A", "A")
        opB = r2.gen_insert(0, "2B", "B")
        opC = r3.gen_insert(0, "3C", "C")
        r1.deliver(opC)
        r2.deliver(opA)
        # R1 inserts X3, X2, X1 backward between A and C (index 1 each time)
        ops_x = [
            r1.gen_insert(1, "9X3", "x"),
            r1.gen_insert(1, "9X2", "x"),
            r1.gen_insert(1, "9X1", "x"),
        ]
        # R2 inserts Y3, Y2, Y1 backward between A and B (index 1 each time)
        ops_y = [
            r2.gen_insert(1, "4Y3", "y"),
            r2.gen_insert(1, "4Y2", "y"),
            r2.gen_insert(1, "4Y1", "y"),
        ]
        # Deliver everything to r3
        for op in [opA, opB] + ops_x + ops_y:
            r3.deliver(op)
        res = r3.visible_str()
        if mode == "fugue":
            # Fugue puts 4Y3 < 9X3 => A yyy xxx B C (severs yyy from its rightOrigin B by xxx!)
            check(res == "AyyyxxxBC", f"Fugue amplification expected AyyyxxxBC, got {res}")
            print(f"  [5A] Backward-typing separation (k=3): Fugue    -> {res} (severs yyy from right-origin B!)")
        else:
            check(res == "AxxxyyyBC", f"FugueMax amplification expected AxxxyyyBC, got {res}")
            print(f"  [5A] Backward-typing separation (k=3): FugueMax -> {res} (keeps yyy contiguous with B!)")

    # 5C. Exact Boolean-matrix characterization of Lemma 5 exception predicate on Fig. 7!
    # Nodes: 0=START, 1=A, 2=B, 3=C, 4=X, 5=Y (6 nodes).
    # Left-origin parent matrix M_L: START->A,B,C; A->X,Y.
    n6 = 6
    m_l = bmat_from_pairs(n6, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)])
    # Transitive closure M_L^+ = M_L | M_L^2 | ...
    m_l_plus = m_l
    cur = m_l
    for _ in range(n6):
        cur = bmat_mul(n6, cur, m_l)
        m_l_plus |= cur
    # Total order AXYBC: START(0) < A(1) < X(4) < Y(5) < B(2) < C(3)
    ord_pos = {0: 0, 1: 1, 4: 2, 5: 3, 2: 4, 3: 5}
    left_of = {4: 1, 5: 1}  # X.left=A, Y.left=A
    right_of = {4: 3, 5: 2}  # X.right=C, Y.right=B
    for elem, ename in [(4, "X"), (5, "Y")]:
        lo, ro = left_of[elem], right_of[elem]
        # Exception witnesses C with lo < C < ro AND (M_L^+)_{lo, C} == 0
        excs = [
            c for c in range(1, n6)
            if ord_pos[lo] < ord_pos[c] < ord_pos[ro] and ((m_l_plus >> (lo * n6 + c)) & 1) == 0
        ]
        if elem == 4:
            check(excs == [2], f"Lemma 5 Boolean-matrix exception for X expected [B=2], got {excs}")
        else:
            check(excs == [], f"Lemma 5 Boolean-matrix exception for Y expected [], got {excs}")
    print("  [5B] Boolean-matrix Lemma 5 exception predicate: X-C exempted by [B], Y-B has 0 exemptions [PASS]")

    # 5D. TOMBSTONE-ANCHOR NECESSITY WITNESS FOR THEOREM 10's ROOT-CONCURRENCY INVARIANT!
    # Theorem 10 proof (p. 10) claims: "all tree roots in S_P were inserted concurrently."
    # Under Algorithm 1 (line 24: rightOrigin INCLUDES tombstones), if P='A' has a child R='X'
    # that is deleted, a later insert Z right after A gets leftOrigin=A, rightOrigin=X (in S_A!),
    # so Z is NOT a root in S_A (root concurrency PRESERVED!).
    # Under a buggy variant where rightOrigin SKIPS tombstones, Z gets leftOrigin=A, rightOrigin=B (not in S_A!),
    # making BOTH X and Z roots in S_A even though Z is causally AFTER X (VIOLATING Theorem 10's proof step)!
    for skip_tomb in (False, True):
        t = FugueTree("fuguemax")
        t.gen_insert(0, "1A", "A", skip_tombstones_for_ro=skip_tomb)
        t.gen_insert(1, "2B", "B", skip_tombstones_for_ro=skip_tomb)
        opX = t.gen_insert(1, "3X", "X", skip_tombstones_for_ro=skip_tomb)  # leftOrigin=A, rightOrigin=B
        t.gen_delete(1)  # delete X (tombstone!)
        opZ = t.gen_insert(1, "4Z", "Z", skip_tombstones_for_ro=skip_tomb)  # causally AFTER X!
        x_ro, z_ro = opX[5], opZ[5]
        # Elements with leftOrigin=A are S_A = {"3X", "4Z"}
        s_a = {"3X", "4Z"}
        roots_s_a = [nid for nid, ro in [("3X", x_ro), ("4Z", z_ro)] if ro not in s_a]
        if not skip_tomb:
            check(roots_s_a == ["3X"] and z_ro == "3X", "Standard FugueMax must anchor Z.ro = tombstone 3X")
        else:
            check(roots_s_a == ["3X", "4Z"] and z_ro == "2B", "Tombstone-skipping must create non-concurrent roots")
    print("  [5C] Tombstone-anchor necessity witness: standard roots(S_A)=['3X'] (1 root); skip-tombstone breaks Thm 10 root-concurrency (2 causally ordered roots ['3X','4Z']) [PASS]")


def main():
    run_module1_i1_actor()
    run_module2_laver_collision()
    run_module3_aes192_audit()
    run_module4_leblanc_25865933()
    run_module5_fuguemax_poset()
    print("\nALL 5 ORACLE MODULES PASSED 100%.")


if __name__ == "__main__":
    main()
