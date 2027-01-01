#!/usr/bin/env python3
"""Zero-shared-code adversarial verifier for Wave 3B (B1, B2, B3, C1).
Pure Python stdlib, exact integer arithmetic, zero floats, zero bare asserts.
Passes: python3 -I -B, python3 -I -O -B, python3 -I -B -W error.
"""

from itertools import combinations, permutations, product
from math import gcd


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"AUDIT FAILURE: {msg}")


# ============================================================================
# Part 1: Independent brute-force + Apéry-set numerical semigroup oracle
# ============================================================================

def bellman_apery(gens, mod_g):
    """Compute Ap(S, mod_g) for ANY chosen generator mod_g (not necessarily min!).
    Uses exact Bellman-Ford / SPFA-style relaxation (independent of Dijkstra).
    """
    others = [g for g in gens if g != mod_g]
    inf = 10 ** 30
    ap = [inf] * mod_g
    ap[0] = 0
    changed = True
    while changed:
        changed = False
        for r in range(mod_g):
            v = ap[r]
            if v == inf:
                continue
            for g in others:
                nv = v + g
                nr = nv % mod_g
                if nv < ap[nr]:
                    ap[nr] = nv
                    changed = True
    check(all(v < inf for v in ap), ("incomplete Ap", gens, mod_g))
    # Independent minimality & reachability proof check
    for r, v in enumerate(ap):
        check(v % mod_g == r, ("mod mismatch", gens, r, v))
        if r > 0:
            check(any(v - g == ap[(r - g) % mod_g] for g in others), ("no pred", gens, r, v))
        for g in others:
            check(v + g >= ap[(r + g) % mod_g], ("not minimal", gens, r, g))
    return ap


def in_sg(x, ap):
    return x >= 0 and x >= ap[x % len(ap)]


def brute_semigroup_and_betti(gens):
    """Completely independent brute-force membership, PF(S), atoms(T), and
    full factorization-graph beta_1(k[S]) without using Apéry Betti shortcut.
    """
    ap = bellman_apery(gens, gens[0])
    m = gens[0]
    frob_upper = max(ap) - m
    bound = max(ap) + max(gens)
    # Enumerate ALL factorizations up to bound by DP
    facts = [[] for _ in range(bound + 1)]
    facts[0].append((0,) * len(gens))
    for i, g in enumerate(gens):
        for n in range(g, bound + 1):
            for vec in facts[n - g]:
                nv = vec[:i] + (vec[i] + 1,) + vec[i + 1:]
                facts[n].append(nv)
    # Verify exact minimal generators
    for g in gens:
        check(len(facts[g]) == 1 and sum(facts[g][0]) == 1, ("not minimal gen", gens, g))
    s_set = {n for n in range(bound + 1) if facts[n]}
    # Exact PF(S) directly from definition: x not in S and x + g in S for all g in gens
    pf = tuple(x for x in range(1, frob_upper + 1)
               if x not in s_set and all((x + g) in s_set for g in gens))
    # Exact T = S U PF(S) and its minimal generators
    t_set = s_set | set(pf)
    atoms_t = tuple(n for n in range(1, max(gens[-1], pf[-1]) + 1)
                    if n in t_set and not any((k in t_set and (n - k) in t_set) for k in range(1, n)))
    # Exact beta_1 via full factorization graph connected components
    beta1 = 0
    betti_elts = {}
    for n in range(1, bound + 1):
        flist = facts[n]
        if len(flist) <= 1:
            continue
        # Connected components where two factorizations are adjacent iff dot-support overlaps
        n_f = len(flist)
        vis = [False] * n_f
        comps = 0
        for s_idx in range(n_f):
            if vis[s_idx]:
                continue
            comps += 1
            stack = [s_idx]
            vis[s_idx] = True
            while stack:
                u = stack.pop()
                fu = flist[u]
                for v in range(n_f):
                    if not vis[v] and any(fu[k] and flist[v][k] for k in range(len(gens))):
                        vis[v] = True
                        stack.append(v)
        if comps > 1:
            beta1 += comps - 1
            betti_elts[n] = comps - 1
    return ap, pf, atoms_t, beta1, betti_elts


def verify_b2_proof_internals(gens):
    """Explicitly check EVERY internal claim of the B2 proof on a t=4 loss witness:
    - unique lost atom b and paired atom a with b - a in PF(S)
    - H = <a, c, d> has gcd=1, t(H)=2, exact downset exclusions (alpha,0),(0,beta),(gamma,delta)
    - exact equations alpha*c = u*a + (beta-delta)*d, beta*d = w*a + (alpha-gamma)*c, gamma*c+delta*d = (u+w)*a
    - inequalities u >= k+1 >= 2, w >= 1, alpha-gamma >= 2, delta >= 2
    - ZERO binomial ties in k[S]/(t^a) and exact 7-monomial antichain
    - ALL 12 arrows E, X, Y, Z in H^+ and exact 2Z classification!
    """
    ap_min, pf, atoms_t, beta1, _ = brute_semigroup_and_betti(gens)
    check(len(gens) == 4 and len(pf) == 4, ("expected e=4,t=4", gens, pf))
    lost = [g for g in gens if g not in atoms_t]
    check(len(lost) == 1, ("expected unique lost", gens, lost))
    b = lost[0]
    a_cands = [g for g in gens if g != b and (b - g) in pf]
    check(len(a_cands) >= 1, ("expected atom diff b-a in PF", gens, pf, b))
    a = a_cands[0]
    c, d = [g for g in gens if g not in (a, b)]
    check(gcd(gcd(a, c), d) == 1, ("gcd H != 1", gens, a, c, d))

    # Compute Ap(H, a) and Ap(S, a)
    ap_h = bellman_apery((a, c, d), a)
    ap_s = bellman_apery(gens, a)
    W = ap_h[b % a]
    check((W - b) % a == 0 and W > b, ("W != b + k*a", gens, W, b, a))
    k = (W - b) // a
    check(k >= 1, ("k < 1", k))
    # Verify Ap(S, a) = (Ap(H, a) \ {W}) U {b}
    for r in range(a):
        if r == b % a:
            check(ap_s[r] == b, ("Ap(S,a) b mismatch", gens))
        else:
            check(ap_s[r] == ap_h[r], ("Ap(S,a) other mismatch", gens, r))

    # Build exact (weight, lex)-minimal downset D for Ap(H, a)
    best = {}
    max_exp = a
    for x in range(max_exp + 1):
        for y in range(max_exp + 1):
            wt = x * c + y * d
            r = wt % a
            if wt == ap_h[r]:
                cur = best.get(r)
                if cur is None or (wt, x, y) < (cur[0], cur[1], cur[2]):
                    best[r] = (wt, x, y)
    # Also check ZERO weight ties in Ap(H, a) (proves I_bar is purely monomial!)
    tie_count = 0
    for x in range(a + 1):
        for y in range(a + 1):
            wt = x * c + y * d
            if wt == ap_h[wt % a]:
                _, bx, by = best[wt % a]
                if (x, y) != (bx, by):
                    tie_count += 1
    check(tie_count == 0, ("weight tie found in Ap(H,a)!", gens, tie_count))

    D = {(x, y) for _, x, y in best.values()}
    check(len(D) == a, ("|D| != a", len(D), a))
    # Find minimal exclusions of D
    alpha = min(x for x in range(1, a + 2) if (x, 0) not in D)
    beta = min(y for y in range(1, a + 2) if (0, y) not in D)
    mixed = [(x, y) for x in range(1, alpha) for y in range(1, beta)
             if (x, y) not in D and (x - 1, y) in D and (x, y - 1) in D]
    check(len(mixed) == 1, ("expected unique mixed exclusion", gens, mixed))
    gamma, delta = mixed[0]
    # Orient c, d so W = (alpha-1, delta-1) and U = (gamma-1, beta-1)
    if (alpha - 1) * c + (delta - 1) * d != W:
        c, d = d, c
        alpha, beta = beta, alpha
        gamma, delta = delta, gamma
    check((alpha - 1) * c + (delta - 1) * d == W, ("W corner mismatch", gens))
    U = (gamma - 1) * c + (beta - 1) * d

    # Verify exact linear identities & strict bounds
    check((alpha * c - (beta - delta) * d) % a == 0, ("u eq", gens))
    u = (alpha * c - (beta - delta) * d) // a
    check((beta * d - (alpha - gamma) * c) % a == 0, ("w eq", gens))
    w = (beta * d - (alpha - gamma) * c) // a
    check(gamma * c + delta * d == (u + w) * a, ("mixed eq", gens))
    check(u >= k + 1 and w >= 1 and alpha - gamma >= 2 and delta >= 2 and gamma >= 1 and beta - delta >= 1,
          ("bound fail", gens, (alpha, beta, gamma, delta, u, w, k)))

    # Verify 7-monomial antichain in k[xb, xc, xd]: (eb, ec, ed)
    mons = [
        (0, alpha, 0),
        (0, 0, beta),
        (0, gamma, delta),
        (0, alpha - 1, delta - 1),
        (1, 1, 0),
        (1, 0, 1),
        (2, 0, 0),
    ]
    for i in range(7):
        for j in range(7):
            if i != j:
                # None divides another
                check(not all(mons[i][t] <= mons[j][t] for t in range(3)),
                      ("not antichain", gens, mons[i], mons[j]))
    check(len(atoms_t) == 7 and beta1 == 7, ("e(T) or beta1 != 7", gens, atoms_t, beta1))

    # Verify ALL 12 arrows in H^+
    E, X, Y, Z = b - a, W - c - a, W - d - a, U - a
    check(set(pf) == {E, X, Y, Z}, ("PF != {E,X,Y,Z}", gens, pf, (E, X, Y, Z)))
    in_h_pos = lambda v: v > 0 and in_sg(v, ap_h)
    arrows = [
        (E, c, d), (E, d, a), (E, d, c),
        (X, a, c), (X, a, d), (X, d, a),
        (Y, a, c), (Y, c, a), (Y, c, d),
        (Z, a, d), (Z, c, a), (Z, d, c),
    ]
    for f, g1, g2 in arrows:
        check(in_h_pos(f + g1 - g2), ("arrow fail", gens, f, g1, g2))
    # Verify 2Z identity
    check(2 * Z == (alpha + gamma - 2) * c + (beta - 2) * d + (w - 2) * a, ("2Z id", gens))
    is_2z_eq_b = (2 * Z == b)
    if is_2z_eq_b:
        check(w == 1 and gamma == 1 and beta - delta == 1 and k == 1, ("2Z=b params", gens))
    return dict(gens=gens, a=a, b=b, c=c, d=d, params=(alpha, beta, gamma, delta, u, w, k),
                is_2z_eq_b=is_2z_eq_b, b_nonmax=(b != gens[-1]), a_nonmin=(a != gens[0]))


# ============================================================================
# Part 2: Independent B3 structural checks (sharpness & non-almost-sym/non-NG)
# ============================================================================

def verify_b3_structural():
    # 1. t=3 witness with atom diff: <4,6,7,9>
    _, pf1, atoms1, beta1, _ = brute_semigroup_and_betti((4, 6, 7, 9))
    check(pf1 == (2, 3, 5) and atoms1 == (2, 3) and beta1 == 6, ("<4,6,7,9>", pf1, atoms1, beta1))

    # 2. t=3 witness that is NEITHER almost symmetric NOR nearly Gorenstein, with 2x = z < F!
    g2 = (11, 13, 14, 18)
    ap2, pf2, atoms2, beta2, _ = brute_semigroup_and_betti(g2)
    check(pf2 == (15, 30, 34) and 15 + 15 == 30 and 30 < 34, ("<11,13,14,18>", pf2))
    # Check NOT almost symmetric (34 - 15 = 19 not in PF)
    check((34 - 15) not in pf2, ("should not be almost sym", pf2))
    # Check NOT nearly Gorenstein (Moscariello-Strazzanti criterion: forall g_i exists f in PF s.t. g_i + f' - f in S forall f' in PF)
    is_ng = all(any(all(in_sg(gi + fp - f, ap2) for fp in pf2) for f in pf2) for gi in g2)
    check(not is_ng, ("<11,13,14,18> should not be nearly Gorenstein!",))

    # 3. e=5 sharpness witness at t=4: <5,6,7,8,9> and non-ordinary <6,7,8,9,11>
    ap5, pf5, _, _, _ = brute_semigroup_and_betti((5, 6, 7, 8, 9))
    check(pf5 == (1, 2, 3, 4) and not in_sg(1 + 1, ap5), ("e=5 witness", pf5))
    # Also 5-atom B1 sharpness witness <10,11,13,14,29> (t=6 with lost atom 29)
    _, pf5b, atoms5b, beta5b, _ = brute_semigroup_and_betti((10, 11, 13, 14, 29))
    check(len(pf5b) == 6 and 29 not in atoms5b and beta5b == 12, ("B1 e=5 witness", pf5b, atoms5b, beta5b))

    # 4. Verify exact RF-digraph (Dx, Dy) classification for B3 without atom differences
    def pure_inj(adj):
        ts = [adj[i][0] for i in range(4) if len(adj[i]) == 1]
        return len(ts) == len(set(ts))

    def canon1(adj):
        best = None
        for p in permutations(range(4)):
            inv = [0] * 4
            for i, v in enumerate(p):
                inv[v] = i
            g = tuple(tuple(sorted(inv[j] for j in adj[p[i]])) for i in range(4))
            if best is None or g < best:
                best = g
        return best

    def canon2(a1, a2):
        best = None
        for p in permutations(range(4)):
            inv = [0] * 4
            for i, v in enumerate(p):
                inv[v] = i
            g1 = tuple(tuple(sorted(inv[j] for j in a1[p[i]])) for i in range(4))
            g2 = tuple(tuple(sorted(inv[j] for j in a2[p[i]])) for i in range(4))
            c = (g1, g2) if g1 <= g2 else (g2, g1)
            if best is None or c < best:
                best = c
        return best

    pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    diag_surv = set()
    for bits in product((0, 1, 2), repeat=6):
        adj = [[] for _ in range(4)]
        for (i, j), b in zip(pairs, bits):
            if b == 1:
                adj[i].append(j)
            elif b == 2:
                adj[j].append(i)
        if all(len(a) >= 1 for a in adj) and pure_inj(adj):
            diag_surv.add(canon1([tuple(sorted(a)) for a in adj]))
    # Every diagonal digraph has a pure-power 2-path u -> v -> w
    for adj in diag_surv:
        has_2path = any(len(adj[u]) == 1 and len(adj[adj[u][0]]) == 1 for u in range(4))
        check(has_2path, ("diag missing 2-path", adj))

    mixed_surv = set()
    for mask in range(1 << 12):
        ax = [[] for _ in range(4)]
        ay = [[] for _ in range(4)]
        idx = 0
        for i in range(4):
            for j in range(4):
                if i == j:
                    continue
                if (mask >> idx) & 1:
                    ax[i].append(j)
                else:
                    ay[j].append(i)
                idx += 1
        if not (all(ax) and all(ay) and pure_inj(ax) and pure_inj(ay)):
            continue
        # No shared pure-power edge (i -> j) when x != y
        if any(len(ax[i]) == 1 and len(ay[i]) == 1 and ax[i][0] == ay[i][0] for i in range(4)):
            continue
        mixed_surv.add(canon2([tuple(sorted(a)) for a in ax], [tuple(sorted(a)) for a in ay]))
    check(len(diag_surv) == 5 and len(mixed_surv) == 8,
          ("RF pattern counts", len(diag_surv), len(mixed_surv)))
    return len(diag_surv), len(mixed_surv)


# ============================================================================
# Part 3: Independent from-scratch meet-semilattice braid (Theorem C1)
# ============================================================================

def build_meet_from_leq(leq_matrix):
    """Build meet table directly from a k x k partial-order matrix (0=vacancy, 1..k=colors).
    Independently certifies reflexivity, antisymmetry, transitivity, and unique GLB.
    """
    k = len(leq_matrix)
    # Verify poset axioms
    for i in range(k):
        check(leq_matrix[i][i] == 1, ("not reflexive", i))
        for j in range(k):
            if leq_matrix[i][j] and leq_matrix[j][i]:
                check(i == j, ("not antisymmetric", i, j))
            for u in range(k):
                if leq_matrix[i][j] and leq_matrix[j][u]:
                    check(leq_matrix[i][u] == 1, ("not transitive", i, j, u))
    # Compute meets on 1..k (0 = vacancy)
    meet = [[0] * (k + 1) for _ in range(k + 1)]
    for x in range(k):
        for y in range(k):
            lbs = [z for z in range(k) if leq_matrix[z][x] and leq_matrix[z][y]]
            glbs = [z for z in lbs if all(leq_matrix[w][z] for w in lbs)]
            if len(glbs) != 1:
                return None  # Not a meet-semilattice
            meet[x + 1][y + 1] = glbs[0] + 1
    return meet


def r_switch(meet, x, y):
    if x == 0 or y == 0:
        return y, x
    return x, meet[x][y]


def verify_braid_axioms(meet, k):
    for x in range(k + 1):
        for y in range(k + 1):
            for z in range(k + 1):
                a, b = r_switch(meet, x, y)
                c, d = r_switch(meet, b, z)
                lhs = (*r_switch(meet, a, c), d)
                u, v = r_switch(meet, y, z)
                w, t = r_switch(meet, x, u)
                rhs = (w, *r_switch(meet, t, v))
                check(lhs == rhs, ("braid fail", x, y, z, lhs, rhs))


def layer_step(state, meet, parity):
    """Apply even-start (parity=0) or odd-start (parity=1) bonds on ring of length 2m."""
    L = len(state)
    out = [0] * L
    for i in range(parity, L, 2):
        j = (i + 1) % L
        out[i], out[j] = r_switch(meet, state[i], state[j])
    return tuple(out)


def whole_step(state, meet):
    return layer_step(layer_step(state, meet, 0), meet, 1)


def exact_c1_formula(m, a, b):
    if a == 0 or b == 0:
        return 0
    q, r = divmod(a - 1, b)
    return 2 * m - a + 1 + q * m + r + (m - b if r > 0 else 0)


def census_c1_independent(name, leq, m):
    """Independently compute BOTH 2-phase layer transients AND direct whole-step
    transients + periods across all (k+1)^(2m) states.
    """
    k = len(leq)
    meet = build_meet_from_leq(leq)
    check(meet is not None, ("not a meet-semilattice", name))
    verify_braid_axioms(meet, k)

    # 1. Exact layer graph on (state, phase in {0,1})
    all_states = list(product(range(k + 1), repeat=2 * m))
    layer_dist = {}   # (state, phase) -> layers to cycle
    layer_per = {}

    def solve_layer(start_node):
        if start_node in layer_dist:
            return layer_dist[start_node]
        path = []
        pos = {}
        cur = start_node
        while cur not in layer_dist and cur not in pos:
            pos[cur] = len(path)
            path.append(cur)
            st, ph = cur
            cur = (layer_step(st, meet, ph), ph ^ 1)
        if cur in layer_dist:
            d = layer_dist[cur]
            per = layer_per[cur]
            for node in reversed(path):
                d += 1
                layer_dist[node] = d
                layer_per[node] = per
        else:
            idx = pos[cur]
            per = len(path) - idx
            for node in path[idx:]:
                layer_dist[node] = 0
                layer_per[node] = per
            d = 0
            for node in reversed(path[:idx]):
                d += 1
                layer_dist[node] = d
                layer_per[node] = per
        return layer_dist[start_node]

    # 2. Direct whole-step graph on state (completely independent!)
    ws_dist = {}
    ws_per = {}

    def solve_whole(st0):
        if st0 in ws_dist:
            return ws_dist[st0]
        path = []
        pos = {}
        cur = st0
        while cur not in ws_dist and cur not in pos:
            pos[cur] = len(path)
            path.append(cur)
            cur = whole_step(cur, meet)
        if cur in ws_dist:
            d = ws_dist[cur]
            per = ws_per[cur]
            for node in reversed(path):
                d += 1
                ws_dist[node] = d
                ws_per[node] = per
        else:
            idx = pos[cur]
            per = len(path) - idx
            for node in path[idx:]:
                ws_dist[node] = 0
                ws_per[node] = per
            d = 0
            for node in reversed(path[:idx]):
                d += 1
                ws_dist[node] = d
                ws_per[node] = per
        return ws_dist[st0]

    max_layer = [[-1] * (m + 1) for _ in range(m + 1)]
    max_ws = 0
    rec_cnt = 0
    for st in all_states:
        ld = solve_layer((st, 0))
        wd = solve_whole(st)
        # Check exact bridge: whole-step transient == ceil(layer_transient / 2)
        check(wd == (ld + 1) // 2, ("layer vs whole mismatch", name, m, st, ld, wd))
        # Check eventual period divides m (in whole steps) and 2m (in layers)
        check(m % ws_per[st] == 0, ("period !| m", name, m, st, ws_per[st]))
        check((2 * m) % layer_per[(st, 0)] == 0, ("layer period !| 2m", name, m, st))
        if ld == 0:
            check(wd == 0, ("rec mismatch", name, m, st))
            rec_cnt += 1
        a = sum(1 for i in range(0, 2 * m, 2) if st[i] != 0)
        b = sum(1 for i in range(1, 2 * m, 2) if st[i] != 0)
        if ld > max_layer[a][b]:
            max_layer[a][b] = ld
        if wd > max_ws:
            max_ws = wd

    exp_rec = 2 * (k + 1) ** m - 1 + k * (2 ** m - 1) ** 2
    check(rec_cnt == exp_rec, ("recurrent count mismatch", name, m, rec_cnt, exp_rec))
    global_max_l = 0
    for a in range(m + 1):
        for b in range(m + 1):
            exp_h = exact_c1_formula(m, a, b)
            check(max_layer[a][b] == exp_h, ("H(m,a,b) mismatch", name, m, a, b, max_layer[a][b], exp_h))
            if max_layer[a][b] > global_max_l:
                global_max_l = max_layer[a][b]
    check(global_max_l == m * m + 1, ("global layer max", name, m, global_max_l))
    check(max_ws == (m * m) // 2 + 1, ("global whole-step max", name, m, max_ws))
    return len(all_states), rec_cnt


def poset_from_edges(k, edges):
    """Transitive-reflexive closure of cover edges on 0..k-1."""
    leq = [[1 if i == j else 0 for j in range(k)] for i in range(k)]
    for u, v in edges:
        leq[u][v] = 1
    for mid in range(k):
        for i in range(k):
            if leq[i][mid]:
                for j in range(k):
                    if leq[mid][j]:
                        leq[i][j] = 1
    return leq


def run_all():
    # 1. Select diverse boundary B2 witnesses (nonmax_b, nonmin_a, 2Z=b, k>=2, w>=2)
    b2_cases = [
        (7, 8, 10, 19),   # standard k=1, b=max, a=min
        (7, 9, 10, 22),   # 2Z = b (w=1, gamma=1, beta-delta=1, k=1)
        (10, 11, 13, 19), # check nonmax_b / other? Let's find guaranteed ones dynamically below!
    ]
    # Dynamically locate exact boundary witnesses in box <= 32
    found_nonmax_b = found_nonmin_a = found_k2 = found_2z_b_nonmin = None
    for g in combinations(range(6, 33), 4):
        if gcd(*g) != 1:
            continue
        ap = bellman_apery(g, g[0])
        m = g[0]
        if any(ap[g[i] % m] != g[i] or any(in_sg(g[i] - g[j], ap) for j in range(1, i)) for i in range(1, 4)):
            continue
        pf = tuple(sorted(v - m for v in ap[1:] if all(v + x > ap[(v + x) % m] for x in g[1:])))
        if len(pf) != 4:
            continue
        diffs = [(g[j], g[i]) for i in range(4) for j in range(4) if g[j] - g[i] in pf]
        if not diffs:
            continue
        b, a = diffs[0]
        if b != g[-1] and found_nonmax_b is None:
            found_nonmax_b = g
        if a != g[0] and found_nonmin_a is None:
            found_nonmin_a = g
        # Check k >= 2 via Ap(H, a)
        others = tuple(x for x in g if x != b)
        if gcd(*others) == 1:
            aph = bellman_apery(others, a)
            k_val = (aph[b % a] - b) // a
            if k_val >= 2 and found_k2 is None:
                found_k2 = g
        if any(2 * p == b for p in pf) and a != g[0] and found_2z_b_nonmin is None:
            found_2z_b_nonmin = g
        if found_nonmax_b and found_nonmin_a and found_k2 and found_2z_b_nonmin:
            break

    witnesses = [(7, 8, 10, 19), (7, 9, 10, 22), found_nonmax_b, found_nonmin_a, found_k2]
    if found_2z_b_nonmin:
        witnesses.append(found_2z_b_nonmin)
    witnesses = [w for w in witnesses if w is not None]
    b2_reports = []
    for w in witnesses:
        rep = verify_b2_proof_internals(w)
        b2_reports.append(rep)
    print(f"B1/B2 deep internal proof audit: {len(b2_reports)} boundary witnesses PASSED (all 12 arrows, 0 binomial ties, 7-monomial antichain, literal beta1=e(T)=7)")
    for r in b2_reports:
        print(f"  {r['gens']} a={r['a']} b={r['b']} (alpha,beta,gamma,delta,u,w,k)={r['params']} nonmax_b={r['b_nonmax']} nonmin_a={r['a_nonmin']} 2Z=b={r['is_2z_eq_b']}")

    # 2. B3 structural & RF-pattern audit
    nd, nm = verify_b3_structural()
    print(f"B3 structural audit PASSED: non-AS/non-NG t=3 witness <11,13,14,18>, e=5 t=4 witness <5,6,7,8,9>, RF patterns=(diag:{nd}, mixed_max:{nm})")

    # 3. C1 independent verification across diverse meet-semilattices (including non-lattices!)
    # Negative control: 4-element bowtie {0,1} below {2,3} has NO unique meet for (2,3)
    bowtie = poset_from_edges(4, [(0, 2), (0, 3), (1, 2), (1, 3)])
    check(build_meet_from_leq(bowtie) is None, ("bowtie should fail meet-semilattice check",))

    posets = [
        ("chain2", poset_from_edges(2, [(0, 1)]), 5),
        ("chain3", poset_from_edges(3, [(0, 1), (1, 2)]), 3),
        ("B2_diamond", poset_from_edges(4, [(0, 1), (0, 2), (1, 3), (2, 3)]), 3),
        ("Y_nonlattice", poset_from_edges(4, [(0, 1), (1, 2), (1, 3)]), 3),
        ("N5_pentagon", poset_from_edges(5, [(0, 1), (1, 2), (2, 4), (0, 3), (3, 4)]), 2),
        ("crown6_nonlattice", poset_from_edges(6, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (2, 5), (3, 5)]), 2),
    ]
    tot_states = tot_rec = 0
    for name, leq, max_m in posets:
        for m in range(1, max_m + 1):
            ns, nr = census_c1_independent(name, leq, m)
            tot_states += ns
            tot_rec += nr

    # Large-m direct extremizer check (both layers and whole steps!)
    meet_y = build_meet_from_leq(poset_from_edges(4, [(0, 1), (1, 2), (1, 3)]))
    ext_checked = 0
    for m in (8, 13, 21):
        for a in range(1, m + 1):
            for b in range(1, m + 1):
                # Construct extremizer on colors 1 < 2 (1 = bottom, 2 = incomparable branch above 1)
                # Right rays at even sites 2*1, 2*2, ..., 2*a (mod 2m); left rays at odd sites 2*(0), 2*(-1), ..., 2*(-(b-1)) + 1 with single 1 at odd site 1
                st = [0] * (2 * m)
                for i in range(1, a + 1):
                    st[2 * (i % m)] = 2
                for j in range(b):
                    st[(2 * (-j % m) + 1) % (2 * m)] = 1 if j == 0 else 2
                st = tuple(st)
                # Simulate layer by layer until all occupied become 1 (recurrent!)
                cur = st
                ph = 0
                steps = 0
                exp_h = exact_c1_formula(m, a, b)
                while any(x == 2 for x in cur):
                    cur = layer_step(cur, meet_y, ph)
                    ph ^= 1
                    steps += 1
                    check(steps <= exp_h + 1, ("exceeded H", m, a, b, steps, exp_h))
                check(steps == exp_h, ("extremizer mismatch", m, a, b, steps, exp_h))
                ext_checked += 1
    print(f"C1 independent audit PASSED: {len(posets)} meet-semilattices (incl. 2 non-lattices) + 1 negative control, {tot_states} exact states, {tot_rec} recurrent, {ext_checked} large-m extremizers")
    print("ALL_NEON_W3B_AUDITS_PASS")


if __name__ == "__main__":
    run_all()
