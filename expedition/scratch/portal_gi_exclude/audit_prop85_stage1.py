#!/usr/bin/env python3
"""Stage-1 exact audit (GI-1): B_{r,s} witnesses, Prop 8.5 overgroup descent vs
0-shared-code brute force, Prop B.6/(B.6) finite-field moment spot-checks.
Zero bare asserts: every gate is an explicit recorded check. Always exits 0
(unless an internal error occurs); findings go to STAGE1_GI_VERDICT.json."""
import json
import math
import random
from collections import Counter
from itertools import combinations, permutations

OUT = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_gi_exclude/STAGE1_GI_VERDICT.json"
FAILURES = []


def check(name, cond, detail=""):
    if not cond:
        FAILURES.append({"check": name, "detail": str(detail)[:600]})
    return bool(cond)


# ---------------- permutation utilities: p[i] = image of i ----------------
def compose(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


def all_perms(b):
    return [tuple(p) for p in permutations(range(b))]


def subgroup_closure(gens, b):
    elems = {tuple(range(b))}
    frontier = [tuple(range(b))]
    gens = list(gens)
    while frontier:
        a = frontier.pop()
        for g in gens:
            for c in (compose(a, g), compose(g, a)):
                if c not in elems:
                    elems.add(c)
                    frontier.append(c)
    return frozenset(elems)


def all_subgroups(b):
    S = all_perms(b)
    subs = set()
    for g in S:
        subs.add(subgroup_closure([g], b))
    for g in S:
        for h in S:
            subs.add(subgroup_closure([g, h], b))
    return sorted(subs, key=lambda H: (len(H), sorted(H)))


# ---------------- Check 1: B_{r,s} witnesses ----------------
def build_B(r, s):
    """Edge xy plus r+s internally disjoint paths x-a_i-b_i-y; leaf on a_i for
    i<r, on b_i otherwise (main.txt, Figure 1 definition)."""
    adj = {0: set(), 1: set()}

    def add(u, v):
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)

    add(0, 1)
    idx = 2
    for i in range(r + s):
        a, bb, leaf = idx, idx + 1, idx + 2
        idx += 3
        add(0, a)
        add(a, bb)
        add(bb, 1)
        add(a if i < r else bb, leaf)
    return {u: sorted(adj[u]) for u in range(idx)}


def isomorphisms(G1, G2, limit=None):
    """Exact complete backtracking search (no external solver)."""
    n1, n2 = len(G1), len(G2)
    if n1 != n2:
        return []
    if sorted(len(G1[v]) for v in G1) != sorted(len(G2[v]) for v in G2):
        return []
    order = sorted(G1, key=lambda v: -len(G1[v]))
    cand = {v: [w for w in G2 if len(G2[w]) == len(G1[v])] for v in G1}
    res = []
    assign = {}
    used = set()

    def bt(k):
        if limit is not None and len(res) >= limit:
            return
        if k == len(order):
            res.append(tuple(assign[v] for v in range(n1)))
            return
        v = order[k]
        for w in cand[v]:
            if w in used:
                continue
            ok = True
            for u, uu in assign.items():
                if (u in G1[v]) != (uu in G2[w]):
                    ok = False
                    break
            if not ok:
                continue
            assign[v] = w
            used.add(w)
            bt(k + 1)
            del assign[v]
            used.discard(w)

    bt(0)
    return res


def simple_paths(G, s, t, banned):
    paths = []
    stack = [(s, (s,))]
    while stack:
        u, path = stack.pop()
        if u == t:
            paths.append(path)
            continue
        for w in G[u]:
            if w in path:
                continue
            if w in banned and w != t:
                continue
            stack.append((w, path + (w,)))
    return paths


def has_k4_subdivision(G):
    """Exact: exists 4 branch vertices and 6 pairwise internally-disjoint paths."""
    V = list(G)
    for branches in combinations(V, 4):
        bset = set(branches)
        pairs = list(combinations(branches, 2))
        plists = []
        ok = True
        for (s, t) in pairs:
            ps = [p for p in simple_paths(G, s, t, bset - {s, t})
                  if all(x not in bset for x in p[1:-1])]
            if not ps:
                ok = False
                break
            plists.append(ps)
        if not ok:
            continue
        used = set()

        def bt2(k):
            if k == len(pairs):
                return True
            for p in plists[k]:
                internal = set(p[1:-1])
                if internal & used or internal & bset:
                    continue
                used.update(internal)
                if bt2(k + 1):
                    return True
                used.difference_update(internal)
            return False

        if bt2(0):
            return True
    return False


def run_check1():
    B31, B13, B22 = build_B(3, 1), build_B(1, 3), build_B(2, 2)
    res = {"n_vertices": {k: len(g) for k, g in
                          [("B_3,1", B31), ("B_1,3", B13), ("B_2,2", B22)]}}
    degs = {k: sorted(len(g[v]) for v in g)
            for k, g in [("B_3,1", B31), ("B_1,3", B13), ("B_2,2", B22)]}
    res["degree_sequences"] = {k: v for k, v in degs.items()}
    check("C1.degseq_equal",
          degs["B_3,1"] == degs["B_1,3"] == degs["B_2,2"], degs)
    iso_31_13 = isomorphisms(B31, B13)
    iso_31_22 = isomorphisms(B31, B22)
    iso_31_31 = isomorphisms(B31, B31)
    res["iso_count_B31_B13"] = len(iso_31_13)
    res["iso_count_B31_B22"] = len(iso_31_22)
    res["aut_count_B31"] = len(iso_31_31)
    check("C1.B31_cong_B13", len(iso_31_13) > 0)
    check("C1.B31_notcong_B22", len(iso_31_22) == 0)
    check("C1.aut_nontrivial_sanity", len(iso_31_31) > 0)
    k4 = {k: has_k4_subdivision(g)
          for k, g in [("B_3,1", B31), ("B_1,3", B13), ("B_2,2", B22)]}
    res["has_K4_subdivision"] = k4
    check("C1.K4_subdivision_free", not any(k4.values()), k4)
    res["pass"] = not any(f["check"].startswith("C1.") for f in FAILURES)
    return res


# ---------------- Check 2: Prop 8.5 descent vs brute force ----------------
def coset(g, H):
    return frozenset(compose(g, h) for h in H)


def left_action(p, C):
    return frozenset(compose(p, c) for c in C)


def transports(p, M1, M2):
    """Exact multiset transport: p maps colored coset multiset M1 onto M2."""
    c1 = Counter(M1)
    c2 = Counter(M2)
    if sum(c1.values()) != sum(c2.values()):
        return False
    img = Counter()
    for (col, cs), m in c1.items():
        img[(col, left_action(p, cs))] += m
    return img == c2


def brute_force(M1, M2, b):
    return {p for p in all_perms(b) if transports(p, M1, M2)}


def orbit_parts(M, R):
    """Occupied parts: orbits of (color, coset) rows under R (left action)."""
    n = len(M)
    part_of = [None] * n
    parts = []
    for i in range(n):
        if part_of[i] is not None:
            continue
        col, cs = M[i]
        orb = set()
        for g in R:
            img = left_action(g, cs)
            for j in range(n):
                if part_of[j] is None and M[j][0] == col and M[j][1] == img:
                    orb.add(j)
        orb.add(i)
        idx = len(parts)
        for j in orb:
            part_of[j] = idx
        parts.append(sorted(orb))
    return parts


def row_key(col, cs):
    """Canonical total-order key for a (color, coset) row."""
    return (col, tuple(sorted(cs)))


def part_sig(part, M):
    return tuple(sorted(row_key(M[j][0], M[j][1]) for j in part))


def descent(M1, M2, b, true_set, step_cap):
    """Prop 8.5 skeleton: R = S_b > J > ... > Theta, occupied parts, restart
    from the ORIGINAL rows each step. Returns (final, steps, info)."""
    S = all_perms(b)
    R = frozenset(S)
    C = set(S)
    steps = 0
    halving_ok = True
    invariant_ok = True
    invariant_break_step = None
    history = []
    while True:
        if not true_set <= set(R):
            invariant_ok = False
            if invariant_break_step is None:
                invariant_break_step = steps
        parts1 = orbit_parts(M1, R)
        parts2 = orbit_parts(M2, R)
        sigs1 = [part_sig(p, M1) for p in parts1]
        sigs2 = [part_sig(p, M2) for p in parts2]

        def parts_ok(p):
            for part in parts1:
                mapped = tuple(sorted(row_key(M1[j][0], left_action(p, M1[j][1]))
                                      for j in part))
                if mapped not in sigs2:
                    return False
            return True

        C = {p for p in C if parts_ok(p)}
        if not true_set <= C:
            invariant_ok = False
            if invariant_break_step is None:
                invariant_break_step = steps
        mark = None
        for pi in range(len(parts1)):
            if sigs1.count(sigs1[pi]) == 1 and sigs1[pi] in sigs2:
                mark = pi
                break
        if mark is None or len(R) <= 1 or steps >= step_cap:
            break
        target = set()
        for j in parts1[mark]:
            target.add(M1[j][1])
        for pj in range(len(parts2)):
            if sigs2[pj] == sigs1[mark]:
                for j in parts2[pj]:
                    target.add(M2[j][1])
                break
        tf = frozenset(target)
        J = frozenset(g for g in R
                      if frozenset(left_action(g, cs) for cs in tf) == tf)
        history.append({"|R|": len(R), "|J|": len(J)})
        if len(J) >= len(R):
            break
        if len(J) > len(R) // 2:
            halving_ok = False
        R = J
        steps += 1
    final = {p for p in C if transports(p, M1, M2)}
    info = {"halving_ok": halving_ok, "invariant_ok": invariant_ok,
            "invariant_break_step": invariant_break_step,
            "history": history, "final_R_size": len(R)}
    return final, steps, info


def run_check2():
    rng = random.Random(20261118)
    res = {"families": {}, "totals": {}}
    total_pass = 0
    total_fail = 0
    counterexamples = []
    max_depth = 0
    depth_bound_ok = True
    halving_all_ok = True
    invariant_all_ok = True
    for b in (2, 3, 4):
        S = all_perms(b)
        subs = all_subgroups(b)
        orders = sorted({len(H) for H in subs})
        bound = math.floor(math.log2(math.factorial(b)))
        fams = {}

        def rand_row(ncolors):
            H = rng.choice(subs)
            g = rng.choice(S)
            return (rng.randrange(ncolors), coset(g, H))

        def rand_multiset(size, ncolors):
            return [rand_row(ncolors) for _ in range(size)]

        cases = []
        # (a) isomorphic pairs: M2 = p . M1
        for _ in range(12):
            M1 = rand_multiset(rng.randint(1, 5), 3)
            p = rng.choice(S)
            M2 = [(c, left_action(p, cs)) for (c, cs) in M1]
            rng.shuffle(M2)
            cases.append(("iso", M1, M2))
        # (b) random same-size pairs
        for _ in range(12):
            sz = rng.randint(1, 5)
            cases.append(("random", rand_multiset(sz, 3),
                          rand_multiset(sz, 3)))
        # (c) near-collisions: one coset swapped, same color/subgroup
        for _ in range(8):
            M1 = rand_multiset(rng.randint(2, 5), 2)
            M2 = list(M1)
            i = rng.randrange(len(M2))
            col, cs = M2[i]
            H = rng.choice(subs)
            M2[i] = (col, coset(rng.choice(S), H))
            cases.append(("near_collision", M1, M2))
        # (d) repeated cosets (binary multiplicities)
        for _ in range(6):
            row = rand_row(2)
            M1 = [row] * rng.randint(2, 4) + rand_multiset(2, 2)
            p = rng.choice(S)
            M2 = [(c, left_action(p, cs)) for (c, cs) in M1]
            cases.append(("repeated", M1, M2))
        # (e) empty-intersection (disjoint color palettes)
        for _ in range(4):
            M1 = [(0, cs) for (_, cs) in rand_multiset(3, 1)]
            M2 = [(1, cs) for (_, cs) in rand_multiset(3, 1)]
            cases.append(("empty_intersection", M1, M2))
        # (f) named nonabelian stabilizers for b=4: A4, D4, S3, V4
        if b == 4:
            def inv(p):
                r = [0] * len(p)
                for i, j in enumerate(p):
                    r[j] = i
                return tuple(r)
            named = {}
            for H in subs:
                if len(H) == 12:
                    named.setdefault("A4", H)
                if len(H) == 8:
                    named.setdefault("D4", H)
                if len(H) == 6:
                    named.setdefault("S3", H)
                if len(H) == 4 and all(
                        frozenset(compose(compose(g, h), inv(g)) for h in H) == H
                        for g in S):
                    named.setdefault("V4_normal", H)
            res["named_subgroups_found_b4"] = sorted(named)
            check("C2.named_subgroups_present_b4",
                  {"A4", "D4", "S3"} <= set(named), sorted(named))
            for name, H in named.items():
                for _ in range(3):
                    M1 = [(rng.randrange(2), coset(rng.choice(S), H))
                          for _ in range(rng.randint(1, 4))]
                    p = rng.choice(S)
                    M2 = [(c, left_action(p, cs)) for (c, cs) in M1]
                    cases.append(("named_" + name, M1, M2))
                    cases.append(("named_" + name + "_nc", M1,
                                  rand_multiset(len(M1), 2)))
        fam_pass = 0
        fam_fail = 0
        for tag, M1, M2 in cases:
            true_set = brute_force(M1, M2, b)
            final, steps, info = descent(M1, M2, b, true_set, bound + 2)
            max_depth = max(max_depth, steps)
            if steps > bound:
                depth_bound_ok = False
            if not info["halving_ok"]:
                halving_all_ok = False
            if not info["invariant_ok"]:
                invariant_all_ok = False
            ok = (final == true_set)
            if ok:
                fam_pass += 1
                total_pass += 1
            else:
                fam_fail += 1
                total_fail += 1
                if len(counterexamples) < 12:
                    counterexamples.append({
                        "b": b, "family": tag,
                        "missed": len(true_set - final),
                        "extra": len(final - true_set),
                        "steps": steps,
                        "invariant_ok": info["invariant_ok"],
                        "invariant_break_step": info["invariant_break_step"],
                        "history": info["history"]})
            fams[tag] = fams.get(tag, [0, 0])
            fams[tag][0 if ok else 1] += 1
        res["families"]["b=%d" % b] = {
            "subgroup_orders": orders,
            "floor_log2_bfact": bound,
            "cases": len(cases),
            "per_family_pass_fail": fams}
    res["totals"] = {"pass": total_pass, "fail": total_fail,
                     "max_descent_depth": max_depth,
                     "depth_bound_floor_log2_bfact_all_ok": depth_bound_ok,
                     "per_step_halving_all_ok": halving_all_ok,
                     "overgroup_invariant_all_ok": invariant_all_ok}
    res["counterexamples"] = counterexamples
    check("C2.no_counterexamples", total_fail == 0, counterexamples[:3])
    check("C2.depth_bound", depth_bound_ok, max_depth)
    check("C2.halving", halving_all_ok)
    res["pass"] = total_fail == 0 and depth_bound_ok and halving_all_ok
    res["invariant_all_ok"] = invariant_all_ok
    return res


# ---------------- Check 3: Prop B.6 / (B.6) spot-checks ----------------
def lcm_upto(v):
    L = 1
    for k in range(1, v + 1):
        L = L * k // math.gcd(L, k)
    return L


def max_prime_powers(L):
    """Maximal prime powers q^a exactly dividing L."""
    out = []
    n = L
    q = 2
    while q * q <= n:
        if n % q == 0:
            a = 0
            while n % q == 0:
                n //= q
                a += 1
            out.append(q ** a)
        q += 1
    if n > 1:
        out.append(n)
    return out


def run_check3():
    res = {"B6_scalar_fiber": {}, "moment_compression": {}}
    # --- (B.6) scalar fiber: chi: L -> GF(p)^x, L cyclic of order m | p-1 ---
    fiber_pass = 0
    fiber_fail = 0
    fiber_cases = []
    primes = [3, 5, 7, 11, 13]
    for p in primes:
        # primitive root mod p (small p: brute force)
        def primitive_root(p):
            for g in range(2, p):
                if len({pow(g, k, p) for k in range(1, p)}) == p - 1:
                    return g
            return None
        g0 = primitive_root(p)
        for m in [d for d in range(1, p) if (p - 1) % d == 0]:
            gen = pow(g0, (p - 1) // m, p)  # generator of order-m subgroup
            L_elems = [pow(gen, k, p) for k in range(m)]
            v = m
            Lambda = lcm_upto(v)
            check("C3.lambda_multiple_of_m", Lambda % m == 0, (p, m, Lambda))
            for chi_gen in L_elems:  # chi(gen) = chi_gen (order divides m)
                def chi(l, cg=chi_gen, gn=gen, p=p):
                    # l = gen^k -> chi(l) = cg^k
                    k = L_elems.index(l)
                    return pow(cg, k, p)
                for lam in range(1, p):
                    # brute force fiber
                    bf = [l for l in L_elems if chi(l) == lam]
                    # (B.6) method: reject if lam^Lambda != 1; else intersect
                    # the Lambda-equation answer (all of L, since m | Lambda)
                    # with each maximal-prime-power raised equation.
                    if pow(lam, Lambda, p) != 1 % p:
                        b6 = []
                    else:
                        acc = {l for l in L_elems
                               if pow(chi(l), Lambda, p) == pow(lam, Lambda, p)}
                        for qpow in max_prime_powers(Lambda):
                            e = Lambda // qpow
                            tgt = pow(lam, e, p)
                            acc &= {l for l in L_elems
                                    if pow(chi(l), e, p) == tgt}
                        b6 = sorted(acc)
                    ok = sorted(bf) == sorted(b6)
                    # rejection rule soundness: lam^Lambda != 1 => empty
                    if pow(lam, Lambda, p) != 1 % p:
                        ok = ok and len(bf) == 0
                    if ok:
                        fiber_pass += 1
                    else:
                        fiber_fail += 1
                        if len(fiber_cases) < 10:
                            fiber_cases.append({"p": p, "m": m,
                                                "chi_gen": chi_gen,
                                                "lambda": lam,
                                                "brute": bf, "b6": b6})
    res["B6_scalar_fiber"] = {"pass": fiber_pass, "fail": fiber_fail,
                              "examples": fiber_cases,
                              "primes": primes}
    check("C3.B6_fiber_exact", fiber_fail == 0, fiber_cases[:3])

    # --- incidence-moment compression mod p: characteristic collisions ---
    # Two distinct failure modes are measured separately:
    #  (W) value wrapping: distinct integer multisets with equal residues mod p;
    #  (N) Newton breakdown: equal power sums mod p with DIFFERENT residue
    #      multisets (possible only when p <= s, since Newton needs 1..s
    #      invertible mod p).
    from itertools import combinations_with_replacement as cwr

    def moments(ms, p, K):
        return tuple(sum(pow(x, k, p) for x in ms) % p for k in range(K + 1))

    def residue_multiset(ms, p):
        return tuple(sorted(x % p for x in ms))

    MAXV = 6
    single = {}
    sound_when_large = True
    breakdown_implies_small_p = True
    for s in (2, 3, 4, 5):
        mss = sorted({tuple(sorted(m)) for m in cwr(range(MAXV + 1), s)})
        for p in (2, 3, 5, 7, 11):
            groups = {}
            for ms in mss:
                groups.setdefault(moments(ms, p, s), []).append(ms)
            coll_groups = [g for g in groups.values() if len(set(g)) > 1]
            n_coll = sum(len(set(g)) - 1 for g in coll_groups)
            wrapping_only = all(
                len({residue_multiset(ms, p) for ms in set(g)}) == 1
                for g in coll_groups)
            breakdown = any(
                len({residue_multiset(ms, p) for ms in set(g)}) > 1
                for g in coll_groups)
            if p > max(s, MAXV) and n_coll != 0:
                sound_when_large = False
            if breakdown and p > s:
                breakdown_implies_small_p = False
            single["s=%d,p=%d" % (s, p)] = {
                "multisets": len(mss), "colliding_extra": n_coll,
                "collision_groups": len(coll_groups),
                "wrapping_only": wrapping_only,
                "newton_breakdown": breakdown,
                "p_le_s": p <= s, "p_le_maxval": p <= MAXV}
    prod = {}
    prod_sound = True
    for s in (3, 4, 5):
        mss = sorted({tuple(sorted(m)) for m in cwr(range(MAXV + 1), s)})
        for (p1, p2) in ((2, 3), (3, 5), (2, 5), (5, 7), (7, 11)):
            P = p1 * p2
            groups = {}
            for ms in mss:
                groups.setdefault(moments(ms, P, s), []).append(ms)
            n_coll = sum(len(set(g)) - 1 for g in groups.values()
                         if len(set(g)) > 1)
            if min(p1, p2) > max(s, MAXV) and n_coll != 0:
                prod_sound = False
            prod["s=%d,%d*%d" % (s, p1, p2)] = {
                "product": P, "colliding_extra_mod_product": n_coll,
                "each_prime_gt_s_and_maxval": min(p1, p2) > max(s, MAXV)}
    check("C3.moment_sound_when_prime_large", sound_when_large)
    check("C3.breakdown_only_when_p_le_s", breakdown_implies_small_p)
    check("C3.product_sound_when_each_prime_large", prod_sound)
    res["moment_compression"] = {
        "single_prime": single, "coprime_products": prod,
        "sound_when_prime_gt_max(s,maxval)": sound_when_large,
        "breakdown_only_when_p_le_s": breakdown_implies_small_p,
        "product_sound_when_each_prime_large": prod_sound}
    res["pass"] = fiber_fail == 0 and sound_when_large and \
        breakdown_implies_small_p and prod_sound
    return res


def main():
    verdict = {"script": "audit_prop85_stage1.py", "checks": {}}
    verdict["checks"]["check1_Brs_witnesses"] = run_check1()
    verdict["checks"]["check2_prop85_descent"] = run_check2()
    verdict["checks"]["check3_propB6_moments"] = run_check3()
    verdict["failures"] = FAILURES
    verdict["all_checks_pass"] = len(FAILURES) == 0
    with open(OUT, "w") as f:
        json.dump(verdict, f, indent=1, default=str)
    print(json.dumps({"failures": len(FAILURES),
                      "all_checks_pass": len(FAILURES) == 0,
                      "c2": verdict["checks"]["check2_prop85_descent"]["totals"],
                      "c3_fiber": verdict["checks"]["check3_propB6_moments"]["B6_scalar_fiber"]["pass"]},
                     default=str))


if __name__ == "__main__":
    main()
