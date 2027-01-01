"""Independent exact zero-float Python oracle for the four-portal Phase-1 discovery ring:
  1. sigilante/lean-ski & sigilante/paper-ski-in-ski
  2. arXiv:2602.00361v2 (Quantum Generator Kernels)
  3. arXiv:2605.15284v2 (Tadpole: 3D PDE Autoencoder Foundation Model)
  4. arXiv:2612.44397v1 (ReDAPT: Recurrent Depth Adaptation for Large Reasoning Models)

Exactness guarantees:
  - Uses strictly int and fractions.Fraction (zero floats, zero math.float ops).
  - Zero bare assert statements (all invariants enforced via explicit check()).
  - Deterministic byte-identical stdout across -I -B, -I -O -B, and -I -B -W error.
"""

from fractions import Fraction
from itertools import product

CHECKS_PASSED = 0


def check(cond, msg):
    global CHECKS_PASSED
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")
    CHECKS_PASSED += 1


# ============================================================================
# SECTION 1: Portal 1 (sigilante/lean-ski & sigilante/paper-ski-in-ski)
# ============================================================================

S_ATOM = "S"
F_ATOM = "F"


def sf_is_atom(t):
    return isinstance(t, str)


def sf_is_compound(t):
    """Factorable compound form in Jay's {S, F} calculus: S a, S a b, F a, F a b."""
    if sf_is_atom(t):
        return False
    u, _v = t
    if sf_is_atom(u):
        return True
    return sf_is_atom(u[0])


def sf_size(t):
    if sf_is_atom(t):
        return 1
    return sf_size(t[0]) + sf_size(t[1])


def sf_fmt(t):
    if sf_is_atom(t):
        return t
    l, r = t
    ls = sf_fmt(l)
    rs = sf_fmt(r) if sf_is_atom(r) else f"({sf_fmt(r)})"
    return f"{ls} {rs}"


def sf_step_no(t):
    """One leftmost-outermost normal-order SFStep (reducing F's first arg if needed)."""
    if sf_is_atom(t):
        return None
    spine = []
    cur = t
    while not sf_is_atom(cur):
        spine.append(cur[1])
        cur = cur[0]
    spine.reverse()
    if cur == S_ATOM and len(spine) >= 3:
        x, y, z = spine[0], spine[1], spine[2]
        res = ((x, z), (y, z))
        for a in spine[3:]:
            res = (res, a)
        return res
    if cur == F_ATOM and len(spine) >= 3:
        x, y, z = spine[0], spine[1], spine[2]
        if sf_is_atom(x):
            res = y
            for a in spine[3:]:
                res = (res, a)
            return res
        if sf_is_compound(x):
            res = ((z, x[0]), x[1])
            for a in spine[3:]:
                res = (res, a)
            return res
        x2 = sf_step_no(x)
        if x2 is not None:
            res = (((F_ATOM, x2), y), z)
            for a in spine[3:]:
                res = (res, a)
            return res
    return None


def sf_step_full_no(t):
    """Full normal-order SFStep (head first, then left-to-right under congruence)."""
    t2 = sf_step_no(t)
    if t2 is not None:
        return t2
    if sf_is_atom(t):
        return None
    l2 = sf_step_full_no(t[0])
    if l2 is not None:
        return (l2, t[1])
    r2 = sf_step_full_no(t[1])
    if r2 is not None:
        return (t[0], r2)
    return None


def sf_is_valid_one_step(src, dst):
    """Independent exact verifier that dst is reachable from src by ONE valid SFStep."""
    if src == dst:
        return False
    # Check root redexes
    if not sf_is_atom(src):
        f, z = src
        if not sf_is_atom(f):
            f1, y = f
            if not sf_is_atom(f1):
                h, x = f1
                if h == S_ATOM and dst == ((x, z), (y, z)):
                    return True
                if h == F_ATOM:
                    if sf_is_atom(x) and dst == y:
                        return True
                    if sf_is_compound(x) and dst == ((z, x[0]), x[1]):
                        return True
        # Congruence
        if not sf_is_atom(dst):
            if dst[1] == z and sf_is_valid_one_step(f, dst[0]):
                return True
            if dst[0] == f and sf_is_valid_one_step(z, dst[1]):
                return True
    return False


def sf_all_steps(t):
    """All non-deterministic single SFStep reducts of t."""
    out = []
    if not sf_is_atom(t):
        f, z = t
        if not sf_is_atom(f):
            f1, y = f
            if not sf_is_atom(f1):
                h, x = f1
                if h == S_ATOM:
                    out.append(((x, z), (y, z)))
                elif h == F_ATOM:
                    if sf_is_atom(x):
                        out.append(y)
                    elif sf_is_compound(x):
                        out.append(((z, x[0]), x[1]))
        for f2 in sf_all_steps(f):
            out.append((f2, z))
        for z2 in sf_all_steps(z):
            out.append((f, z2))
    return out


def sf_eval_gen(expr, X):
    if expr == "X":
        return X
    return (sf_eval_gen(expr[0], X), sf_eval_gen(expr[1], X))


def sf_gen_copies(expr):
    if expr == "X":
        return 1
    return sf_gen_copies(expr[0]) + sf_gen_copies(expr[1])


def sf_verify_reduction(start, target, fuel=60):
    cur = start
    steps = 0
    while cur != target and steps < fuel:
        nxt = sf_step_full_no(cur)
        check(nxt is not None, f"stuck before {target} at {sf_fmt(cur)}")
        check(sf_is_valid_one_step(cur, nxt), f"invalid SFStep: {sf_fmt(cur)} -> {sf_fmt(nxt)}")
        cur = nxt
        steps += 1
    check(cur == target, f"failed to reach {target} within {fuel} steps")
    return steps


def run_portal1():
    print("=== PORTAL 1: sigilante/lean-ski & sigilante/paper-ski-in-ski ===")

    # ------------------------------------------------------------------
    # 1A: Complete 16/16 classification of ALL size-3 {S, F} terms!
    # ------------------------------------------------------------------
    all_size3 = []
    for a in (S_ATOM, F_ATOM):
        for b in (S_ATOM, F_ATOM):
            for c in (S_ATOM, F_ATOM):
                all_size3.append(((a, b), c))
                all_size3.append((a, (b, c)))
    check(len(all_size3) == 16 and len(set(all_size3)) == 16, "exactly 16 size-3 SF terms")

    # All 6 size-3 single-combinator bases with exact certified SFGen(X) witnesses:
    # Tuple format: (term, expr_to_S, expr_to_F)
    basis_witnesses = [
        (
            (F_ATOM, (F_ATOM, S_ATOM)),
            (("X", "X"), ("X", "X")),
            (((("X", "X"), "X"), "X"), "X"),
        ),
        (
            (F_ATOM, (S_ATOM, F_ATOM)),
            (("X", "X"), (("X", "X"), (("X", "X"), "X"))),
            ((("X", "X"), "X"), "X"),
        ),
        (
            ((F_ATOM, S_ATOM), F_ATOM),
            (
                ((((("X", "X"), "X"), "X"), ("X", "X"))),
                ((((("X", "X"), "X"), "X"), ("X", "X"))),
            ),
            ("X", "X"),
        ),
        (
            ((S_ATOM, S_ATOM), F_ATOM),
            (((("X", "X"), "X"), "X"), ("X", "X")),
            (("X", (("X", "X"), "X")), "X"),
        ),
        (
            ((S_ATOM, F_ATOM), S_ATOM),
            (("X", (("X", "X"), "X")), ((("X", "X"), "X"), (("X", "X"), "X"))),
            ((("X", "X"), (("X", "X"), "X")), ("X", (("X", "X"), "X"))),
        ),
        (
            ((S_ATOM, F_ATOM), F_ATOM),
            ((("X", (("X", "X"), "X")), "X"), "X"),
            ((("X", "X"), "X"), "X"),
        ),
    ]

    basis_set = set()
    print("[1A] Complete 16-term size-3 {S, F} single-combinator basis census:")
    for X, eS, eF in basis_witnesses:
        check(sf_size(X) == 3, f"size 3 for {sf_fmt(X)}")
        stS = sf_verify_reduction(sf_eval_gen(eS, X), S_ATOM)
        stF = sf_verify_reduction(sf_eval_gen(eF, X), F_ATOM)
        basis_set.add(X)
        print(
            f"  BASIS | {sf_fmt(X):7s} | S: {sf_gen_copies(eS):2d} copies, {stS:2d} steps"
            f" | F: {sf_gen_copies(eF):2d} copies, {stF:2d} steps"
        )
    check(len(basis_set) == 6, "6 distinct size-3 bases")

    # Classify all 10 remaining non-bases with exact invariant predicates closed under ALL SFSteps!
    non_bases = [t for t in all_size3 if t not in basis_set]
    check(len(non_bases) == 10, "10 non-bases")

    def inv_pureS(t):
        return t == S_ATOM or (not sf_is_atom(t) and inv_pureS(t[0]) and inv_pureS(t[1]))

    def inv_pureF(t):
        return t == F_ATOM or (not sf_is_atom(t) and inv_pureF(t[0]) and inv_pureF(t[1]))

    def inv_constS(X):
        # For X in {F S S, F F S}: every term is built from X and S by application -> never F!
        def pred(t):
            if t == X or t == S_ATOM:
                return True
            if sf_is_atom(t):
                return False
            return pred(t[0]) and pred(t[1])
        return pred

    def inv_F_SS(t):
        # For X = F (S S): X y z -> z S S; every term is built from X and S -> never F!
        X = (F_ATOM, (S_ATOM, S_ATOM))
        if t == X or t == S_ATOM:
            return True
        if sf_is_atom(t):
            return False
        return inv_F_SS(t[0]) and inv_F_SS(t[1])

    def inv_S_Fa(a):
        # For X = S (F a) with a in {S, F}: X y z -> (F a z) (y z) -> z!
        # Allowed subterms: X, ((F, a), z) ONLY as left child of (((F, a), z), w), or app of allowed!
        X = (S_ATOM, (F_ATOM, a))
        def pred(t):
            if t == X:
                return True
            if sf_is_atom(t):
                return False
            l, r = t
            if not sf_is_atom(l) and l[0] == (F_ATOM, a):
                return pred(l[1]) and pred(r)
            return pred(l) and pred(r)
        return pred

    X_ssf = (S_ATOM, (S_ATOM, F_ATOM))

    def inv_SafeSSF_V(t):
        if t == X_ssf:
            return True
        if sf_is_atom(t):
            return False
        l, r = t
        if l == F_ATOM:
            return inv_SafeSSF_P(r)
        if not sf_is_atom(l) and l[0] == (S_ATOM, F_ATOM):
            return inv_SafeSSF_V(l[1]) and inv_SafeSSF_V(r)
        return inv_SafeSSF_V(l) and inv_SafeSSF_V(r)

    def inv_SafeSSF_P(t):
        if sf_is_atom(t) or t == X_ssf:
            return False
        l, r = t
        if l == F_ATOM:
            return False
        if not sf_is_atom(l) and l[0] == (S_ATOM, F_ATOM):
            return inv_SafeSSF_V(l[1]) and inv_SafeSSF_V(r)
        return inv_SafeSSF_V(l) and inv_SafeSSF_V(r)

    non_basis_specs = [
        (((S_ATOM, S_ATOM), S_ATOM), "PureS_sf", inv_pureS, F_ATOM),
        ((S_ATOM, (S_ATOM, S_ATOM)), "PureS_sf", inv_pureS, F_ATOM),
        (((F_ATOM, F_ATOM), F_ATOM), "PureF_sf", inv_pureF, S_ATOM),
        ((F_ATOM, (F_ATOM, F_ATOM)), "PureF_sf", inv_pureF, S_ATOM),
        (((F_ATOM, S_ATOM), S_ATOM), "ConstS_SKI", inv_constS(((F_ATOM, S_ATOM), S_ATOM)), F_ATOM),
        (((F_ATOM, F_ATOM), S_ATOM), "ConstS_SKI", inv_constS(((F_ATOM, F_ATOM), S_ATOM)), F_ATOM),
        ((F_ATOM, (S_ATOM, S_ATOM)), "PairSS_SKI", inv_F_SS, F_ATOM),
        ((S_ATOM, (F_ATOM, S_ATOM)), "KI_SFS_SKI", inv_S_Fa(S_ATOM), F_ATOM),
        ((S_ATOM, (F_ATOM, F_ATOM)), "KI_SFF_SKI", inv_S_Fa(F_ATOM), F_ATOM),
        (X_ssf, "SafeSSF_NoAtom", inv_SafeSSF_V, F_ATOM),
    ]
    check({x[0] for x in non_basis_specs} == set(non_bases), "non-basis specs partition all 10 non-bases")

    for X, inv_name, inv_fn, blocked_atom in non_basis_specs:
        check(inv_fn(X), f"{inv_name} holds on base {sf_fmt(X)}")
        check(not inv_fn(blocked_atom), f"{inv_name} excludes {blocked_atom}")
        # Exhaustive BFS over non-deterministic SFSteps on small SFGen(X) seeds
        seeds = [
            X,
            (X, X),
            ((X, X), X),
            (X, (X, X)),
            (((X, X), X), X),
            (((X, (X, X)), X), X),
            ((((X, (X, X)), X), X), X),
        ]
        visited = set(seeds)
        queue = list(seeds)
        steps_ok = 0
        while queue and steps_ok < 2000:
            cur = queue.pop(0)
            check(inv_fn(cur), f"{inv_name} violated on {sf_fmt(cur)}")
            for nxt in sf_all_steps(cur):
                check(sf_is_valid_one_step(cur, nxt), "valid step")
                check(inv_fn(nxt), f"{inv_name} violated after step on {sf_fmt(nxt)}")
                steps_ok += 1
                if nxt not in visited and len(visited) < 400:
                    visited.add(nxt)
                    queue.append(nxt)
        print(
            f"  NON   | {sf_fmt(X):7s} | invariant={inv_name:14s} | blocks={blocked_atom}"
            f" | steps_checked={steps_ok:4d}, states={len(visited):3d}"
        )

    # ------------------------------------------------------------------
    # 1B: Exhaustive Order-2 & Order-3 Left-Identity Magma Census + Laver Non-Collision
    # ------------------------------------------------------------------
    print("[1B] Exhaustive order-2 & order-3 left-identity magma census:")
    total_magmas = 0
    for n in (2, 3):
        n_magmas = 0
        sbi_models = 0
        sbi_with_W_in_submagma = 0
        sbi_sep_W = 0
        scwti_sep_B = 0
        for rest in product(range(n), repeat=n * (n - 1)):
            n_magmas += 1
            tbl = [list(range(n))] + [list(rest[i * n : (i + 1) * n]) for i in range(n - 1)]

            def mul(a, b):
                return tbl[a][b]

            Ss = [
                s
                for s in range(n)
                if all(
                    mul(mul(mul(s, x), y), z) == mul(mul(x, z), mul(y, z))
                    for x in range(n)
                    for y in range(n)
                    for z in range(n)
                )
            ]
            Bs = [
                b
                for b in range(n)
                if all(
                    mul(mul(mul(b, x), y), z) == mul(x, mul(y, z))
                    for x in range(n)
                    for y in range(n)
                    for z in range(n)
                )
            ]
            Ws = [
                w
                for w in range(n)
                if all(mul(mul(w, x), y) == mul(mul(x, y), y) for x in range(n) for y in range(n))
            ]
            Cs = [
                c
                for c in range(n)
                if all(
                    mul(mul(mul(c, x), y), z) == mul(mul(x, z), y)
                    for x in range(n)
                    for y in range(n)
                    for z in range(n)
                )
            ]
            Ts = [
                t
                for t in range(n)
                if all(mul(mul(t, x), y) == mul(y, x) for x in range(n) for y in range(n))
            ]
            Is = [e for e in range(n) if all(mul(e, x) == x for x in range(n))]

            def closure(gens):
                cl = set(gens)
                while True:
                    nxt = cl | {mul(a, b) for a in cl for b in cl}
                    if len(nxt) == len(cl):
                        return cl
                    cl = nxt

            if Ss and Bs:
                sbi_models += 1
                all_have_w = True
                for s in Ss:
                    for b in Bs:
                        for e in Is:
                            cl = closure([s, b, e])
                            if not (cl & set(Ws)):
                                sbi_sep_W += 1
                                all_have_w = False
                if all_have_w:
                    sbi_with_W_in_submagma += 1

            for s in Ss:
                for c in Cs:
                    for w in Ws:
                        for t in Ts:
                            for e in Is:
                                cl = closure([s, c, w, t, e])
                                if not (cl & set(Bs)):
                                    scwti_sep_B += 1

        total_magmas += n_magmas
        check(sbi_sep_W == 0, f"order-{n} SBI_sep_W == 0")
        check(scwti_sep_B == 0, f"order-{n} SCWTI_sep_B == 0")
        print(
            f"  order={n}: magmas={n_magmas:3d}, SBI_models={sbi_models:2d}"
            f" (all_contain_W={sbi_with_W_in_submagma:2d}), SBI_sep_W={sbi_sep_W}, SCWTI_sep_B={scwti_sep_B}"
        )
    check(total_magmas == 733, "4 + 729 == 733 magmas checked")

    # Laver table A_1, A_2, A_3 exact non-collision check: LD(A_n) & RD(A_n^op), zero S elements!
    for k in (1, 2, 3):
        N = 1 << k
        L = [[0] * N for _ in range(N)]
        for q in range(N):
            L[N - 1][q] = q
        for p in range(N - 2, -1, -1):
            L[p][0] = p + 1
            for q in range(1, N):
                L[p][q] = L[L[p][q - 1]][L[p][0]]
        R = [[L[b][a] for b in range(N)] for a in range(N)]
        check(
            all(L[x][L[y][z]] == L[L[x][y]][L[x][z]] for x in range(N) for y in range(N) for z in range(N)),
            f"Laver A_{k} left-distributive",
        )
        check(
            all(R[R[x][y]][z] == R[R[x][z]][R[y][z]] for x in range(N) for y in range(N) for z in range(N)),
            f"Opposite Laver A_{k}^op right-distributive",
        )
        S_in_L = [
            s
            for s in range(N)
            if all(L[L[L[s][x]][y]][z] == L[L[x][z]][L[y][z]] for x in range(N) for y in range(N) for z in range(N))
        ]
        S_in_R = [
            s
            for s in range(N)
            if all(R[R[R[s][x]][y]][z] == R[R[x][z]][R[y][z]] for x in range(N) for y in range(N) for z in range(N))
        ]
        check(len(S_in_L) == 0 and len(S_in_R) == 0, f"A_{k} has no S combinator")
    print("  Laver A_1..A_3: LD(A_n)=True, RD(A_n^op)=True, S_in_A_n=[], S_in_A_n^op=[] (clean negative collision)")

    # ------------------------------------------------------------------
    # 1C: Exact BCKW #W=2 Conserved-Yet-Universal Phase Transition
    # ------------------------------------------------------------------
    print("[1C] Exact BCKW #W-budget phase transition (#W<=1 SN, #W=2 conserved-yet-universal, #W=3 unbounded):")

    def bckw_step(t):
        if isinstance(t, str):
            return None
        spine = []
        cur = t
        while not isinstance(cur, str):
            spine.append(cur[1])
            cur = cur[0]
        spine.reverse()
        if cur == "I" and len(spine) >= 1:
            res = spine[0]
            for a in spine[1:]:
                res = (res, a)
            return res
        if cur == "K" and len(spine) >= 2:
            res = spine[0]
            for a in spine[2:]:
                res = (res, a)
            return res
        if cur == "W" and len(spine) >= 2:
            res = ((spine[0], spine[1]), spine[1])
            for a in spine[2:]:
                res = (res, a)
            return res
        if cur == "B" and len(spine) >= 3:
            res = (spine[0], (spine[1], spine[2]))
            for a in spine[3:]:
                res = (res, a)
            return res
        if cur == "C" and len(spine) >= 3:
            res = ((spine[0], spine[2]), spine[1])
            for a in spine[3:]:
                res = (res, a)
            return res
        l2 = bckw_step(t[0])
        if l2 is not None:
            return (l2, t[1])
        r2 = bckw_step(t[1])
        if r2 is not None:
            return (t[0], r2)
        return None

    def count_W(t):
        if isinstance(t, str):
            return 1 if t == "W" else 0
        return count_W(t[0]) + count_W(t[1])

    def bckw_abst_lin(v, body):
        def fvs(u):
            if isinstance(u, str):
                return {u} if u not in ("B", "C", "K", "W", "I") else set()
            return fvs(u[0]) | fvs(u[1])

        if isinstance(body, str):
            return "I" if body == v else ("K", body)
        e, f = body
        fe, ff = v in fvs(e), v in fvs(f)
        if not fe and not ff:
            return ("K", body)
        if f == v and not fe:
            return e
        if not fe:
            return (("B", e), bckw_abst_lin(v, f))
        if not ff:
            return (("C", bckw_abst_lin(v, e)), f)
        raise RuntimeError(f"Non-linear variable {v}")

    def lam_lin(vs, body):
        for v in reversed(vs):
            body = bckw_abst_lin(v, body)
        return body

    def ap(*xs):
        r = xs[0]
        for x in xs[1:]:
            r = (r, x)
        return r

    scott_0 = lam_lin(["z", "s"], "z")
    scott_S = lam_lin(["n", "z", "s"], ap("s", "n"))
    Pair = lam_lin(["a", "b", "k"], ap("k", "a", "b"))

    def mk_scott(n):
        r = scott_0
        for _ in range(n):
            r = ap(scott_S, r)
        return r

    branch_zero = lam_lin(["p1", "p2", "acc"], ap("K", ap("K", "acc", "p1"), "p2"))
    branch_succ = lam_lin(
        ["m", "p1", "p2", "acc"],
        ap(
            "p1",
            lam_lin(
                ["w1", "hf1"],
                ap(
                    "hf1",
                    lam_lin(
                        ["h1", "f1"],
                        ap(
                            "p2",
                            lam_lin(
                                ["w2", "hf2"],
                                ap(
                                    "hf2",
                                    lam_lin(
                                        ["h2", "f2"],
                                        ap(
                                            "w1",
                                            "h1",
                                            ap(Pair, "w2", ap(Pair, "h2", "f2")),
                                            "m",
                                            ap("f1", "acc"),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )
    H_lin = lam_lin(["p1", "p2", "n", "acc"], ap("n", branch_zero, branch_succ, "p1", "p2", "acc"))
    ToChurch = lam_lin(["n", "f", "x"], ap("W", H_lin, ap(Pair, "W", ap(Pair, H_lin, "f")), "n", "x"))

    check(count_W(H_lin) == 0, "H_lin uses 0 W atoms (pure BCKI)")
    check(count_W(ToChurch) == 2, "ToChurch uses exactly 2 W atoms")

    for n in range(0, 7):
        cur = ap(ToChurch, mk_scott(n), "f_var", "x_var")
        check(count_W(cur) == 2, f"start #W == 2 for n={n}")
        max_w = 2
        steps = 0
        while True:
            nxt = bckw_step(cur)
            if nxt is None:
                break
            cw = count_W(nxt)
            check(cw <= 2, f"#W invariant <= 2 violated at step {steps}: {cw}")
            if cw > max_w:
                max_w = cw
            cur = nxt
            steps += 1
            check(steps <= 2000, f"step bound exceeded for n={n}")
        exp = "x_var"
        for _ in range(n):
            exp = ("f_var", exp)
        check(cur == exp, f"ToChurch({n}) reduces to f^{n} x")
        if n >= 1:
            check(steps == 120 * n + 9, f"exact step law 120*n + 9 for n={n}")
        print(f"  ToChurch({n}): exact=True, steps={steps:3d}, max_W={max_w}, final_W={count_W(cur)}")

    # #W=3 unbounded growth witness: W I (Pair W W) -> (Pair W W) (Pair W W) has #W = 4 > 3!
    grow3 = ap("W", "I", ap(Pair, "W", "W"))
    check(count_W(grow3) == 3, "grow3 starts with #W = 3")
    g1 = bckw_step(grow3)
    g2 = bckw_step(g1)
    check(count_W(g2) == 4, "#W=3 breaks #W conservation to #W=4 in 2 steps")
    print(f"  #W=3 growth witness: W I (Pair W W) -> {count_W(grow3)} -> {count_W(g1)} -> {count_W(g2)} W atoms")


# ============================================================================
# SECTION 2: Portal 2 (arXiv:2602.00361v2 — Quantum Generator Kernels)
# ============================================================================


def rank_over_Q(mat):
    """Exact Gaussian elimination rank over Q (Fraction)."""
    M = [row[:] for row in mat]
    rows, cols = len(M), len(M[0])
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = Fraction(1, M[r][c])
        M[r] = [x * inv for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(cols)]
        r += 1
    return r


def run_portal2():
    print("\n=== PORTAL 2: arXiv:2602.00361v2 (Quantum Generator Kernels) ===")

    # 2A: Exact Jacobsthal factorization & Cartan stabilizer collapse su(N) = k_|Psi> (+) m_|Psi>
    print("[2A] Exact Jacobsthal factorization & Cartan stabilizer collapse:")
    for eta in range(1, 9):
        N = 1 << eta
        dim_su = N * N - 1
        sign = -1 if (eta % 2 == 1) else 1
        check((N - sign) % 3 == 0, f"Jacobsthal divisibility eta={eta}")
        Gamma = (N - sign) // 3
        g = 3 * (N + sign)
        check(Gamma * g == dim_su, f"Gamma * g == 4^eta - 1 at eta={eta}")
        # Verify Eq. (2) formula: 3*2^eta - 6*(eta mod 2) + 3
        g_eq2 = 3 * N - 6 * (eta % 2) + 3
        check(g == g_eq2, f"g matches Eq.(2) at eta={eta}")
        dim_CP = 2 * N - 2
        dim_stab = (N - 1) * (N - 1)
        check(dim_CP + dim_stab == dim_su, f"Cartan split at eta={eta}")
        dead_frac = Fraction(dim_stab, dim_su)
        check(dead_frac == Fraction(N - 1, N + 1), f"dead_frac == (N-1)/(N+1) at eta={eta}")
        min_vgg_null = g - dim_CP
        check(min_vgg_null > 0, f"VGG always has strictly positive first-order nullity at eta={eta}")
        print(
            f"  eta={eta}: su={dim_su:5d}, Gamma={Gamma:2d}, g={g:3d}, dim_CP={dim_CP:3d},"
            f" stab={dim_stab:5d} ({dead_frac}), min_VGG_null={min_vgg_null:3d} ({Fraction(min_vgg_null, g)})"
        )

    # Exact Q-rank verification of tangent map d(psi_0) on full su(2^eta) for eta = 1, 2, 3
    for eta in (1, 2, 3):
        N = 1 << eta
        cols = []
        for r in range(N):
            for c in range(r + 1, N):
                # Symmetric h^(S)_{r,c}: A*1 - mean -> imag component
                vS = [Fraction(0)] * (2 * N)
                for k in range(N):
                    vS[N + k] = Fraction((1 if k == r else 0) + (1 if k == c else 0)) - Fraction(2, N)
                cols.append(vS)
                # Antisymmetric h^(A)_{r,c}: -i*h^(A)*1 = -(e_r - e_c) -> real component
                vA = [Fraction(0)] * (2 * N)
                vA[r] = Fraction(-1)
                vA[c] = Fraction(1)
                cols.append(vA)
        # Diagonal h^(D)_k (up to positive normalization): trace 0 -> imag component
        for k in range(1, N):
            vD = [Fraction(0)] * (2 * N)
            for m in range(k):
                vD[N + m] = Fraction(1)
            vD[N + k] = Fraction(-k)
            cols.append(vD)
        check(len(cols) == 4**eta - 1, f"generator count 4^{eta}-1")
        M = [[cols[j][i] for j in range(len(cols))] for i in range(2 * N)]
        rk = rank_over_Q(M)
        nullity = len(cols) - rk
        check(rk == 2 * N - 2, f"exact Q-rank == 2N-2 at eta={eta}")
        check(nullity == (N - 1) ** 2, f"exact Q-nullity == (N-1)^2 at eta={eta}")
        print(f"  EXACT Q-RANK eta={eta}: rank(d psi_0) = {rk} == 2N-2, nullity = {nullity} == (N-1)^2")

    # 2B: Exact counterexamples to Theorem F.5 (both sides) and Eq. (35) empty-interval contradiction!
    print("[2B] Exact refutations of Theorem F.5 & Eq. (35):")

    # (i) Lower bound refutation: exact orthogonal qubit states |+> and -i|-> via U(0)=I, U(0,0,pi/2)=-i*sigma_z
    # Exact Gaussian rational vectors (scaled by sqrt(2)): v1 = (1, 1), v2 = (1, -1)
    # Overlap |<v1, v2>|^2 / (||v1||^2 ||v2||^2) = 0, so K = I_2 -> normalized eigs (1/2, 1/2) -> E_act = 0!
    v1 = (Fraction(1), Fraction(1))
    v2 = (Fraction(1), Fraction(-1))
    ip12 = v1[0] * v2[0] + v1[1] * v2[1]
    n1 = v1[0] ** 2 + v1[1] ** 2
    n2 = v2[0] ** 2 + v2[1] ** 2
    K2 = [
        [Fraction(1), Fraction(ip12 * ip12, n1 * n2)],
        [Fraction(ip12 * ip12, n1 * n2), Fraction(1)],
    ]
    check(K2 == [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]], "exact K = I_2")
    # Uniform active eigenvalues lambda_+ = (1/2, 1/2) => E_act = sum (1/2)*ln(2*(1/2)) = 0!
    # Yet claimed lower bound is c1 / (r * g) = c1 / 6 > 0 for EVERY c1 > 0!
    print("  F.5 Lower-Bound Counterexample: eta=1, K=I_2 (|+>, -i|->), lambda_+=(1/2, 1/2) => E_act = 0 < c1/6 for ALL c1 > 0")

    # (ii) Upper bound refutation at Gamma_eta = 1 (g = 4^eta - 1):
    # Family K_r(eps) = (1 - eps) 1_r 1_r^T + eps I_r (rational PSD Gram matrix with Tr=r, rank=r)
    # Exact normalized eigenvalues: lam1 = 1 - (r-1)*eps/r, lam_j = eps/r (j=2..r).
    # Exact rational lower bound on E_act = lam1*ln(r*lam1) + (r-1)*(eps/r)*ln(eps):
    # Using ln(u) >= 1 - 1/u for u > 0 and x*ln(x) >= -1/e > -1/2 for x in (0,1],
    # or even tighter: for any integer m >= 1 with r >= 2^m and lam1 >= 3/4, r*lam1 >= (3/4)*2^m,
    # Wait: even simpler, ln(2) > 2/3 (since e^(2/3) < 2 <=> e^2 < 8, as e < 2.72 -> (272/100)^2 = 73984/10000 < 8!),
    # and for x = eps in (0, 1), eps*ln(eps) = -eps*ln(1/eps) >= -eps*(1/eps - 1) = eps - 1? No, use ln(1/eps) <= 2/sqrt(eps)
    # -> exact rational bound: choose eps = 1 / (r^2) with r = 4^eta!
    # Then (r-1)*eps/r < 1/r^2, and for u = 1/eps = r^2: ln(r^2) < r (since ln(t) <= t - 1 -> ln(r^2) = 2 ln(r) <= 2(sqrt(r) - 1)*2? Better: ln(u) <= 2*(sqrt(u) - 1)!).
    # For u = r^2, sqrt(u) = r, so ln(1/eps) = ln(r^2) <= 2*(r - 1) < 2*r!
    # Thus |(r-1)*(eps/r)*ln(eps)| = ((r-1)/r^3)*ln(r^2) < (r/r^3)*(2r) = 2/r!
    # Meanwhile lam1 = 1 - (r-1)/r^3 >= 1 - 1/r^2, and r*lam1 >= r - 1/r >= r/2 = 2^(2*eta - 1)!
    # Since ln(2) > 2/3 (proved by exact rational Taylor bound e < 272/100 => e^2 < 8 => 2 < ln(8) => ln(2) > 2/3):
    # E_act(K_r(1/r^2)) > (1 - 1/r^2) * (2*eta - 1) * (2/3) - 2/r  --> grows linearly as (4/3)*eta -> +infinity!
    # Verify e < 272/100 via exact rational Taylor remainder: e = sum_{k=0}^6 1/k! + R_7, R_7 < 2/7!
    e_upper = sum(Fraction(1, 1) / Fraction(1 if k == 0 else __import__("math").factorial(k)) for k in range(7)) + Fraction(2, 5040)
    check(e_upper * e_upper < Fraction(8), "exact proof e^2 < 8 => ln(2) > 2/3")
    for eta in (2, 4, 8, 16):
        r = 4**eta
        eps = Fraction(1, r * r)
        lam1 = Fraction(1) - Fraction(r - 1, r) * eps
        check(r * lam1 >= Fraction(r, 2), f"r*lam1 >= r/2 at eta={eta}")
        # Tail magnitude bound: ((r-1)/r)*eps * ln(r^2) <= ((r-1)/r^3) * 2*(r-1)
        tail_bound = Fraction(2 * (r - 1) * (r - 1), r**3)
        # Main term lower bound: lam1 * (2*eta - 1) * (2/3)
        e_act_lb = lam1 * Fraction(2 * (2 * eta - 1), 3) - tail_bound
        print(
            f"  F.5 Upper-Bound Refutation (Gamma=1, eta={eta:2d}, r=4^{eta}):"
            f" E_act(K_r(1/r^2)) > {e_act_lb} (>{e_act_lb.numerator // e_act_lb.denominator}) -> inf (contradicts O(1)!)"
        )
    check(e_act_lb > Fraction(20), "E_act grows unboundedly past 20 at eta=16 despite Gamma=1")

    # (iii) Eq. (35) exact pure-algebraic empty-interval contradiction under uniform scaling W -> s*W:
    # Balanced groups |G_i| = Gamma, ||W_{i,:}||_2 = s => LHS = c1' / (r * g), RHS = c2' * Gamma * s^2.
    for c1_p, c2_p, eta in [(Fraction(1), Fraction(100), 4), (Fraction(1, 1000), Fraction(1000), 4)]:
        N = 1 << eta
        Gamma = (N - (-1) ** eta) // 3
        g = 3 * (N + (-1) ** eta)
        r = N * N
        # Choose rational M with M^2 > (c2'/c1') * r * g * Gamma, set s = 1/M
        ratio = (c2_p / c1_p) * r * g * Gamma
        M = int(ratio.numerator // ratio.denominator) + 2
        s = Fraction(1, M)
        lhs = c1_p / (r * g)
        rhs = c2_p * Gamma * s * s
        check(lhs > rhs, f"Eq. (35) empty interval: LHS {lhs} > RHS {rhs}")
        print(f"  Eq.(35) Empty-Interval Contradiction (c1'={c1_p}, c2'={c2_p}, s=1/{M}): LHS={lhs} > RHS={rhs}")

    # 2C: Exact Lemma H.2 / Table 5 vs classical 2^eta-dim quadratic fidelity kernel domination
    print("[2C] Classical 2^eta-dim quadratic fidelity kernel strictly dominates QGK classical simulation:")
    benchmarks = [
        ("moons", 2, 2, 200, 15),
        ("bank", 2, 16, 2000, 15),
        ("MNIST", 4, 784, 10000, 51),
        ("CIFAR10", 4, 768, 10000, 51),
    ]
    for name, eta, d, n, g in benchmarks:
        N = 1 << eta
        # 90/10 split factor from footnote 3: n_tr^2 + n_tr*n_te = (9/10)*n^2
        n_tr = (9 * n) // 10
        n_te = n - n_tr
        pair_ops = n_tr * n_tr + n_tr * n_te
        qgk_ops = (4**eta) + n * d * g + n * (8**eta) + pair_ops * N
        cls_raw_ops = pair_ops * d
        cls_proj2eta_ops = n * d * N + pair_ops * N
        check(cls_proj2eta_ops < qgk_ops, f"2^eta classical quad kernel beats QGK on {name}")
        print(
            f"  {name:7s}: QGK={qgk_ops:12d}, RawClassical={cls_raw_ops:12d},"
            f" Classical-2^eta-Quad={cls_proj2eta_ops:12d} (savings={qgk_ops - cls_proj2eta_ops:11d})"
        )


# ============================================================================
# SECTION 3: Portal 3 (arXiv:2605.15284v2 — Tadpole 3D PDE Foundation Model)
# ============================================================================


def run_portal3():
    print("\n=== PORTAL 3: arXiv:2605.15284v2 (Tadpole 3D PDE Foundation Model) ===")

    # 3A: Exact rational Kolmogorov UV-enstrophy vs IR-energy fraction above downsampling cutoff
    print("[3A] Exact 3D Kolmogorov E(k)~k^(-5/3) UV-Energy vs UV-Enstrophy above spatial cutoff k_c = K/s:")
    for K_cbrt, kc_cbrt in [(4, 2), (6, 3), (8, 4)]:
        K = K_cbrt**3
        kc = kc_cbrt**3
        s_axis = K // kc
        fE = (Fraction(1, kc_cbrt**2) - Fraction(1, K_cbrt**2)) / (Fraction(1) - Fraction(1, K_cbrt**2))
        fZ = Fraction(K_cbrt**4 - kc_cbrt**4, K_cbrt**4 - 1)
        amp = fZ / fE
        check(fZ > Fraction(9, 10), f"UV enstrophy > 90% for K={K}, k_c={kc}")
        check(fE <= Fraction(1, 5), f"UV energy <= 20% for K={K}, k_c={kc}")
        print(
            f"  K={K:3d}, k_c={kc:2d} (s_axis={s_axis}): E_UV/E_tot = {str(fE):5s}, Z_UV/Z_tot = {str(fZ):7s},"
            f" amplification = {amp} (~{amp.numerator // amp.denominator}x)"
        )

    # 3B: Exact 3D Helmholtz-Hodge Leray projection off-diagonal energy & channel-separable div violation
    print("[3B] Exact 3D Helmholtz-Hodge Leray projection P_ij(k) = delta_ij - k_i k_j / |k|^2:")
    for kvec in [(1, 1, 1), (1, 1, 0), (1, 2, 3)]:
        k2 = sum(c * c for c in kvec)
        P = [[Fraction(1 if i == j else 0) - Fraction(kvec[i] * kvec[j], k2) for j in range(3)] for i in range(3)]
        # Verify exact idempotence P^2 == P and Tr(P) == 2
        P2 = [[sum(P[i][m] * P[m][j] for m in range(3)) for j in range(3)] for i in range(3)]
        check(P2 == P, f"Leray P^2 == P at k={kvec}")
        trP = sum(P[i][i] for i in range(3))
        check(trP == Fraction(2), f"Tr(P) == 2 at k={kvec}")
        frob2 = sum(P[i][j] ** 2 for i in range(3) for j in range(3))
        off2 = sum(P[i][j] ** 2 for i in range(3) for j in range(3) if i != j)
        check(frob2 == Fraction(2), f"||P||_F^2 == 2 at k={kvec}")
        print(f"  k={kvec}: Tr(P)={trP}, ||P||_F^2={frob2}, off_diag_F^2={off2}, off_diag_share={off2 / frob2}")

    # Exact divergence-violation share of single-channel perturbation e = (1, 0, 0) on div-free mode u = (1, -1, 0) at k=(1,1,1)
    k_diag = (1, 1, 1)
    u_divfree = (Fraction(1), Fraction(-1), Fraction(0))
    check(sum(k_diag[i] * u_divfree[i] for i in range(3)) == 0, "u is exactly divergence-free")
    e_chan = (Fraction(1), Fraction(0), Fraction(0))
    k_dot_e = sum(k_diag[i] * e_chan[i] for i in range(3))
    div_energy_share = Fraction(k_dot_e * k_dot_e, sum(c * c for c in k_diag) * sum(c * c for c in e_chan))
    check(div_energy_share == Fraction(1, 3), "1/3 of single-channel error at k=(1,1,1) violates div(u)=0")
    print(f"  Channel-separable error e=(1,0,0) at k=(1,1,1): div-violating energy share = {div_energy_share}")

    # 3C: Exact rational audit of Appendix A.6 hidden benchmark anomalies
    tbl_fpft = Fraction(581, 100)
    tbl_scratch = Fraction(518, 100)
    tbl_lora64 = Fraction(264, 100)
    tbl_latent = Fraction(6912, 100)
    tbl_swin_pix = Fraction(329, 100)
    tbl_best_tad_pix = Fraction(368, 100)
    iso_swin_pix = Fraction(1543, 100)
    iso_best_tad_pix = Fraction(1650, 100)
    iso_1pde = Fraction(11236, 100)
    iso_3pde = Fraction(335, 100)
    check(tbl_fpft > tbl_scratch, "TBL NRMSEES: FPFT (5.81) worse than Scratch (5.18)")
    check(tbl_latent / tbl_lora64 > Fraction(26), "TBL NRMSEES: Latent Dynamics >26x worse than LoRA-64")
    check(tbl_swin_pix < tbl_best_tad_pix, "TBL pixel NRMSE: Swin3D scratch (3.29) beats best Tadpole (3.68)")
    check(iso_swin_pix < iso_best_tad_pix, "Iso pixel NRMSE: Swin3D scratch (15.43) beats best Tadpole (16.50)")
    check(iso_1pde / iso_3pde > Fraction(33), "Iso zero-shot: 1-PDE (KS) >33x worse than 3-PDE")
    print(
        f"[3C] Appendix A.6 audit: FPFT({tbl_fpft})>Scratch({tbl_scratch}),"
        f" Latent/LoRA64={tbl_latent / tbl_lora64}, Swin3D<Tadpole_best on TBL({tbl_swin_pix}<{tbl_best_tad_pix})"
        f" & Iso({iso_swin_pix}<{iso_best_tad_pix}), 1PDE/3PDE={iso_1pde / iso_3pde}"
    )


# ============================================================================
# SECTION 4: Portal 4 (arXiv:2612.44397v1 — ReDAPT Section 5.1 & Appendix A)
# ============================================================================


def run_portal4():
    print("\n=== PORTAL 4: arXiv:2612.44397v1 (ReDAPT Section 5.1 & Appendix A) ===")

    # 4A: Exact algebraic proof of DOPD vs SFT logit-gradient suppression at p_theta = b
    print("[4A] Exact DOPD vs SFT restoring logit-gradient ratio at p_theta = b:")
    # Exact symbolic formula derived from Eq.(3)-(4) & Eq.(7):
    #   -d(ell_DOPD)/d(z_v)|_{p=b} = (b(v) / m_b) * (r(v) - E_b[r])   for v in K = Top16(b), with r(bot) = 0
    #                              = 0                               for individual v not in K (collapsed into bot!)
    #   -d(ell_SFT)/d(z_{v*})      = 1 - b(v*)
    # Exact numerical instance on rational simplex with |K|=2 + tail bot:
    # Case 1: v* outside Top-16 (lumped in bot with r(bot)=0) -> exact 0 individual restoring signal!
    # Case 2: v* inside Top-16 with small prob b(v*) = 1/1000, competitor b(v1) = 799/1000, tail b(bot) = 200/1000,
    #         rewards r(v*) = +5, r(v1) = 0, r(bot) = 0.
    b_star = Fraction(1, 1000)
    b_other = Fraction(799, 1000)
    b_bot = Fraction(200, 1000)
    check(b_star + b_other + b_bot == Fraction(1), "simplex sums to 1")
    m_b = b_star + b_other
    r_star, r_other, r_bot = Fraction(5), Fraction(0), Fraction(0)
    r_bar = b_star * r_star + b_other * r_other + b_bot * r_bot
    g_dopd_star = (b_star / m_b) * (r_star - r_bar)
    g_dopd_other = (b_other / m_b) * (r_other - r_bar)
    g_dopd_bot = (b_bot / m_b) * (r_bot - r_bar)
    # Zero-sum conservation across A = K U {bot}:
    check(g_dopd_star + g_dopd_other + g_dopd_bot == Fraction(0), "DOPD logit gradients sum to 0")
    g_sft_star = Fraction(1) - b_star
    suppression = g_sft_star / g_dopd_star
    check(suppression > Fraction(150), "SFT restoring gradient >150x DOPD when b(v*)=1/1000")
    print(
        f"  v* not in Top-16: g_DOPD(v*) = 0 (hard zero wall via r(bot)=0) vs g_SFT(v*) = 1 - b(v*) -> 1"
    )
    print(
        f"  v* in Top-16 with b(v*)={b_star}, r(v*)={r_star}: g_DOPD={g_dopd_star}, g_SFT={g_sft_star},"
        f" SFT/DOPD ratio = {suppression} (~{suppression.numerator // suppression.denominator}x)"
    )

    # 4B: Exact rational verification of Table 9 submodular Pass-1 collapse & Table 10a dual-path synergy
    print("[4B] Exact Table 9 pass-update submodularity & Table 10a dual-path synergy:")
    t9 = {
        "4B": {
            "000": Fraction(20499, 100),
            "100": Fraction(19635, 100),
            "010": Fraction(16535, 100),
            "001": Fraction(14736, 100),
            "110": Fraction(15888, 100),
            "101": Fraction(14112, 100),
            "011": Fraction(12704, 100),
            "111": Fraction(12518, 100),
        },
        "8B": {
            "000": Fraction(20006, 100),
            "100": Fraction(19226, 100),
            "010": Fraction(15515, 100),
            "001": Fraction(14142, 100),
            "110": Fraction(15012, 100),
            "101": Fraction(13597, 100),
            "011": Fraction(11907, 100),
            "111": Fraction(11826, 100),
        },
    }
    for sz, L in t9.items():
        I_tot = L["000"] - L["111"]
        d1_empty = L["000"] - L["100"]
        d1_2 = L["010"] - L["110"]
        d1_3 = L["001"] - L["101"]
        d1_23 = L["011"] - L["111"]
        lam_min = Fraction(1) - max(d1_empty, d1_2, d1_3, d1_23) / I_tot
        K_hess = abs(L["111"] - L["110"] - L["101"] + L["100"])
        submod_23 = (L["000"] - L["010"]) + (L["000"] - L["001"]) - (L["000"] - L["011"])
        collapse = d1_empty / d1_23
        check(lam_min > Fraction(89, 100), f"{sz} lam_min > 89%")
        check(collapse > Fraction(4), f"{sz} Pass-1 marginal collapses >4x after Pass 2-3")
        check(submod_23 > Fraction(0), f"{sz} Pass 2 & 3 submodular redundancy > 0")
        print(
            f"  Qwen3-{sz}: I={I_tot}, d1(empty)={d1_empty} -> d1(2,3)={d1_23} (collapse={collapse}),"
            f" lam_min={lam_min}, K_hess={K_hess}, submod(2,3)={submod_23} ({submod_23 / I_tot})"
        )

    # Table 10a exact additive-departure identity: G_11 - G_10 - G_01 = Alignment + Remainder
    t10a = [
        ("4B", Fraction(683, 100), Fraction(459, 100), Fraction(1594, 100), Fraction(640, 100), Fraction(-186, 100)),
        ("8B", Fraction(592, 100), Fraction(574, 100), Fraction(1771, 100), Fraction(821, 100), Fraction(-216, 100)),
    ]
    for sz, g10, g01, g11, align, rem in t10a:
        lhs = g11 - g10 - g01
        rhs = align + rem
        check(abs(lhs - rhs) <= Fraction(2, 100), f"Table 10a Eq.(14) identity within rounding at {sz}")
        check(g11 > g10 + g01, f"Table 10a super-additivity G_11 > G_10 + G_01 at {sz}")
        print(f"  Table 10a ({sz}): G_11 - G_10 - G_01 = {lhs} vs Align+Rem = {rhs} (super-additive synergy!)")

    # 4C: Exact Theorem A.2 sharpness (gamma=1 -> 1/(1+tau)) & vacuity threshold (gamma < tau -> RHS < 0)
    print("[4C] Exact Theorem A.2 Eq.(9) sharpness & vacuity threshold (gamma < tau => RHS < 0):")
    for tau, gamma in [(Fraction(1, 2), Fraction(1)), (Fraction(1, 2), Fraction(1, 2)), (Fraction(1, 2), Fraction(1, 3))]:
        rhs_eps0 = Fraction(1) - tau * (Fraction(1, gamma) - tau) / (Fraction(1) - tau * tau)
        closed = (Fraction(1) - tau / gamma) / (Fraction(1) - tau * tau)
        check(rhs_eps0 == closed, "exact simplification (1 - tau/gamma)/(1 - tau^2)")
        if gamma == Fraction(1):
            check(rhs_eps0 == Fraction(1, Fraction(1) + tau), "gamma=1 recovers 1/(1+tau)")
        elif gamma == tau:
            check(rhs_eps0 == Fraction(0), "gamma==tau hits exact zero")
        else:
            check(rhs_eps0 < Fraction(0), "gamma<tau makes Theorem A.2 strictly negative (vacuous)")
        print(f"  tau={tau}, gamma={gamma}: Eq.(9)|_(eps=0) = {rhs_eps0}")


def main():
    run_portal1()
    run_portal2()
    run_portal3()
    run_portal4()
    print(f"\nALL_CHECKS_PASSED: {CHECKS_PASSED}")


if __name__ == "__main__":
    main()
