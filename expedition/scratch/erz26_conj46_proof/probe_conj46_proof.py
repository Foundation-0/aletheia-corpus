"""ERZ26 Conjecture 4.6 -- unconditional all-n proof search (exact int only).

B_n(t) = sum_{pi in Av_n(123,132)} t^{bdes(pi)},  bdes(pi)=|{k: pi_k>pi_{k+1}+1}|.

Positive 3-state system (n>=2), v_n=(E_n,D_n,B_{n-1}), v_{n+1}=M(t) v_n:
    E_{n+1}=E_n+t D_n,  D_{n+1}=D_n+t B_{n-1},  B_n=E_n+D_n.

NEW: 3-state binary-word automaton (A_n,C_n,F_n) = words ending 0 / 01 / 11
(after a 0 seen), padded 1w1, boundary runs capped at 1, interior at 2:
    A_{n+1}=A_n+t C_n+t^2 F_n+t,  C_{n+1}=A_n,  F_{n+1}=C_n+F_n,
    (A_2,C_2,F_2)=(1,0,0),  B_n = A_n + t C_n + t F_n + 1.
Homogenized v=(A,C,F,1) is linear: M(t)=A0+t B0+t^2 C0 (nonnegative entries).

Only stdlib exact arithmetic; no floats; no bare asserts (check() raises).
All loops bounded; cone backward closure capped at |s|<=S_CAP (truncation
is reported, never silently dropped).

Sections:
  A. brute force n<=9 (fast exact avoidance test, equivalence-checked n<=7)
     + max-position decomposition + E_n=first-entry-n.
  B. exact binary-word bijection Av_n <-> {0,1}^{n-1}, LOCAL bdes formulas
     (run formula AND neighbor formula), per-word automaton state weights.
  C. 3-state DP to N_DP; recurrence/GF/count/degree; cert B200 hash.
  D. log-concavity of B,E,D; min margin; ULC failure; ratio monotonicity.
  E. full LR-dominance truth tables: E/D/B library and A/C/F/B library.
  F. q-log-concavity / strong q-log-concavity (bounded n<=N_QLC).
  G. algebraic cone-closure search on bilinear J_s functionals, bases
     (E,D,Bprev), (B,D,Bprev), (A,C,F,1), (B,C,F,1); 1-step & 2-step.
"""
import hashlib
import itertools
import json
import time
from math import comb

N_BRUTE = 9
N_DP = 250
N_LR = 100
N_LR_AUTO = 60
N_WORD = 13
N_QLC = 60
N_CONE_EMP = 60
S_CAP = 4
S_RANGE = range(-3, 4)

CHECKS = {"passed": 0, "failed": 0}
T0 = time.monotonic()


def say(msg):
    print("[%6.2fs] %s" % (time.monotonic() - T0, msg), flush=True)


def check(cond, msg):
    if cond:
        CHECKS["passed"] += 1
    else:
        CHECKS["failed"] += 1
        raise RuntimeError("CHECK FAILED: " + msg)


# ---------------- exact polynomial helpers (low-to-high int coeffs) ----------
def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def get(p, i):
    return p[i] if 0 <= i < len(p) else 0


def padd(a, b):
    return trim([get(a, i) + get(b, i) for i in range(max(len(a), len(b)))])


def psub(a, b):
    return trim([get(a, i) - get(b, i) for i in range(max(len(a), len(b)))])


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i + j] += x * y
    return trim(r)


def pscale(a, s):
    return trim([x * s for x in a])


def mul_t(a):
    return [0] + list(a)


def nonneg(a):
    return all(x >= 0 for x in a)


def lc_margins(c):
    return [c[k] * c[k] - c[k - 1] * c[k + 1] for k in range(1, len(c) - 1)]


def is_lc(c):
    return nonneg(c) and all(m >= 0 for m in lc_margins(c))


# LR: P <=_LR Q  iff  p_k q_{k+1} >= p_{k+1} q_k for all k (zero-padded).
def lr_leq(p, q):
    top = max(len(p), len(q)) + 1
    for k in range(top):
        if get(p, k) * get(q, k + 1) < get(p, k + 1) * get(q, k):
            return False
    return True


def lr_first_fail(p, q):
    top = max(len(p), len(q)) + 1
    for k in range(top):
        lhs = get(p, k) * get(q, k + 1)
        rhs = get(p, k + 1) * get(q, k)
        if lhs < rhs:
            return (k, lhs, rhs)
    return None


# ---------------- A. brute force --------------------------------------------
def has_patterns(p):
    n = len(p)
    for i in range(n):
        for j in range(i + 1, n):
            if p[i] < p[j]:
                for k in range(j + 1, n):
                    if p[i] < p[j] < p[k] or p[i] < p[k] < p[j]:
                        return True
    return False


def fast_avoids(p):
    # avoids {123,132} iff every entry has <=1 larger entry to its right
    n = len(p)
    for i in range(n):
        cnt = 0
        pi = p[i]
        for j in range(i + 1, n):
            if p[j] > pi:
                cnt += 1
                if cnt >= 2:
                    return False
    return True


def bdes(p):
    return sum(1 for a, b in zip(p, p[1:]) if a > b + 1)


def brute():
    eq_ok = True
    for n in range(1, 8):
        for p in itertools.permutations(range(1, n + 1)):
            if fast_avoids(p) == has_patterns(p):
                eq_ok = False
    B = {0: [1]}
    E = {0: [0]}
    decomp_ok = True
    first_entry_ok = True
    for n in range(1, N_BRUTE + 1):
        cb = {}
        ce = {}
        for p in itertools.permutations(range(1, n + 1)):
            if not fast_avoids(p):
                continue
            pos = p.index(n)
            left, right = p[:pos], p[pos + 1:]
            m = len(right)
            if list(left) != list(range(n - 1, m, -1)) or sorted(right) != list(range(1, m + 1)):
                decomp_ok = False
            d = bdes(p)
            cb[d] = cb.get(d, 0) + 1
            if p[0] == n:
                ce[d] = ce.get(d, 0) + 1
        B[n] = trim([cb.get(k, 0) for k in range(max(cb) + 1)])
        E[n] = trim([ce.get(k, 0) for k in range(max(ce) + 1)]) if ce else [0]
        if any(x < 0 for x in psub(B[n], E[n])):
            first_entry_ok = False
    return B, E, decomp_ok, first_entry_ok, eq_ok


# ---------------- B. binary-word bijection + local formulas -----------------
def compositions(n):
    if n == 0:
        yield ()
        return
    for k in range(1, n + 1):
        for tail in compositions(n - k):
            yield (k,) + tail


def comp_to_perm(comp):
    if not comp:
        return []
    n = sum(comp)
    k1 = comp[0]
    block = list(range(n - 1, n - k1, -1)) + [n]
    return block + comp_to_perm(comp[1:])


def comp_to_word(comp):
    if not comp:
        return ""
    parts = []
    for i, k in enumerate(comp):
        parts.append("0" * (k - 1) + ("1" if i < len(comp) - 1 else ""))
    return "".join(parts)


def word_bdes_run(w):
    aug = "1" + w + "1"
    total = 0
    run = 0
    for ch in aug + "0":
        if ch == "1":
            run += 1
        else:
            total += min(run, 2)
            run = 0
    return total - 2


def word_bdes_neighbor(w):
    aug = "1" + w + "1"
    return sum(1 for j in range(1, len(aug) - 1)
               if aug[j] == "1" and (aug[j - 1] == "0" or aug[j + 1] == "0"))


def word_state_weight(w):
    # process padded leading 1 then w; leading run closed with min(L,2)-1,
    # interior runs with min(L,2); trailing run left open (state A/C/F/P).
    seen0 = False
    run = 1
    e = 0
    for ch in w:
        if ch == "1":
            run += 1
        else:
            e += min(run, 2) - (0 if seen0 else 1)
            seen0 = True
            run = 0
    if not seen0:
        return ("P", 0)
    if run == 0:
        return ("A", e)
    if run == 1:
        return ("C", e)
    return ("F", e)


def verify_bijection(Bdp, Edp, Adp, Cdp, Fdp):
    perm_ok = formula_ok = agg_ok = e_ok = wc_ok = True
    neighbor_ok = state_ok = True
    for n in range(1, N_WORD + 1):
        cb = {}
        ce = {}
        ca = {}
        cc = {}
        cf = {}
        seen_words = set()
        for comp in compositions(n):
            p = comp_to_perm(comp)
            if sorted(p) != list(range(1, n + 1)):
                perm_ok = False
            if has_patterns(p):
                perm_ok = False
            d = bdes(p)
            w = comp_to_word(comp)
            if len(w) != n - 1:
                wc_ok = False
            seen_words.add(w)
            if word_bdes_run(w) != d:
                formula_ok = False
            if word_bdes_neighbor(w) != d:
                neighbor_ok = False
            st, e = word_state_weight(w)
            if st == "P":
                if e != 0 or w != "1" * (n - 1):
                    state_ok = False
            else:
                tgt = {"A": ca, "C": cc, "F": cf}[st]
                tgt[e] = tgt.get(e, 0) + 1
                close = 0 if st == "A" else 1
                if e + close != d:
                    state_ok = False
            cb[d] = cb.get(d, 0) + 1
            if comp[0] == 1:
                ce[d] = ce.get(d, 0) + 1
        if len(seen_words) != 2 ** (n - 1):
            wc_ok = False
        bn = trim([cb.get(k, 0) for k in range(max(cb) + 1)])
        en = trim([ce.get(k, 0) for k in range(max(ce) + 1)]) if ce else [0]
        if bn != Bdp[n]:
            agg_ok = False
        if en != Edp[n]:
            e_ok = False
        if n >= 2:
            for dct, ref in ((ca, Adp[n]), (cc, Cdp[n]), (cf, Fdp[n])):
                poly = trim([dct.get(k, 0) for k in range(max(dct) + 1)]) if dct else [0]
                if poly != ref:
                    state_ok = False
    return perm_ok, formula_ok, agg_ok, e_ok, wc_ok, neighbor_ok, state_ok


# ---------------- C. 3-state DP + word automaton -----------------------------
def run_dp():
    B = {0: [1], 1: [1], 2: [2]}
    E = {0: [0], 1: [1], 2: [1]}
    D = {1: [0], 2: [1]}
    e, d, c = [1], [1], [1]
    for n in range(2, N_DP + 1):
        en = padd(e, mul_t(d))
        dn = padd(d, mul_t(c))
        bn = padd(e, d)
        B[n] = bn
        E[n] = e
        D[n] = d
        e, d, c = en, dn, bn
    return B, E, D


def run_automaton():
    A = {2: [1]}
    C = {2: [0]}
    F = {2: [0]}
    a, c, f = [1], [0], [0]
    for n in range(2, N_DP + 1):
        A[n], C[n], F[n] = a, c, f
        an = padd(padd(a, mul_t(c)), padd(mul_t(mul_t(f)), [0, 1]))
        cn = a
        fn = padd(c, f)
        a, c, f = an, cn, fn
    return A, C, F


def recurrence_gf_ok(B):
    ok = True
    for n in range(4, N_DP + 1):
        rhs = padd(padd(pscale(B[n - 1], 2), pmul([-1, 1], B[n - 2])),
                   pmul([0, -1, 1], B[n - 3]))
        if trim(rhs) != B[n]:
            ok = False
    q = [[1], [-2], [1, -1], [0, 1, -1]]
    p = [[1], [-1], [1, -1], [-1, 2, -1]]
    for n in range(0, N_DP + 1):
        acc = [0]
        for j in range(0, min(3, n) + 1):
            acc = padd(acc, pmul(q[j], B[n - j]))
        want = p[n] if n <= 3 else [0]
        if trim(acc) != trim(want):
            ok = False
    return ok


# ---------------- E. LR truth tables -----------------------------------------
def lr_table(libfn, names, nlo, nhi):
    pairs = {}
    for n in range(nlo, nhi + 1):
        lib = libfn(n)
        for a in names:
            for b in names:
                if a == b:
                    continue
                key = a + "<=" + b
                if key in pairs and pairs[key]["holds"] is False:
                    continue
                ff = lr_first_fail(lib[a], lib[b])
                if key not in pairs:
                    pairs[key] = {"holds": True, "first_fail_n": None, "first_fail_k": None,
                                  "lhs": None, "rhs": None}
                if ff is not None:
                    pairs[key] = {"holds": False, "first_fail_n": n, "first_fail_k": ff[0],
                                  "lhs": ff[1], "rhs": ff[2]}
    return pairs


# ---------------- F. q-log-concavity ----------------------------------------
def q_lc_report(seq):
    pos_ok = True
    neg_ok = True
    first_mixed = None
    for n in range(2, N_QLC):
        diff = psub(pmul(seq[n], seq[n]), pmul(seq[n - 1], seq[n + 1]))
        has_pos = any(x > 0 for x in diff)
        has_neg = any(x < 0 for x in diff)
        if has_neg:
            pos_ok = False
        if has_pos:
            neg_ok = False
        if has_pos and has_neg and first_mixed is None:
            first_mixed = (n, diff)
    return pos_ok, neg_ok, first_mixed


def strong_q_lc_report(seq):
    ok = True
    first_fail = None
    for a in range(1, 12):
        for b in range(a, 13):
            diff = psub(pmul(seq[a], seq[b]), pmul(seq[a - 1], seq[b + 1]))
            if any(x < 0 for x in diff):
                ok = False
                if first_fail is None:
                    first_fail = (a, b, diff)
    return ok, first_fail


# ---------------- G. cone machinery -----------------------------------------
# Rays mod shift: ('J',u,v,s) u!=v ; ('L',u)=J_0(u,u) ; ('S',u,d)=x_{u,k}x_{u,k+d}.
# M(t) = sum_p t^p P_p.  Entry product P_iu Q_jv (shifts p,q) contributes
# coefficient P_iu*Q_jv to ray J_{s+p-q}(u,v) (exact, up to index shift).
def reduce_self(u, s, out):
    if s == 0:
        out[("L", u)] = out.get(("L", u), 0) + 1
    elif s == 1:
        pass
    elif s == 2:
        out[("L", u)] = out.get(("L", u), 0) - 1
    else:
        d1 = abs(s)
        d2 = abs(s - 1)
        out[("S", u, d1)] = out.get(("S", u, d1), 0) + 1
        out[("S", u, d2)] = out.get(("S", u, d2), 0) - 1


def expand_J(mats, dim, i, j, s):
    raw = {}
    for P, p in mats:
        for Q, q in mats:
            ss = s + p - q
            for u in range(dim):
                if P[i][u] == 0:
                    continue
                for v in range(dim):
                    c = P[i][u] * Q[j][v]
                    if c:
                        raw[(u, v, ss)] = raw.get((u, v, ss), 0) + c
    out = {}
    for (u, v, ss), c in raw.items():
        if u != v:
            key = ("J", u, v, ss)
            out[key] = out.get(key, 0) + c
        else:
            tmp = {}
            reduce_self(u, ss, tmp)
            for key, cc in tmp.items():
                out[key] = out.get(key, 0) + c * cc
    return {k: v for k, v in out.items() if v != 0}


def T_ray(mats, dim, ray):
    if ray[0] == "J":
        return expand_J(mats, dim, ray[1], ray[2], ray[3])
    if ray[0] == "L":
        return expand_J(mats, dim, ray[1], ray[1], 0)
    raise ValueError("S rays are free; not expanded")


def eval_ray(state, ray):
    top = max(len(p) for p in state) + 3
    if ray[0] == "S":
        u, d = ray[1], ray[2]
        return [get(state[u], k) * get(state[u], k + d) for k in range(top)]
    if ray[0] == "L":
        u = ray[1]
        return [get(state[u], k) ** 2 - get(state[u], k + 1) * get(state[u], k - 1)
                for k in range(top)]
    _, u, v, s = ray
    return [get(state[u], k) * get(state[v], k + s) - get(state[u], k + 1) * get(state[v], k + s - 1)
            for k in range(top)]


def ray_sign_over_n(states, ray):
    pos = neg = False
    for st in states:
        vals = eval_ray(st, ray)
        if any(x > 0 for x in vals):
            pos = True
        if any(x < 0 for x in vals):
            neg = True
        if pos and neg:
            return 0
    if pos and not neg:
        return 1
    if neg and not pos:
        return -1
    return 0


def cone_search(mats, dim, states, target_ray, srange, steps=1):
    rays = []
    for u in range(dim):
        rays.append(("L", u))
        for v in range(dim):
            if u != v:
                for s in srange:
                    rays.append(("J", u, v, s))
    sign = {}
    for r in rays:
        sg = ray_sign_over_n(states, r)
        if sg != 0:
            sign[r] = sg

    def Tstep_map(ray):
        cur = {ray: 1}
        for _ in range(steps):
            nxt = {}
            for r, c in cur.items():
                if r[0] == "S":
                    nxt[r] = nxt.get(r, 0) + c
                    continue
                for r2, c2 in T_ray(mats, dim, r).items():
                    nxt[r2] = nxt.get(r2, 0) + c * c2
            cur = {k: v for k, v in nxt.items() if v != 0}
        return cur

    defects = []
    for r, sg in sign.items():
        img = Tstep_map(r)
        for r2, c in img.items():
            if r2[0] == "S":
                if c < 0:
                    defects.append((r, sg, r2, c, "negative_free_S"))
                continue
            if r2 not in sign:
                defects.append((r, sg, r2, c, "indefinite_ray"))
            elif c * sign[r2] < 0:
                defects.append((r, sg, r2, c, "wrong_sign"))
    required = {}
    conflict = None
    truncated = False
    frontier = [target_ray]
    seen = set()
    while frontier:
        r = frontier.pop()
        if r in seen:
            continue
        seen.add(r)
        if r[0] == "S":
            continue
        if r[0] == "J" and abs(r[3]) > S_CAP:
            truncated = True
            continue
        img = Tstep_map(r)
        for r2, c in img.items():
            need = 1 if c > 0 else -1
            if r2[0] == "S":
                if c < 0:
                    conflict = (r, r2, c, "negative_free_S")
                continue
            if r2[0] == "J" and abs(r2[3]) > S_CAP:
                truncated = True
                continue
            if r2 in required and required[r2] != need:
                conflict = (r, r2, c, "sign_conflict")
            if r2 not in required:
                required[r2] = need
                frontier.append(r2)
    return {
        "empirical_cone_size": len(sign),
        "forward_defects": defects[:20],
        "forward_defect_count": len(defects),
        "forward_closed": len(defects) == 0,
        "backward_required": {str(k): v for k, v in required.items()},
        "backward_conflict": conflict,
        "backward_s_truncated": truncated,
        "s_cap": S_CAP,
        "target": str(target_ray),
    }


# ---------------- main -------------------------------------------------------
def main():
    say("A. brute force n<=%d (fast test equivalence-checked n<=7)" % N_BRUTE)
    Bb, Eb, decomp_ok, fe_ok, eq_ok = brute()
    check(eq_ok, "fast avoidance test == pattern test on all perms n<=7")
    B, E, D = run_dp()
    A, C, F = run_automaton()
    check(all(B[n] == Bb[n] for n in range(1, N_BRUTE + 1)), "DP B == brute n<=9")
    check(all(E[n] == Eb[n] for n in range(1, N_BRUTE + 1)), "DP E == brute n<=9")
    check(decomp_ok, "max-position decomposition lemma")
    check(fe_ok, "E_n = first-entry-n piece (D>=0)")
    check(all(psub(B[n], E[n]) == D[n] for n in range(2, N_DP + 1)), "D=B-E consistent")
    say("A done: brute n<=9 matches DP; checks=%d" % CHECKS["passed"])

    say("B. binary-word bijection + automaton state weights n<=%d" % N_WORD)
    perm_ok, formula_ok, agg_ok, e_ok, wc_ok, nb_ok, st_ok = verify_bijection(B, E, A, C, F)
    check(perm_ok, "comp->perm is a valid avoiding permutation")
    check(formula_ok, "run bdes formula == direct bdes (n<=%d)" % N_WORD)
    check(nb_ok, "neighbor bdes formula == direct bdes (n<=%d)" % N_WORD)
    check(agg_ok, "binary-word aggregate == B_n (n<=%d)" % N_WORD)
    check(e_ok, "first-part-1 words == E_n")
    check(wc_ok, "bijection word count = 2^(n-1)")
    check(st_ok, "per-word automaton state weights == (A_n,C_n,F_n) and B reconstruction")
    recon_ok = all(padd(padd(A[n], mul_t(C[n])), padd(mul_t(F[n]), [1])) == B[n]
                   for n in range(2, N_DP + 1))
    check(recon_ok, "B_n = A_n + t C_n + t F_n + 1 for all 2<=n<=%d" % N_DP)
    say("B done: bijection + both local formulas + automaton verified")

    say("C. recurrence / GF / count / degree / B200 cert")
    check(recurrence_gf_ok(B), "order-3 recurrence + GF to N_DP")
    check(all(sum(B[n]) == 2 ** (n - 1) for n in range(1, N_DP + 1)), "count 2^(n-1)")
    check(all(len(B[n]) - 1 == (2 * (n - 1)) // 3 for n in range(1, N_DP + 1)), "degree formula")
    b200_fp = hashlib.sha256(",".join(str(x) for x in B[200]).encode()).hexdigest()
    cert_b200 = "7f371305c516ac2697d470926f9ca1f9079235611c3ea813c45511200972bf2b"
    check(b200_fp == cert_b200, "B200 coeff sha256 matches portal687 cert")
    say("C done")

    say("D. log-concavity / margins / ULC / ratios")
    lc_hold = True
    min_margin = None
    min_at = None
    for n in range(1, N_DP + 1):
        for k, m in enumerate(lc_margins(B[n]), start=1):
            if m < 0:
                lc_hold = False
            if min_margin is None or m < min_margin:
                min_margin, min_at = m, (n, k)
    aux_lc = all(is_lc(E[n]) and is_lc(D[n]) for n in range(2, N_DP + 1))
    auto_lc = all(is_lc(A[n]) and is_lc(C[n]) and is_lc(F[n]) for n in range(2, N_DP + 1))
    ratio_ok = True
    for n in range(2, N_DP):
        for k in range(1, min(len(B[n]), len(B[n + 1]))):
            if get(B[n], k - 1) == 0 or get(B[n + 1], k - 1) == 0:
                continue
            if get(B[n + 1], k) * get(B[n], k - 1) < get(B[n], k) * get(B[n + 1], k - 1):
                ratio_ok = False
    ulc_fail = None
    for n in range(1, N_DP + 1):
        c = B[n]
        d = len(c) - 1
        for k in range(1, d):
            lhs = c[k] * c[k] * comb(d, k - 1) * comb(d, k + 1)
            rhs = c[k - 1] * c[k + 1] * comb(d, k) * comb(d, k)
            if lhs < rhs and ulc_fail is None:
                ulc_fail = (n, k, lhs - rhs)
    mut_ok = True
    mut_first = None
    for n in range(2, N_DP + 1):
        if not (is_lc(E[n]) and is_lc(D[n]) and lr_leq(E[n], mul_t(D[n])) and lr_leq(D[n], mul_t(E[n]))):
            mut_ok = False
            if mut_first is None:
                mut_first = n
    # exact identity: L_B(k) = L_E(k)+L_D(k)+J_0(E,D)_k+J_0(D,E)_k, B=E+D
    decomp_id_ok = True
    for n in range(2, N_DP + 1):
        bm = lc_margins(B[n])
        for k in range(1, len(B[n]) - 1):
            le = get(E[n], k) ** 2 - get(E[n], k - 1) * get(E[n], k + 1)
            ld = get(D[n], k) ** 2 - get(D[n], k - 1) * get(D[n], k + 1)
            j1 = get(E[n], k) * get(D[n], k) - get(E[n], k + 1) * get(D[n], k - 1)
            j2 = get(E[n], k) * get(D[n], k) - get(E[n], k - 1) * get(D[n], k + 1)
            if bm[k - 1] != le + ld + j1 + j2:
                decomp_id_ok = False
    check(decomp_id_ok, "exact margin decomposition L_B=L_E+L_D+J0(E,D)+J0(D,E) all n<=%d" % N_DP)
    say("D done: LC_to_%d=%s min_margin=%s" % (N_DP, lc_hold, min_margin))

    say("E. LR truth tables (EDC n<=%d, automaton n<=%d)" % (N_LR, N_LR_AUTO))

    def lib_edc(n):
        return {
            "Bprev": B[n - 1], "D": D[n], "E": E[n], "B": B[n],
            "Dnext": padd(D[n], mul_t(B[n - 1])), "Enext": padd(E[n], mul_t(D[n])),
            "tBprev": mul_t(B[n - 1]), "tD": mul_t(D[n]), "tE": mul_t(E[n]),
        }

    def lib_auto(n):
        return {
            "A": A[n], "C": C[n], "F": F[n], "B": B[n], "Bprev": B[n - 1],
            "tA": mul_t(A[n]), "tC": mul_t(C[n]), "tF": mul_t(F[n]),
            "tBprev": mul_t(B[n - 1]),
        }

    pairs_edc = lr_table(lib_edc, ["Bprev", "D", "E", "B", "Dnext", "Enext", "tBprev", "tD", "tE"], 2, N_LR)
    pairs_auto = lr_table(lib_auto, ["A", "C", "F", "B", "Bprev", "tA", "tC", "tF", "tBprev"], 2, N_LR_AUTO)
    say("E done")

    say("F. q-log-concavity n<=%d" % N_QLC)
    qB = q_lc_report(B)
    qE = q_lc_report(E)
    qD = q_lc_report(D)
    sqB = strong_q_lc_report(B)
    say("F done")

    say("G. cone searches (empirical states n<=%d, backward |s|<=%d)" % (N_CONE_EMP, S_CAP))
    mats_edc = [([[1, 0, 0], [0, 1, 0], [1, 1, 0]], 0),
                ([[0, 1, 0], [0, 0, 1], [0, 0, 0]], 1)]
    mats_bdc = [([[1, 0, 0], [0, 1, 0], [1, 0, 0]], 0),
                ([[0, 1, 1], [0, 0, 1], [0, 0, 0]], 1)]
    # (A,C,F,1): A'=A+tC+t^2F+t, C'=A, F'=C+F, 1'=1
    mats_acf = [([[1, 0, 0, 0], [1, 0, 0, 0], [0, 1, 1, 0], [0, 0, 0, 1]], 0),
                ([[0, 1, 0, 1], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], 1),
                ([[0, 0, 1, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], 2)]
    # (B,C,F,1): B'=(1+t)B+(t-t^2)C, C'=B-tC-tF-1, F'=C+F, 1'=1
    mats_bcf = [([[1, 0, 0, 0], [1, 0, 0, -1], [0, 1, 1, 0], [0, 0, 0, 1]], 0),
                ([[1, 1, 0, 0], [0, -1, -1, 0], [0, 0, 0, 0], [0, 0, 0, 0]], 1),
                ([[0, -1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], 2)]
    st_edc = [[E[n], D[n], B[n - 1]] for n in range(2, N_CONE_EMP + 1)]
    st_bdc = [[B[n], D[n], B[n - 1]] for n in range(2, N_CONE_EMP + 1)]
    st_acf = [[A[n], C[n], F[n], [1]] for n in range(2, N_CONE_EMP + 1)]
    st_bcf = [[B[n], C[n], F[n], [1]] for n in range(2, N_CONE_EMP + 1)]
    cone_edc_LE = cone_search(mats_edc, 3, st_edc, ("L", 0), S_RANGE, 1)
    cone_edc_LD = cone_search(mats_edc, 3, st_edc, ("L", 1), S_RANGE, 1)
    cone_bdc_LB = cone_search(mats_bdc, 3, st_bdc, ("L", 0), S_RANGE, 1)
    cone_bdc_LB2 = cone_search(mats_bdc, 3, st_bdc, ("L", 0), S_RANGE, 2)
    cone_acf_LA = cone_search(mats_acf, 4, st_acf, ("L", 0), S_RANGE, 1)
    cone_bcf_LB = cone_search(mats_bcf, 4, st_bcf, ("L", 0), S_RANGE, 1)
    cone_bcf_LB2 = cone_search(mats_bcf, 4, st_bcf, ("L", 0), S_RANGE, 2)
    say("G done")

    cones = {"edc_LE": cone_edc_LE, "edc_LD": cone_edc_LD,
             "bdc_LB": cone_bdc_LB, "bdc_LB_2step": cone_bdc_LB2,
             "acf_LA": cone_acf_LA, "bcf_LB": cone_bcf_LB, "bcf_LB_2step": cone_bcf_LB2}
    any_closed = any(c["forward_closed"] for c in cones.values())
    any_backward_clean = any(c["backward_conflict"] is None and not c["backward_s_truncated"]
                             for c in cones.values())

    results = {
        "checks": CHECKS,
        "config": {"N_BRUTE": N_BRUTE, "N_DP": N_DP, "N_LR": N_LR, "N_LR_AUTO": N_LR_AUTO,
                   "N_WORD": N_WORD, "N_QLC": N_QLC, "N_CONE_EMP": N_CONE_EMP, "S_CAP": S_CAP},
        "B200_sha256": b200_fp,
        "B200_matches_cert": b200_fp == cert_b200,
        "bijection": {"perm_ok": perm_ok, "formula_ok": formula_ok, "neighbor_formula_ok": nb_ok,
                      "agg_ok": agg_ok, "e_ok": e_ok, "word_count_ok": wc_ok,
                      "automaton_state_weights_ok": st_ok, "N_WORD": N_WORD},
        "automaton": {"reconstruction_all_n_to_N_DP": recon_ok,
                      "recurrence": "A'=A+tC+t^2F+t, C'=A, F'=C+F; B=A+tC+tF+1",
                      "base_n2": {"A": [1], "C": [0], "F": [0]},
                      "A_C_F_all_lc_to_N_DP": auto_lc},
        "logconcave_to_N_DP": lc_hold, "N_DP": N_DP,
        "min_margin": min_margin, "min_at": min_at,
        "aux_E_D_lc": aux_lc, "ratio_monotone": ratio_ok, "ulc_first_fail": ulc_fail,
        "mutual_t_lemma_holds_empirical": mut_ok, "mutual_t_first_fail_n": mut_first,
        "margin_decomposition_identity_all_n_to_N_DP": decomp_id_ok,
        "lr_table_edc": pairs_edc,
        "lr_table_auto": pairs_auto,
        "q_lc_B": {"pos_ok": qB[0], "neg_ok": qB[1], "first_mixed_n": qB[2][0] if qB[2] else None},
        "q_lc_E": {"pos_ok": qE[0], "neg_ok": qE[1], "first_mixed_n": qE[2][0] if qE[2] else None},
        "q_lc_D": {"pos_ok": qD[0], "neg_ok": qD[1], "first_mixed_n": qD[2][0] if qD[2] else None},
        "strong_q_lc_B": {"ok": sqB[0], "first_fail": sqB[1][:2] if sqB[1] else None},
        "cones": cones,
        "any_forward_closed_cone": any_closed,
        "any_backward_clean_cone": any_backward_clean,
    }
    with open("CONJ46_PROOF_CERT.json", "w") as fh:
        json.dump(results, fh, indent=1, sort_keys=True, default=str)

    say("RESULTS")
    print("CHECKS passed=%d failed=%d" % (CHECKS["passed"], CHECKS["failed"]), flush=True)
    print("B200_matches_cert=%s" % (b200_fp == cert_b200), flush=True)
    print("bijection formula_ok=%s neighbor_ok=%s agg_ok=%s state_ok=%s (n<=%d)" % (
        formula_ok, nb_ok, agg_ok, st_ok, N_WORD), flush=True)
    print("LC_to_%d=%s min_margin=%s at=%s" % (N_DP, lc_hold, min_margin, min_at), flush=True)
    print("aux_E_D_lc=%s A_C_F_lc=%s ratio_monotone=%s ULC_first=%s" % (
        aux_lc, auto_lc, ratio_ok, ulc_fail), flush=True)
    print("mutual_t_lemma_empirical=%s first_fail=%s" % (mut_ok, mut_first), flush=True)
    print("q_lc_B pos=%s neg=%s mixed_n=%s" % (qB[0], qB[1], qB[2][0] if qB[2] else None), flush=True)
    print("strong_q_lc_B=%s first=%s" % (sqB[0], sqB[1][:2] if sqB[1] else None), flush=True)
    for tname, pairs in (("EDC", pairs_edc), ("AUTO", pairs_auto)):
        print("--- LR [%s] pairs HOLDING for all n in range ---" % tname, flush=True)
        for k, v in sorted(pairs.items()):
            if v["holds"]:
                print("  " + k, flush=True)
        print("--- LR [%s] pairs FAILING (first counterexample) ---" % tname, flush=True)
        for k, v in sorted(pairs.items()):
            if not v["holds"]:
                print("  %s : n=%d k=%d lhs=%d rhs=%d" % (
                    k, v["first_fail_n"], v["first_fail_k"], v["lhs"], v["rhs"]), flush=True)
    print("--- cone searches ---", flush=True)
    for nm, c in sorted(cones.items()):
        print("  %s: emp_cone=%d forward_closed=%s defects=%d backward_conflict=%s s_trunc=%s" % (
            nm, c["empirical_cone_size"], c["forward_closed"], c["forward_defect_count"],
            c["backward_conflict"], c["backward_s_truncated"]), flush=True)
        for d in c["forward_defects"][:4]:
            print("     defect:", d, flush=True)
    say("DONE")


if __name__ == "__main__":
    main()
