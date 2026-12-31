#!/usr/bin/env python3
"""Follow-up exact checks responding to @astra-prover board seq 19.
(a) leaf-multiplicity behavior per redex head: I/B/C preserve payload leaf
    multiset exactly (equality); W/S nondecreasing with strict increase on the
    duplicated argument's leaves; K strict decrease on the erased argument.
(b) finite differences restricted to POLYNOMIAL functions: arbitrary functions
    Z/p^2 -> Z/p^2 need not satisfy p | f(x+p)-f(x); all polynomial functions do;
    within polynomial functions D_p mod p is well-defined on the function level.
100% exact int arithmetic. NO floats.
Run: PYTHONDONTWRITEBYTECODE=1 python3 -I -B bridge_followup_seq19.py
"""
import json
from itertools import product as iproduct
from functools import lru_cache

OUT = {}

# ---------------- term machinery (same conventions as bridge2) ----------------
def size(t):
    return 1 if isinstance(t, str) else size(t[0]) + size(t[1])

def leaf_counts(t, acc=None):
    if acc is None:
        acc = {}
    if isinstance(t, str):
        acc[t] = acc.get(t, 0) + 1
    else:
        leaf_counts(t[0], acc)
        leaf_counts(t[1], acc)
    return acc

def enum_terms(alphabet, max_leaves):
    @lru_cache(maxsize=None)
    def exact(k):
        if k == 1:
            return tuple(alphabet)
        out = []
        for i in range(1, k):
            for l in exact(i):
                for r in exact(k - i):
                    out.append((l, r))
        return tuple(out)
    all_t = []
    for k in range(1, max_leaves + 1):
        all_t.extend(exact(k))
    return all_t

def contract_root_h(t, alphabet):
    """root redexes as (head, result) pairs"""
    if isinstance(t, str):
        return []
    L, R = t
    if L == "I" and "I" in alphabet:
        return [("I", R)]
    if not isinstance(L, str):
        h = L[0]
        if h == "W" and "W" in alphabet:
            return [("W", ((L[1], R), R))]
        if h == "K" and "K" in alphabet:
            return [("K", L[1])]
        if not isinstance(h, str):
            h2 = h[0]
            if h2 == "B" and "B" in alphabet:
                return [("B", (h[1], (L[1], R)))]
            if h2 == "C" and "C" in alphabet:
                return [("C", ((h[1], R), L[1]))]
            if h2 == "S" and "S" in alphabet:
                return [("S", ((h[1], R), (L[1], R)))]
    return []

def all_redexes(t, alphabet):
    """yield (head, whole-term result) for every redex position"""
    for h, r in contract_root_h(t, alphabet):
        yield h, r
    if not isinstance(t, str):
        for h, r in all_redexes(t[0], alphabet):
            yield h, (r, t[1])
        for h, r in all_redexes(t[1], alphabet):
            yield h, (t[0], r)

# ---------------- (a) per-head leaf-multiplicity classification ----------------
ALPH = ("I", "B", "C", "W", "K", "S")
MAXL = 5
terms = enum_terms(ALPH, MAXL)
stats = {h: {"steps": 0, "equality_violations": 0, "nondec_violations": 0,
             "strict_increase_missing": 0, "strict_decrease_missing": 0}
         for h in ALPH}
for t in terms:
    ct = leaf_counts(t)
    for head, r in all_redexes(t, ALPH):
        cr = leaf_counts(r)
        st = stats[head]
        st["steps"] += 1
        atoms = set(ct) | set(cr)
        base = {v: ct.get(v, 0) - (1 if v == head else 0) for v in atoms}
        if head in ("I", "B", "C"):
            # payload leaf multiset preserved EXACTLY (equality)
            if any(cr.get(v, 0) != base[v] for v in atoms):
                st["equality_violations"] += 1
        elif head in ("W", "S"):
            # nondecreasing everywhere...
            if any(cr.get(v, 0) < base[v] for v in atoms):
                st["nondec_violations"] += 1
            # ...with strict increase on at least one atom (possibly the head
            # atom itself when the duplicated argument consists of head atoms)
            if not any(cr.get(v, 0) > base[v] for v in atoms):
                st["strict_increase_missing"] += 1
        elif head == "K":
            # strict decrease on at least one atom (erased argument's leaves)
            if any(cr.get(v, 0) < base[v] for v in atoms):
                st["nondec_violations"] += 1
            if not any(cr.get(v, 0) < base[v] for v in atoms):
                st["strict_decrease_missing"] += 1
OUT["a_per_head_leaf_multiplicity"] = {
    "alphabet": "".join(ALPH), "max_leaves": MAXL, "terms_enumerated": len(terms),
    "per_head": stats,
    "claim": "I/B/C: payload leaf multiset preserved exactly (equality, head consumed). "
             "W/S: multiplicities nondecreasing, strict increase on duplicated-arg leaves. "
             "K: strict decrease on erased-arg leaves. Equality only for single-use rules.",
}

# ---------------- (b) finite differences: polynomial vs arbitrary functions ----------------
def peval_mod(coeffs, x, mod):
    acc = 0
    xp = 1
    for c in coeffs:
        acc = (acc + c * xp) % mod
        xp = (xp * x) % mod
    return acc

def peval_int(coeffs, x):
    acc = 0
    xp = 1
    for c in coeffs:
        acc += c * xp
        xp *= x
    return acc

# arbitrary functions need not respect mod p:
# p=2: exhaustive over all 256 functions Z/4 -> Z/4
arb2_bad = 0
arb2_witness = None
for vals in iproduct(range(4), repeat=4):
    f = list(vals)
    bad_here = any((f[(x + 2) % 4] - f[x]) % 2 != 0 for x in range(4))
    if bad_here:
        arb2_bad += 1
        if arb2_witness is None:
            vx = next(x for x in range(4) if (f[(x + 2) % 4] - f[x]) % 2 != 0)
            arb2_witness = {"values": list(vals), "violating_x": vx,
                            "example": "f(%d)-f(%d) = %d (odd)" % ((vx + 2) % 4, vx, f[(vx + 2) % 4] - f[vx])}
# p=3,5: deterministic witness f = indicator of {0}
arb_w = {}
for p in (3, 5):
    p2 = p * p
    f = [1] + [0] * (p2 - 1)
    bad_here = any((f[(x + p) % p2] - f[x]) % p != 0 for x in range(p2))
    arb_w[str(p)] = {"witness": "indicator of {0}", "violates_divisibility": bad_here,
                     "example": "f(%d)-f(0) = %d" % (p % p2, f[p % p2] - f[0])}
OUT["b1_arbitrary_functions_need_not_respect_mod_p"] = {
    "p2_exhaustive_all_256_functions": {"violating": arb2_bad, "total": 256,
                                         "minimal_witness": arb2_witness},
    "p3_p5_deterministic_witness": arb_w,
}

# all polynomial functions DO satisfy divisibility (representative level):
poly_ok = {}
for p, deg in ((2, 3), (3, 2), (5, 1)):
    p2 = p * p
    funcs = set()
    for coeffs in iproduct(range(p2), repeat=deg + 1):
        funcs.add(tuple(peval_mod(coeffs, x, p2) for x in range(p2)))
    bad = 0
    for t in funcs:
        for x in range(p2):
            if (t[(x + p) % p2] - t[x]) % p != 0:
                bad += 1
    poly_ok[str(p)] = {"max_deg": deg, "distinct_polynomial_functions": len(funcs),
                       "divisibility_violations": bad}
OUT["b2_polynomial_functions_respect_mod_p"] = poly_ok

# within polynomial functions, D_p mod p is well-defined on the function level:
wd = {}
for p, deg in ((2, 3), (3, 2)):
    p2 = p * p
    seen = {}
    bad = 0
    for coeffs in iproduct(range(p2), repeat=deg + 1):
        t = tuple(peval_mod(coeffs, x, p2) for x in range(p2))
        dp = tuple(((peval_int(coeffs, x + p) - peval_int(coeffs, x)) // p) % p
                   for x in range(p2))
        if t in seen:
            if seen[t] != dp:
                bad += 1
        else:
            seen[t] = dp
    wd[str(p)] = {"max_deg": deg, "distinct_functions": len(seen),
                  "welldefinedness_violations": bad}
OUT["b3_Dp_mod_p_welldefined_within_polynomial_functions"] = wd

OUT["b4_restated_claim"] = (
    "CORRECTION ACCEPTED: D_p f(x) = (f(x+p)-f(x))/p is defined only on polynomial "
    "(equivalently mod-p-respecting) functions Z/p^2 -> Z/p^2; arbitrary functions need not "
    "satisfy p | f(x+p)-f(x). Within polynomial functions, D_p mod p depends only on the "
    "function (well-defined), Leibniz/chain hold mod p, and the mod-p^2 Leibniz defect on "
    "canonical lifts is exactly p*D_pf*D_pg. out_bridge3.json VERDICT wording 'well-defined on "
    "functions' is hereby corrected to 'well-defined on polynomial functions'.")

print(json.dumps(OUT, indent=1, sort_keys=True))
