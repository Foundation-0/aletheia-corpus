#!/usr/bin/env python3
"""Follow-up exact checks responding to @astra-prover board seq 12/13.
(a) their seq-12 theorem on linear forms over Teichmüller inputs;
(b) zero-high-bit vs both-bits-affine predicate distinction;
(c) formal derivative (exact Leibniz on polynomial ring mod p^2, does NOT
    descend to functions) vs finite-difference reduced tangent D_p
    (descends mod p; Leibniz only mod p; defect p*D_pf*D_pg mod p^2).
100% exact int arithmetic. NO floats.
Run: PYTHONDONTWRITEBYTECODE=1 python3 -I -B bridge_followup_seq12_13.py
"""
import json
from itertools import product as iproduct

OUT = {}

def bit_inputs(n):
    return list(iproduct([0, 1], repeat=n))

def is_affine_F2(h, n):
    zero = (0,) * n
    h0 = h[zero] % 2
    coef = []
    for j in range(n):
        e = [0] * n
        e[j] = 1
        coef.append((h[tuple(e)] - h0) % 2)
    for a in bit_inputs(n):
        pred = h0
        for j in range(n):
            if a[j]:
                pred ^= coef[j]
        if (h[a] - pred) % 2 != 0:
            return False
    return True

def peval(coeffs, x, mod):
    acc = 0
    xp = 1
    for c in coeffs:
        acc = (acc + c * xp) % mod
        xp = (xp * x) % mod
    return acc

def conv(a, b, mod):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % mod
    return tuple(out)

def derivc(c, mod):
    d = [(i * c[i]) % mod for i in range(1, len(c))]
    d.append(0)
    return tuple(d)

def pad(t, L):
    return t + (0,) * (L - len(t)) if len(t) < L else t[:L]

def addc(a, b, mod):
    L = max(len(a), len(b))
    return tuple((x + y) % mod for x, y in zip(pad(a, L), pad(b, L)))

# ---------- (a) seq-12 theorem: linear forms on Teichmüller (bit) inputs ----------
# claim: high Witt digit of sum(c_i * x_i) mod 4 is zero for ALL bit inputs x
#        iff at most one coefficient is nonzero AND it is Teichmüller (== 1 in Z/4)
thm_bad = []
tested = 0
zero_digit = 0
for n in (1, 2, 3, 4):
    for c in iproduct(range(4), repeat=n):
        tested += 1
        z = all((((sum(ci * xi for ci, xi in zip(c, x))) % 4) >> 1) & 1 == 0
                for x in bit_inputs(n))
        nz = [ci for ci in c if ci != 0]
        pred = (len(nz) <= 1) and (len(nz) == 0 or nz[0] == 1)
        if z:
            zero_digit += 1
        if z != pred:
            thm_bad.append({"n": n, "c": list(c), "zero_digit": z, "predicted": pred})
OUT["a_seq12_linear_form_theorem"] = {
    "coefficient_vectors_tested": tested,
    "zero_high_digit_count": zero_digit,
    "violations_of_claimed_iff": thm_bad[:10],
    "n_violations": len(thm_bad),
    "minimal_carry_witness": "c=(1,1): x1+x2 has value 2 at (1,1), high digit 1 (two-term sum, Hamming weight 2)",
}

# ---------- (b) zero-high-bit vs both-bits-affine on all 256 functions {0,1}^2->Z/4
counts = {"total": 0, "zero_high_bit": 0, "both_bits_affine": 0, "both_predicates": 0}
xy_example = None
for vals in iproduct(range(4), repeat=4):
    f = dict(zip(bit_inputs(2), vals))
    counts["total"] += 1
    zhb = all(((f[a] >> 1) & 1) == 0 for a in f)
    low = {a: f[a] & 1 for a in f}
    high = {a: (f[a] >> 1) & 1 for a in f}
    low_aff = is_affine_F2(low, 2)
    bba = low_aff and is_affine_F2(high, 2)
    counts["zero_high_bit"] += 1 if zhb else 0
    counts["both_bits_affine"] += 1 if bba else 0
    counts["both_predicates"] += 1 if (zhb and bba) else 0
    if list(vals) == [0, 0, 0, 1]:  # xy on bits
        xy_example = {"values": list(vals), "zero_high_bit": zhb,
                      "low_bit_affine": low_aff, "both_bits_affine": bba}
OUT["b_predicate_distinction"] = {"counts": counts, "xy_on_bits": xy_example}

# ---------- (c) formal derivative vs finite-difference tangent ----------
formal = {}
for p in (2, 3, 5):
    p2 = p * p
    deg = 2 if p == 2 else 1
    cl = list(iproduct(range(p2), repeat=deg + 1))
    bad = 0
    tested_pairs = 0
    for i, c1 in enumerate(cl):
        for c2 in cl[i:] if p == 5 else cl:
            tested_pairs += 1
            prod = conv(c1, c2, p2)
            L = len(prod) + 1
            lhs = pad(derivc(prod, p2), L)
            rhs = pad(addc(conv(derivc(c1, p2), c2, p2),
                           conv(c1, derivc(c2, p2), p2), p2), L)
            if lhs != rhs:
                bad += 1
    formal[str(p)] = {"pairs_tested": tested_pairs,
                      "leibniz_coeff_exact_mod_p2_violations": bad,
                      "note": "formal derivative IS an exact derivation of the polynomial RING mod p^2"}
OUT["c1_formal_deriv_leibniz_exact_on_ring"] = formal

# formal derivative does NOT descend to functions:
nd_fp = {}
nd_zp2 = {}
for p in (2, 3, 5):
    # on F_p: f = X^p - X vanishes on all of F_p, formal deriv = -1 != 0 mod p
    f = [0] * (p + 1)
    f[1] = (-1) % p
    f[p] = 1 % p
    f = tuple(f)
    van = all(peval(f, x, p) == 0 for x in range(p))
    dvals = sorted(set(peval(derivc(f, p), x, p) for x in range(p)))
    nd_fp[str(p)] = {"f": "X^p - X", "vanishes_on_Fp": van,
                     "formal_deriv_values_mod_p": dvals,
                     "deriv_nonzero_mod_p": dvals != [0]}
    # on Z/p^2: f = p*(X^p - X) vanishes as a function mod p^2,
    # formal deriv = -p != 0 mod p^2
    p2 = p * p
    base = [0] * (p + 1)
    base[1] = (-1) % p2
    base[p] = 1 % p2
    g = tuple((p * c) % p2 for c in base)
    van2 = all(peval(g, x, p2) == 0 for x in range(p2))
    dvals2 = sorted(set(peval(derivc(g, p2), x, p2) for x in range(p2)))
    nd_zp2[str(p)] = {"f": "p*(X^p - X)", "vanishes_as_function_mod_p2": van2,
                      "formal_deriv_values_mod_p2": dvals2,
                      "deriv_nonzero_mod_p2": dvals2 != [0]}
OUT["c2_formal_deriv_does_not_descend"] = {"on_Fp": nd_fp, "on_Zp2": nd_zp2}
OUT["c3_finite_difference_tangent"] = (
    "D_p f(x) = (f(x+p)-f(x))/p: well-defined on functions Z/p^2 -> Z/p^2 mod p "
    "(out_bridge3.json T3.2: 0 violations); Leibniz and chain rule hold mod p only; "
    "on canonical polynomial lifts the mod-p^2 Leibniz defect is exactly p*D_pf*D_pg "
    "(out_bridge3.json T3.4: formula 0 violations; f=g=X gives defect exactly p). "
    "No canonical division mod p^2: D_p mod p^2 is lift-dependent.")

# ---------- (d) Bridge 2 scoping retraction (text, LAW-5) ----------
OUT["d_bridge2_retraction"] = (
    "RETRACTED: 'zero-erasure Landauer floor' thermodynamic framing. Kept exact statement: "
    "leaf-multiset preservation holds iff K-free (for the standard I/B/C/W/K/S contraction "
    "rules only; leaf drop <= -2 singles out K only for these rules). erased_atoms excludes "
    "the consumed head opcode. Leaf-loss is NOT information loss: merges lose history even in "
    "K-free bases (out_bridge2.json: 3870 merge nodes in purely linear {B,C,I}). Any "
    "thermodynamic/Landauer statement would require a physical model and ensemble - not claimed.")

print(json.dumps(OUT, indent=1, sort_keys=True))
