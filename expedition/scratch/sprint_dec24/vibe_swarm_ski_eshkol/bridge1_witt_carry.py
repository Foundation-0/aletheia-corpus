#!/usr/bin/env python3
"""Bridge 1 — Duplication/Fan-Out <-> Mod-4 Witt Carry Obstruction.
Bare operators only (LAW-5): duplication map, erasure map, swap, composition;
Witt carry over W_2(F_2) ~= Z/4Z. 100% exact stdlib int arithmetic. NO floats.
Run: PYTHONDONTWRITEBYTECODE=1 python3 -I -B bridge1_witt_carry.py
"""
import json
from itertools import product as iproduct

R = {}

def rec(k, v):
    R[k] = v

# ---------------- T1.1 squaring: mod-2 collapse vs mod-4 defect ----------------
rec("T1.1_F2_x2_eq_x_all", all((x * x) % 2 == x for x in range(2)))
rec("T1.1_Z4_x2_eq_x_mod2_all", all((x * x) % 2 == x % 2 for x in range(4)))
rec("T1.1_Z4_x2_ne_x_mod4_witnesses", [x for x in range(4) if (x * x) % 4 != x % 4])
# exact defect law over Z/16: x^2 - x === 2*bit1(x) (mod 4)
rec("T1.1_defect_law_Z16_holds",
    all(((x * x - x) % 4) == (2 * ((x >> 1) & 1)) % 4 for x in range(16)))

# ---------------- T1.2 Witt addition W_2(F_2) ~= Z/4Z ----------------
bad = []
for a in range(4):
    for b in range(4):
        a0, a1 = a & 1, (a >> 1) & 1
        b0, b1 = b & 1, (b >> 1) & 1
        s0 = (a0 + b0) % 2
        carry = (a0 * b0) % 2
        s1 = (a1 + b1 + carry) % 2
        if (a + b) % 4 != (s0 + 2 * s1) % 4:
            bad.append([a, b])
rec("T1.2_witt_add_eq_Z4_add_bad_pairs", bad)
# decomposition a+b = (a0^b0) + 2*(a1^b1) + 2*a0*b0 (mod 4): carry = unique deg-2 term
rec("T1.2_carry_decomposition_holds",
    all(((a + b) % 4) == (((a & 1) ^ (b & 1))
                          + 2 * (((a >> 1) & 1) ^ ((b >> 1) & 1))
                          + 2 * ((a & 1) * (b & 1))) % 4
        for a in range(4) for b in range(4)))
c = lambda a, b: (a & 1) * (b & 1)
rec("T1.2_carry_bit_not_F2_linear",
    {"c(1,1)": c(1, 1), "c(1,0) XOR c(0,1)": c(1, 0) ^ c(0, 1)})

# ---------------- T1.3 zero-carry class on bit domains ----------------
def bit_inputs(n):
    return list(iproduct([0, 1], repeat=n))

def is_affine_F2(h, n):
    """h: dict bit-tuple -> int. Affine over F_2 (degree <= 1)?"""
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

def func_from_vals(n, vals):
    return dict(zip(bit_inputs(n), vals))

def is_zero_carry(f, n):
    """f: {0,1}^n -> Z/4Z. Zero-carry iff BOTH bit components are F_2-affine."""
    low = {a: f[a] & 1 for a in f}
    high = {a: (f[a] >> 1) & 1 for a in f}
    return is_affine_F2(low, n) and is_affine_F2(high, n)

def all_funcs(n):
    inputs = bit_inputs(n)
    for vals in iproduct(range(4), repeat=len(inputs)):
        yield func_from_vals(n, vals)

zc_counts = {}
for n in (1, 2, 3):
    total = 0
    zc = 0
    for f in all_funcs(n):
        total += 1
        if is_zero_carry(f, n):
            zc += 1
    zc_counts[str(n)] = {"total": total, "zero_carry": zc}
rec("T1.3_zero_carry_counts_by_n", zc_counts)

zc2 = [f for f in all_funcs(2) if is_zero_carry(f, 2)]
zc1 = [f for f in all_funcs(1) if is_zero_carry(f, 1)]

# swap closure (C): n=2
swap_bad = 0
for f in zc2:
    g = {a: f[(a[1], a[0])] for a in bit_inputs(2)}
    if not is_zero_carry(g, 2):
        swap_bad += 1
rec("T1.3_swap_C_closure_violations_n2", swap_bad)

# duplication closure (W): f:{0,1}^2->Z/4 zero-carry => g(x)=f((x,x)) zero-carry on n=1
dup_bad = 0
for f in zc2:
    g = {(x,): f[(x, x)] for x in (0, 1)}
    if not is_zero_carry(g, 1):
        dup_bad += 1
rec("T1.3_duplication_W_closure_violations_n2_to_n1", dup_bad)

# composition closure (B) with F_2-affine inner maps (the linear-axis denotables)
def affine_maps_to_bit(n):
    outs = []
    for coef in iproduct([0, 1], repeat=n + 1):
        outs.append({a: (sum(coef[j] * a[j] for j in range(n)) + coef[n]) % 2
                     for a in bit_inputs(n)})
    return outs

comp_bad = 0
for f in zc1:
    for g in affine_maps_to_bit(2):
        h = {ab: f[(g[ab],)] for ab in bit_inputs(2)}
        if not is_zero_carry(h, 2):
            comp_bad += 1
rec("T1.3_composition_B_closure_violations_linear_inner", comp_bad)

comp2_bad = 0
aff2 = affine_maps_to_bit(2)
for f in zc2:
    for g1 in aff2:
        for g2 in aff2:
            g = {ab: (g1[ab], g2[ab]) for ab in bit_inputs(2)}
            h = {ab: f[g[ab]] for ab in bit_inputs(2)}
            if not is_zero_carry(h, 2):
                comp2_bad += 1
rec("T1.3_composition_B_closure_violations_linear_inner_n2_n2", comp2_bad)

# composition with NON-linear zero-carry inner map (AND) breaks closure:
and_map = {(a, b): (a * b) % 2 for a in (0, 1) for b in (0, 1)}
comp_nl_bad = 0
for f in zc1:
    h = {ab: f[(and_map[ab],)] for ab in bit_inputs(2)}
    if not is_zero_carry(h, 2):
        comp_nl_bad += 1
rec("T1.3_composition_nonlinear_inner_AND_violations", comp_nl_bad)

# pointwise Z/4 addition of zero-carry BIT-VALUED (affine) functions: NOT closed
aff_bit = [f for f in zc2 if all(v in (0, 1) for v in f.values())]
add_bad = 0
for f in aff_bit:
    for g in aff_bit:
        h = {a: (f[a] + g[a]) % 4 for a in bit_inputs(2)}
        if not is_zero_carry(h, 2):
            add_bad += 1
rec("T1.3_addition_closure_violation_count", add_bad)
rec("T1.3_addition_closure_total_pairs", len(aff_bit) * len(aff_bit))
# high bit of f+g is exactly f*g mod 2:
rec("T1.3_highbit_of_sum_eq_product",
    all(((((f[a] + g[a]) % 4) >> 1) & 1) == ((f[a] & 1) * (g[a] & 1)) % 2
        for f in aff_bit for g in aff_bit for a in bit_inputs(2)))
# minimal witness: projections pi1, pi2
pi1 = {(a, b): a for a in (0, 1) for b in (0, 1)}
pi2 = {(a, b): b for a in (0, 1) for b in (0, 1)}
s = {a: (pi1[a] + pi2[a]) % 4 for a in bit_inputs(2)}
rec("T1.3_minimal_carry_witness", {
    "f": "pi1", "g": "pi2",
    "inputs": [list(a) for a in bit_inputs(2)],
    "sum_values": [s[a] for a in bit_inputs(2)],
    "high_bit_values": [(s[a] >> 1) & 1 for a in bit_inputs(2)],
    "product_values": [(pi1[a] * pi2[a]) % 2 for a in bit_inputs(2)],
    "sum_is_zero_carry": is_zero_carry(s, 2)})

# ---------------- T1.4 structural census + full-ring Z/4Z duplication ----------------
occ = {
    "I": {"x": 1},                    # I x = x
    "B": {"f": 1, "g": 1, "x": 1},    # B f g x = f (g x)
    "C": {"f": 1, "x": 1, "y": 1},    # C f x y = f y x
    "K": {"x": 1, "y": 0},            # K x y = x   (erases y)
    "W": {"f": 1, "x": 2},            # W f x = f x x (duplicates x)
    "S": {"f": 1, "g": 1, "x": 2},    # S f g x = f x (g x) (duplicates x)
}
census = {}
for k, d in occ.items():
    census[k] = {
        "erases": any(v == 0 for v in d.values()),
        "duplicates": any(v >= 2 for v in d.values()),
        "linear": all(v == 1 for v in d.values()),
        "max_occ": max(d.values()),
    }
rec("T1.4_combinator_census", census)
rec("T1.4_minimal_duplicator",
    "W (redex 'W f x' = 3 atoms) vs S (redex 'S f g x' = 4 atoms); K erases; B,C,I linear")

# full-ring Z/4Z: affine iff all step-1 second differences vanish mod 4
def delta2(f, x):
    return (f[(x + 2) % 4] - 2 * f[(x + 1) % 4] + f[x]) % 4

def is_affine_Z4(f):
    return all(delta2(f, x) == 0 for x in range(4))

affine_funcs = [f for f in iproduct(range(4), repeat=4) if is_affine_Z4(list(f))]
rec("T1.4_affine_function_count_Z4", len(affine_funcs))
axb = set()
for a in range(4):
    for b in range(4):
        axb.add(tuple((a * x + b) % 4 for x in range(4)))
rec("T1.4_delta2_test_matches_axb", set(map(tuple, affine_funcs)) == axb)

# bilinear maps beta_c(x,y) = c*x*y mod 4; duplication g_c(x) = beta_c(x,x) = c*x^2
bil = {}
for cc in range(4):
    g = tuple((cc * x * x) % 4 for x in range(4))
    gl = list(g)
    bil[str(cc)] = {
        "g_values": list(g),
        "mod2_affine": all((g[x] % 2) == ((cc * x) % 2) for x in range(4)),
        "mod4_affine": is_affine_Z4(gl),
        "delta2_values": [delta2(gl, x) for x in range(4)],
    }
rec("T1.4_bilinear_duplication_Z4", bil)
rec("T1.4_sharp_law_holds",
    all(bil[str(cc)]["mod4_affine"] == (cc % 2 == 0) for cc in range(4))
    and all(bil[str(cc)]["delta2_values"] == [(2 * cc) % 4] * 4 for cc in range(4)))

# bilinear maps restricted to BITS: zero-carry?
bil_bits_zc = {}
for cc in range(4):
    f = {(a, b): (cc * a * b) % 4 for a in (0, 1) for b in (0, 1)}
    bil_bits_zc[str(cc)] = is_zero_carry(f, 2)
rec("T1.4_bilinear_on_bits_zero_carry", bil_bits_zc)

# multilinear maps Z/4^2 -> Z/4: a + b x + c y + d xy; duplication x=y
ml_total = 0
ml_bad = 0
for a in range(4):
    for b in range(4):
        for cc in range(4):
            for d in range(4):
                ml_total += 1
                g = tuple((a + (b + cc) * x + d * x * x) % 4 for x in range(4))
                if not is_affine_Z4(list(g)):
                    ml_bad += 1
rec("T1.4_multilinear_duplication_counts",
    {"total": ml_total, "non_affine_after_W": ml_bad})
rec("T1.4_multilinear_sharp_law_d_odd", ml_bad == 128)
rec("T1.4_multilinear_mod2_all_collapse_affine",
    all(((a + (b + cc) * x + d * x * x) % 2) == ((a + (b + cc + d) * x) % 2)
        for a in range(2) for b in range(2) for cc in range(2) for d in range(2)
        for x in range(4)))

# ---------------- verdicts (bare-operator language, LAW-5) ----------------
rec("VERDICT_naive_bridge", "FALSIFIED as stated: duplication W does NOT generate Witt carry on bit domains; the zero-carry class is closed under I,B,C,W. Carry is generated by pointwise Z/4 addition of functions of INDEPENDENT variables (high bit = product f*g).")
rec("VERDICT_sharp_replacement", "On bits {0,1}^n: zero-carry (both bits F_2-affine) is closed under swap/composition-with-affine/duplication, broken exactly by pointwise addition (highbit(f+g)=f*g) and by composition with nonlinear inner maps. On full Z/4Z: W applied to odd bilinear beta_c gives a mod-2-affine but mod-4-NONaffine map with Delta2 = 2c mod 4 (the Witt carry); minimal duplicating combinator = W. No nonzero bilinear map on bits is zero-carry.")

print(json.dumps(R, indent=1, sort_keys=True))
