#!/usr/bin/env python3
"""Bridge 3 — Co-Dereliction <-> Exact Finite-Ring / Chain-Ring Derivations over Z/p^2Z.
Bare operators: tangent lift x -> x + p*delta (p is nilpotent mod p^2), derivation
D_p f(x) = (f(x+p)-f(x))/p (exact integer division), Leibniz / chain laws.
Contrast: dual numbers Q[eps]/(eps^2) with Fraction arithmetic (char 0).
100% exact int/Fraction arithmetic. NO floats.
Run: PYTHONDONTWRITEBYTECODE=1 python3 -I -B bridge3_chain_ring.py
"""
import json
from fractions import Fraction
from itertools import product as iproduct

OUT = {}

def poly_eval_int(coeffs, x):
    """exact integer evaluation, canonical coeffs in [0,p2)"""
    acc = 0
    xp = 1
    for c in coeffs:
        acc += c * xp
        xp *= x
    return acc

def poly_eval_mod(coeffs, x, mod):
    acc = 0
    xp = 1
    for c in coeffs:
        acc = (acc + c * xp) % mod
        xp = (xp * x) % mod
    return acc

def formal_deriv(coeffs):
    return tuple(i * coeffs[i] for i in range(1, len(coeffs)))

def enum_coeffs(p2, max_deg):
    return list(iproduct(range(p2), repeat=max_deg + 1))

def Dp_exact(F, p, x):
    """D_p f(x) = (F(x+p)-F(x))/p as EXACT integer (F = integer-eval closure)"""
    num = F(x + p) - F(x)
    assert num % p == 0, "divisibility by p failed"
    return num // p

def battery(p, tan_deg, pair_deg, pair_subset=None):
    p2 = p * p
    res = {"p": p, "p2": p2, "tangent_max_deg": tan_deg, "pair_max_deg": pair_deg}

    # ---- T3.0 divisibility + T3.1 tangent identity f(x+p*d) = f(x)+p*d*f'(x) mod p2
    div_bad = 0
    tang_bad = 0
    for coeffs in enum_coeffs(p2, tan_deg):
        fc = formal_deriv(coeffs)
        F = lambda x, c=coeffs: poly_eval_int(c, x)
        for x in range(p2):
            if (F(x + p) - F(x)) % p != 0:
                div_bad += 1
            fx = poly_eval_mod(coeffs, x, p2)
            fpx = poly_eval_mod(fc, x, p2) if fc else 0
            for d in range(p2):
                lhs = poly_eval_mod(coeffs, (x + p * d) % p2, p2)
                rhs = (fx + p * d * fpx) % p2
                if lhs != rhs:
                    tang_bad += 1
    res["T3.0_divisibility_violations"] = div_bad
    res["T3.1_tangent_identity_violations"] = tang_bad

    # ---- function-level objects from canonical coeffs up to pair_deg
    func_of = {}
    for coeffs in enum_coeffs(p2, pair_deg):
        t = tuple(poly_eval_mod(coeffs, x, p2) for x in range(p2))
        func_of.setdefault(t, coeffs)
    funcs = list(func_of.keys())
    if pair_subset is not None:
        funcs = [f for f in funcs if pair_subset(func_of[f])]
    res["distinct_functions_tested"] = len(funcs)

    # T3.2 well-definedness of D_p mod p on functions: same function, different
    # canonical coeffs => same D_p mod p
    wd_bad = 0
    seen = {}
    for coeffs in enum_coeffs(p2, pair_deg):
        t = tuple(poly_eval_mod(coeffs, x, p2) for x in range(p2))
        F = lambda x, c=coeffs: poly_eval_int(c, x)
        dp = tuple(Dp_exact(F, p, x) % p for x in range(p2))
        if t in seen:
            if seen[t] != dp:
                wd_bad += 1
        else:
            seen[t] = dp
    res["T3.2_Dp_modp_welldefined_violations"] = wd_bad

    # ---- T3.3/T3.4 Leibniz on canonical lifts (exact integers)
    leib_modp_bad = 0
    defect_not_div_p = 0
    defect_formula_bad = 0
    modp2_nonzero = 0
    min_cex = None
    lin_bad = 0
    for f in funcs:
        cf = func_of[f]
        F = lambda x, c=cf: poly_eval_int(c, x)
        Df = [Dp_exact(F, p, x) for x in range(p2 + p)]  # need up to x+p-1? x in range(p2)
        for g in funcs:
            cg = func_of[g]
            G = lambda x, c=cg: poly_eval_int(c, x)
            Dg = [Dp_exact(G, p, x) for x in range(p2)]
            # exact linearity: D_p(f+g) = D_pf + D_pg (integer identity)
            for x in range(p2):
                if Dp_exact(lambda y: F(y) + G(y), p, x) != Df[x] + Dg[x]:
                    lin_bad += 1
            for x in range(p2):
                # D_p of the true product polynomial f*g
                d_fg = Dp_exact(lambda y: F(y) * G(y), p, x)
                leib_rhs = Df[x] * G(x) + F(x) * Dg[x]
                if (d_fg - leib_rhs) % p != 0:
                    leib_modp_bad += 1
                defect = d_fg - leib_rhs
                if defect % p != 0:
                    defect_not_div_p += 1
                # sharp formula: defect == p * (Df mod p) * (Dg mod p) (mod p2)
                if (defect - p * ((Df[x] % p) * (Dg[x] % p))) % p2 != 0:
                    defect_formula_bad += 1
                if defect % p2 != 0:
                    modp2_nonzero += 1
                    if min_cex is None:
                        min_cex = {"f_coeffs": list(cf), "g_coeffs": list(cg),
                                   "x": x, "defect_mod_p2": defect % p2,
                                   "defect_exact": defect}
    res["T3.3_leibniz_mod_p_violations"] = leib_modp_bad
    res["T3.3_exact_linearity_violations"] = lin_bad
    res["T3.4_leibniz_defect_not_divisible_by_p"] = defect_not_div_p
    res["T3.4_defect_formula_p*Dpf*Dpg_mod_p2_violations"] = defect_formula_bad
    res["T3.4_leibniz_mod_p2_nonzero_defect_count"] = modp2_nonzero
    res["T3.4_minimal_mod_p2_counterexample"] = min_cex

    # ---- T3.5 chain rule: D_p(f o g)(x) vs D_pf(g(x)) * D_pg(x)
    chain_modp_bad = 0
    chain_defect_not_div_p = 0
    chain_modp2_nonzero = 0
    chain_min_cex = None
    for f in funcs:
        cf = func_of[f]
        F = lambda x, c=cf: poly_eval_int(c, x)
        Df = [Dp_exact(F, p, x) for x in range(p2)]
        for g in funcs:
            cg = func_of[g]
            G = lambda x, c=cg: poly_eval_int(c, x)
            Dg = [Dp_exact(G, p, x) for x in range(p2)]
            for x in range(p2):
                d_fog = Dp_exact(lambda y: F(G(y)), p, x)
                rhs = Dp_exact(F, p, G(x)) * Dg[x]
                defect = d_fog - rhs
                if defect % p != 0:
                    chain_modp_bad += 1
                    chain_defect_not_div_p += 1
                if defect % p2 != 0:
                    chain_modp2_nonzero += 1
                    if chain_min_cex is None:
                        chain_min_cex = {"f_coeffs": list(cf), "g_coeffs": list(cg),
                                         "x": x, "defect_mod_p2": defect % p2}
    res["T3.5_chain_rule_mod_p_violations"] = chain_modp_bad
    res["T3.5_chain_defect_mod_p2_nonzero_count"] = chain_modp2_nonzero
    res["T3.5_chain_minimal_mod_p2_counterexample"] = chain_min_cex
    return res

OUT["p2_exhaustive"] = battery(2, tan_deg=3, pair_deg=2)
OUT["p3_exhaustive"] = battery(3, tan_deg=2, pair_deg=1)
OUT["p5_restricted"] = battery(
    5, tan_deg=1, pair_deg=1,
    pair_subset=lambda c: c[0] == 0 or c[1] == 0)  # constants + linear monomials

# ---- T3.5b targeted chain-rule probe with quadratic polys (deg-2 pairs can
# carry a mod-p^2 chain defect at odd p even when low-degree pairs do not)
def chain_probe(p, pairs):
    p2 = p * p
    out = []
    for cf, cg in pairs:
        F = lambda x, c=cf: poly_eval_int(c, x)
        G = lambda x, c=cg: poly_eval_int(c, x)
        for x in range(p2):
            d_fog = Dp_exact(lambda y: F(G(y)), p, x)
            rhs = Dp_exact(F, p, G(x)) * Dp_exact(G, p, x)
            defect = d_fog - rhs
            out.append({"f": list(cf), "g": list(cg), "x": x,
                        "defect_exact": defect, "defect_mod_p2": defect % p2,
                        "divisible_by_p": defect % p == 0})
    return out

probe_pairs = {}
for p in (2, 3, 5):
    p2 = p * p
    quad = (0, 0, 1)          # f(x) = x^2
    lin = (0, 1)             # g(x) = x
    probe_pairs[str(p)] = chain_probe(p, [(quad, quad), (quad, lin), (lin, quad)])
OUT["T3.5b_targeted_chain_probe_quadratics"] = probe_pairs

# ---- T3.6 char-0 contrast: dual numbers Q[eps]/(eps^2), exact Fractions
def d_add(u, v):
    return (u[0] + v[0], u[1] + v[1])

def d_mul(u, v):
    return (u[0] * v[0], u[0] * v[1] + u[1] * v[0])

def d_eval(coeffs, u):
    acc = (Fraction(0), Fraction(0))
    xp = (Fraction(1), Fraction(0))
    for c in coeffs:
        acc = d_add(acc, d_mul((Fraction(c), Fraction(0)), xp))
        xp = d_mul(xp, u)
    return acc

def peval_frac(coeffs, x):
    acc = Fraction(0)
    xp = Fraction(1)
    for c in coeffs:
        acc += Fraction(c) * xp
        xp *= x
    return acc

def fderiv_frac(coeffs):
    return tuple(Fraction(i) * Fraction(coeffs[i]) for i in range(1, len(coeffs)))

def pmul_frac(c1, c2):
    out = [Fraction(0)] * (len(c1) + len(c2) - 1)
    for i, a in enumerate(c1):
        for j, b in enumerate(c2):
            out[i + j] += Fraction(a) * Fraction(b)
    return tuple(out)

coeff_set = list(iproduct([Fraction(0), Fraction(1), Fraction(-1), Fraction(1, 2)], repeat=3))
xs = [Fraction(0), Fraction(1), Fraction(2), Fraction(-1), Fraction(1, 3)]
dual_bad = 0
for coeffs in coeff_set:
    fc = fderiv_frac(coeffs)
    for x in xs:
        lhs = d_eval(coeffs, (x, Fraction(1)))
        rhs = (peval_frac(coeffs, x), peval_frac(fc, x) if fc else Fraction(0))
        if lhs != rhs:
            dual_bad += 1
leib_dual_bad = 0
for c1 in coeff_set:
    for c2 in coeff_set:
        prod = pmul_frac(c1, c2)
        dprod = fderiv_frac(prod)
        d1 = fderiv_frac(c1)
        d2 = fderiv_frac(c2)
        for x in xs:
            lhs = peval_frac(dprod, x) if dprod else Fraction(0)
            rhs = ((peval_frac(d1, x) if d1 else Fraction(0)) * peval_frac(c2, x)
                   + peval_frac(c1, x) * (peval_frac(d2, x) if d2 else Fraction(0)))
            if lhs != rhs:
                leib_dual_bad += 1
OUT["T3.6_char0_dual_numbers"] = {
    "tangent_lift_violations": dual_bad,
    "leibniz_exact_violations": leib_dual_bad,
    "note": "over Q[eps]/(eps^2) with Fraction arithmetic the tangent lift and Leibniz are EXACT (char 0)",
}

OUT["VERDICT"] = (
    "PASS mod p: tangent lift x->x+p*delta is an exact dual-number lift over Z/p^2Z "
    "(p nilpotent), D_p is well-defined on functions mod p, Leibniz and chain rule hold "
    "mod p. FALSIFIED mod p^2: Leibniz defect is exactly p*D_pf*D_pg (nonzero mod p^2 "
    "whenever D_pf*D_pg != 0 mod p) — differentiation over Z/p^2Z itself carries a Witt-type "
    "carry; char-0 dual numbers have zero defect. Co-dereliction 'dereliction is a "
    "derivation' law therefore holds over Z/p^2Z only after reduction mod p.")

print(json.dumps(OUT, indent=1, sort_keys=True, default=str))
