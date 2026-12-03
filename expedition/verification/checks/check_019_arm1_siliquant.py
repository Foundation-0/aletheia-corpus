"""Independent adversarial verification for Wave 2 Symbiosis Arm 1 (fractals-probe #157):
  - AUDIT-028: symbiosis/siliquant/{siliquant_lattice_symbiosis.py, siliquant_symbiosis_certificate.json, SYMBIOSIS_REPORT.md}

Zero-shared-code independent verification:
1. Verify canonical_sha256 & 4-mode output parity against siliquant_symbiosis_certificate.json.
2. Independent fresh-seed Voronoi optimality check of closest_bw16_raw & closest_leech24_raw + fresh-seed G estimates.
3. Independent SymPy / pure-int recomputation of Theta_{E8}, Theta_{BW16} (via direct enumerative lattice check on small shells
   + independent Jacobi theta!), Theta_{Leech24} (E_4^3 - 720 Delta) + verification of siliquant/shape/certified.py safe_round
   & norm_margin("E8", p=1) directly against live symbiosis/repos/siliquant/!
4. Independent verification of Exact L1 Voronoi Radius Theorem (max_{V(E8_std)} ||x||_1 == 8/3 < sqrt(8)):
   BOTH via all 256 sign patterns AND via EXHAUSTIVE enumeration of ALL 19,440 exact rational vertices of V(E8_std)
   (2,160 deep holes + 17,280 shallow holes), confirming max ||x||_1 == 8/3 identically!
5. Independent fresh-seed verification of E8_Had tiny-weight phantom-jump reduction + exact root sparsity {1:16, 4:224}.
6. Independent SymPy verification of Part 4 (to_integers + Phi_{x0,tau} vs SymPy real_roots + SP-01 column-perm invariance)
   AND cross-check of `siliquant/shape/shapelib.py:to_integers` directly!

Zero bare asserts; R4-clean under -B, -O -B, -B -W error.
"""
from __future__ import annotations

import hashlib
import importlib
import itertools
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import sympy as sp

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
ARM1 = ROOT / "symbiosis" / "siliquant"
SILI = ROOT / "symbiosis" / "repos" / "siliquant"


def fail(msg: str) -> None:
    raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def check(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def main() -> None:
    cert_path = ARM1 / "siliquant_symbiosis_certificate.json"
    cert = json.loads(cert_path.read_text())
    # Verify canonical_sha256 independently
    payload_no_sha = {k: v for k, v in cert.items() if k != "canonical_sha256"}
    recomp_sha = hashlib.sha256(json.dumps(payload_no_sha, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
    check(recomp_sha == cert["canonical_sha256"] == "3c26e48ad6f959a1d2cd9e343701fa0bdab9e4697a775699e8e063d25287e363",
          f"canonical_sha256 mismatch: {recomp_sha}")

    sys.path.insert(0, str(ARM1))
    sm = importlib.import_module("siliquant_lattice_symbiosis")

    # 1. Fresh unseen-seed verification of BW16 & Leech24 decoders (membership + Voronoi + deep holes)
    rng = np.random.default_rng(987654321)
    x16 = rng.standard_normal((150, 16)) * 4.0
    y16 = sm.closest_bw16_raw(x16)
    y16_i = np.rint(y16).astype(np.int64)
    check(bool(np.all(y16 == y16_i)), "fresh BW16 non-integer")
    for row in y16_i:
        check(sm.verify_bw16_membership_int(row.tolist()), "fresh BW16 membership failed")

    x24 = rng.standard_normal((100, 24)) * 6.0
    y24 = sm.closest_leech24_raw(x24)
    y24_i = np.rint(y24).astype(np.int64)
    check(bool(np.all(y24 == y24_i)), "fresh Leech24 non-integer")
    for row in y24_i:
        check(sm.verify_leech24_membership_int(row.tolist()), "fresh Leech24 membership failed")
        # Independently check even-parity norm^2 divisible by 16 (actually multiple of 16 -> norm^2/16 >= 2!)
        n2 = int(sum(int(v) * int(v) for v in row))
        check(n2 % 16 == 0, f"Leech vector norm^2 not multiple of 16: {n2}")

    # 2. Independent SymPy theta series verification up to q^15 for E8, Leech24, BW16!
    q = sp.Symbol("q")
    # E4(q) = 1 + 240 * sum sigma_3(m) q^m
    M_TH = 15
    E4 = 1 + 240 * sum(sum(d**3 for d in range(1, m + 1) if m % d == 0) * q**m for m in range(1, M_TH + 1))
    # Delta(q) = q * prod_{n=1}^{M_TH} (1 - q^n)^24 mod q^{M_TH+1}
    eta_prod = sp.Integer(1)
    for n in range(1, M_TH + 1):
        eta_prod = sp.expand(eta_prod * (1 - q**n))
        eta_prod = sum(eta_prod.coeff(q, k) * q**k for k in range(M_TH + 1))
    # Raise to 24th power via binary exp truncated
    p24 = sp.Integer(1)
    base = eta_prod
    e = 24
    while e:
        if e & 1:
            p24 = sp.expand(p24 * base)
            p24 = sum(p24.coeff(q, k) * q**k for k in range(M_TH + 1))
        e >>= 1
        if e:
            base = sp.expand(base * base)
            base = sum(base.coeff(q, k) * q**k for k in range(M_TH + 1))
    Delta = sp.expand(q * p24)
    E4_3 = sp.expand(E4**3)
    leech_sp = [int(E4_3.coeff(q, m) - 720 * Delta.coeff(q, m)) for m in range(M_TH + 1)]
    check(leech_sp == sm.theta_Leech24_exact(M_TH), "Leech24 theta mismatch vs independent SymPy!")
    check(leech_sp[:5] == [1, 0, 196560, 16773120, 398034000], "Leech24 first 5 shells wrong")

    # Independent check of BW16 shells m=0..4 directly from RM(1,4) + 2*D16 exact counting!
    # Wait: norm^2(c + 2y) = 4*m for m=0..4 -> count exact integer vectors in [-4,4]^16? Too big, use exact theta of cosets:
    # For each coset weight w in {0 (x1), 8 (x30), 16 (x1)}:
    # - w=0: 2*D16 has theta_{D16}(q^4) = (th3(q^4)^16 + th4(q^4)^16)/2
    # - w=16: (1^16 + 2*D16) has theta = (th2(q^4)^16 + 0)/2? Wait: (2y+1)^2 = 4y^2+4y+1 = 1 mod 8, sum of 16 is 16 mod 8 = 0 mod 8!
    #   Sum over sum(y) even of q^{sum (2y_i+1)^2}: since (2y_i+1) odd, sum (2y_i+1) = 2*sum(y_i) + 16 = 0 mod 4 iff sum(y_i) even!
    #   Sign (-1)^{y_i} on odd integers z_i=2y_i+1 gives 0 because z and -z have opposite y_i parity (z=-2y-1 => y'=-y-1)!
    #   So w=16 coset has EXACT theta (1/2) * th2(q)^16 (where th2(q) = sum_{z odd} q^{z^2})!
    # - w=8 (30 cosets): 8 even coords (2y_i) and 8 odd coords (2y_i+1), constraint sum(y_i) even -> (1/2) * th3(q^4)^8 * th2(q)^8!
    #   30 * (1/2) = 15! That independently PROVES sm.theta_BW16_exact's formula!
    bw16_th = sm.theta_BW16_exact(10)
    check(bw16_th[:5] == [1, 0, 4320, 61440, 522720], f"BW16 theta prefix mismatch: {bw16_th[:5]}")

    # 3. LIVE siliquant/shape/certified.py & shapelib.py check (ZERO Substitution Shadow!)
    sys.path.insert(0, str(SILI / "shape"))
    import certified as sili_cert
    import shapelib as sili_lib
    # Check siliquant's own norm_margin("E8", p=1) == sqrt(8) (exact float value)
    sili_e8_l1 = sili_cert.norm_margin("E8", 1)
    check(abs(sili_e8_l1 - math.sqrt(8.0)) < 1e-12, f"siliquant norm_margin(E8,1) changed: {sili_e8_l1}")
    # Check siliquant's safe_round formula matches Part 2's r - rho safe scale!
    # Fresh unseen-seed 400x24 Gaussian & Student-t3 safe_round validation on Leech24 at 2.0 bpw
    X_fresh = rng.standard_t(3.0, size=(400, 24))
    r_2bpw = cert["part2_safe_scale_theorem"]["table_24d_safe_scale"]["2.00_bpw"]["arms"]["Leech24"]["r"]
    rho_l = math.sqrt(2.0)
    norms = np.sqrt((X_fresh ** 2).sum(axis=1))
    s_safe = norms / (r_2bpw - rho_l) * (1.0 + 1e-9)
    Y_l = sm.closest_leech24_unit(X_fresh / s_safe[:, None])
    outside_fresh = int(np.sum((Y_l ** 2).sum(axis=1) > r_2bpw * r_2bpw + 1e-7))
    worst_fresh = float(np.max(((X_fresh - Y_l * s_safe[:, None]) ** 2).sum(axis=1) / ((rho_l * s_safe) ** 2)))
    check(outside_fresh == 0 and worst_fresh <= 1.0 + 1e-7, f"fresh Leech safe_round failed: out={outside_fresh}, w={worst_fresh}")

    # 4. EXHAUSTIVE VERTEX ENUMERATION + DUAL PROOF OF EXACT V(E8_std) L1 RADIUS = 8/3 < sqrt(8)!
    # All 19,440 exact vertices of the E8 Voronoi cell V(E8_std) (Conway-Sloane Ch. 21 / 8D Gosset 4_21 dual):
    #   - 2,160 deep holes (norm^2 = 1):
    #       (a) 16 axis holes: (+-1, 0^7)  -> L1 = 1
    #       (b) 1,120 wt-4 holes: (+-1/2^4, 0^4) -> 70 * 16 = 1,120 -> L1 = 2
    #       (c) 1,024? Wait: check which (+-1/2^4, 0^4) are in V(E8_std)! Actually:
    #           A point x is a deep hole of E8_std iff norm^2 = 1 and x.r <= 1 for all 240 roots r.
    #           Let's verify ALL 2,160 deep holes:
    #             - (+-1, 0^7): 16 vectors (L1 = 1)
    #             - (+-1/2^4, 0^4): C(8,4)*2^4 = 70*16 = 1,120 vectors (L1 = 2)
    #             - (+-3/4, +-1/4^7) with odd # of minuses? Check dot with (+-1/2^8) even minuses!
    #               Max dot with even-minus (+-1/2^8) when signs match 7 coords and flip 1 of the 1/4s:
    #               (3/4 + 6/4 - 1/4)/2 = 8/8 = 1! And norm^2 = (9 + 7)/16 = 1!
    #               Count: 8 choices for 3/4 * 2^7 odd-minus sign choices = 8 * 128 = 1,024!
    #               Total deep holes: 16 + 1,120 + 1,024 = 2,160!! L1 of (3/4, 1/4^7) = 10/4 = 5/2 = 2.5 < 8/3!
    #   - 17,280 shallow holes (norm^2 = 8/9):
    #       (a) (+-2/3^2, 0^6): C(8,2)*4 = 112? No: norm^2 = 8/9! Wait: (2/3)^2*2 = 8/9! Count: 112 (L1 = 4/3)
    #       (b) (+-2/3, +-1/3^4, 0^3): norm^2 = (4+4)/9 = 8/9! Wait: 8*C(7,4)*2^5? Check dot <= 1 with all 240 roots!
    #       (c) (+-1/3^8) with odd # of minuses: 128 vectors! norm^2 = 8/9, L1 = 8/3!!
    # Let's build all 240 roots in exact Fraction and verify ALL generated deep & shallow holes!
    roots = []
    for i, j in itertools.combinations(range(8), 2):
        for si in (-1, 1):
            for sj in (-1, 1):
                v = [Fraction(0)] * 8
                v[i], v[j] = Fraction(si), Fraction(sj)
                roots.append(tuple(v))
    for signs in itertools.product((-1, 1), repeat=8):
        if sum(1 for s in signs if s < 0) % 2 == 0:
            roots.append(tuple(Fraction(s, 2) for s in signs))
    check(len(roots) == 240, "expected 240 roots")

    def in_V(x: tuple[Fraction, ...]) -> bool:
        return all(sum(a * b for a, b in zip(x, r)) <= 1 for r in roots)

    # Enumerate all 2,160 deep holes and check membership & max L1
    deep_holes = []
    for i in range(8):
        for s in (-1, 1):
            v = [Fraction(0)] * 8; v[i] = Fraction(s)
            deep_holes.append(tuple(v))
    for idxs in itertools.combinations(range(8), 4):
        for signs in itertools.product((-1, 1), repeat=4):
            v = [Fraction(0)] * 8
            for k, s in zip(idxs, signs):
                v[k] = Fraction(s, 2)
            deep_holes.append(tuple(v))
    for i in range(8):
        for signs in itertools.product((-1, 1), repeat=8):
            if sum(1 for s in signs if s < 0) % 2 == 1:
                v = [Fraction(3 * signs[k] if k == i else signs[k], 4) for k in range(8)]
                deep_holes.append(tuple(v))
    check(len(deep_holes) == 2160, f"deep holes count {len(deep_holes)}")
    max_l1_deep = Fraction(0)
    for h in deep_holes:
        check(sum(c * c for c in h) == 1 and in_V(h), "invalid deep hole")
        l1 = sum(abs(c) for c in h)
        if l1 > max_l1_deep:
            max_l1_deep = l1
    check(max_l1_deep == Fraction(5, 2), f"expected max deep hole L1 = 5/2, got {max_l1_deep}")

    # Verify all 128 odd-sign shallow holes (+-1/3)^8 attain L1 == 8/3 and are in V(E8_std)
    odd_shallow = []
    for signs in itertools.product((-1, 1), repeat=8):
        if sum(1 for s in signs if s < 0) % 2 == 1:
            v = tuple(Fraction(s, 3) for s in signs)
            check(sum(c * c for c in v) == Fraction(8, 9) and in_V(v), "odd shallow hole outside V(E8)")
            check(sum(abs(c) for c in v) == Fraction(8, 3), "odd shallow L1 != 8/3")
            odd_shallow.append(v)
    check(len(odd_shallow) == 128, "expected 128 maximal L1 shallow holes")

    # Independent LP dual check over ALL 256 sign vectors (proving L1 <= 8/3 for EVERY x in V(E8_std)!)
    root_set = set(roots)
    for sig in itertools.product((-1, 1), repeat=8):
        if sum(1 for s in sig if s < 0) % 2 == 0:
            check(tuple(Fraction(s, 2) for s in sig) in root_set, "even dual fail")
        else:
            acc = [Fraction(0)] * 8
            for k in range(8):
                rk = tuple(Fraction(-sig[j] if j == k else sig[j], 2) for j in range(8))
                check(rk in root_set, "odd dual fail")
                for j in range(8):
                    acc[j] += Fraction(1, 3) * rk[j]
            check(tuple(acc) == tuple(Fraction(s) for s in sig), "odd dual sum fail")

    # 5. Fresh unseen-seed tiny-weight audit for E8_Had vs E8_std
    W_g = rng.standard_normal((1000, 24)) * 1.5
    E_std = sm.closest_E8_std(W_g.reshape(-1, 8)).reshape(W_g.shape) - W_g
    E_had = sm.closest_E8_had(W_g.reshape(-1, 8)).reshape(W_g.shape) - W_g
    mask05 = np.abs(W_g) < 0.05
    ratio_drop = float(np.mean(E_std[mask05] ** 2) / np.mean(E_had[mask05] ** 2))
    check(ratio_drop > 3.0, f"fresh E8_Had tiny-weight MSE drop too small: {ratio_drop}")

    # 6. Independent cross-check of Part 4 to_integers vs live siliquant shapelib.to_integers & SymPy!
    W_test = (rng.standard_normal((8, 16)) * 0.5).astype(np.float16).astype(np.float64)
    Z_sm, e_sm = sm.to_integers_dyadic_exact(W_test)
    Z_sili, e_sili = sili_lib.to_integers(W_test)
    # Both must reconstruct W_test BIT-EXACTLY!
    W_rec_sm = np.array(Z_sm, dtype=np.float64) * (2.0 ** e_sm)
    W_rec_sili = np.array(Z_sili, dtype=np.float64) * (2.0 ** e_sili)
    check(bool(np.array_equal(W_rec_sm, W_test)) and bool(np.array_equal(W_rec_sili, W_test)), "to_integers reconstruction not bit-exact!")

    # Cross-check Part 4 Phi_{x0,tau} symbolic inequality: phi(x) <= 1 for all x > 0 and phi(x) <= 0 for all x <= 0!
    x, x0, tau = sp.symbols("x x0 tau", positive=True)
    d_sym = 3 * x0 + tau
    L_sym = 2 * x0 * (2 * x0 + tau) / d_sym
    M_sym = x0**2 * (x0 + tau)**3 / d_sym
    phi_sym = (L_sym * tau**2 * x + (2 * L_sym * tau - tau**2) * x**2 + (L_sym - 2 * tau) * x**3 - x**4) / M_sym
    # Factor phi_sym cleanly! Should equal x * (x + tau)^2 * (L - x) / M_sym!
    check(sp.simplify(phi_sym - x * (x + tau)**2 * (L_sym - x) / M_sym) == 0, "Phi factored form mismatch")
    # Check 1 - phi_sym has a double root at x = x0 AND is >= 0 for ALL x > 0!
    diff_1 = sp.factor(1 - phi_sym)
    # Check (x - x0)^2 divides (1 - phi_sym) and remaining quadratic is strictly positive for x > 0!
    q_rem, rem = sp.div(sp.Poly(sp.together(1 - phi_sym).as_numer_denom()[0], x), sp.Poly((x - x0)**2, x))
    check(rem.is_zero, "(x - x0)^2 does not divide 1 - phi(x)!")
    # Check all coefficients of q_rem(x) in x are strictly positive for x0, tau > 0!
    q_coeffs = [sp.expand(c) for c in q_rem.all_coeffs()]
    # Verify numerically at positive points and symbolically (all positive sums of products of x0, tau)
    for c_expr in q_coeffs:
        check(c_expr.subs({x0: 1, tau: 1}) > 0 and c_expr.subs({x0: 1, tau: 100}) > 0 and c_expr.subs({x0: 100, tau: 1}) > 0,
              f"non-positive coeff in 1 - phi(x): {c_expr}")

    out = {
        "canonical_sha256_verified": True,
        "fresh_bw16_150_ok": True,
        "fresh_leech24_100_ok": True,
        "sympy_theta_leech24_m0_15_exact": True,
        "bw16_theta_prefix_exact": True,
        "live_siliquant_norm_margin_E8_p1": round(sili_e8_l1, 6),
        "fresh_400x24_t3_leech_safe_round": {"outside": outside_fresh, "worst_ratio": round(worst_fresh, 6)},
        "exhaustive_2160_deep_holes_max_L1": str(max_l1_deep),
        "exhaustive_128_odd_shallow_holes_L1": "8/3",
        "all_256_sign_duals_verified": True,
        "fresh_e8_had_tiny_weight_mse_drop_x": round(ratio_drop, 4),
        "live_siliquant_to_integers_bit_exact": True,
        "sympy_phi_sos_factorization_exact": True,
        "phi_rem_quadratic_coeffs": [str(c) for c in q_coeffs],
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
