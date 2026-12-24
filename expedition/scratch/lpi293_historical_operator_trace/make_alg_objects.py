#!/usr/bin/env python3
"""Generate exact-integer pure-math algebraic objects dataset for hist_alg_sieve.c (H4-clean)."""
import hashlib
import json
from pathlib import Path

BASE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace")
OUT = BASE / "ALGEBRAIC_OBJECTS_PURE_MATH.json"

HIST_OBJECTS = [
    # 1-2: Sharaf al-Din al-Tusi (12c) cubic margin & shifted SOS cusp
    {
        "id": "tusi_cubic_margin_poly",
        "scholar_or_domain": "Sharaf al-Din al-Tusi",
        "century_ce": 12,
        "kind": "poly",
        "description": "27*x^2*(1-x) - 4 = -27*x^3 + 27*x^2 - 4 (double root at x=2/3)",
        "coeffs": [-4, 0, 27, -27],
    },
    {
        "id": "tusi_shifted_sos_poly",
        "scholar_or_domain": "Sharaf al-Din al-Tusi",
        "century_ce": 12,
        "kind": "poly",
        "description": "2*(3*s-1)^2*(6*s+1) = 108*s^3 - 54*s^2 + 2 (double root at s=1/3)",
        "coeffs": [2, 0, -54, 108],
    },
    # 3-4: Omar Khayyam (11c-12c) irreducible conic cubic & tangency cusp
    {
        "id": "khayyam_conic_cubic",
        "scholar_or_domain": "Omar Khayyam",
        "century_ce": 11,
        "kind": "poly",
        "description": "x^3 + 2*x - 2 (irreducible S3 cubic)",
        "coeffs": [-2, 2, 0, 1],
    },
    {
        "id": "khayyam_tangency_cusp",
        "scholar_or_domain": "Omar Khayyam",
        "century_ce": 11,
        "kind": "poly",
        "description": "x^3 - 3*x + 2 = (x-1)^2*(x+2) (conic tangency double root)",
        "coeffs": [2, -3, 0, 1],
    },
    # 5-6: Ibn al-Haytham (11c) specular reflection quartic & mod-3 Ferrari cubic resolvent
    {
        "id": "haytham_specular_quartic",
        "scholar_or_domain": "Ibn al-Haytham",
        "century_ce": 11,
        "kind": "poly",
        "description": "Alhazen specular quartic x^4 - 2*x^3 - x^2 + 2*x + 2 (S4 Galois)",
        "coeffs": [2, 2, -1, -2, 1],
    },
    {
        "id": "haytham_ferrari_resolvent_mod3",
        "scholar_or_domain": "Ibn al-Haytham",
        "century_ce": 11,
        "kind": "poly",
        "description": "Ferrari cubic resolvent y^3 - y - 1 (irreducible mod 3, S3 Galois)",
        "coeffs": [-1, -1, 0, 1],
    },
    # 7-8: al-Kashi (15c) trisection cubics (C3 cyclic vs S3 shifted)
    {
        "id": "kashi_trisection_c3_cubic",
        "scholar_or_domain": "Ghiyath al-Din Jamshid al-Kashi",
        "century_ce": 15,
        "kind": "poly",
        "description": "8*x^3 - 6*x + 1 (minimal cubic of 2*cos(2pi/9)/2, cyclic C3 Galois)",
        "coeffs": [1, -6, 0, 8],
    },
    {
        "id": "kashi_sin1_shifted_cubic",
        "scholar_or_domain": "Ghiyath al-Din Jamshid al-Kashi",
        "century_ce": 15,
        "kind": "poly",
        "description": "4*x^3 - 3*x - 1 = (x-1)*(2*x+1)^2 (Chebyshev extremum cusp)",
        "coeffs": [-1, -3, 0, 4],
    },
    # 9: Kamal al-Din al-Farisi (14c) primary rainbow fold polynomial (n=4/3, k=1)
    {
        "id": "farisi_rainbow_fold_poly",
        "scholar_or_domain": "Kamal al-Din al-Farisi",
        "century_ce": 14,
        "kind": "poly",
        "description": "27*x^2 - 20 (primary rainbow critical cos^2(i) = 20/27 at n=4/3, C2)",
        "coeffs": [-20, 0, 27],
    },
    # 10-11: Nasir al-Din al-Tusi (13c) Walsh H4 & planar symmetrizer
    {
        "id": "nasir_tusi_walsh_h4",
        "scholar_or_domain": "Nasir al-Din al-Tusi",
        "century_ce": 13,
        "kind": "sym_matrix",
        "description": "4x4 Walsh-Hadamard character matrix (spectrum 2,2,-2,-2)",
        "dim": 4,
        "entries": [
            1, 1, 1, 1,
            1, -1, 1, -1,
            1, 1, -1, -1,
            1, -1, -1, 1,
        ],
    },
    {
        "id": "nasir_tusi_couple_sym",
        "scholar_or_domain": "Nasir al-Din al-Tusi",
        "century_ce": 13,
        "kind": "sym_matrix",
        "description": "2x2 symmetric couple projection [[1,1],[1,1]] (spectrum 2,0)",
        "dim": 2,
        "entries": [1, 1, 1, 1],
    },
    # 12-13: Madhava-Nilakantha (14c-15c) Kerala rational end-correction denominators
    {
        "id": "madhava_pade_denom_d3",
        "scholar_or_domain": "Madhava / Nilakantha",
        "century_ce": 14,
        "kind": "poly",
        "description": "4*n^3 + 5*n (Kerala third-order rational end-correction denominator)",
        "coeffs": [0, 5, 0, 4],
    },
    {
        "id": "madhava_pade_denom_d4",
        "scholar_or_domain": "Madhava / Nilakantha",
        "century_ce": 15,
        "kind": "poly",
        "description": "16*n^4 + 56*n^2 + 9 (fourth-order even Stieltjes denominator)",
        "coeffs": [9, 0, 56, 0, 16],
    },
    # 14-15: Shen Kuo (11c) stacked tetrahedral sums & Ibn al-Haytham k=4 power sums
    {
        "id": "shen_kuo_tetrahedral_seq",
        "scholar_or_domain": "Shen Kuo",
        "century_ce": 11,
        "kind": "sequence",
        "description": "Binomial stacked sums C(n+2,3): exact Delta^4 = 0 over Z and F_p",
        "terms": [1, 4, 10, 20, 35, 56, 84, 120, 165, 220, 286, 364],
    },
    {
        "id": "haytham_fourth_power_sum_seq",
        "scholar_or_domain": "Ibn al-Haytham",
        "century_ce": 11,
        "kind": "sequence",
        "description": "sum_{j=0}^n j^4: exact degree-5 polynomial sequence, Delta^6 = 0",
        "terms": [0, 1, 17, 98, 354, 979, 2275, 4676, 8772, 15333, 25333, 39974],
    },
    # 16: Abu al-Wafa al-Buzjani (10c) heptagon chord minimal cubic (C3 Galois!)
    {
        "id": "buzjani_heptagon_cubic",
        "scholar_or_domain": "Abu al-Wafa al-Buzjani",
        "century_ce": 10,
        "kind": "poly",
        "description": "8*x^3 + 4*x^2 - 4*x - 1 (minimal cubic of cos(2pi/7), cyclic C3 Galois)",
        "coeffs": [-1, -4, 4, 8],
    },
    # 17: Minggatu (18c) Catalan sequence
    {
        "id": "minggatu_catalan_seq",
        "scholar_or_domain": "Minggatu",
        "century_ce": 18,
        "kind": "sequence",
        "description": "Catalan numbers C_n (non-linear recurrence, full Hankel rank)",
        "terms": [1, 1, 2, 5, 14, 42, 132, 429, 1430, 4862, 16796, 58786],
    },
    # 18-19: al-Karaji (11c) & al-Samawal (12c)
    {
        "id": "karaji_triangular_seq",
        "scholar_or_domain": "al-Karaji",
        "century_ce": 11,
        "kind": "sequence",
        "description": "Triangular sums C(n+1,2): exact Delta^3 = 0",
        "terms": [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78],
    },
    {
        "id": "samawal_laurent_square_poly",
        "scholar_or_domain": "al-Samawal al-Maghribi",
        "century_ce": 12,
        "kind": "poly",
        "description": "(x^2 + x + 1)^2 = x^4 + 2*x^3 + 3*x^2 + 2*x + 1 (palindromic square)",
        "coeffs": [1, 2, 3, 2, 1],
    },
    # 20: al-Kindi (9c) C4 cycle metric matrix (Gromov delta=1)
    {
        "id": "kindi_c4_metric_mat",
        "scholar_or_domain": "al-Kindi",
        "century_ce": 9,
        "kind": "sym_matrix",
        "description": "4x4 C4 cycle distance matrix (spectrum 4, 0, -2, -2)",
        "dim": 4,
        "entries": [
            0, 1, 2, 1,
            1, 0, 1, 2,
            2, 1, 0, 1,
            1, 2, 1, 0,
        ],
    },
    # 21: Wasan / Japanese cyclic quadrilateral inradius cubic
    {
        "id": "wasan_cyclic_inradius_poly",
        "scholar_or_domain": "Wasan / Maruyama",
        "century_ce": 18,
        "kind": "poly",
        "description": "(x-1)*(x-2)*(x-3) = x^3 - 6*x^2 + 11*x - 6 (3 distinct rational roots)",
        "coeffs": [-6, 11, -6, 1],
    },
    # 22: Plimpton 322 (-18c) reciprocal quadratic
    {
        "id": "plimpton_reciprocal_quad",
        "scholar_or_domain": "Babylonian scribe (Plimpton 322)",
        "century_ce": -18,
        "kind": "poly",
        "description": "x^2 - 2*x - 1 (Pythagorean regular reciprocal quadratic, C2)",
        "coeffs": [-1, -2, 1],
    },
]

MODERN_OBJECTS = [
    # 1-4: 3D Trace-One Gram Envelope (tau=-1, tau=+1, D=0 median, triple apex)
    {
        "id": "incentre_sq_gram_8x",
        "scholar_or_domain": "incentre-lattices",
        "century_ce": 21,
        "kind": "sym_matrix",
        "description": "8 * IncentreSq 3x3 Gram (spectrum 3,3,2; tau=-1 double-root cusp)",
        "dim": 3,
        "entries": [3, 0, 0, 0, 3, 0, 0, 0, 2],
    },
    {
        "id": "heptagon_cone_gram_4x",
        "scholar_or_domain": "math0 / continuum",
        "century_ce": 21,
        "kind": "sym_matrix",
        "description": "4 * Heptagon rank-3 Gram (spectrum 2,1,1; tau=+1 double-root cusp)",
        "dim": 3,
        "entries": [2, 0, 0, 0, 1, 0, 0, 0, 1],
    },
    {
        "id": "clebsch_2k2_gram_9x",
        "scholar_or_domain": "math0 / continuum",
        "century_ce": 21,
        "kind": "sym_matrix",
        "description": "9 * Clebsch 2K_2 Gram block (spectrum 4,3,2; D=0 singular median)",
        "dim": 3,
        "entries": [4, 0, 0, 0, 3, 0, 0, 0, 2],
    },
    {
        "id": "k14_apex_gram_3x",
        "scholar_or_domain": "incentre-lattices / continuum",
        "century_ce": 21,
        "kind": "sym_matrix",
        "description": "3 * K_{1,4} apex Gram (spectrum 1,1,1; triple root)",
        "dim": 3,
        "entries": [1, 0, 0, 0, 1, 0, 0, 0, 1],
    },
    # 5-6: 4D Rank-4 Trace-One Gram Envelope (3+1 vs 2+2 axial strata!)
    {
        "id": "rank4_axial_3plus1_gram",
        "scholar_or_domain": "continuum (4D envelope)",
        "century_ce": 21,
        "kind": "sym_matrix",
        "description": "I_4 + J_4 (spectrum 5,1,1,1; 3+1 triple-root stratum)",
        "dim": 4,
        "entries": [
            2, 1, 1, 1,
            1, 2, 1, 1,
            1, 1, 2, 1,
            1, 1, 1, 2,
        ],
    },
    {
        "id": "rank4_axial_2plus2_gram",
        "scholar_or_domain": "continuum (4D envelope)",
        "century_ce": 21,
        "kind": "sym_matrix",
        "description": "2*I_4 + block(J_2,J_2) (spectrum 4,4,2,2; 2+2 balanced pair stratum)",
        "dim": 4,
        "entries": [
            3, 1, 0, 0,
            1, 3, 0, 0,
            0, 0, 3, 1,
            0, 0, 1, 3,
        ],
    },
    # 7: Maxwell 6->4 caustic quartic fold polynomial
    {
        "id": "maxwell_caustic_fold_poly",
        "scholar_or_domain": "point-charges",
        "century_ce": 21,
        "kind": "poly",
        "description": "Quartic fold polynomial x^4 - 6*x^2 + 8*x - 3 = (x-1)^3*(x+3) (triple cusp)",
        "coeffs": [-3, 8, -6, 0, 1],
    },
    # 8: Horn 5x5 copositive witness (COP \ (PSD + N))
    {
        "id": "horn_copositive_5x5",
        "scholar_or_domain": "verge (copositivity)",
        "century_ce": 21,
        "kind": "sym_matrix",
        "description": "5x5 Horn matrix (COP minus PSD+N witness, spectrum with sqrt(5))",
        "dim": 5,
        "entries": [
            1, -1, 1, 1, -1,
            -1, 1, -1, 1, 1,
            1, -1, 1, -1, 1,
            1, 1, -1, 1, -1,
            -1, 1, 1, -1, 1,
        ],
    },
    # 9-10: Odd-girth C5 adjacency & C7 minimal spectral cubic (exact C3 Galois match to al-Buzjani!)
    {
        "id": "c5_odd_girth_adj",
        "scholar_or_domain": "math0 (odd-girth)",
        "century_ce": 21,
        "kind": "sym_matrix",
        "description": "5x5 cycle C_5 adjacency matrix (golden-ratio quadratic spectrum)",
        "dim": 5,
        "entries": [
            0, 1, 0, 0, 1,
            1, 0, 1, 0, 0,
            0, 1, 0, 1, 0,
            0, 0, 1, 0, 1,
            1, 0, 0, 1, 0,
        ],
    },
    {
        "id": "c7_spectral_minimal_cubic",
        "scholar_or_domain": "math0 (odd-girth C7)",
        "century_ce": 21,
        "kind": "poly",
        "description": "x^3 + x^2 - 2*x - 1 (exact minimal cubic of 2*cos(2pi/7), cyclic C3 Galois)",
        "coeffs": [-1, -2, 1, 1],
    },
    # 11-12: Finite-difference monomial sequences (Delta^p = p! = 0 mod p!)
    {
        "id": "fp_monomial_cubic_seq",
        "scholar_or_domain": "finite-field lifting",
        "century_ce": 21,
        "kind": "sequence",
        "description": "n^3 sequence: Delta^3 = 6 = 3! vanishes mod 3, Delta^4 = 0 over Z",
        "terms": [0, 1, 8, 27, 64, 125, 216, 343, 512, 729, 1000, 1331],
    },
    {
        "id": "fp_monomial_quintic_seq",
        "scholar_or_domain": "finite-field lifting",
        "century_ce": 21,
        "kind": "sequence",
        "description": "n^5 sequence: Delta^5 = 120 = 5! vanishes mod 5, Delta^6 = 0 over Z",
        "terms": [0, 1, 32, 243, 1024, 3125, 7776, 16807, 32768, 59049, 100000, 161051],
    },
    # 13: 3D Gram envelope exact axial cusp polynomial
    {
        "id": "gram_envelope_3d_cusp_poly",
        "scholar_or_domain": "continuum (3D envelope)",
        "century_ce": 21,
        "kind": "poly",
        "description": "4*t^3 - 3*t + 1 = (2*t-1)^2*(t+1) (3D Gram envelope boundary |tau|=1)",
        "coeffs": [1, -3, 0, 4],
    },
    # 14: Union-closed extremal 4x4 Gram matrix
    {
        "id": "union_closed_b3_gram",
        "scholar_or_domain": "math0 (union-closed)",
        "century_ce": 21,
        "kind": "sym_matrix",
        "description": "4x4 intersection Gram of B_3 ground-set pairs (spectrum 5,1,1,1)",
        "dim": 4,
        "entries": [
            2, 1, 1, 1,
            1, 2, 1, 1,
            1, 1, 2, 1,
            1, 1, 1, 2,
        ],
    },
]

def main() -> None:
    # Validate symmetry and strict integer payloads
    for grp_name, grp in (("historical", HIST_OBJECTS), ("modern", MODERN_OBJECTS)):
        for obj in grp:
            k = obj["kind"]
            if k == "poly":
                c = obj["coeffs"]
                if not c or c[-1] == 0 or any(not isinstance(v, int) for v in c):
                    raise SystemExit(f"BAD POLY: {obj['id']}")
            elif k == "sym_matrix":
                n = obj["dim"]
                e = obj["entries"]
                if len(e) != n * n or any(not isinstance(v, int) for v in e):
                    raise SystemExit(f"BAD MAT: {obj['id']}")
                for i in range(n):
                    for j in range(n):
                        if e[i * n + j] != e[j * n + i]:
                            raise SystemExit(f"NON_SYM: {obj['id']} ({i},{j})")
            elif k == "sequence":
                t = obj["terms"]
                if len(t) < 8 or any(not isinstance(v, int) for v in t):
                    raise SystemExit(f"BAD SEQ: {obj['id']}")
            else:
                raise SystemExit(f"BAD KIND: {obj['id']}")

    payload = {
        "schema": "lpi293.algebraic_objects_pure_math.v1",
        "scope": "pure_mathematics_and_classical_science_only",
        "historical_objects": HIST_OBJECTS,
        "modern_objects": MODERN_OBJECTS,
    }
    raw = json.dumps(payload, indent=2) + "\n"
    OUT.write_text(raw, encoding="utf-8")
    sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    print(f"OK H={len(HIST_OBJECTS)} M={len(MODERN_OBJECTS)} pairs={len(HIST_OBJECTS)*len(MODERN_OBJECTS)} bytes={len(raw)} sha256={sha[:16]}")

if __name__ == "__main__":
    main()
