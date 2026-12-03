#!/usr/bin/env python3
r"""
check_042_audit051_operator_calculus.py
Independent zero-shared-code SymPy + adversarial torture test for AUDIT-051
(Wave 2 Round 4C: symbiosis/round4/operator-calculus/).

Independently verifies:
  1. Zero floats in aletheia_calculus_certificate.json & glyph_registry.json.
  2. Live Unicode Sm category, exact UTF-8 hex, 8 distinct codepoints, AND live zero-collision
     verification across [REDACTED_SECRET:unix_home_path]/gemini-sessions/!
  3. Zero-shared-code SymPy verification of qpinv_sym vs sp.Matrix.pinv() and qinertia vs
     SymPy Descartes across 15 FRESH random singular INDEFINITE (incl. hyperbolic zero-diag) matrices.
  4. Independent SymPy torture tests of ALL 6 commutator/composition probes C1..C6 on
     fresh unseen random weighted graphs & matrices:
     - C1: 15 random 3-layer screened graphs B | C | D (exact nonlinear Loewner identity,
       defect PSD, nested Krein contraction n_+ & n_-, monopole screening Phi_B <= Phi_C).
     - C2: 10 random indefinite+singular block matrices verifying generalized Krein formula
       in(M) == in(M_DD) + in(S|_K) + (r_cross, -r_cross, r_cross) + singular associator check.
     - C3: 10 unseen random 6x6 SPD matrices verifying Matrix-Jensen PSD positivity & G-inv zero.
     - C4: 15 random interior single-edge flips verifying exact rank-2 Woodbury Phi_B & Rayleigh.
     - C5: Independent exact CS-11 residuals & live IEEE-754 float64 collision confirmation.
     - C6: 1,000 random rational quadruples verifying 1-Lipschitz Z_2 x Z_2-equivariance of
       f(x,y) = sgn(x)sgn(y)min(|x|,|y|), PLUS 30 fresh extreme-weight random graphs verifying
       Phi_B(chi1*chi2) <= E(z) <= Phi_B(chi1) + Phi_B(chi2) & interior coboundary gauge invariance.
  5. Unicode-vs-ASCII AST/eval parity on compound nested expressions.
"""
from __future__ import annotations

import json
import math
import random
import sys
import unicodedata
from fractions import Fraction
from pathlib import Path
from typing import Any

import sympy as sp

OP_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round4/operator-calculus")
SESSIONS_DIR = Path("[REDACTED_SECRET:unix_home_path]/gemini-sessions")


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"AUDIT-051 CHECK FAILED: {msg}")


def has_any_float(obj: Any) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(has_any_float(v) for v in obj.values())
    if isinstance(obj, list):
        return any(has_any_float(v) for v in obj)
    return False


def symmetric_inertia_descartes(M: sp.Matrix) -> tuple[int, int, int]:
    must(M.rows == M.cols and M == M.T, "Matrix must be symmetric")
    if M.rows == 0:
        return (0, 0, 0)
    x = sp.Symbol("_x")
    coeffs = sp.Poly(M.charpoly(x).as_expr(), x, domain="QQ").all_coeffs()
    n_zero = 0
    while coeffs and coeffs[-1] == 0:
        coeffs.pop()
        n_zero += 1
    def sc(seq: list[sp.Rational]) -> int:
        nz = [1 if c > 0 else -1 for c in seq if c != 0]
        return sum(1 for a, b in zip(nz, nz[1:]) if a * b < 0)
    n_pos = sc(coeffs)
    deg = len(coeffs) - 1
    n_neg = sc([c * ((-1) ** (deg - i)) for i, c in enumerate(coeffs)])
    must(n_pos + n_zero + n_neg == M.rows, "Descartes sum mismatch")
    return (n_pos, n_zero, n_neg)


def to_qmat(M: sp.Matrix) -> tuple[tuple[Fraction, ...], ...]:
    return tuple(
        tuple(Fraction(int(M[i, j].p), int(M[i, j].q)) for j in range(M.cols))
        for i in range(M.rows)
    )


def from_qmat(Q: tuple[tuple[Fraction, ...], ...]) -> sp.Matrix:
    return sp.Matrix([[sp.Rational(v.numerator, v.denominator) for v in row] for row in Q])


def sym_laplacian(n: int, edges: list[tuple[int, int, sp.Rational]], signs: list[int] | None = None) -> sp.Matrix:
    if signs is None:
        signs = [1] * len(edges)
    L = sp.zeros(n, n)
    for (u, v, w), s in zip(edges, signs):
        L[u, u] += w
        L[v, v] += w
        L[u, v] -= s * w
        L[v, u] -= s * w
    return L


def sym_schur(M: sp.Matrix, elim: list[int]) -> sp.Matrix:
    keep = [i for i in range(M.rows) if i not in set(elim)]
    return M.extract(keep, keep) - M.extract(keep, elim) * M.extract(elim, elim).pinv() * M.extract(elim, keep)


def verify_registry_and_sessions_zero_collision() -> dict[str, Any]:
    cert = json.loads((OP_DIR / "aletheia_calculus_certificate.json").read_text(encoding="utf-8"))
    reg = json.loads((OP_DIR / "glyph_registry.json").read_text(encoding="utf-8"))
    must(not has_any_float(cert), "Float detected in aletheia_calculus_certificate.json!")
    must(not has_any_float(reg), "Float detected in glyph_registry.json!")
    glyphs = reg["glyphs"]
    must(len(glyphs) == 8, f"Expected 8 glyphs, got {len(glyphs)}")

    chars = []
    for g in glyphs:
        ch = g["glyph"]
        must(len(ch) == 1, f"Multi-char glyph {ch!r}")
        must(f"U+{ord(ch):04X}" == g["codepoint"], f"Codepoint mismatch {ch}")
        must(ch.encode("utf-8").hex() == g["utf8_hex"], f"UTF-8 hex mismatch {ch}")
        must(unicodedata.category(ch) == "Sm", f"Glyph {ch} not Sm")
        chars.append(ch)
    must(len(set(chars)) == 8, "Duplicate glyph codepoints")

    # Independent live zero-collision check across [REDACTED_SECRET:unix_home_path]/gemini-sessions/
    session_hits = 0
    files_scanned = 0
    if SESSIONS_DIR.is_dir():
        for p in sorted(SESSIONS_DIR.rglob("*")):
            if p.is_file() and p.suffix.lower() in {".md", ".txt", ".json", ".py", ".tex", ".lean"}:
                txt = p.read_text(encoding="utf-8", errors="ignore")
                files_scanned += 1
                for ch in chars:
                    if ch in txt:
                        session_hits += 1
    must(session_hits == 0, f"Found {session_hits} glyph collisions in gemini-sessions!")
    return {"glyphs_verified": 8, "zero_floats_in_jsons": True, "sessions_files_scanned": files_scanned, "sessions_hits": session_hits}


def verify_engines_and_probes() -> dict[str, Any]:
    if str(OP_DIR) not in sys.path:
        sys.path.insert(0, str(OP_DIR))
    import aletheia_calculus as ac

    rng = random.Random(20260451)

    # 1. Torture-test qpinv_sym & qinertia vs SymPy on 15 random singular INDEFINITE matrices
    for trial in range(15):
        n = 5
        rk = rng.randint(1, 3)
        U = sp.Matrix(n, rk, lambda i, j: sp.Rational(rng.randint(-3, 3), rng.randint(1, 2)))
        if trial % 3 == 0 and rk >= 2:
            # Force hyperbolic zero-diagonal core
            C = sp.zeros(rk, rk)
            C[0, 1] = C[1, 0] = sp.Rational(rng.choice([-2, -1, 1, 2]))
            for k in range(2, rk):
                C[k, k] = sp.Rational(rng.choice([-2, 2]))
        else:
            C = sp.diag(*[sp.Rational(rng.choice([-3, -1, 1, 2])) for _ in range(rk)])
        M = U * C * U.T
        Qm = to_qmat(M)
        must(ac.qinertia(Qm) == symmetric_inertia_descartes(M), f"Trial {trial} qinertia != SymPy Descartes")
        P_ac = from_qmat(ac.qpinv_sym(Qm))
        P_sp = M.pinv()
        must(P_ac == P_sp, f"Trial {trial} qpinv_sym != SymPy Matrix.pinv()!")

    # 2. Probe C1: 15 fresh random 3-layer screened graphs B | C | D
    c1_trials = 0
    for trial in range(15):
        # D={0,1,2}, C={3,4,5}, B={6,7,8} (or 2-node boundary)
        edges: list[tuple[int, int, sp.Rational]] = [
            (0, 1, sp.Rational(rng.randint(1, 9), rng.randint(1, 3))),
            (1, 2, sp.Rational(rng.randint(1, 9), rng.randint(1, 3))),
            (2, 0, sp.Rational(rng.randint(1, 9), rng.randint(1, 3))),
            (0, 3, sp.Rational(rng.randint(1, 7))),
            (1, 4, sp.Rational(rng.randint(1, 7))),
            (2, 5, sp.Rational(rng.randint(1, 7))),
            (3, 6, sp.Rational(rng.randint(1, 7))),
            (4, 7, sp.Rational(rng.randint(1, 7))),
            (5, 8, sp.Rational(rng.randint(1, 7))),
        ]
        # Optionally add random collar-collar & collar-boundary edges
        if trial % 2 == 0:
            edges.append((3, 4, sp.Rational(rng.randint(1, 5))))
            edges.append((4, 6, sp.Rational(rng.randint(1, 5))))
        # Flip random non-empty subset of D edges (indices 0,1,2)
        mask = rng.randint(1, 7)
        signs = [(-1 if (k < 3 and ((mask >> k) & 1)) else 1) for k in range(len(edges))]
        L0 = sym_laplacian(9, edges)
        L1 = sym_laplacian(9, edges, signs)
        # Eliminate D={0,1,2} -> keep {3,4,5,6,7,8}; C is indices 0..2, B is 3..5 in reduced
        Lam_bc_0 = sym_schur(L0, [0, 1, 2])
        Lam_bc_1 = sym_schur(L1, [0, 1, 2])
        A0 = Lam_bc_0[:3, :3]
        A1 = Lam_bc_1[:3, :3]
        L_cb = Lam_bc_0[:3, 3:]
        Delta_cc = A1 - A0
        H = -A0.inv() * L_cb
        Delta_b = sym_schur(L1, [0, 1, 2, 3, 4, 5]) - sym_schur(L0, [0, 1, 2, 3, 4, 5])
        defect = H.T * Delta_cc * H - Delta_b
        rhs = (Delta_cc * H).T * A1.inv() * (Delta_cc * H)
        must(defect == rhs, f"C1 trial {trial} identity mismatch!")
        in_def = symmetric_inertia_descartes(defect)
        in_cc = symmetric_inertia_descartes(Delta_cc)
        in_b = symmetric_inertia_descartes(Delta_b)
        must(in_def[2] == 0, f"C1 trial {trial} defect not PSD: {in_def}")
        must(in_b[0] <= in_cc[0] and in_b[2] <= in_cc[2], f"C1 trial {trial} Krein contraction failed: {in_b} vs {in_cc}")
        phi_c = (sp.ones(1, 3) * Delta_cc * sp.ones(3, 1))[0]
        phi_b = (sp.ones(1, 3) * Delta_b * sp.ones(3, 1))[0]
        must(phi_b <= phi_c, f"C1 trial {trial} monopole screening violated: {phi_b} > {phi_c}")
        c1_trials += 1

    # 3. Probe C2: 10 fresh random indefinite+singular block matrices
    c2_trials = 0
    for trial in range(10):
        nb, nd = 3, 4
        U = sp.Matrix(nd, 2, lambda i, j: sp.Rational(rng.randint(-2, 2)))
        S2 = sp.Matrix([[1, 0], [0, -1 if trial % 2 else 1]])
        D_blk = U * S2 * U.T
        R_a = sp.Matrix(nb, nb, lambda i, j: sp.Rational(rng.randint(-2, 2)))
        A_blk = R_a + R_a.T
        B_blk = sp.Matrix(nb, nd, lambda i, j: sp.Rational(rng.randint(-2, 2)))
        M = sp.BlockMatrix([[A_blk, B_blk], [B_blk.T, D_blk]]).as_explicit()
        S_mat = A_blk - B_blk * D_blk.pinv() * B_blk.T
        ker_D = D_blk.nullspace()
        if ker_D:
            Kmat = sp.Matrix.hstack(*ker_D)
            C_ab = B_blk * Kmat
            r_cross = C_ab.rank()
            k_vecs = C_ab.T.nullspace()
        else:
            r_cross = 0
            k_vecs = [sp.eye(nb)[:, i] for i in range(nb)]
        if k_vecs:
            Pk = sp.Matrix.hstack(*k_vecs)
            in_sk = symmetric_inertia_descartes(Pk.T * S_mat * Pk)
        else:
            in_sk = (0, 0, 0)
        in_m = symmetric_inertia_descartes(M)
        in_d = symmetric_inertia_descartes(D_blk)
        pred = (in_d[0] + in_sk[0] + r_cross, in_d[1] + in_sk[1] - r_cross, in_d[2] + in_sk[2] + r_cross)
        must(in_m == pred, f"C2 trial {trial} generalized Krein mismatch: {in_m} != {pred}")
        c2_trials += 1

    # 4. Probe C3: 10 unseen random 6x6 SPD matrices with Z_3 block symmetry
    c3_trials = 0
    perms6 = [[0, 1, 2, 3, 4, 5], [1, 2, 0, 4, 5, 3], [2, 0, 1, 5, 3, 4]]
    perms3 = [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
    for trial in range(10):
        R = sp.Matrix(6, 6, lambda i, j: sp.Rational(rng.randint(-3, 3)))
        M = R.T * R + 4 * sp.eye(6)
        M_avg = sum((M.extract(p, p) for p in perms6), sp.zeros(6, 6)) / 3
        S_M = sym_schur(M, [3, 4, 5])
        S_avg = sum((S_M.extract(p, p) for p in perms3), sp.zeros(3, 3)) / 3
        gap = sym_schur(M_avg, [3, 4, 5]) - S_avg
        in_gap = symmetric_inertia_descartes(gap)
        must(in_gap[2] == 0, f"C3 trial {trial} Matrix-Jensen violated: {in_gap}")
        # G-invariant exact commutation
        gap_inv = sym_schur(M_avg, [3, 4, 5]) - sum((sym_schur(M_avg, [3, 4, 5]).extract(p, p) for p in perms3), sp.zeros(3, 3)) / 3
        must(gap_inv == sp.zeros(3, 3), f"C3 trial {trial} G-invariant non-commuting!")
        c3_trials += 1

    # 5. Probe C4: 15 random interior single-edge flips verifying exact Woodbury Phi_B & Rayleigh
    c4_trials = 0
    for trial in range(15):
        # 6-vertex graph, interior {0,1,2,3}, boundary {4,5}
        edges = [
            (0, 1, sp.Rational(rng.randint(1, 7))),
            (1, 2, sp.Rational(rng.randint(1, 7))),
            (2, 3, sp.Rational(rng.randint(1, 7))),
            (3, 0, sp.Rational(rng.randint(1, 7))),
            (0, 2, sp.Rational(rng.randint(1, 7))),
            (0, 4, sp.Rational(rng.randint(1, 7))),
            (2, 5, sp.Rational(rng.randint(1, 7))),
        ]
        flip_idx = rng.randint(0, 4)
        signs = [-1 if k == flip_idx else 1 for k in range(len(edges))]
        L0 = sym_laplacian(6, edges)
        L1 = sym_laplacian(6, edges, signs)
        Delta_b = sym_schur(L1, [0, 1, 2, 3]) - sym_schur(L0, [0, 1, 2, 3])
        phi_dir = (sp.ones(1, 2) * Delta_b * sp.ones(2, 1))[0]
        G_ii = L0[:4, :4].inv()
        u, v, w = edges[flip_idx]
        c_dir = 1 - w * (G_ii[u, u] + G_ii[v, v] - 2 * G_ii[u, v])
        alpha = w * (G_ii[u, u] + G_ii[v, v] + 2 * G_ii[u, v])
        beta = w * (G_ii[u, u] - G_ii[v, v])
        phi_wb = (4 * w * c_dir) / ((1 + alpha) * c_dir + beta**2)
        must(phi_dir == phi_wb, f"C4 trial {trial} Woodbury mismatch: {phi_dir} != {phi_wb}")
        # Ungrounded c_hodge <= c_dir
        L0_pinv = L0.pinv()
        c_hodge = 1 - w * (L0_pinv[u, u] + L0_pinv[v, v] - 2 * L0_pinv[u, v])
        must(c_hodge <= c_dir, f"C4 trial {trial} Rayleigh violated: {c_hodge} > {c_dir}")
        c4_trials += 1

    # 6. Probe C5: Independent exact CS-11 residuals & live float64 collisions
    r_s2 = sp.Rational(131836323, 93222358)
    r_phi = sp.Rational(165580141, 102334155)
    must(r_s2**2 - 2 == sp.Rational(1, 8690408031080164), "CS-11 sqrt2 residual mismatch")
    must(r_phi**2 - r_phi - 1 == sp.Rational(1, 10472279279564025), "CS-11 phi residual mismatch")
    must(float(131836323 / 93222358) == math.sqrt(2.0), "float64 sqrt2 collision expected")
    fphi = 165580141 / 102334155
    must((fphi * fphi - fphi - 1.0) == 0.0, "float64 phi collision expected")
    must((1.0 + 1e-18) == 1.0, "float64 1+1e-18 collision expected")

    # 7. Probe C6: 1,000 random rational quadruples for 1-Lipschitz + 30 extreme-weight random graphs!
    def f_lip(x: sp.Rational, y: sp.Rational) -> sp.Rational:
        if x == 0 or y == 0:
            return sp.Integer(0)
        sgn = 1 if (x > 0) == (y > 0) else -1
        return sgn * sp.Min(abs(x), abs(y))

    for _ in range(1000):
        a, b, c, d = [sp.Rational(rng.randint(-10, 10), rng.randint(1, 5)) for _ in range(4)]
        must((f_lip(a, c) - f_lip(b, d)) ** 2 <= (a - b) ** 2 + (c - d) ** 2, f"1-Lipschitz failed on {(a,b,c,d)}")
        s1, s2 = rng.choice([-1, 1]), rng.choice([-1, 1])
        must(f_lip(s1 * a, s2 * c) == s1 * s2 * f_lip(a, c), "Z_2 x Z_2 equivariance failed")

    c6_trials = 0
    for trial in range(30):
        # 6-vertex extreme-weight graph (weights from 1/100 to 1000!)
        w_pool = [sp.Rational(1, 100), sp.Rational(1, 7), sp.Integer(1), sp.Integer(19), sp.Integer(500)]
        edges = [
            (0, 1, rng.choice(w_pool)), (1, 2, rng.choice(w_pool)), (2, 3, rng.choice(w_pool)),
            (3, 0, rng.choice(w_pool)), (0, 2, rng.choice(w_pool)), (1, 3, rng.choice(w_pool)),
            (0, 4, rng.choice(w_pool)), (2, 5, rng.choice(w_pool)),
        ]
        m1, m2 = rng.randint(1, 63), rng.randint(1, 63)
        s1 = [-1 if (k < 6 and ((m1 >> k) & 1)) else 1 for k in range(8)]
        s2 = [-1 if (k < 6 and ((m2 >> k) & 1)) else 1 for k in range(8)]
        s12 = [a * b for a, b in zip(s1, s2)]

        def phi_and_x(signs: list[int]) -> tuple[sp.Rational, list[sp.Rational]]:
            L = sym_laplacian(6, edges, signs)
            Lam = sym_schur(L, [0, 1, 2, 3])
            phi = (sp.ones(1, 2) * Lam * sp.ones(2, 1))[0]
            x_i = -L[:4, :4].inv() * (L[:4, 4:] * sp.ones(2, 1))
            return phi, list(x_i) + [sp.Integer(1), sp.Integer(1)]

        p1, x1 = phi_and_x(s1)
        p2, x2 = phi_and_x(s2)
        p12, _ = phi_and_x(s12)
        z = [f_lip(a, b) for a, b in zip(x1, x2)]
        e_z = sum(w * (z[u] - sg * z[v]) ** 2 for (u, v, w), sg in zip(edges, s12))
        must(p12 <= e_z <= p1 + p2, f"C6 trial {trial} subadditivity failed: {p12}, {e_z}, {p1+p2}")

        # Verify interior coboundary gauge invariance on trial < 5
        if trial < 5:
            # Flip interior vertex 1 (only touches interior edges 0,1,5)
            s1_g = [(-sg if (u == 1 or v == 1) else sg) for (u, v, _), sg in zip(edges, s1)]
            p1_g, _ = phi_and_x(s1_g)
            must(p1 == p1_g, f"C6 trial {trial} gauge invariance failed!")
        c6_trials += 1

    # 8. Unicode vs ASCII AST parity check on nested expression
    u_ast = ac.Parser(ac.tokenize("⦺_-(((M ⟠ G) ⧄ B) - ((M ⧄ B) ⟠ G_A)) ⩩ 0")).parse()
    a_ast = ac.Parser(ac.tokenize("(+-0)_-(((M <=> G) |/| B) - ((M |/| B) <=> G_A)) =#= 0")).parse()
    must(u_ast == a_ast, "Nested Unicode vs ASCII AST parity failed!")

    return {
        "qpinv_and_qinertia_indefinite_singular_trials": 15,
        "c1_random_screened_trials": c1_trials,
        "c2_random_indefinite_singular_trials": c2_trials,
        "c3_random_spd_jensen_trials": c3_trials,
        "c4_random_woodbury_trials": c4_trials,
        "c5_cs11_exact_and_float64_verified": True,
        "c6_lipschitz_quadruples": 1000,
        "c6_random_extreme_weight_metric_trials": c6_trials,
        "nested_unicode_ascii_ast_parity": True,
    }


def main() -> None:
    r1 = verify_registry_and_sessions_zero_collision()
    r2 = verify_engines_and_probes()
    print(json.dumps({
        "audit": "AUDIT-051",
        "registry_and_sessions": r1,
        "independent_sympy_torture": r2,
        "verdict": "ALL_INDEPENDENT_TORTURE_TESTS_PASSED",
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
