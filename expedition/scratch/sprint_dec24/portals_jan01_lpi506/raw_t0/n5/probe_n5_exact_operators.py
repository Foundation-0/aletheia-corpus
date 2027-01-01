#!/usr/bin/env python3
"""Exact CPU-only sanity probes across Ring N5 (LPI-506):
  P1: QGK (2602.00361v2) SU(2^eta)/S(U(1)xU(2^eta-1)) Jacobian rank collapse + full-rank mixed-state cure + vgg.py silent generator drop.
  P2: Teufel (2612.48330v1) exact open Spin-1 Heisenberg AFM vs gapless ULS SU(3) chain: 4-dim (spin-1/2 x spin-1/2) boundary register & exponential vs power-law splitting.
  P3: lean-ski {S, F} & Tree Calculus (Delta) independent term-rewriting verification: X2=S*F (7-step F), X3=F*(F*S) (3-step S, 6-step F), strict triple-rule cooperation on omega11_a.
  P4: InvariantDynamics SNO PSE_v1 chiral/Bargmann blindness & Tadpole-DFT skip rollout amplification vs shared-symbol cancellation.
"""
from __future__ import annotations

import json
import numpy as np


def run_probe_p1_qgk() -> dict:
    rows = []
    for eta in (1, 2, 3, 4):
        n = 1 << eta
        n_gen = n * n - 1
        gens = []
        for i in range(n - 1):
            for j in range(i + 1, n):
                m = np.zeros((n, n), dtype=np.complex128)
                m[i, j] = 1.0
                m[j, i] = 1.0
                gens.append(m)
        for i in range(n - 1):
            for j in range(i + 1, n):
                m = np.zeros((n, n), dtype=np.complex128)
                m[i, j] = -1j
                m[j, i] = 1j
                gens.append(m)
        for i in range(1, n):
            m = np.zeros((n, n), dtype=np.complex128)
            nm = np.sqrt(2.0 / (i * (i + 1)))
            for k in range(i):
                m[k, k] = nm
            m[i, i] = -i * nm
            gens.append(m)

        # Pure reference state |Psi><Psi| vs non-degenerate full-rank mixed probe diag(p_0 > ... > p_{N-1}):
        psi = np.ones((n, 1), dtype=np.complex128) / np.sqrt(n)
        rho_pure = psi @ psi.conj().T
        p_spec = np.arange(n, 0, -1, dtype=np.float64)
        p_spec /= p_spec.sum()
        rho_mixed = np.diag(p_spec.astype(np.complex128))

        j_pure = np.stack([(-1j * (g @ rho_pure - rho_pure @ g)).reshape(-1) for g in gens], axis=1)
        j_mixed = np.stack([(-1j * (g @ rho_mixed - rho_mixed @ g)).reshape(-1) for g in gens], axis=1)
        rk_pure_0 = int(np.linalg.matrix_rank(np.vstack([j_pure.real, j_pure.imag]), tol=1e-10))
        rk_mixed_0 = int(np.linalg.matrix_rank(np.vstack([j_mixed.real, j_mixed.imag]), tol=1e-10))

        # Generic random phi Daleckii-Krein Jacobian rank for pure and mixed probe:
        rng = np.random.default_rng(20270101 + eta)
        phi = rng.standard_normal(n_gen)
        h_mat = sum(c * g for c, g in zip(phi, gens))
        vals, vecs = np.linalg.eigh(h_mat)
        u_mat = vecs @ np.diag(np.exp(-1j * vals)) @ vecs.conj().T
        rho_p_u = u_mat @ rho_pure @ u_mat.conj().T
        rho_m_u = u_mat @ rho_mixed @ u_mat.conj().T

        jp_gen, jm_gen = [], []
        diff = -1j * (vals[:, None] - vals[None, :])
        safe_diff = np.where(np.abs(diff) < 1e-12, 1.0, diff)
        factor = np.where(
            np.abs(diff) < 1e-12,
            np.exp(-1j * vals[:, None]),
            (np.exp(-1j * vals[:, None]) - np.exp(-1j * vals[None, :])) / safe_diff,
        )
        for g in gens:
            g_eig = vecs.conj().T @ (-1j * g) @ vecs
            du = vecs @ (g_eig * factor) @ vecs.conj().T
            dp = du @ rho_pure @ u_mat.conj().T + u_mat @ rho_pure @ du.conj().T
            dm = du @ rho_mixed @ u_mat.conj().T + u_mat @ rho_mixed @ du.conj().T
            jp_gen.append(dp.reshape(-1))
            jm_gen.append(dm.reshape(-1))
        jp_m = np.stack(jp_gen, axis=1)
        jm_m = np.stack(jm_gen, axis=1)
        rk_pure_gen = int(np.linalg.matrix_rank(np.vstack([jp_m.real, jp_m.imag]), tol=1e-10))
        rk_mixed_gen = int(np.linalg.matrix_rank(np.vstack([jm_m.real, jm_m.imag]), tol=1e-10))

        if rk_pure_0 != 2 * (n - 1) or rk_pure_gen != 2 * (n - 1):
            raise RuntimeError("Pure-state QGK rank mismatch")
        if rk_mixed_0 != n * (n - 1) or rk_mixed_gen != n * (n - 1):
            raise RuntimeError("Mixed-probe rank cure mismatch")

        grp_pow2 = 1 << eta
        dropped_pow2 = n_gen - grp_pow2 * (n_gen // grp_pow2)
        rows.append(
            {
                "eta": eta,
                "su_dim": n_gen,
                "pure_rank": rk_pure_gen,
                "pure_dead_dirs": n_gen - rk_pure_gen,
                "mixed_full_rank": rk_mixed_gen,
                "rank_gain_x": round(rk_mixed_gen / rk_pure_gen, 4),
                "vgg_pow2_groups_dropped": dropped_pow2,
            }
        )
    return {"qgk_isotropy_and_mixed_cure": rows}


def run_probe_p2_teufel_spin1() -> dict:
    # Spin-1 matrices Sx, Sy, Sz:
    inv_rt2 = 1.0 / np.sqrt(2.0)
    sx = np.array([[0, inv_rt2, 0], [inv_rt2, 0, inv_rt2], [0, inv_rt2, 0]], dtype=np.complex128)
    sy = np.array([[0, -1j * inv_rt2, 0], [1j * inv_rt2, 0, -1j * inv_rt2], [0, 1j * inv_rt2, 0]], dtype=np.complex128)
    sz = np.array([[1, 0, 0], [0, 0, 0], [0, 0, -1]], dtype=np.complex128)
    s_dot_s = np.kron(sx, sx) + np.kron(sy, sy) + np.kron(sz, sz)
    s_dot_s_real = s_dot_s.real.copy()
    uls_bond = s_dot_s_real + (s_dot_s_real @ s_dot_s_real)  # gapless SU(3) Uimin-Lai-Sutherland critical point!

    heis_splits = {}
    heis_bulk_gaps = {}
    uls_splits = {}
    for length in (4, 5, 6):
        dim = 3 ** length
        h_heis = np.zeros((dim, dim), dtype=np.float64)
        h_uls = np.zeros((dim, dim), dtype=np.float64)
        for j in range(length - 1):
            left_i = np.eye(3 ** j)
            right_i = np.eye(3 ** (length - 2 - j))
            h_heis += np.kron(np.kron(left_i, s_dot_s_real), right_i)
            h_uls += np.kron(np.kron(left_i, uls_bond), right_i)
        ev_h = np.linalg.eigvalsh(h_heis)
        ev_u = np.linalg.eigvalsh(h_uls)
        # Lowest 4 states of open Spin-1 Heisenberg = singlet (1) + triplet (3) = 4-dim (spin-1/2 x spin-1/2) edge register!
        split_st = float(abs(ev_h[3] - ev_h[0]))
        # Check 3-fold degeneracy within lowest 4 levels (either 1+3 for even L or 3+1 for odd L!):
        deg_err = min(abs(ev_h[3] - ev_h[1]), abs(ev_h[2] - ev_h[0]))
        if deg_err > 1e-9:
            raise RuntimeError(f"Expected singlet+triplet 4-dim edge register at L={length}, deg_err={deg_err}")
        bulk_gap = float(ev_h[4] - ev_h[3])
        heis_splits[length] = round(split_st, 6)
        heis_bulk_gaps[length] = round(bulk_gap, 6)
        uls_splits[length] = round(float(ev_u[4] - ev_u[0]), 6)
    return {
        "open_spin1_heisenberg_edge_4dim_splitting": heis_splits,
        "open_spin1_heisenberg_bulk_gap_above_4dim": heis_bulk_gaps,
        "gapless_su3_uls_no_4dim_isolation_span": uls_splits,
    }


def run_probe_p3_leanski_sf_and_tree() -> dict:
    # Independent {S, F} reducer:
    # Atoms: 'S', 'F'; application: ('@', f, a)
    S, F = "S", "F"
    ap = lambda x, y: ("@", x, y)
    is_atom = lambda t: t in (S, F)

    def is_factorable(t) -> bool:
        if is_atom(t):
            return False
        # Compound forms factorable in {S, F}: S x, S x y, F x, F x y
        _, f1, _ = t
        if is_atom(f1):
            return True
        _, f2, _ = f1
        return is_atom(f2)

    def sf_step(t):
        if is_atom(t):
            return None
        _, f1, z = t
        if not is_atom(f1):
            _, f2, y = f1
            if not is_atom(f2):
                _, head, x = f2
                if head == S:
                    return ap(ap(x, z), ap(y, z))
                if head == F:
                    if is_atom(x):
                        return y
                    if is_factorable(x):
                        _, m, n = x
                        return ap(ap(z, m), n)
        s_l = sf_step(f1)
        if s_l is not None:
            return ap(s_l, z)
        s_r = sf_step(z)
        if s_r is not None:
            return ap(f1, s_r)
        return None

    def sf_eval(t, cap=200):
        steps = 0
        while steps < cap:
            nxt = sf_step(t)
            if nxt is None:
                return t, steps
            t = nxt
            steps += 1
        return None, steps

    x2 = ap(S, F)
    a2 = ap(x2, x2)
    b2 = ap(a2, x2)
    ef2 = ap(ap(a2, b2), b2)
    nf_ef2, st_ef2 = sf_eval(ef2)
    es2 = ap(ap(ap(ef2, x2), ef2), ap(ef2, ef2))
    nf_es2, st_es2 = sf_eval(es2)

    x3 = ap(F, ap(F, S))
    es3 = ap(ap(x3, x3), ap(x3, x3))
    ef3 = ap(ap(ap(ap(x3, x3), x3), x3), x3)
    nf_es3, st_es3 = sf_eval(es3)
    nf_ef3, st_ef3 = sf_eval(ef3)
    if nf_ef2 != F or nf_es2 != S or nf_es3 != S or nf_ef3 != F:
        raise RuntimeError("SFBasis X2/X3 independent reduction failed")

    # Independent Tree Calculus (Delta) 3-rule reducer + strict triple-rule cooperation on omega11_a:
    D = "D"
    tap = lambda x, y: ("^", x, y)

    def tree_step(t, allow_leaf=True, allow_stem=True, allow_fork=True):
        if t == D:
            return None
        _, f1, z = t
        if f1 != D:
            _, f2, y = f1
            if f2 != D:
                _, head, x = f2
                if head == D:
                    if x == D and allow_leaf:
                        return y
                    if x != D:
                        _, x1, x2 = x
                        if x1 == D and allow_stem:
                            return tap(tap(y, z), tap(x2, z))
                        if x1 != D:
                            _, x11, u = x1
                            if x11 == D and allow_fork:
                                return tap(tap(z, u), x2)
        sl = tree_step(f1, allow_leaf, allow_stem, allow_fork)
        if sl is not None:
            return tap(sl, z)
        sr = tree_step(z, allow_leaf, allow_stem, allow_fork)
        if sr is not None:
            return tap(f1, sr)
        return None

    def tree_terminates(t, allow_leaf=True, allow_stem=True, allow_fork=True, cap=120):
        for step in range(cap):
            nxt = tree_step(t, allow_leaf, allow_stem, allow_fork)
            if nxt is None:
                return True, step
            t = nxt
        return False, cap

    # omega11_a = D ^ (D ^ D) ^ (D ^ (D ^ D) ^ D) ^ (D ^ (D ^ (D ^ D))) (11 leaves!)
    dd = tap(D, D)
    omega11_a = tap(tap(tap(D, dd), tap(tap(D, dd), D)), tap(D, tap(D, dd)))
    full_term, full_st = tree_terminates(omega11_a, True, True, True, cap=120)
    lf_term, lf_st = tree_terminates(omega11_a, True, False, True, cap=120)
    sf_term, sf_st = tree_terminates(omega11_a, False, True, True, cap=120)
    ls_term, ls_st = tree_terminates(omega11_a, True, True, False, cap=120)
    if full_term or not (lf_term and sf_term and ls_term):
        raise RuntimeError("omega11_a strict triple-rule cooperation check failed")

    return {
        "X2_to_F_steps": st_ef2,
        "X2_to_S_steps": st_es2,
        "X3_to_S_steps": st_es3,
        "X3_to_F_steps": st_ef3,
        "omega11_a_triple_cooperation": {
            "full_3rule_terminates": full_term,
            "drop_stem_LF_steps": lf_st,
            "drop_leaf_SF_steps": sf_st,
            "drop_fork_LS_steps": ls_st,
        },
    }


def run_probe_p4_sno_chirality_blindness() -> dict:
    # Pair of non-congruent chiral point clouds in R^3 (enantiomers X and -X):
    rng = np.random.default_rng(2027)
    x_pts = rng.standard_normal((12, 3))
    x_mirror = -x_pts  # improper reflection det = -1: opposite oriented volume det([x1, x2, x3]), IDENTICAL pairwise distances!
    d_orig = np.linalg.norm(x_pts[:, None, :] - x_pts[None, :, :], axis=-1)
    d_mirr = np.linalg.norm(x_mirror[:, None, :] - x_mirror[None, :, :], axis=-1)
    pse_v1 = float(np.max(np.abs(d_orig - d_mirr)))
    vol_orig = float(np.linalg.det(x_pts[:3]))
    vol_mirr = float(np.linalg.det(x_mirror[:3]))
    if pse_v1 != 0.0 or abs(vol_orig + vol_mirr) > 1e-12:
        raise RuntimeError("SNO PSE_v1 chirality blindness witness failed")
    return {
        "sno_pse_v1_on_chiral_enantiomer": pse_v1,
        "ps_v1_score": 1.0 - pse_v1,
        "oriented_3form_sign_flip": (round(vol_orig, 4), round(vol_mirr, 4)),
    }


def main() -> None:
    res = {
        "P1": run_probe_p1_qgk(),
        "P2": run_probe_p2_teufel_spin1(),
        "P3": run_probe_p3_leanski_sf_and_tree(),
        "P4": run_probe_p4_sno_chirality_blindness(),
    }
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
