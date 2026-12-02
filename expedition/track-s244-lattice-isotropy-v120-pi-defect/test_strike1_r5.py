#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 LatticeIsotropy Formalization Authors
"""Dedicated boundary and negative-control test suite for verify_strike1.py.

Pure exact integer and Fraction / QPhi / QPhiS2 arithmetic ONLY (0 floats, 0 `/`, 0 bare asserts).
Runs cleanly under 3x `-I` isolated parity (`-I -B`, `-I -O -B`, `-I -B -W error`).
"""

import sys

sys.dont_write_bytecode = True

import ast
import importlib.util
import json
import os
import tempfile
from fractions import Fraction
from pathlib import Path


class TestFailure(RuntimeError):
    """Explicit test failure (never stripped by -O)."""


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise TestFailure(msg)


def load_verifier():
    here = os.path.dirname(os.path.abspath(__file__))
    vpath = os.path.join(here, "verify_strike1.py")
    spec = importlib.util.spec_from_file_location("verify_strike1", vpath)
    if spec is None or spec.loader is None:
        raise TestFailure("Unable to load verify_strike1.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, vpath


def expect_err(mod, code: str, fn) -> None:
    try:
        fn()
    except mod.VerificationError as exc:
        check(exc.code == code, f"Expected error {code}, got {exc.code}: {exc.detail}")
        return
    raise TestFailure(f"Expected VerificationError({code}), but call succeeded")


def test_core_and_obstructions(mod) -> None:
    # expect_rejection direct negative tests
    expect_err(mod, "CONTROL_NOT_REJECTED", lambda: mod.expect_rejection(lambda: None, "X"))
    expect_err(mod, "CONTROL_WRONG_CODE",
               lambda: mod.expect_rejection(lambda: mod.require(False, "A"), "B"))

    # isqrt_exact boundary (0 passes, -1 fails)
    check(mod.isqrt_exact(0) == 0 and mod.isqrt_exact(15) == 3, "isqrt_exact boundary")
    expect_err(mod, "ISQRT_NEGATIVE", lambda: mod.isqrt_exact(-1))

    # poly_mod_monic non-monic guard
    expect_err(mod, "POLY_MOD_NOT_MONIC", lambda: mod.poly_mod_monic([1, 2], [1, 2]))

    # verify_non_monic_quad_obstruction boundaries & rejections (a=0 fails, a=1 fails)
    expect_err(mod, "QUAD_LEADING_NOT_POSITIVE", lambda: mod.verify_non_monic_quad_obstruction(0, 1, 1))
    expect_err(mod, "QUAD_NOT_PRIMITIVE", lambda: mod.verify_non_monic_quad_obstruction(4, 2, -2))
    expect_err(mod, "QUAD_REDUCIBLE", lambda: mod.verify_non_monic_quad_obstruction(2, -3, 1))
    expect_err(mod, "QUAD_MONIC_NO_OBSTRUCTION", lambda: mod.verify_non_monic_quad_obstruction(1, -1, -1))

    # verify_cheb_nonintegral_qphi rejection (integral y=1 fails)
    expect_err(mod, "CHEB_DENOMINATOR", lambda: mod.verify_cheb_nonintegral_qphi(mod.QPhi(1, 0), 3, 2))


def test_part_a(mod) -> None:
    v120 = mod.build_v120()
    adj = mod.verify_v120_shell(v120)
    tets = mod.enumerate_tetrahedra(adj)
    dual = mod.verify_v120_cells(v120, tets)
    v600 = mod.verify_v600_orbit_construction(dual, mod.build_v600_orbits())

    # verify_v120_shell guards
    expect_err(mod, "V120_CARD", lambda: mod.verify_v120_shell(v120[:-1]))
    expect_err(mod, "V120_DUPLICATE", lambda: mod.verify_v120_shell(v120[:-1] + [v120[0]]))
    expect_err(mod, "V120_NORM", lambda: mod.verify_v120_shell(v120[:-1] + [mod.zv((3, 0), (0, 0), (0, 0), (0, 0))]))
    v120_big = list(v120)
    # Perturb vertex 0 slightly in norm^2 = 4? Use another vector with <u,w> > 2*phi by duplicating & shifting?
    # Better: swap vertex 1 with -vertex 0? That keeps norm^2=4 and <v0,-v0>=-4 <= 2*phi, while deg drops!
    v120_deg = list(v120)
    v120_deg[1] = v120[0]  # won't pass DUPLICATE; instead use a distinct norm-4 vector outside V120
    # (1, 1, 1, 1) is in V120; contrast (2,0,0,0) with a non-V120 norm-4 vector:
    # (phi, phi_inv, 1, 0) has norm phi^2 + phi^-2 + 1 = 3 + 1 = 4 -> IS in V120 (even perm).
    # An odd permutation of (phi, 1, phi_inv, 0) is NOT in V120 and has norm^2 = 4:
    odd_perm = mod.zv(mod.Z_PHI, (1, 0), mod.Z_ZERO, mod.Z_PHI_INV)
    partner = mod.zv(mod.Z_PHI, (1, 0), mod.Z_PHI_INV, mod.Z_ZERO)
    p_idx = v120.index(partner)
    v120_bad_nn = list(v120)
    v120_bad_nn[0], v120_bad_nn[p_idx] = v120_bad_nn[p_idx], v120_bad_nn[0]
    v120_bad_nn[1] = odd_perm
    expect_err(mod, "V120_NN_BOUND", lambda: mod.verify_v120_shell(v120_bad_nn))
    expect_err(mod, "V120_KISSING", lambda: mod.verify_v120_shell(v120, nn=(4, 0)))

    # verify_v120_cells guards
    expect_err(mod, "V120_CELL_COUNT", lambda: mod.verify_v120_cells(v120, tets[:-1]))
    expect_err(mod, "V120_CELL_EQUIDISTANT",
               lambda: mod.verify_v120_cells(v120, [(0, 1, 2, 119)], expected_cells=1))
    # Equidistant 4 vertices NOT forming a regular tetrahedron of V120:
    # take 4 vertices of a square/pyramid with s != 0:
    # (1,1,1,1), (1,-1,-1,1) etc.: let's pick 4 equidistant points in V120:
    # (1,1,1,1), (1,1,-1,-1), (1,-1,1,-1), (1,-1,-1,1) -> s = (4, 0, 0, 0), |s|^2=16, d0 = 4!
    # Check cos^2 = 4^2 / (16 * 4) = 1/4 != (2+3*phi)/8 -> hits V120_CELL_COS_SQ!
    i_eq = [v120.index(mod.zv((1, 0), (s1, 0), (s2, 0), (s3, 0)))
            for s1, s2, s3 in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))]
    # Note: those 4 have s = (4, 0, 0, 0), d0 = 4; (2,0,0,0) has dot 8 > 4,
    # and here it hits V120_CELL_COS_SQ first.
    expect_err(mod, "V120_CELL_COS_SQ", lambda: mod.verify_v120_cells(v120, [tuple(i_eq)], expected_cells=1))

    # For V120_CELL_VORONOI: need a 4-tuple whose sum s has cos^2 == (2+3*phi)/8 AND another V120 vertex has dot > d0.
    # Add one extra vector v_extra = s_of_tet0 (verify_v120_cells checks Voronoi max dot directly).
    s_tet0 = mod.zadd(mod.zadd(v120[tets[0][0]], v120[tets[0][1]]), mod.zadd(v120[tets[0][2]], v120[tets[0][3]]))
    expect_err(mod, "V120_CELL_VORONOI",
               lambda: mod.verify_v120_cells(v120 + [s_tet0], [tets[0]], expected_cells=1))

    # For V120_CELL_TIES: duplicate one vertex v120[tets[0][0]] at index 120 so ties increase by 1.
    expect_err(mod, "V120_CELL_TIES",
               lambda: mod.verify_v120_cells(v120 + [v120[tets[0][0]]], [tets[0]], expected_cells=1))

    # For V600_DUAL_CARD: two identical tetrahedra (or distinct cells with same sum s, e.g. tets[0], tets[0])
    expect_err(mod, "V600_DUAL_CARD",
               lambda: mod.verify_v120_cells(v120, [tets[0], tets[0]], expected_cells=2))
    expect_err(mod, "V120_KISSING", lambda: mod.verify_v120_shell(v120, nn=(4, 0)))

    # verify_v600_orbit_construction guards
    orbits = mod.build_v600_orbits()
    expect_err(mod, "V600_ORBIT_SIZES", lambda: mod.verify_v600_orbit_construction(dual, orbits[:-1]))
    bad_dup_orbits = [list(o) for o in orbits]
    bad_dup_orbits[0][0] = bad_dup_orbits[0][1]
    expect_err(mod, "V600_ORBIT_DUPLICATE", lambda: mod.verify_v600_orbit_construction(dual, bad_dup_orbits))
    bad_set_orbits = [list(o) for o in orbits]
    bad_set_orbits[0][0] = mod.zv((9, 0), (0, 0), (0, 0), (0, 0))
    expect_err(mod, "V600_ORBIT_MISMATCH", lambda: mod.verify_v600_orbit_construction(dual, bad_set_orbits))

    # verify_v600_cells & verify_v600_edge_graph guards
    expect_err(mod, "V600_CELL_SIZE", lambda: mod.verify_v600_cells(v120, tets[1:], dual, v600))
    # Find a v600 vertex NOT in v120[0]'s cell with positive dot with v120[0], scale by 10 -> V600_CELL_VORONOI
    cell0_idx = {v600.index(dual[t]) for t, tet in enumerate(tets) if 0 in tet}
    pos_out = next(k for k, w in enumerate(v600) if k not in cell0_idx and mod.zle((1, 0), mod.zdot(v120[0], w)))
    v600_vor = list(v600)
    v600_vor[pos_out] = mod.zscale((10, 0), v600[pos_out])
    expect_err(mod, "V600_CELL_VORONOI", lambda: mod.verify_v600_cells(v120, tets, dual, v600_vor))
    v600_arg = list(v600)
    v600_arg[pos_out] = v600[next(iter(cell0_idx))]
    expect_err(mod, "V600_CELL_ARGMAX", lambda: mod.verify_v600_cells(v120, tets, dual, v600_arg))
    expect_err(mod, "V600_CELL_CUBIC", lambda: mod.verify_v600_cells(v120, tets, dual, v600, edge_dot=(0, 0)))
    expect_err(mod, "V600_CELL_PENTAGONS",
               lambda: mod.verify_v600_cells(v120, tets, dual, v600, expected_5cycles=121))
    expect_err(mod, "V600_CELL_MEMBERSHIP",
               lambda: mod.verify_v600_cells(v120, tets, dual, v600 + [mod.zv((0, 0), (0, 0), (0, 0), (0, 0))]))
    expect_err(mod, "V600_NN_BOUND", lambda: mod.verify_v600_edge_graph([v600[0], v600[0]]))
    expect_err(mod, "V600_EDGE_DEGREE", lambda: mod.verify_v600_edge_graph(v600[:2]))

    # verify_pi_over_6_duality guards
    ca = mod.QPhi(Fraction(1, 2), Fraction(1, 4))  # cos(theta_cov(V120)) approx 0.9255
    cb = mod.QPhi(Fraction(3, 4), Fraction(1, 8))
    c_half = mod.QPhi(Fraction(1, 2), 0)
    expect_err(mod, "DUALITY_COS_A_RANGE", lambda: mod.verify_pi_over_6_duality(mod.QPhi(0, 0), c_half))
    expect_err(mod, "DUALITY_COS_A_RANGE", lambda: mod.verify_pi_over_6_duality(mod.QPhi(1, 0), c_half))
    expect_err(mod, "DUALITY_COS_B_RANGE", lambda: mod.verify_pi_over_6_duality(c_half, mod.QPhi(0, 0)))
    expect_err(mod, "DUALITY_COS_B_RANGE", lambda: mod.verify_pi_over_6_duality(c_half, mod.QPhi(1, 0)))
    expect_err(mod, "DUALITY_SINE_PRODUCT_SIGN",
               lambda: mod.verify_pi_over_6_duality(mod.QPhi(Fraction(1, 2)), mod.QPhi(Fraction(1, 2))))
    expect_err(mod, "DUALITY_PI_OVER_3",
               lambda: mod.verify_pi_over_6_duality(mod.QPhi(Fraction(4, 5)), mod.QPhi(Fraction(4, 5))))

    # verify_part_a_identities guards
    ed = (-2, 6)
    expect_err(mod, "A_CHEB5_PHI", lambda: mod.verify_part_a_identities(ed, phi=mod.QPhi(0, 0)))
    # Note: in verify_part_a_identities, C_5(phi)=-2 implies C_10(phi) = C_5(phi)^2 - 2 = 2 identically.
    expect_err(mod, "A_CHEB5_PI10",
               lambda: mod.verify_part_a_identities(ed, minpoly_pi10=[1, 0, 0, 0, 1]))
    expect_err(mod, "A_Y_COV",
               lambda: mod.verify_part_a_identities(ed, cov_cos_sq=mod.QPhi(0, 0)))
    expect_err(mod, "A_Y_PACK600_MINPOLY", lambda: mod.verify_part_a_identities((0, 0)))
    expect_err(mod, "A_Y_PACK120_MINPOLY", lambda: mod.verify_part_a_identities(ed, phi=mod.QPhi(-2, 0)))


def test_part_b(mod) -> None:
    d4 = mod.build_dn_shell(4)
    expect_err(mod, "MOMENT_SHAPE", lambda: mod.four_design_moments([], 4, 0))
    expect_err(mod, "MOMENT_ODD_NONZERO", lambda: mod.four_design_moments([(1, 1, 0, 0)], 4, 0))
    expect_err(mod, "MOMENT_ALPHA_NONUNIFORM",
               lambda: mod.four_design_moments([(1, 0, 0, 0), (-1, 0, 0, 0)], 4, 0))
    # Uniform alpha, zero odd moments, non-uniform beta: permute 3 coords only -> (1,1,0,0) and (0,0,1,1) etc
    non_beta = [(1, 1, 0, 0), (-1, 1, 0, 0), (1, -1, 0, 0), (-1, -1, 0, 0),
                (0, 0, 1, 1), (0, 0, -1, 1), (0, 0, 1, -1), (0, 0, -1, -1)]
    expect_err(mod, "MOMENT_BETA_NONUNIFORM", lambda: mod.four_design_moments(non_beta, 4, 0))
    expect_err(mod, "ZENER_ANISOTROPIC", lambda: mod.verify_four_design_zener(mod.build_dn_shell(3), 3))

    # Golay G24 guards
    rows = mod.build_golay_rows()
    expect_err(mod, "GOLAY_ROW_SHAPE", lambda: mod.verify_golay_g24(rows[:-1]))
    bad_orth = list(rows)
    bad_orth[1] ^= 1 << 15
    expect_err(mod, "GOLAY_NOT_SELF_ORTHOGONAL", lambda: mod.verify_golay_g24(bad_orth))
    bad_rank = list(rows)
    bad_rank[0] = 0
    expect_err(mod, "GOLAY_RANK", lambda: mod.verify_golay_g24(bad_rank))
    # All-000011111111... non-Golay self-orthogonal 12-row code (12 disjoint 2-bit blocks -> self-orthogonal, rank 12, wrong spectrum!)
    disjoint_rows = [0b11 << (2 * i) for i in range(12)]
    expect_err(mod, "GOLAY_SPECTRUM", lambda: mod.verify_golay_g24(disjoint_rows))

    # leech_shape_counts odd_coeff guard
    expect_err(mod, "LEECH_ODD_SHAPES", lambda: mod.leech_shape_counts({0: 1}, odd_coeff=99))

    # Fast 1152-vector Leech checks (codewords=[0, 0xFFFFFF] -> closed under complement, predicted = 1152)
    cw0 = [0, 0xFFFFFF]
    vecs_1152 = mod.build_leech_min_vectors(cw0, [])
    expect_err(mod, "LEECH_PREDICTED_TOTAL", lambda: mod.verify_leech_196560([0] * 4096, [], rows))
    expect_err(mod, "LEECH_COUNT",
               lambda: mod.verify_leech_196560(cw0, [], rows, vec_builder=lambda *_: vecs_1152[:-1], expected_count=1152))
    bad_norm = list(vecs_1152)
    bad_norm[0] = (1,) + (0,) * 23
    expect_err(mod, "LEECH_NORM",
               lambda: mod.verify_leech_196560(cw0, [], rows, vec_builder=lambda *_: bad_norm, expected_count=1152))
    bad_par = list(vecs_1152)
    bad_par[0] = (4, 3, 2, 1, 1, 1) + (0,) * 18
    expect_err(mod, "LEECH_PARITY_CLASS",
               lambda: mod.verify_leech_196560(cw0, [], rows, vec_builder=lambda *_: bad_par, expected_count=1152))
    bad_sum = list(vecs_1152)
    bad_sum[0] = (-2,) + (2,) * 7 + (0,) * 16
    expect_err(mod, "LEECH_SUM_MOD8",
               lambda: mod.verify_leech_196560(cw0, [], rows, vec_builder=lambda *_: bad_sum, expected_count=1152))
    bad_res = list(vecs_1152)
    bad_res[0] = (2,) * 8 + (0,) * 16
    expect_err(mod, "LEECH_GOLAY_RESIDUES",
               lambda: mod.verify_leech_196560(cw0, [], rows, vec_builder=lambda *_: bad_res, expected_count=1152))
    bad_dup = list(vecs_1152)
    bad_dup[1] = bad_dup[0]
    expect_err(mod, "LEECH_DUPLICATE",
               lambda: mod.verify_leech_196560(cw0, [], rows, vec_builder=lambda *_: bad_dup, expected_count=1152))
    # LEECH_SHAPE_COUNTS mismatch using cw = [0, 0xF, 0xFFFFF0, 0xFFFFFF] (closed under complement)
    cw_w4 = [0, 0xF, 0xFFFFF0, 0xFFFFFF]
    v_w4_base = mod.build_leech_min_vectors(cw_w4, [])
    v_1x4_a = (-2, 2, 2, 2, 4) + (0,) * 19
    v_1x4_b = (-2, 2, 2, 2, -4) + (0,) * 19
    v_shape_mismatch = v_w4_base[:-1] + [v_1x4_a, v_1x4_b]  # 1104 + 95 + 2 = 1201 == predicted
    expect_err(mod, "LEECH_SHAPE_COUNTS",
               lambda: mod.verify_leech_196560(cw_w4, [], rows, vec_builder=lambda *_: v_shape_mismatch, expected_count=1201))

    expect_err(mod, "LEECH_ZENER",
               lambda: mod.verify_leech_196560(cw0, [], rows, vec_builder=lambda *_: vecs_1152, expected_count=1152))

    # Use full cached 196,560 vectors once for fast sign invariance / odd set / direct odd moment tests
    codewords, octads = mod.verify_golay_g24(rows)
    full_vecs = mod.build_leech_min_vectors(codewords, octads)
    expect_err(mod, "LEECH_SIGN_INVARIANCE",
               lambda: mod.verify_leech_196560(codewords, octads, [1], vec_builder=lambda *_: full_vecs))
    expect_err(mod, "LEECH_ODD_SET_UNCOVERED",
               lambda: mod.verify_leech_196560(codewords, octads, [], vec_builder=lambda *_: full_vecs))
    expect_err(mod, "LEECH_DIRECT_ODD_MOMENT",
               lambda: mod.verify_leech_196560(codewords, octads, rows, vec_builder=lambda *_: full_vecs,
                                               expected_direct_odd=[1, 0, 0]))

    # verify_part_b_shells guards
    e8 = mod.build_two_e8_shell()
    expect_err(mod, "B_V120_MOMENTS",
               lambda: mod.verify_part_b_shells(mod.build_v120(), e8, expected_v120=(1, 1)))
    expect_err(mod, "B_E8_SHELL",
               lambda: mod.verify_part_b_shells(mod.build_v120(), e8[:-1]))
    expect_err(mod, "B_E8_MOMENTS",
               lambda: mod.verify_part_b_shells(mod.build_v120(), e8, expected_e8=(1, 1)))
    # Golay row boundary 0 <= r < (1 << 24)
    bad_hi = list(rows)
    bad_hi[0] = 1 << 24
    expect_err(mod, "GOLAY_ROW_SHAPE", lambda: mod.verify_golay_g24(bad_hi))

    # LEECH_ALPHA_NONUNIFORM: [0, 0xFF, 0xFFFF00, 0xFFFFFF] -> 1 octad on bits 0..7 -> alpha[0..7] > alpha[8..23]
    cw_oct1 = [0, 0xFF, 0xFFFF00, 0xFFFFFF]
    expect_err(mod, "LEECH_ALPHA_NONUNIFORM",
               lambda: mod.verify_leech_196560(cw_oct1, [0xFF], rows, expected_count=1104 + 128 + 4 * 24))

    # LEECH_BETA_NONUNIFORM: 3 disjoint octads partition 0..23 -> uniform alpha, non-uniform beta!
    b0, b1, b2 = 0x0000FF, 0x00FF00, 0xFF0000
    cw_oct3 = [0, b0, b1, b2, b0 ^ b1, b0 ^ b2, b1 ^ b2, b0 ^ b1 ^ b2]
    expect_err(mod, "LEECH_BETA_NONUNIFORM",
               lambda: mod.verify_leech_196560(cw_oct3, [b0, b1, b2], rows, expected_count=1104 + 3 * 128 + 8 * 24))

    # D_n family guards
    dn4 = mod.build_dn_shell(4)
    expect_err(mod, "DN_CARD", lambda: mod.verify_dn_family(4, shell=dn4[:-1]))
    expect_err(mod, "DN_MOMENTS",
               lambda: mod.verify_dn_family(4, shell=[tuple(2 * x for x in v) for v in dn4]))
    expect_err(mod, "DN_ZENER_RATIO", lambda: mod.verify_dn_family(4, zener_rhs_mult=1))
    expect_err(mod, "DN_ISOTROPY_IFF_4", lambda: mod.verify_dn_family(4, expected_iso_n=5))
    expect_err(mod, "DN_QUARTIC_IDENTITY", lambda: mod.verify_dn_family(4, quartic_beta_mult=2))


def test_part_c(mod) -> None:
    v120 = mod.build_v120()
    v600 = [w for o in mod.build_v600_orbits() for w in o]
    roots = mod.h4_simple_roots()
    rays = mod.h4_chamber_rays()

    # reflect_zphi non-integral guard
    expect_err(mod, "H4_REFLECT_NOT_INTEGRAL",
               lambda: mod.reflect_zphi(roots[0], mod.zv((1, 0), (0, 0), (0, 0), (0, 0))))

    # verify_h4_system guards
    expect_err(mod, "H4_ROOT_NORM", lambda: mod.verify_h4_system([v120[0]] + roots[1:], rays, v120, v600))
    expect_err(mod, "H4_CARTAN", lambda: mod.verify_h4_system([roots[1], roots[0], roots[2], roots[3]], rays, v120, v600))
    v120_bad = [mod.zscale((2, 0), v120[0])] + v120[1:]
    expect_err(mod, "H4_REFLECT_V120", lambda: mod.verify_h4_system(roots, rays, v120_bad, v600))
    v600_bad = [mod.zscale((2, 0), v600[0])] + v600[1:]
    expect_err(mod, "H4_REFLECT_V600", lambda: mod.verify_h4_system(roots, rays, v120, v600_bad))

    bad_rays_orth = [rays[0], mod.zadd(rays[1], rays[0]), rays[2], rays[3]]
    expect_err(mod, "H4_RAY_ORTHOGONAL", lambda: mod.verify_h4_system(roots, bad_rays_orth, v120, v600))
    bad_rays_neg = [mod.zscale((-1, 0), rays[0]), rays[1], rays[2], rays[3]]
    expect_err(mod, "H4_RAY_POSITIVE", lambda: mod.verify_h4_system(roots, bad_rays_neg, v120, v600))
    bad_rays_mem = [mod.zscale((2, 0), rays[0]), rays[1], rays[2], rays[3]]
    expect_err(mod, "H4_CENTERS_MEMBERSHIP", lambda: mod.verify_h4_system(roots, bad_rays_mem, v120, v600))

    # verify_chamber_voronoi guards
    expect_err(mod, "C_VORONOI", lambda: mod.verify_chamber_voronoi([mod.zscale((-1, 0), rays[0])] + rays[1:], v120, v600))
    expect_err(mod, "C_VORONOI_TIES", lambda: mod.verify_chamber_voronoi([rays[0], rays[0], rays[2], rays[3]], v120, v600))

    # verify_v720_certificates guards
    rays_s2 = mod.lift_rays(rays)
    roots_s2 = [tuple(mod.QPhiS2(x) for x in mod.zvec_to_qphi(r)) for r in roots]
    expect_err(mod, "C_EQUAL_NORM_16",
               lambda: mod.verify_v720_certificates([mod.scale_vec(mod.QPhiS2(2), rays_s2[0])] + rays_s2[1:],
                                                    mod.V720_COS_SQ_NUM))
    expect_err(mod, "C_BISECTOR_OFFSETS",
               lambda: mod.verify_v720_certificates([rays_s2[0], mod.scale_vec(mod.QPhiS2(-1), rays_s2[1]),
                                                     rays_s2[2], rays_s2[3]], mod.V720_COS_SQ_NUM))
    expect_err(mod, "CERT_M0_NEGATIVE", lambda: mod.verify_v720_certificates(rays_s2, mod.V720_COS_SQ_NUM + 1))
    expect_err(
        mod,
        "CERT_M3_NEGATIVE",
        lambda: mod.verify_v720_certificates(
            [rays_s2[0], rays_s2[1], mod.sub_vec(rays_s2[3], mod.scale_vec(mod.QPhiS2(2), rays_s2[0])), rays_s2[3]],
            mod.V720_COS_SQ_NUM,
        ),
    )
    expect_err(mod, "CERT_NOT_TIGHT", lambda: mod.verify_v720_certificates(rays_s2, mod.V720_COS_SQ_NUM - 1))

    # verify_v720_cone_bound guards
    n3, r3 = roots_s2[3], rays_s2[3]
    x_ext = mod.sub_vec(r3, mod.scale_vec(2 * mod.dot_vec(n3, r3) * mod.dot_vec(n3, n3).inv(), n3))
    expect_err(mod, "CONE_POINT_OUTSIDE_CHAMBER",
               lambda: mod.verify_v720_cone_bound(x_ext, roots_s2, rays_s2, mod.V720_COS_SQ_NUM))
    _, w = mod.bisector_rays(rays_s2)
    w1 = w[0]
    expect_err(mod, "CONE_BOUND_VIOLATED",
               lambda: mod.verify_v720_cone_bound(w1, roots_s2, rays_s2, mod.V720_COS_SQ_NUM + 1))

    # psi151 & verify_v720_mod151 guards
    expect_err(mod, "MOD151_NOT_INTEGRAL", lambda: mod.psi151(mod.QPhiS2(Fraction(1, 2))))
    y720_num = mod.V720_COS_SQ_NUM - mod.QPhiS2(302)
    expect_err(mod, "MOD151_PHI_RELATION", lambda: mod.verify_v720_mod151(y720_num, 2, phi_img=1))
    expect_err(mod, "MOD151_SQRT2_RELATION", lambda: mod.verify_v720_mod151(y720_num, 2, sqrt2_img=1))
    expect_err(mod, "MOD151_NOT_UNIT", lambda: mod.verify_v720_mod151(mod.QPhiS2(151), 2))
    expect_err(mod, "MOD151_CHEB_RESIDUE",
               lambda: mod.verify_v720_mod151(y720_num, 2, expected_residues=[0, 0]))

    # verify_angle_enclosure guards
    cos_sq = mod.V720_COS_SQ_NUM * mod.QPhiS2(Fraction(1, 604))
    lo_ok = Fraction(138922784356, 10 ** 10)
    hi_ok = Fraction(138922784357, 10 ** 10)
    expect_err(mod, "ANGLE_RANGE", lambda: mod.verify_angle_enclosure(cos_sq, Fraction(0), hi_ok))
    expect_err(mod, "ANGLE_RANGE", lambda: mod.verify_angle_enclosure(cos_sq, hi_ok, lo_ok))
    expect_err(mod, "ANGLE_RANGE", lambda: mod.verify_angle_enclosure(cos_sq, lo_ok, Fraction(45)))
    expect_err(mod, "ANGLE_PI_BOUNDS",
               lambda: mod.verify_angle_enclosure(cos_sq, lo_ok, hi_ok, pi_bounds=(Fraction(3), Fraction(4))))
    expect_err(mod, "ANGLE_ENCLOSURE_UPPER",
               lambda: mod.verify_angle_enclosure(cos_sq, Fraction(13), Fraction(138922784355, 10 ** 10)))
    expect_err(mod, "ANGLE_ENCLOSURE_LOWER",
               lambda: mod.verify_angle_enclosure(cos_sq, Fraction(138922784357, 10 ** 10), Fraction(14)))

    # verify_v720_witness_and_cone guards
    l120 = [tuple(2 * mod.QPhiS2(x) for x in mod.zvec_to_qphi(v)) for v in v120]
    l600 = [tuple(mod.SQRT2 * mod.QPhiS2(x) for x in mod.zvec_to_qphi(v)) for v in v600]
    expect_err(mod, "C_W1_TIGHT",
               lambda: mod.verify_v720_witness_and_cone(roots_s2, rays_s2, rays_s2[0], l120, l600, mod.V720_COS_SQ_NUM))
    expect_err(mod, "C_W1_NEAREST",
               lambda: mod.verify_v720_witness_and_cone(roots_s2, rays_s2, w1,
                                                        [mod.scale_vec(mod.QPhiS2(10), rays_s2[0])], [], mod.V720_COS_SQ_NUM))
    expect_err(mod, "C_CONE_SAMPLE_CENTERS",
               lambda: mod.verify_v720_witness_and_cone(roots_s2, rays_s2, w1, l120, l600, mod.V720_COS_SQ_NUM,
                                                        expected_centers={0}))
    expect_err(mod, "C_Y720_QUARTIC",
               lambda: mod.verify_v720_witness_and_cone(roots_s2, rays_s2, w1, l120, l600, mod.V720_COS_SQ_NUM,
                                                        quartic=[1]))


def test_audits(mod, vpath: str) -> None:
    # audit_self_exact_q & audit_source_text negative controls
    src = Path(vpath).read_text(encoding="utf-8")
    check(mod.audit_self_exact_q(Path(vpath)) > 0, "self audit positive")
    expect_err(mod, "SELF_FORBIDDEN_IMPORT", lambda: mod.audit_source_text("import math\n"))
    expect_err(mod, "SELF_FORBIDDEN_IMPORT", lambda: mod.audit_source_text("from math import sqrt\n"))
    expect_err(mod, "SELF_FLOAT_LITERAL", lambda: mod.audit_source_text("x = 1." + "5\n"))
    expect_err(mod, "SELF_TRUE_DIVISION", lambda: mod.audit_source_text("x = 1 " + "/ 2\n"))
    expect_err(mod, "SELF_BARE_ASSERT", lambda: mod.audit_source_text("ass" + "ert True\n"))
    expect_err(mod, "SELF_FLOAT_NAME", lambda: mod.audit_source_text("x = sq" + "rt(2)\n"))
    expect_err(mod, "SELF_SCRATCH_MARKER", lambda: mod.audit_source_text("# " + "Wa" + "it: todo\n"))

    # strip_lean_comments & lean_exported_theorems & parse_axiom_output errors
    cleaned = mod.strip_lean_comments('theorem x : /- a /- b -/\n -/ "str\\"q" -- cmt\n True := trivial\n')
    check("theorem x" in cleaned and "cmt" not in cleaned and "b" not in cleaned, "strip comments")
    check(
        mod.lean_exported_theorems(
            "namespace LatticeIsotropy\nprivate theorem h : True := trivial\n"
            "protected theorem p : True := trivial\nlemma l : True := trivial\nend LatticeIsotropy\n"
        ) == ["p", "l"],
        "protected theorem and lemma exported",
    )
    expect_err(mod, "LEAN_UNTERMINATED_STRING", lambda: mod.strip_lean_comments('"unclosed'))
    expect_err(mod, "LEAN_UNTERMINATED_COMMENT", lambda: mod.strip_lean_comments("/- unclosed"))
    expect_err(mod, "LEAN_UNBALANCED_END", lambda: mod.lean_exported_theorems("end Stray\n"))
    expect_err(mod, "LEAN_THEOREM_OUTSIDE_ROOT", lambda: mod.lean_exported_theorems("theorem top : True := trivial\n"))
    expect_err(mod, "LEAN_AXIOM_OUTPUT_ROOT",
               lambda: mod.parse_axiom_output("'Other.t1' does not depend on any axioms\n"))

    # audit_lean_project comprehensive temp-dir tests
    with tempfile.TemporaryDirectory() as tmp:
        root_dir = Path(tmp)

        def write_tree(tc="leanprover/lean4:v4.36.0",
                       manifest=None,
                       lakefile='name = "LatticeIsotropy"\nversion = "0.1.0"\n',
                       spdx="-- SPDX-License-Identifier: MIT\n",
                       zphi_body="namespace LatticeIsotropy\ntheorem t1 : True := trivial\nend LatticeIsotropy\n",
                       ax_body="#print axioms t1\n"):
            mod_dir = root_dir.joinpath("LatticeIsotropy")
            mod_dir.mkdir(exist_ok=True)
            root_dir.joinpath("lean-toolchain").write_text(tc + "\n", encoding="utf-8")
            if manifest is None:
                manifest = {"version": 7, "packagesDir": ".lake/packages", "packages": []}
            root_dir.joinpath("lake-manifest.json").write_text(json.dumps(manifest), encoding="utf-8")
            root_dir.joinpath("lakefile.toml").write_text(lakefile, encoding="utf-8")
            root_dir.joinpath("LatticeIsotropy.lean").write_text(spdx + "import LatticeIsotropy.ZPhi\n", encoding="utf-8")
            for name in mod.LEAN_MODULES:
                body = zphi_body if name == "ZPhi" else "namespace LatticeIsotropy\nend LatticeIsotropy\n"
                mod_dir.joinpath(f"{name}.lean").write_text(spdx + body, encoding="utf-8")
            root_dir.joinpath("VerifyAxioms.lean").write_text(
                spdx + "import LatticeIsotropy\nopen LatticeIsotropy\n" + ax_body, encoding="utf-8"
            )

        write_tree(tc="leanprover/lean4:v4.0.0")
        expect_err(mod, "LEAN_TOOLCHAIN", lambda: mod.audit_lean_project(root_dir, live_lean=False))
        write_tree(manifest={"packages": [{"name": "mathlib"}]})
        expect_err(mod, "LEAN_MANIFEST_PACKAGES", lambda: mod.audit_lean_project(root_dir, live_lean=False))
        write_tree(lakefile='name = "LatticeIsotropy"\nrequire mathlib\n')
        expect_err(mod, "LEAN_LAKEFILE_REQUIRE", lambda: mod.audit_lean_project(root_dir, live_lean=False))
        write_tree(lakefile='name = "Other"\n')
        expect_err(mod, "LEAN_LAKEFILE_NAME", lambda: mod.audit_lean_project(root_dir, live_lean=False))

        write_tree()
        extra_mod = root_dir.joinpath("LatticeIsotropy", "Extra.lean")
        extra_mod.write_text("-- SPDX-License-Identifier: MIT\n", encoding="utf-8")
        expect_err(mod, "LEAN_MODULE_SET", lambda: mod.audit_lean_project(root_dir, live_lean=False))
        extra_mod.unlink()

        write_tree(spdx="-- no license header\n")
        expect_err(mod, "LEAN_SPDX_MISSING", lambda: mod.audit_lean_project(root_dir, live_lean=False))
        write_tree(zphi_body="namespace LatticeIsotropy\ntheorem t1 : True := sor" + "ry\nend LatticeIsotropy\n")
        expect_err(mod, "LEAN_FORBIDDEN_TOKEN", lambda: mod.audit_lean_project(root_dir, live_lean=False))
        write_tree(zphi_body="namespace LatticeIsotropy\ntheorem t1 : True := Lean." + "ofReduceBool\nend LatticeIsotropy\n")
        expect_err(mod, "LEAN_FORBIDDEN_TOKEN", lambda: mod.audit_lean_project(root_dir, live_lean=False))
        write_tree(zphi_body="namespace LatticeIsotropy\ntheorem t1 : True := trivial\ntheorem t1 : True := trivial\nend LatticeIsotropy\n")
        expect_err(mod, "LEAN_DUPLICATE_THEOREM", lambda: mod.audit_lean_project(root_dir, live_lean=False))
        write_tree(ax_body="#print axioms t1\n#print axioms t1\n")
        expect_err(mod, "AXIOMS_DUPLICATE_PRINT", lambda: mod.audit_lean_project(root_dir, live_lean=False))
        write_tree(ax_body="#print axioms t2\n")
        expect_err(mod, "AXIOMS_SET_MISMATCH", lambda: mod.audit_lean_project(root_dir, live_lean=False))

        write_tree()

        def mk_runner(rc=0, out="'LatticeIsotropy.t1' does not depend on any axioms\n"):
            return lambda cmd, cwd: (rc, out)

        expect_err(mod, "LEAN_VERIFY_RC", lambda: mod.audit_lean_project(root_dir, True, mk_runner(rc=1, out="bad")))
        expect_err(mod, "LEAN_VERIFY_DIAGNOSTIC",
                   lambda: mod.audit_lean_project(root_dir, True, mk_runner(out="warning: x\n")))
        expect_err(mod, "LEAN_AXIOM_OUTPUT_MISMATCH",
                   lambda: mod.audit_lean_project(root_dir, True,
                                                  mk_runner(out="'LatticeIsotropy.t2' does not depend on any axioms\n")))
        expect_err(mod, "LEAN_AXIOM_FORBIDDEN",
                   lambda: mod.audit_lean_project(root_dir, True,
                                                  mk_runner(out="'LatticeIsotropy.t1' depends on axioms: [propext, Classical.choice]\n")))

        ok = mod.audit_lean_project(root_dir, True,
                                    mk_runner(out="'LatticeIsotropy.t1' depends on axioms: [propext, Quot.sound]\n"))
        check(ok["theorems"] == 1 and ok["breakdown"] == {"[propext, Quot.sound]": 1}, "mock live audit pass")


def test_self_hygiene() -> None:
    here = os.path.abspath(__file__)
    with open(here, "r", encoding="utf-8", newline="") as fh:
        src = fh.read()
    check("\r" not in src, "CR forbidden")
    tree = ast.parse(src, filename=here)
    for node in ast.walk(tree):
        check(not isinstance(node, ast.Assert), f"bare assert at line {getattr(node, 'lineno', 0)}")
        check(not (isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex")),
              f"float literal at line {getattr(node, 'lineno', 0)}")
        check(not isinstance(node, ast.Div), f"true division at line {getattr(node, 'lineno', 0)}")


def main() -> int:
    test_self_hygiene()
    mod, vpath = load_verifier()
    check(mod.main(["--static-lean"]) == 0, "production static main pass")
    test_core_and_obstructions(mod)
    test_part_a(mod)
    test_part_b(mod)
    test_part_c(mod)
    test_audits(mod, vpath)
    return 0


if __name__ == "__main__":
    sys.exit(main())
