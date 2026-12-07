#!/usr/bin/env python3
"""
R1-R5 Mutation-Killing Verification Suite for `coordinate_free_obstruction_lens.py`.

Exercises all exact algebraic identities, zero-numerology invariance laws, boundary cases,
and fail-closed input validators targeting 100.0% kill rate via `aletheia mutate`.
Zero bare `assert`s; R4-clean under `-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`.
"""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys
from typing import Any, Callable

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import coordinate_free_obstruction_lens as lens  # noqa: E402


def require_cond(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"TEST_FAILED: {msg}")


def expect_raises(
    exc_cls: type[BaseException],
    fn: Callable[[], Any],
    label: str,
    match: str | None = None,
) -> None:
    try:
        fn()
    except exc_cls as exc:
        if match is not None and match not in str(exc):
            raise RuntimeError(f"UNEXPECTED_MSG ({label}): {exc!r} missing {match!r}")
        return
    raise RuntimeError(f"EXPECTED_{exc_cls.__name__}_NOT_RAISED: {label}")


def run_all_tests() -> int:
    groups = 0

    # 1. Exact Schur-complement / parallel-sum commutator + validators
    expect_raises(ValueError, lambda: lens.schur_harmonic_gap_direct([]), "empty pairs")
    expect_raises(ValueError, lambda: lens.schur_harmonic_gap_direct([(1.0, 2.0)]), "float pair rejected")  # type: ignore[list-item]
    expect_raises(ValueError, lambda: lens.schur_harmonic_gap_direct([(Fraction(-1), Fraction(2))]), "neg x rejected")
    expect_raises(ValueError, lambda: lens.schur_harmonic_gap_direct([(Fraction(0), Fraction(0))]), "zero sum rejected")
    expect_raises(ValueError, lambda: lens.schur_harmonic_gap_determinant([]), "empty pairs det")

    p_r1 = [(Fraction(2), Fraction(4)), (Fraction(3), Fraction(6))]
    r1 = lens.schur_harmonic_gap_direct(p_r1)
    require_cond(r1["gap"] == Fraction(0) and r1["rho_schur"] == Fraction(0), "rank-1 zero gap")
    require_cond(lens.schur_harmonic_gap_determinant(p_r1) == Fraction(0), "rank-1 det oracle zero")

    p_r2 = [(Fraction(2), Fraction(1)), (Fraction(1), Fraction(3))]
    r2 = lens.schur_harmonic_gap_direct(p_r2)
    g2 = lens.schur_harmonic_gap_determinant(p_r2)
    require_cond(r2["gap"] == g2 and r2["gap"] > 0, "rank-2 exact oracle parity")

    # Zero-y edge case (h_macro == 0 -> rho_schur == 0 without ZeroDivisionError)
    p_z = [(Fraction(3), Fraction(0)), (Fraction(5), Fraction(0))]
    rz = lens.schur_harmonic_gap_direct(p_z)
    require_cond(rz["h_macro"] == Fraction(0) and rz["rho_schur"] == Fraction(0), "degenerate zero-y")
    groups += 1

    # 2. Exact Hodge-1 cohomology decomposition + linear solver + K_3 oracle
    expect_raises(ValueError, lambda: lens._solve_exact_linear([[Fraction(0), Fraction(0)], [Fraction(0), Fraction(1)]], [Fraction(1), Fraction(1)]), "singular matrix")
    sol = lens._solve_exact_linear([[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]], [Fraction(3), Fraction(5)])
    require_cond(sol == [Fraction(5), Fraction(3)], "pivot swap exact")

    expect_raises(ValueError, lambda: lens.exact_hodge1_decomposition(1, [(0, 1)], [Fraction(1)]), "n_verts < 2", match="n_verts")
    expect_raises(ValueError, lambda: lens.exact_hodge1_decomposition(2.0, [(0, 1)], [Fraction(1)]), "n_verts float", match="n_verts")  # type: ignore[arg-type]
    expect_raises(ValueError, lambda: lens.exact_hodge1_decomposition(True, [(0, 1)], [Fraction(1)]), "n_verts bool", match="n_verts")  # type: ignore[arg-type]
    expect_raises(ValueError, lambda: lens.exact_hodge1_decomposition(2, [], []), "empty edges")
    expect_raises(ValueError, lambda: lens.exact_hodge1_decomposition(2, [(0, 1)], [Fraction(1), Fraction(2)]), "len mismatch")
    expect_raises(ValueError, lambda: lens.exact_hodge1_decomposition(2, [(0, 0)], [Fraction(1)]), "self-loop rejected")
    expect_raises(ValueError, lambda: lens.exact_hodge1_decomposition(2, [(0, 2)], [Fraction(1)]), "oob endpoint rejected")
    expect_raises(ValueError, lambda: lens.exact_hodge1_decomposition(2, [(0, 1)], [1.0]), "float weight rejected")  # type: ignore[list-item]
    expect_raises(ValueError, lambda: lens.k3_cycle_curl_oracle(1.0, Fraction(0), Fraction(0)), "k3 float rejected")  # type: ignore[arg-type]

    # Pure Condorcet cycle -> kappa_h1 == 1; pure transitive gradient -> kappa_h1 == 0; zero weights -> 0
    cyc = lens.exact_hodge1_decomposition(3, [(0, 1), (1, 2), (2, 0)], [Fraction(1), Fraction(1), Fraction(1)])
    require_cond(cyc["kappa_h1"] == "1" and cyc["orthogonality_dot"] == "0" and cyc["max_abs_curl_div"] == "0", "pure cycle")
    require_cond(lens.k3_cycle_curl_oracle(Fraction(1), Fraction(1), Fraction(1)) == Fraction(1), "k3 pure cycle")
    tr = lens.exact_hodge1_decomposition(3, [(0, 1), (1, 2), (2, 0)], [Fraction(1), Fraction(2), Fraction(-3)])
    require_cond(tr["kappa_h1"] == "0" and tr["pythagorean_residual"] == "0", "pure gradient")
    zero_w = lens.exact_hodge1_decomposition(2, [(0, 1)], [Fraction(0)])
    require_cond(zero_w["kappa_h1"] == "0", "zero cochain")
    require_cond(lens.k3_cycle_curl_oracle(Fraction(0), Fraction(0), Fraction(0)) == Fraction(0), "k3 zero")

    # Disconnected graph (2 components of 2 vertices each)
    disc = lens.exact_hodge1_decomposition(4, [(0, 1), (2, 3)], [Fraction(3), Fraction(-2)])
    require_cond(disc["kappa_h1"] == "0" and disc["orthogonality_dot"] == "0", "disconnected tree pure grad")
    groups += 1

    # 3. Sheaf gluing, homomorphism equivariance, & live repo verification (when repos present)
    expect_raises(ValueError, lambda: lens.exact_sheaf_gluing_gap({}, {"A": {}}), "empty facets")
    expect_raises(ValueError, lambda: lens.exact_sheaf_gluing_gap({"q": 2}, {}), "empty models")
    sg_full = lens.exact_sheaf_gluing_gap({"q": 2}, {"A": {"q": {0, 1}}, "B": {"q": {0}}})
    require_cond(sg_full["gluing_gap"] == "0", "already complete => 0 gap")
    sg_split = lens.exact_sheaf_gluing_gap({"q": 2}, {"A": {"q": {0}}, "B": {"q": {1}}})
    require_cond(sg_split["gluing_gap"] == "1", "split facets => gap 1")

    heq = lens.audit_homomorphism_equivariance()
    require_cond(all(heq.values()), "all homomorphism equivariances pass")

    if (lens.REPOS_ROOT / "zai-rpc-bench").is_dir():
        rep = lens.run_all()
        require_cond(rep["rpc_bench"]["schur_commutator_live"]["all_two_oracle_exact_match"] is True, "live RPC Schur match")
        require_cond(rep["rpc_bench"]["schur_commutator_live"]["scale_swap_perm_invariance_pass"] is True, "live RPC Schur inv")
        require_cond(rep["rpc_bench"]["hodge1_curl_live"]["decomposition"]["kappa_h1"] == "1/3", "live RPC Hodge 1/3")
        require_cond(rep["rpc_bench"]["hodge1_curl_live"]["two_oracle_exact_match"] is True, "live RPC Hodge match")
        require_cond(rep["rpc_bench"]["hodge1_curl_live"]["perm_flip_scale_invariance_pass"] is True, "live RPC Hodge inv")
        require_cond(rep["rpc_bench"]["r01_dead_code_denominator_shrinkage"]["dead_branch_verified_in_eval_py"] is True, "live RPC R-01")
        require_cond(rep["elephantbench"]["base_fiber_observer_invariance_pass"] is True, "live EB sheaf inv")
    groups += 1

    return groups


if __name__ == "__main__":
    n = run_all_tests()
    print(f"ROUND3_COORD_FREE_LENS_R5_OK: {n}/3 test groups passed")
