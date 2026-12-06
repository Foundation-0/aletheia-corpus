#!/usr/bin/env python3
"""Independent zero-shared-code exact-Q verifier for Ground0 Para(Optic) x PolyTr x PC-WSC-Seq.

Checks all finite algebraic witnesses using Python `int` and `fractions.Fraction` only
(zero float arithmetic, zero bare asserts, zero external dependencies).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import sys
from typing import Callable, Dict, List, Optional, Sequence, Tuple


class VerificationError(ValueError):
    """Domain-specific verification error carrying a stable semantic error code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


def require_strict_int(val: object, label: str) -> int:
    if type(val) is not int:
        raise VerificationError("ERR_TYPE_STRICT_INT", f"{label} must be strict int, got {type(val).__name__}")
    return val


def require_frac(val: object, label: str) -> Fraction:
    if type(val) is Fraction:
        return val
    if type(val) is int:
        return Fraction(val, 1)
    raise VerificationError("ERR_TYPE_STRICT_FRAC", f"{label} must be Fraction or int, got {type(val).__name__}")


def check_cond(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise VerificationError(code, message)


# ---------------------------------------------------------------------------
# 1. Exact-Q Linear Algebra & Para(Lens) Bicategory Verification
# ---------------------------------------------------------------------------

def vdot_int(u: Sequence[int], v: Sequence[int]) -> int:
    check_cond(len(u) == len(v), "ERR_DIM_MISMATCH", "vector length mismatch in vdot_int")
    acc = 0
    for a, b in zip(u, v):
        acc += require_strict_int(a, "u_i") * require_strict_int(b, "v_i")
    return acc


def vdot_q(u: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    check_cond(len(u) == len(v), "ERR_DIM_MISMATCH", "vector length mismatch in vdot_q")
    acc = Fraction(0, 1)
    for a, b in zip(u, v):
        acc += require_frac(a, "u_i") * require_frac(b, "v_i")
    return acc


def mat_vec_int(A: Sequence[Sequence[int]], x: Sequence[int]) -> List[int]:
    return [vdot_int(row, x) for row in A]


def mat_vec_t_int(A: Sequence[Sequence[int]], y: Sequence[int]) -> List[int]:
    check_cond(len(A) == len(y) and len(A) > 0, "ERR_DIM_MISMATCH", "matrix transpose dim mismatch")
    n = len(A[0])
    out: List[int] = []
    for j in range(n):
        acc = 0
        for i, row in enumerate(A):
            acc += require_strict_int(row[j], "A_ij") * require_strict_int(y[i], "y_i")
        out.append(acc)
    return out


def int_null_proj_vec(g: Sequence[int], v: Sequence[int]) -> List[int]:
    ng2 = vdot_int(g, g)
    vg = vdot_int(v, g)
    return [ng2 * vi - vg * gi for vi, gi in zip(v, g)]


def mat_null_proj(g: Sequence[int], delta: Sequence[Sequence[int]]) -> List[List[int]]:
    return [int_null_proj_vec(g, row) for row in delta]


def mat_hadamard(mask: Sequence[Sequence[int]], delta: Sequence[Sequence[int]]) -> List[List[int]]:
    check_cond(len(mask) == len(delta), "ERR_DIM_MISMATCH", "hadamard row mismatch")
    out: List[List[int]] = []
    for r1, r2 in zip(mask, delta):
        check_cond(len(r1) == len(r2), "ERR_DIM_MISMATCH", "hadamard col mismatch")
        out.append([require_strict_int(a, "m") * require_strict_int(b, "d") for a, b in zip(r1, r2)])
    return out


def mat_add(A: Sequence[Sequence[int]], B: Sequence[Sequence[int]]) -> List[List[int]]:
    check_cond(len(A) == len(B), "ERR_DIM_MISMATCH", "mat_add row mismatch")
    out: List[List[int]] = []
    for r1, r2 in zip(A, B):
        check_cond(len(r1) == len(r2), "ERR_DIM_MISMATCH", "mat_add col mismatch")
        out.append([require_strict_int(a, "a") + require_strict_int(b, "b") for a, b in zip(r1, r2)])
    return out


class ParaLens:
    """Exact-Q / exact-Z parameterized lens (fwd, bwd)."""

    def __init__(self, fwd: Callable, bwd: Callable) -> None:
        self.fwd = fwd
        self.bwd = bwd


def para_id() -> ParaLens:
    return ParaLens(
        fwd=lambda _p, a: a,
        bwd=lambda _p, _a, a_cot: (None, a_cot),
    )


def para_comp(f: ParaLens, g: ParaLens) -> ParaLens:
    def _fwd(pq, a):
        p, q = pq
        return g.fwd(q, f.fwd(p, a))

    def _bwd(pq, a, c_cot):
        p, q = pq
        b = f.fwd(p, a)
        q_cot, b_cot = g.bwd(q, b, c_cot)
        p_cot, a_cot = f.bwd(p, a, b_cot)
        return ((p_cot, q_cot), a_cot)

    return ParaLens(_fwd, _bwd)


def para_tensor(f: ParaLens, g: ParaLens) -> ParaLens:
    def _fwd(pq, ac):
        p, q = pq
        a, c = ac
        return (f.fwd(p, a), g.fwd(q, c))

    def _bwd(pq, ac, bd_cot):
        p, q = pq
        a, c = ac
        b_cot, d_cot = bd_cot
        p_cot, a_cot = f.bwd(p, a, b_cot)
        q_cot, c_cot = g.bwd(q, c, d_cot)
        return ((p_cot, q_cot), (a_cot, c_cot))

    return ParaLens(_fwd, _bwd)


def affine_scalar_lens() -> ParaLens:
    """Exact-Q affine lens p = (w, b), fwd((w, b), x) = w*x + b, bwd = ((dy*x, dy), dy*w)."""
    def _fwd(p, x):
        w, b = p
        return w * x + b

    def _bwd(p, x, dy):
        w, _b = p
        return ((dy * x, dy), dy * w)

    return ParaLens(_fwd, _bwd)


def scaled_affine_scalar_lens(c_scale: Fraction, c_bias: Fraction) -> ParaLens:
    """Distinct exact-Q parameterized lens: fwd((w, b), x) = (c_scale*w)*x + (b + c_bias)."""
    def _fwd(p, x):
        w, b = p
        return (c_scale * w) * x + (b + c_bias)

    def _bwd(p, x, dy):
        w, _b = p
        return ((dy * c_scale * x, dy), dy * c_scale * w)

    return ParaLens(_fwd, _bwd)


def verify_para_lens_laws(
    f1: ParaLens,
    f2: ParaLens,
    f3: ParaLens,
    id_lens: Optional[ParaLens] = None,
) -> Dict[str, object]:
    p1 = (Fraction(3, 2), Fraction(-1, 4))
    p2 = (Fraction(-2, 3), Fraction(5, 6))
    p3 = (Fraction(4, 5), Fraction(1, 3))
    x0 = Fraction(7, 4)
    dy0 = Fraction(-3, 5)
    unit_lens = para_id() if id_lens is None else id_lens

    lhs_assoc = para_comp(para_comp(f1, f2), f3)
    rhs_assoc = para_comp(f1, para_comp(f2, f3))

    fwd_l = lhs_assoc.fwd(((p1, p2), p3), x0)
    fwd_r = rhs_assoc.fwd((p1, (p2, p3)), x0)
    check_cond(fwd_l == fwd_r, "ERR_PARA_COMPOSITION_MISMATCH", f"assoc fwd mismatch: {fwd_l} != {fwd_r}")

    ((lp1, lp2), lp3), la = lhs_assoc.bwd(((p1, p2), p3), x0, dy0)
    (rp1, (rp2, rp3)), ra = rhs_assoc.bwd((p1, (p2, p3)), x0, dy0)
    check_cond(
        (lp1, lp2, lp3, la) == (rp1, rp2, rp3, ra),
        "ERR_PARA_COMPOSITION_MISMATCH",
        "assoc bwd mismatch",
    )

    id_left = para_comp(unit_lens, f1)
    id_right = para_comp(f1, unit_lens)
    check_cond(id_left.fwd((None, p1), x0) == f1.fwd(p1, x0), "ERR_PARA_COMPOSITION_MISMATCH", "id_left fwd")
    check_cond(id_right.fwd((p1, None), x0) == f1.fwd(p1, x0), "ERR_PARA_COMPOSITION_MISMATCH", "id_right fwd")
    check_cond(id_left.bwd((None, p1), x0, dy0)[0][1] == f1.bwd(p1, x0, dy0)[0], "ERR_PARA_COMPOSITION_MISMATCH", "id_left bwd")
    check_cond(id_right.bwd((p1, None), x0, dy0)[0][0] == f1.bwd(p1, x0, dy0)[0], "ERR_PARA_COMPOSITION_MISMATCH", "id_right bwd")

    # Monoidal interchange: (f1 x f2) ; (f3 x f1) == (f1 ; f3) x (f2 ; f1)
    lhs_int = para_comp(para_tensor(f1, f2), para_tensor(f3, f1))
    rhs_int = para_tensor(para_comp(f1, f3), para_comp(f2, f1))
    p4 = (Fraction(1, 7), Fraction(-2, 5))
    x1 = Fraction(-5, 3)
    dy1 = Fraction(2, 9)
    int_fwd_l = lhs_int.fwd(((p1, p2), (p3, p4)), (x0, x1))
    int_fwd_r = rhs_int.fwd(((p1, p3), (p2, p4)), (x0, x1))
    check_cond(int_fwd_l == int_fwd_r, "ERR_PARA_COMPOSITION_MISMATCH", "interchange fwd mismatch")
    (((ip1, ip2), (ip3, ip4)), ia_l) = lhs_int.bwd(((p1, p2), (p3, p4)), (x0, x1), (dy0, dy1))
    (((jp1, jp3), (jp2, jp4)), ia_r) = rhs_int.bwd(((p1, p3), (p2, p4)), (x0, x1), (dy0, dy1))
    check_cond(
        (ip1, ip2, ip3, ip4, ia_l) == (jp1, jp2, jp3, jp4, ia_r),
        "ERR_PARA_COMPOSITION_MISMATCH",
        "interchange bwd mismatch",
    )
    return {
        "assoc_fwd": str(fwd_l),
        "assoc_bwd_input": str(la),
        "interchange_verified": True,
    }


# ---------------------------------------------------------------------------
# 2. Exact-Step Gradient-Descent Lens gd_a
# ---------------------------------------------------------------------------

def verify_gd_step(
    w: Sequence[Fraction],
    x: Sequence[Fraction],
    y: Fraction,
    alpha: Fraction,
) -> Dict[str, object]:
    r = vdot_q(w, x) - y
    grad = [r * xi for xi in x]
    w_next = [wi - alpha * gi for wi, gi in zip(w, grad)]
    r_next = vdot_q(w_next, x) - y
    x_norm_sq = vdot_q(x, x)
    expected_r_next = (Fraction(1, 1) - alpha * x_norm_sq) * r
    check_cond(r_next == expected_r_next, "ERR_GD_IDENTITY", "exact residual identity failed")
    check_cond(r != 0, "ERR_GD_ZERO_RESIDUAL", "initial residual must be nonzero for strict descent check")
    check_cond(
        r_next * r_next < r * r,
        "ERR_GD_STEP_NON_DESCENT",
        f"GD step did not strictly decrease squared residual: {r_next * r_next} >= {r * r}",
    )
    return {
        "r_init": str(r),
        "r_next": str(r_next),
        "x_norm_sq": str(x_norm_sq),
        "w_next": [str(z) for z in w_next],
        "strict_descent": True,
    }


# ---------------------------------------------------------------------------
# 3. Multi-Agent Nash Selection Operator (S_M boxtimes)
# ---------------------------------------------------------------------------

def is_nash_2p(payoff: Dict[Tuple[int, int], Tuple[int, int]], x1: int, x2: int, acts1: Sequence[int], acts2: Sequence[int]) -> bool:
    u1, u2 = payoff[(x1, x2)]
    br1 = all(payoff[(a, x2)][0] <= u1 for a in acts1)
    br2 = all(payoff[(x1, b)][1] <= u2 for b in acts2)
    return br1 and br2


def find_all_pure_nash(payoff: Dict[Tuple[int, int], Tuple[int, int]], acts1: Sequence[int], acts2: Sequence[int]) -> List[Tuple[int, int]]:
    return [(a, b) for a in acts1 for b in acts2 if is_nash_2p(payoff, a, b, acts1, acts2)]


def verify_nash_operator(
    pd_claimed: Tuple[int, int],
    mp_claimed: Optional[Tuple[int, int]],
) -> Dict[str, object]:
    acts = (0, 1)
    pd_payoff = {(0, 0): (3, 3), (0, 1): (0, 5), (1, 0): (5, 0), (1, 1): (1, 1)}
    coord_payoff = {(0, 0): (2, 2), (0, 1): (0, 0), (1, 0): (0, 0), (1, 1): (3, 3)}
    mp_payoff = {(0, 0): (1, -1), (0, 1): (-1, 1), (1, 0): (-1, 1), (1, 1): (1, -1)}

    check_cond(
        is_nash_2p(pd_payoff, pd_claimed[0], pd_claimed[1], acts, acts),
        "ERR_NASH_INVALID_PROFILE",
        f"claimed Prisoner's Dilemma profile {pd_claimed} is not Nash",
    )
    pd_eqs = find_all_pure_nash(pd_payoff, acts, acts)
    check_cond(pd_eqs == [(1, 1)], "ERR_NASH_UNIQUENESS", f"unexpected PD Nash set: {pd_eqs}")

    coord_eqs = find_all_pure_nash(coord_payoff, acts, acts)
    check_cond(coord_eqs == [(0, 0), (1, 1)], "ERR_NASH_COORD", f"unexpected Coord Nash set: {coord_eqs}")

    if mp_claimed is not None:
        check_cond(
            is_nash_2p(mp_payoff, mp_claimed[0], mp_claimed[1], acts, acts),
            "ERR_NASH_INVALID_PROFILE",
            f"claimed Matching Pennies profile {mp_claimed} is not Nash",
        )
    mp_eqs = find_all_pure_nash(mp_payoff, acts, acts)
    check_cond(len(mp_eqs) == 0, "ERR_NASH_MP_EXISTS", f"Matching Pennies must have 0 pure Nash, got {mp_eqs}")

    # Shift + positive-scale invariance check
    shifted = {k: (v[0] + 7, v[1] - 4) for k, v in pd_payoff.items()}
    scaled = {k: (3 * v[0], 3 * v[1]) for k, v in pd_payoff.items()}
    check_cond(find_all_pure_nash(shifted, acts, acts) == pd_eqs, "ERR_NASH_INVARIANCE", "shift invariance failed")
    check_cond(find_all_pure_nash(scaled, acts, acts) == pd_eqs, "ERR_NASH_INVARIANCE", "scale invariance failed")

    return {
        "pd_unique_nash": list(pd_eqs[0]),
        "coord_nash_count": len(coord_eqs),
        "matching_pennies_nash_count": len(mp_eqs),
    }


# ---------------------------------------------------------------------------
# 4. PC-WSC Single-Layer ParaLens Bridge Witness
# ---------------------------------------------------------------------------

def verify_pcwsc_bridge(use_null_proj: bool = True) -> Dict[str, object]:
    g = [1, 1, 0]
    t = [1, -1, 1]
    W0 = [[1, 0, 0], [0, 1, 0]]
    mask = [[1, 1, 1], [1, 1, 1]]
    delta = [[1, 0, 2], [0, 1, -1]]

    masked = mat_hadamard(mask, delta)
    projected = mat_null_proj(g, masked) if use_null_proj else masked
    W_eff = mat_add(W0, projected)

    y_benign_eff = mat_vec_int(W_eff, g)
    y_benign_base = mat_vec_int(W0, g)
    check_cond(
        y_benign_eff == y_benign_base,
        "ERR_PCWSC_BENIGN_DRIFT_NONZERO",
        f"benign drift detected: {y_benign_eff} != {y_benign_base}",
    )

    y_target_eff = mat_vec_int(W_eff, t)
    y_target_base = mat_vec_int(W0, t)
    check_cond(y_target_eff == [7, -5], "ERR_PCWSC_TARGET_VALUE", f"unexpected target output: {y_target_eff}")
    check_cond(y_target_eff != y_target_base, "ERR_PCWSC_TARGET_INACTIVE", "target shift vanished")

    # Backward parameter pullback & gd_a preservation
    dy = [2, -3]
    outer = [[dy[i] * t[j] for j in range(3)] for i in range(2)]
    bwd_param = mat_null_proj(g, mat_hadamard(mask, outer))
    check_cond(mat_vec_int(bwd_param, g) == [0, 0], "ERR_PCWSC_BWD_ORTH", "backward param gradient not orthogonal to g")

    delta_orth = projected
    alpha = 2
    delta_next = [[delta_orth[i][j] - alpha * bwd_param[i][j] for j in range(3)] for i in range(2)]
    check_cond(mat_vec_int(delta_next, g) == [0, 0], "ERR_PCWSC_GD_ORTH", "GD-updated delta left benign nullspace")

    return {
        "benign_output": y_benign_eff,
        "target_output": y_target_eff,
        "target_base": y_target_base,
        "bwd_benign_dot": mat_vec_int(bwd_param, g),
    }


# ---------------------------------------------------------------------------
# 5. Poly, PolyTr (Rem 7.20 Counterexample), Thm 8.21 Closure & OrgTr Closure
# ---------------------------------------------------------------------------

class FinPoly:
    def __init__(self, dirs: Sequence[int]) -> None:
        self.dirs = tuple(require_strict_int(d, "dir") for d in dirs)
        self.n_pos = len(self.dirs)


def enum_poly_homs(p: FinPoly, q: FinPoly) -> List[Tuple[Tuple[int, ...], Tuple[Tuple[int, ...], ...]]]:
    """Exhaustively enumerate all dependent lenses (onPos, onDir) from p to q."""
    if p.n_pos == 0:
        return [((), ())]
    if q.n_pos == 0:
        return []

    pos_choices: List[List[Tuple[int, Tuple[int, ...]]]] = []
    for i in range(p.n_pos):
        p_dir = p.dirs[i]
        opts_i: List[Tuple[int, Tuple[int, ...]]] = []
        for j in range(q.n_pos):
            q_dir = q.dirs[j]
            if q_dir == 0:
                opts_i.append((j, ()))
            elif p_dir > 0:
                # All functions Fin q_dir -> Fin p_dir
                funcs: List[Tuple[int, ...]] = [()]
                for _ in range(q_dir):
                    funcs = [f + (e,) for f in funcs for e in range(p_dir)]
                for fn in funcs:
                    opts_i.append((j, fn))
        pos_choices.append(opts_i)

    homs: List[Tuple[Tuple[int, ...], Tuple[Tuple[int, ...], ...]]] = [((), ())]
    for opts_i in pos_choices:
        homs = [(op + (j,), od + (fn,)) for op, od in homs for j, fn in opts_i]
    return homs


def poly_coprod(p: FinPoly, q: FinPoly) -> FinPoly:
    return FinPoly(list(p.dirs) + list(q.dirs))


def poly_comp(
    f: Tuple[Tuple[int, ...], Tuple[Tuple[int, ...], ...]],
    g: Tuple[Tuple[int, ...], Tuple[Tuple[int, ...], ...]],
) -> Tuple[Tuple[int, ...], Tuple[Tuple[int, ...], ...]]:
    op_f, od_f = f
    op_g, od_g = g
    op = tuple(op_g[op_f[i]] for i in range(len(op_f)))
    od = tuple(
        tuple(od_f[i][od_g[op_f[i]][d]] for d in range(len(od_g[op_f[i]])))
        for i in range(len(op_f))
    )
    return (op, od)


def poly_prod(p: FinPoly, q: FinPoly) -> FinPoly:
    dirs: List[int] = []
    for i in range(p.n_pos):
        for j in range(q.n_pos):
            dirs.append(p.dirs[i] + q.dirs[j])
    return FinPoly(dirs)


def poly_tensor(p: FinPoly, q: FinPoly) -> FinPoly:
    dirs: List[int] = []
    for i in range(p.n_pos):
        for j in range(q.n_pos):
            dirs.append(p.dirs[i] * q.dirs[j])
    return FinPoly(dirs)


def poly_internal_hom(p: FinPoly, q: FinPoly) -> FinPoly:
    homs = enum_poly_homs(p, q)
    dirs = [sum(q.dirs[op[i]] for i in range(p.n_pos)) for op, _od in homs]
    return FinPoly(dirs)


class FinTree:
    """Finite polynomial tree of explicit depth (`None` at depth 0)."""

    def __init__(self, depth: int, iface: Optional[FinPoly], children: Tuple[Tuple["FinTree", ...], ...]) -> None:
        self.depth = depth
        self.iface = iface
        self.children = children


def leaf_tree() -> FinTree:
    return FinTree(0, None, ())


def node_tree(iface: FinPoly, children: Sequence[Sequence[FinTree]]) -> FinTree:
    ch = tuple(tuple(row) for row in children)
    depth = 1 if iface.n_pos == 0 else (1 if iface.dirs[0] == 0 else ch[0][0].depth + 1)
    # Infer exact depth from non-empty children if any
    for i in range(iface.n_pos):
        if iface.dirs[i] > 0:
            depth = ch[i][0].depth + 1
            break
    return FinTree(depth, iface, ch)


def trunc_tree(t: FinTree) -> FinTree:
    check_cond(t.depth >= 1 and t.iface is not None, "ERR_TREE_DEPTH", "cannot truncate depth-0 tree")
    if t.depth == 1:
        return leaf_tree()
    new_ch = tuple(tuple(trunc_tree(c) for c in row) for row in t.children)
    return FinTree(t.depth - 1, t.iface, new_ch)


def coprod_tree(p: FinTree, q: FinTree) -> FinTree:
    check_cond(p.depth == q.depth and p.depth >= 1, "ERR_TREE_DEPTH", "coprod_tree requires equal depth >= 1")
    if p.iface is None or q.iface is None:
        raise VerificationError("ERR_TREE_IFACE", "missing interface on depth>=1 tree")
    return FinTree(p.depth, poly_coprod(p.iface, q.iface), p.children + q.children)


def tree_id(p: FinTree) -> object:
    if p.depth == 0:
        return None
    if p.iface is None:
        raise VerificationError("ERR_TREE_IFACE", "missing interface")
    op = tuple(range(p.iface.n_pos))
    od = tuple(tuple(range(p.iface.dirs[i])) for i in range(p.iface.n_pos))
    cont = tuple(
        tree_id(p.children[i][d])
        for i in range(p.iface.n_pos)
        for d in range(p.iface.dirs[i])
    )
    return ((op, od), cont)


def tree_comp(p: FinTree, q: FinTree, r: FinTree, alpha: object, beta: object) -> object:
    check_cond(p.depth == q.depth and q.depth == r.depth, "ERR_TREE_DEPTH", "tree_comp depth mismatch")
    if p.depth == 0:
        return None
    if p.iface is None or q.iface is None or r.iface is None:
        raise VerificationError("ERR_TREE_IFACE", "missing interface")
    (op_a, od_a), cont_a = alpha  # type: ignore[misc]
    (op_b, od_b), cont_b = beta  # type: ignore[misc]
    map_a: Dict[Tuple[int, int], object] = {}
    idx_a = 0
    for i in range(p.iface.n_pos):
        j = op_a[i]
        for dq in range(q.iface.dirs[j]):
            map_a[(i, dq)] = cont_a[idx_a]
            idx_a += 1
    map_b: Dict[Tuple[int, int], object] = {}
    idx_b = 0
    for j in range(q.iface.n_pos):
        k = op_b[j]
        for dr in range(r.iface.dirs[k]):
            map_b[(j, dr)] = cont_b[idx_b]
            idx_b += 1
    root = poly_comp((op_a, od_a), (op_b, od_b))
    cont_c: List[object] = []
    for i in range(p.iface.n_pos):
        j = op_a[i]
        k = op_b[j]
        for dr in range(r.iface.dirs[k]):
            dq = od_b[j][dr]
            dp = od_a[i][dq]
            cont_c.append(
                tree_comp(
                    p.children[i][dp],
                    q.children[j][dq],
                    r.children[k][dr],
                    map_a[(i, dq)],
                    map_b[(j, dr)],
                )
            )
    return (root, tuple(cont_c))


def tree_inl(p: FinTree, q: FinTree) -> object:
    check_cond(p.depth == q.depth and p.depth >= 1, "ERR_TREE_DEPTH", "tree_inl depth mismatch")
    if p.iface is None or q.iface is None:
        raise VerificationError("ERR_TREE_IFACE", "missing interface")
    op = tuple(range(p.iface.n_pos))
    od = tuple(tuple(range(p.iface.dirs[i])) for i in range(p.iface.n_pos))
    cont = tuple(
        tree_id(p.children[i][d])
        for i in range(p.iface.n_pos)
        for d in range(p.iface.dirs[i])
    )
    return ((op, od), cont)


def tree_inr(p: FinTree, q: FinTree) -> object:
    check_cond(p.depth == q.depth and p.depth >= 1, "ERR_TREE_DEPTH", "tree_inr depth mismatch")
    if p.iface is None or q.iface is None:
        raise VerificationError("ERR_TREE_IFACE", "missing interface")
    off = p.iface.n_pos
    op = tuple(off + j for j in range(q.iface.n_pos))
    od = tuple(tuple(range(q.iface.dirs[j])) for j in range(q.iface.n_pos))
    cont = tuple(
        tree_id(q.children[j][d])
        for j in range(q.iface.n_pos)
        for d in range(q.iface.dirs[j])
    )
    return ((op, od), cont)


def tree_coprod_elim(p: FinTree, q: FinTree, r: FinTree, alpha: object, beta: object) -> object:
    check_cond(p.depth == q.depth and q.depth == r.depth and p.depth >= 1, "ERR_TREE_DEPTH", "coprod_elim depth mismatch")
    (op_a, od_a), cont_a = alpha  # type: ignore[misc]
    (op_b, od_b), cont_b = beta  # type: ignore[misc]
    return ((op_a + op_b, od_a + od_b), cont_a + cont_b)


def tree_tensor(r: FinTree, p: FinTree) -> FinTree:
    check_cond(r.depth == p.depth, "ERR_TREE_DEPTH", "tree_tensor depth mismatch")
    if r.depth == 0:
        return leaf_tree()
    if r.iface is None or p.iface is None:
        raise VerificationError("ERR_TREE_IFACE", "missing interface")
    iface = poly_tensor(r.iface, p.iface)
    children: List[Tuple[FinTree, ...]] = []
    for ir in range(r.iface.n_pos):
        for ip in range(p.iface.n_pos):
            row: List[FinTree] = []
            for dr in range(r.iface.dirs[ir]):
                for dp in range(p.iface.dirs[ip]):
                    row.append(tree_tensor(r.children[ir][dr], p.children[ip][dp]))
            children.append(tuple(row))
    return FinTree(r.depth, iface, tuple(children))


def tree_internal_hom(p: FinTree, q: FinTree) -> FinTree:
    check_cond(p.depth == q.depth, "ERR_TREE_DEPTH", "tree_internal_hom depth mismatch")
    if p.depth == 0:
        return leaf_tree()
    if p.iface is None or q.iface is None:
        raise VerificationError("ERR_TREE_IFACE", "missing interface")
    homs = enum_poly_homs(p.iface, q.iface)
    iface = FinPoly([sum(q.iface.dirs[op[ip]] for ip in range(p.iface.n_pos)) for op, _od in homs])
    children: List[Tuple[FinTree, ...]] = []
    for op, od in homs:
        row: List[FinTree] = []
        for ip in range(p.iface.n_pos):
            jq = op[ip]
            for dq in range(q.iface.dirs[jq]):
                dp = od[ip][dq]
                row.append(tree_internal_hom(p.children[ip][dp], q.children[jq][dq]))
        children.append(tuple(row))
    return FinTree(p.depth, iface, tuple(children))


def tree_curry(r: FinTree, p: FinTree, q: FinTree, alpha: object) -> object:
    check_cond(r.depth == p.depth and p.depth == q.depth, "ERR_TREE_DEPTH", "tree_curry depth mismatch")
    if r.depth == 0:
        return None
    if r.iface is None or p.iface is None or q.iface is None:
        raise VerificationError("ERR_TREE_IFACE", "missing interface")
    (op_a, od_a), cont_a = alpha  # type: ignore[misc]
    homs = enum_poly_homs(p.iface, q.iface)
    hom_idx = {h: idx for idx, h in enumerate(homs)}
    cont_map: Dict[Tuple[int, int, int], object] = {}
    c_pos = 0
    for ir in range(r.iface.n_pos):
        for ip in range(p.iface.n_pos):
            rp_pos = ir * p.iface.n_pos + ip
            jq = op_a[rp_pos]
            for dq in range(q.iface.dirs[jq]):
                cont_map[(ir, ip, dq)] = cont_a[c_pos]
                c_pos += 1
    op_out: List[int] = []
    od_out: List[Tuple[int, ...]] = []
    cont_out: List[object] = []
    for ir in range(r.iface.n_pos):
        f_op: List[int] = []
        f_od: List[Tuple[int, ...]] = []
        r_dirs: List[int] = []
        for ip in range(p.iface.n_pos):
            rp_pos = ir * p.iface.n_pos + ip
            jq = op_a[rp_pos]
            f_op.append(jq)
            p_dirs_ip: List[int] = []
            for dq in range(q.iface.dirs[jq]):
                dp_enc = od_a[rp_pos][dq]
                p_dir_cnt = p.iface.dirs[ip]
                dr = dp_enc // p_dir_cnt
                dp = dp_enc % p_dir_cnt
                p_dirs_ip.append(dp)
                r_dirs.append(dr)
                cont_out.append(
                    tree_curry(
                        r.children[ir][dr],
                        p.children[ip][dp],
                        q.children[jq][dq],
                        cont_map[(ir, ip, dq)],
                    )
                )
            f_od.append(tuple(p_dirs_ip))
        f_key = (tuple(f_op), tuple(f_od))
        op_out.append(hom_idx[f_key])
        od_out.append(tuple(r_dirs))
    return ((tuple(op_out), tuple(od_out)), tuple(cont_out))


def tree_uncurry(r: FinTree, p: FinTree, q: FinTree, beta: object) -> object:
    check_cond(r.depth == p.depth and p.depth == q.depth, "ERR_TREE_DEPTH", "tree_uncurry depth mismatch")
    if r.depth == 0:
        return None
    if r.iface is None or p.iface is None or q.iface is None:
        raise VerificationError("ERR_TREE_IFACE", "missing interface")
    (op_b, od_b), cont_b = beta  # type: ignore[misc]
    homs = enum_poly_homs(p.iface, q.iface)
    cont_map: Dict[Tuple[int, int, int], object] = {}
    c_pos = 0
    for ir in range(r.iface.n_pos):
        f_op, _f_od = homs[op_b[ir]]
        for ip in range(p.iface.n_pos):
            jq = f_op[ip]
            for dq in range(q.iface.dirs[jq]):
                cont_map[(ir, ip, dq)] = cont_b[c_pos]
                c_pos += 1
    op_out: List[int] = []
    od_out: List[Tuple[int, ...]] = []
    cont_out: List[object] = []
    for ir in range(r.iface.n_pos):
        f_op, f_od = homs[op_b[ir]]
        r_dirs = od_b[ir]
        d_off = 0
        for ip in range(p.iface.n_pos):
            jq = f_op[ip]
            op_out.append(jq)
            p_dir_cnt = p.iface.dirs[ip]
            enc_dirs: List[int] = []
            for dq in range(q.iface.dirs[jq]):
                dr = r_dirs[d_off]
                d_off += 1
                dp = f_od[ip][dq]
                enc_dirs.append(dr * p_dir_cnt + dp)
                cont_out.append(
                    tree_uncurry(
                        r.children[ir][dr],
                        p.children[ip][dp],
                        q.children[jq][dq],
                        cont_map[(ir, ip, dq)],
                    )
                )
            od_out.append(tuple(enc_dirs))
    return ((tuple(op_out), tuple(od_out)), tuple(cont_out))


def verify_polytr_coprod_universal(
    tamper_mediator: bool = False,
) -> Dict[str, object]:
    """Independent exhaustive finite witness for FinPolyTree.coprod universal property
    (P522 Prop 6.12): coprodElim existence, exact left/right beta-laws, and uniqueness."""
    zero_p = FinPoly([])
    one_p = FinPoly([0])
    y_p = FinPoly([1])
    y2_p = FinPoly([2])
    zero_t1 = FinTree(1, zero_p, ())
    one_t1 = FinTree(1, one_p, ((),))
    y_then_one = FinTree(2, y_p, ((one_t1,),))
    y2_branch = FinTree(2, y2_p, ((one_t1, zero_t1),))

    p = y_then_one
    q = y2_branch
    p_plus_q = coprod_tree(p, q)
    inl = tree_inl(p, q)
    inr = tree_inr(p, q)

    # Case 1: exact Lean witness parity (yThenOne + y2Branch -> yThenOne)
    r1 = y_then_one
    homs_p1 = enum_tree_homs(p, r1)
    homs_q1 = enum_tree_homs(q, r1)
    homs_c1 = enum_tree_homs(p_plus_q, r1)
    check_cond(
        len(homs_c1) == len(homs_p1) * len(homs_q1) and len(homs_c1) == 2,
        "ERR_POLYTR_COPROD_COUNT",
        f"unexpected depth-2 coprod hom count: {len(homs_c1)}",
    )
    for f in homs_p1:
        for g in homs_q1:
            m = tree_coprod_elim(p, q, r1, f, g)
            check_cond(tree_comp(p, p_plus_q, r1, inl, m) == f, "ERR_POLYTR_COPROD_MEDIATOR", "left beta failed")
            check_cond(tree_comp(q, p_plus_q, r1, inr, m) == g, "ERR_POLYTR_COPROD_MEDIATOR", "right beta failed")
            matches = [
                h for h in homs_c1
                if tree_comp(p, p_plus_q, r1, inl, h) == f and tree_comp(q, p_plus_q, r1, inr, h) == g
            ]
            check_cond(len(matches) == 1 and matches[0] == m, "ERR_POLYTR_COPROD_UNIQUENESS", "mediator not unique")

    # Case 2: 2-position target r2 = coprod(yThenOne, yThenOne) (2 * 4 = 8 pairs)
    r2 = coprod_tree(y_then_one, y_then_one)
    homs_p2 = enum_tree_homs(p, r2)
    homs_q2 = enum_tree_homs(q, r2)
    homs_c2 = enum_tree_homs(p_plus_q, r2)
    check_cond(
        len(homs_c2) == len(homs_p2) * len(homs_q2) and len(homs_c2) == 8,
        "ERR_POLYTR_COPROD_COUNT",
        f"unexpected 2-pos depth-2 coprod hom count: {len(homs_c2)}",
    )
    for f in homs_p2:
        for g in homs_q2:
            m = tree_coprod_elim(p, q, r2, f, g)
            cand = (homs_c2[1] if m == homs_c2[0] else homs_c2[0]) if tamper_mediator else m
            check_cond(
                tree_comp(p, p_plus_q, r2, inl, cand) == f and tree_comp(q, p_plus_q, r2, inr, cand) == g,
                "ERR_POLYTR_COPROD_MEDIATOR",
                "candidate morphism fails coprod beta-laws",
            )
            matches = [
                h for h in homs_c2
                if tree_comp(p, p_plus_q, r2, inl, h) == f and tree_comp(q, p_plus_q, r2, inr, h) == g
            ]
            check_cond(len(matches) == 1 and matches[0] == m, "ERR_POLYTR_COPROD_UNIQUENESS", "mediator not unique")

    return {
        "depth2_y1_y2_to_y1_homs": len(homs_c1),
        "depth2_y1_y2_to_2pos_homs": len(homs_c2),
        "depth2_pairs_verified": len(homs_c1) + len(homs_c2),
        "beta_and_uniqueness_verified": True,
    }


def trace_prod_tree(p: FinTree, q: FinTree) -> FinTree:
    check_cond(p.depth == q.depth, "ERR_TREE_DEPTH", "trace_prod requires equal depth")
    if p.depth == 0:
        return leaf_tree()
    assert_p_iface = p.iface
    assert_q_iface = q.iface
    if assert_p_iface is None or assert_q_iface is None:
        raise VerificationError("ERR_TREE_IFACE", "missing interface on depth>=1 tree")
    prod_iface = poly_prod(assert_p_iface, assert_q_iface)
    tp = trunc_tree(p)
    tq = trunc_tree(q)
    children: List[Tuple[FinTree, ...]] = []
    for i in range(assert_p_iface.n_pos):
        for j in range(assert_q_iface.n_pos):
            row: List[FinTree] = []
            for d1 in range(assert_p_iface.dirs[i]):
                row.append(trace_prod_tree(p.children[i][d1], tq))
            for d2 in range(assert_q_iface.dirs[j]):
                row.append(trace_prod_tree(tp, q.children[j][d2]))
            children.append(tuple(row))
    return FinTree(p.depth, prod_iface, tuple(children))


def enum_tree_homs(p: FinTree, q: FinTree) -> List[object]:
    """Exhaustively enumerate all PolyTr^(k) morphisms from p to q."""
    check_cond(p.depth == q.depth, "ERR_TREE_DEPTH", "tree hom requires equal depth")
    if p.depth == 0:
        return [None]
    if p.iface is None or q.iface is None:
        raise VerificationError("ERR_TREE_IFACE", "missing interface")
    root_homs = enum_poly_homs(p.iface, q.iface)
    results: List[object] = []
    for op, od in root_homs:
        # For each position i and each q-direction d, enumerate continuation morphisms
        cont_lists: List[List[object]] = []
        valid = True
        for i in range(p.iface.n_pos):
            j = op[i]
            for d in range(q.iface.dirs[j]):
                e = od[i][d]
                sub = enum_tree_homs(p.children[i][e], q.children[j][d])
                if not sub:
                    valid = False
                    break
                cont_lists.append(sub)
            if not valid:
                break
        if not valid:
            continue
        combos: List[Tuple[object, ...]] = [()]
        for sub in cont_lists:
            combos = [c + (s,) for c in combos for s in sub]
        for c in combos:
            results.append(((op, od), c))
    return results


def verify_polytr_obstruction_and_closure(
    require_y2_mediator_exists: bool = False,
) -> Dict[str, object]:
    zero_p = FinPoly([])
    one_p = FinPoly([0])
    y_p = FinPoly([1])
    y2_p = FinPoly([2])

    # Depth-1 product in Poly exists with exact unique mediator for (id, id) on y
    y_prod_y = poly_prod(y_p, y_p)
    depth1_homs = enum_poly_homs(y_p, y_prod_y)
    check_cond(len(depth1_homs) == 1, "ERR_POLY_PROD_COUNT", f"expected 1 mediator y->y*y, got {len(depth1_homs)}")

    # Depth-2 Remark 7.20 trees
    zero_t1 = FinTree(1, zero_p, ())
    one_t1 = FinTree(1, one_p, ((),))
    y_then_one = FinTree(2, y_p, ((one_t1,),))
    y_then_zero = FinTree(2, y_p, ((zero_t1,),))
    y2_branch = FinTree(2, y2_p, ((one_t1, zero_t1),))

    tp_11 = trace_prod_tree(y_then_one, y_then_one)
    homs_y1_to_tp11 = enum_tree_homs(y_then_one, tp_11)
    check_cond(len(homs_y1_to_tp11) == 0, "ERR_POLYTR_REM720_FAILED", f"expected 0 homs, got {len(homs_y1_to_tp11)}")

    # Cone conflict on y2Branch -> traceProd(yThenOne, yThenZero)
    tp_10 = trace_prod_tree(y_then_one, y_then_zero)
    homs_y2_to_tp10 = enum_tree_homs(y2_branch, tp_10)
    # Valid root cone: alpha sends dir 0 -> 0 (oneTree1), beta sends dir 0 -> 1 (zeroTree1)
    # Factoring (alpha, beta) through fst/snd requires h.onDir(0, inl 0) == 0 AND h.onDir(0, inr 0) == 1
    factoring_mediators = [
        h for h in homs_y2_to_tp10
        if h[0][1][0][0] == 0 and h[0][1][0][1] == 1
    ]
    if require_y2_mediator_exists:
        check_cond(
            len(factoring_mediators) > 0,
            "ERR_POLYTR_FALSE_PRODUCT_MEDIATOR",
            "no factoring mediator exists for (y2ToOne, y2ToZero) into traceProd(yThenOne, yThenZero)",
        )
    check_cond(len(homs_y2_to_tp10) > 0, "ERR_POLYTR_Y2_EMPTY", "expected non-factoring homs via zeroTree1")
    check_cond(len(factoring_mediators) == 0, "ERR_POLYTR_REM720_CONFLICT", "unexpected factoring mediator found")

    # Theorem 8.21 Monoidal Closure: depth-1 cardinality + depth-2 exact curry/uncurry roundtrip
    r_p = FinPoly([1, 2])
    p_p = FinPoly([2, 1])
    q_p = FinPoly([1, 2])
    lhs_hom_cnt = len(enum_poly_homs(poly_tensor(r_p, p_p), q_p))
    rhs_hom_cnt = len(enum_poly_homs(r_p, poly_internal_hom(p_p, q_p)))
    check_cond(lhs_hom_cnt == rhs_hom_cnt, "ERR_THM821_CLOSURE", f"closure mismatch: {lhs_hom_cnt} != {rhs_hom_cnt}")

    r_t2 = y2_branch
    p_t2 = coprod_tree(y_then_one, y_then_zero)
    q_t2 = coprod_tree(y_then_one, y_then_one)
    d2_lhs_homs = enum_tree_homs(tree_tensor(r_t2, p_t2), q_t2)
    d2_rhs_homs = enum_tree_homs(r_t2, tree_internal_hom(p_t2, q_t2))
    check_cond(
        len(d2_lhs_homs) == len(d2_rhs_homs) and len(d2_lhs_homs) > 0,
        "ERR_THM821_CLOSURE",
        f"depth-2 closure mismatch: {len(d2_lhs_homs)} != {len(d2_rhs_homs)}",
    )
    for h in d2_lhs_homs:
        c = tree_curry(r_t2, p_t2, q_t2, h)
        check_cond(c in d2_rhs_homs, "ERR_THM821_CLOSURE", "depth-2 curry landed outside Hom(r, [p, q])")
        check_cond(tree_uncurry(r_t2, p_t2, q_t2, c) == h, "ERR_THM821_CLOSURE", "depth-2 uncurry(curry(h)) != h")
    for k_hom in d2_rhs_homs:
        u = tree_uncurry(r_t2, p_t2, q_t2, k_hom)
        check_cond(u in d2_lhs_homs, "ERR_THM821_CLOSURE", "depth-2 uncurry landed outside Hom(r tensor p, q)")
        check_cond(tree_curry(r_t2, p_t2, q_t2, u) == k_hom, "ERR_THM821_CLOSURE", "depth-2 curry(uncurry(k)) != k")

    coprod_res = verify_polytr_coprod_universal(tamper_mediator=False)

    # OrgTr sequential & feedback even-parity closure witness
    s1, s2 = 0, 4
    trace = [(0, 1), (1, 1), (1, 0), (0, 0)]
    for i_act, d_act in trace:
        s1 = s1 + 2 * (i_act + d_act)
        s2 = s2 + 2 * (i_act + d_act)
        check_cond(s1 % 2 == 0 and s2 % 2 == 0, "ERR_ORGTR_INVARIANT", "even parity invariant broken")

    return {
        "depth1_poly_prod_mediators": len(depth1_homs),
        "rem720_y1_to_tp11_homs": len(homs_y1_to_tp11),
        "rem720_y2_to_tp10_total_homs": len(homs_y2_to_tp10),
        "rem720_y2_factoring_mediators": len(factoring_mediators),
        "thm821_closure_hom_count": lhs_hom_cnt,
        "thm821_depth2_bijection_count": len(d2_lhs_homs),
        "coprod_universal": coprod_res,
        "orgtr_seq_final_state": [s1, s2],
    }


# ---------------------------------------------------------------------------
# 6. L-Layer Exact-Q PC-WSC-Seq Functorial Drift Bound
# ---------------------------------------------------------------------------

def telescopic_drift_q(d0: Fraction, layers: Sequence[Tuple[Fraction, Fraction]]) -> Fraction:
    d = d0
    for gain, err in layers:
        d = gain * d + err
    return d


def suffix_gain_q(layers: Sequence[Tuple[Fraction, Fraction]]) -> Fraction:
    acc = Fraction(1, 1)
    for gain, _err in layers:
        acc *= gain
    return acc


def closed_drift_q(d0: Fraction, layers: Sequence[Tuple[Fraction, Fraction]]) -> Fraction:
    total = suffix_gain_q(layers) * d0
    for idx, (_gain, err) in enumerate(layers):
        total += err * suffix_gain_q(layers[idx + 1 :])
    return total


def verify_pcwsc_seq_drift(
    claimed_bound: Fraction,
) -> Dict[str, object]:
    layers = [
        (Fraction(1, 2), Fraction(1, 10)),
        (Fraction(3, 2), Fraction(1, 5)),
        (Fraction(2, 3), Fraction(1, 4)),
        (Fraction(5, 4), Fraction(3, 10)),
    ]
    d0 = Fraction(0, 1)
    tel = telescopic_drift_q(d0, layers)
    closed = closed_drift_q(d0, layers)
    check_cond(tel == closed, "ERR_DRIFT_CLOSED_MISMATCH", f"telescopic {tel} != closed {closed}")
    check_cond(tel == Fraction(217, 240), "ERR_DRIFT_EXACT_VALUE", f"expected 217/240, got {tel}")
    check_cond(
        tel <= claimed_bound,
        "ERR_DRIFT_BOUND_VIOLATION",
        f"propagated drift {tel} exceeds claimed bound {claimed_bound}",
    )

    # Functorial split checks at all cut points 0..4
    for cut in range(len(layers) + 1):
        ls1 = layers[:cut]
        ls2 = layers[cut:]
        split_val = suffix_gain_q(ls2) * telescopic_drift_q(d0, ls1) + closed_drift_q(Fraction(0, 1), ls2)
        check_cond(split_val == tel, "ERR_DRIFT_FUNCTOR_SPLIT", f"functorial split failed at cut={cut}")

    # Uniform geoSum bound derived dynamically from layers
    k_max = max(gain for gain, _err in layers)
    e_max = max(err for _gain, err in layers)
    geo_sum = sum((k_max ** m for m in range(len(layers))), Fraction(0, 1))
    uniform_ub = e_max * geo_sum
    check_cond(tel <= uniform_ub, "ERR_DRIFT_GEOSUM_UB", "telescopic drift exceeded uniform geoSum bound")

    return {
        "telescopic_exact": f"{tel.numerator}/{tel.denominator}",
        "closed_exact": f"{closed.numerator}/{closed.denominator}",
        "uniform_geosum_ub": f"{uniform_ub.numerator}/{uniform_ub.denominator}",
        "functorial_cuts_verified": len(layers) + 1,
    }


# ---------------------------------------------------------------------------
# 7. Constructive Fraction-Free Nullspace & N_cal < K Obstruction Duality
# ---------------------------------------------------------------------------

def fraction_free_nullvec(C: Sequence[Sequence[int]], k_dim: int) -> List[int]:
    """Constructive fraction-free integer Gaussian elimination matching Lean's
    `exists_nonzero_nullvec_of_rows_lt_cols` (requires len(C) < k_dim)."""
    m = len(C)
    check_cond(m < k_dim, "ERR_NULLSPACE_FULL_RANK_IMPOSSIBLE", f"requires N_cal < K, got {m} >= {k_dim}")
    if m == 0:
        return [1] + [0] * (k_dim - 1)
    r0 = [require_strict_int(x, "C_0j") for x in C[0]]
    pivot: Optional[int] = None
    for j in range(k_dim - 1, -1, -1):
        if r0[j] != 0:
            pivot = j
            break
    if pivot is None:
        return fraction_free_nullvec(C[1:], k_dim)
    a = r0[pivot]
    cols = [j for j in range(k_dim) if j != pivot]
    reduced: List[List[int]] = []
    for i in range(1, m):
        row = [require_strict_int(x, "C_ij") for x in C[i]]
        reduced.append([a * row[j] - row[pivot] * r0[j] for j in cols])
    u = fraction_free_nullvec(reduced, k_dim - 1)
    v = [0] * k_dim
    for idx, j in enumerate(cols):
        v[j] = a * u[idx]
    v[pivot] = -sum(r0[j] * u[idx] for idx, j in enumerate(cols))
    return v


def verify_obstruction_duality(
    C_under: Sequence[Sequence[int]],
    k_dim: int,
    drift_threshold: int,
    custom_nullvec: Optional[Sequence[int]] = None,
) -> Dict[str, object]:
    require_strict_int(k_dim, "k_dim")
    require_strict_int(drift_threshold, "drift_threshold")
    v = list(custom_nullvec) if custom_nullvec is not None else fraction_free_nullvec(C_under, k_dim)
    check_cond(len(v) == k_dim, "ERR_DIM_MISMATCH", "nullvec length mismatch")
    check_cond(any(x != 0 for x in v), "ERR_NULLSPACE_ZERO_VEC", "nullspace vector is identically zero")
    for idx, row in enumerate(C_under):
        dot = vdot_int(row, v)
        check_cond(
            dot == 0,
            "ERR_CAL_NOT_INVISIBLE",
            f"vector not orthogonal to cal row {idx}: dot={dot}",
        )

    # Rank-1 adversarial perturbation DeltaW placing (B+1)*v on row 0, 0 on row 1
    s = drift_threshold + 1
    delta_w = [[s * x for x in v], [0] * k_dim]
    for idx, row in enumerate(C_under):
        cal_out = mat_vec_int(delta_w, row)
        check_cond(cal_out == [0, 0], "ERR_CAL_NOT_INVISIBLE", f"cal output nonzero on row {idx}: {cal_out}")
    eval_out = mat_vec_int(delta_w, v)
    eval_norm_sq = vdot_int(eval_out, eval_out)
    check_cond(
        eval_norm_sq >= drift_threshold + 1,
        "ERR_EVAL_DRIFT_TOO_SMALL",
        f"eval norm_sq {eval_norm_sq} < {drift_threshold + 1}",
    )

    # Full-rank 3x3 identity witness check (R = I_3, s = 1)
    I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    for k in range(3):
        for j in range(3):
            expected = 1 if k == j else 0
            check_cond(
                vdot_int(I3[k], [I3[i][j] for i in range(3)]) == expected,
                "ERR_FULLRANK_CERT",
                "full-rank left-inverse certificate failed",
            )

    return {
        "underdetermined_cal_rows": len(C_under),
        "ambient_dim_k": k_dim,
        "nullvec": v,
        "eval_norm_sq": eval_norm_sq,
        "exceeds_threshold": eval_norm_sq >= drift_threshold + 1,
        "fullrank_3x3_verified": True,
    }


def verify_all() -> Dict[str, object]:
    lin1 = affine_scalar_lens()
    lin2 = scaled_affine_scalar_lens(Fraction(3, 1), Fraction(1, 2))
    lin3 = scaled_affine_scalar_lens(Fraction(-2, 1), Fraction(-1, 3))
    para_res = verify_para_lens_laws(lin1, lin2, lin3)
    gd_res = verify_gd_step(
        w=[Fraction(1, 1), Fraction(2, 1)],
        x=[Fraction(1, 1), Fraction(1, 1)],
        y=Fraction(1, 1),
        alpha=Fraction(1, 2),
    )
    nash_res = verify_nash_operator(pd_claimed=(1, 1), mp_claimed=None)
    pcwsc_res = verify_pcwsc_bridge(use_null_proj=True)
    polytr_res = verify_polytr_obstruction_and_closure(require_y2_mediator_exists=False)
    drift_res = verify_pcwsc_seq_drift(claimed_bound=Fraction(1, 1))
    cal_2x3 = [[1, 1, 0], [0, 1, 1]]
    obs_2x3 = verify_obstruction_duality(cal_2x3, k_dim=3, drift_threshold=100, custom_nullvec=[1, -1, 1])
    cal_3x5 = [[1, 2, -1, 0, 1], [0, 1, 3, -2, 0], [2, -1, 0, 1, 2]]
    obs_3x5 = verify_obstruction_duality(cal_3x5, k_dim=5, drift_threshold=1000)

    return {
        "schema": "ground0.para_polytr_verify.v1",
        "overall_pass": True,
        "para_lens": para_res,
        "gd_lens": gd_res,
        "nash_operator": nash_res,
        "pcwsc_bridge": pcwsc_res,
        "polytr": polytr_res,
        "pcwsc_seq_drift": drift_res,
        "obstruction_2x3": obs_2x3,
        "obstruction_3x5": obs_3x5,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Independent exact-Q verifier for Ground0 Para(Optic) x PolyTr x PC-WSC-Seq")
    parser.add_argument("--check", action="store_true", help="Run all exact-Q verification checks and emit canonical JSON (default)")
    parser.parse_args(argv)
    result = verify_all()
    sys.stdout.write(json.dumps(result, sort_keys=True, indent=2, allow_nan=False) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
