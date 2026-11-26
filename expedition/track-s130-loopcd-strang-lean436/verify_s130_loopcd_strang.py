#!/usr/bin/env python3
"""
Track S130 (`EXP-Q26b` Part 2): Fail-Closed Pure-Q + Lean 4.36.0 Verifier for
`LoopCDStrang` (Spherical Chord Self-Damping Gap, Palindromic Strang Quadratic BCH
Cancellation, Acute-Ball `9/25` & `81/625` Floors, and Commutative Exact Collapse).

Zero IEEE-754 floats in AST, zero bare asserts, zero external dependencies, zero host-path leaks.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any


PURE_CONSTRUCTIVE_AXIOMS: frozenset[str] = frozenset({"propext", "Quot.sound"})
EXPECTED_PUBLIC_THEOREMS: int = 38

_FORBIDDEN_LEAN_CODE_RE = re.compile(
    r"[«»]"
    r"|\b(?:sorry|admit|sorryAx|unsafe|native_decide|ofReduceBool|trustCompiler|"
    r"bv_decide|bv_check|bv_normalize|Classical\.choice|by_cases|grind|"
    r"implemented_by|extern|macro|macro_rules|elab|syntax)\b"
    r"|\b[msf]!"
    r"|decide[ \t]*\+native"
    r"|native[ \t]*:="
    r"|(?<!\.)\baxiom\b"
    r"|(?<!\.)\bpartial\s+(?:def|abbrev|instance)\b"
    r"|\._native\."
)
_ANY_IMPORT_RE = re.compile(r"(?:^|\n)[ \t]*(?:(?:public|private|meta)[ \t]+)*import(?![A-Za-z0-9_'])([^\n]*)")
_VALID_IMPORT_MOD_RE = re.compile(r"LoopCDStrang(?:\.[A-Za-z0-9_]+)*")
_PUB_THM_RE = re.compile(r"(?:^|\n)[ \t]*theorem[ \t]+([A-Za-z0-9_.']+)")
_PRINT_AXIOMS_RE = re.compile(r"(?:^|\n)[ \t]*#print[ \t]+axioms[ \t]+LoopCDStrang\.([A-Za-z0-9_.']+)")


class LoopCDStrangVerifyError(ValueError):
    """Typed fail-closed verification error for Track S130."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        super().__init__(f"{code}: {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise LoopCDStrangVerifyError(code, message)


def dot3_q(a: tuple[Fraction, Fraction, Fraction], b: tuple[Fraction, Fraction, Fraction]) -> Fraction:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross3_q(
    a: tuple[Fraction, Fraction, Fraction],
    b: tuple[Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction]:
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def quat_conj_q(q: tuple[Fraction, Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    return (q[0], -q[1], -q[2], -q[3])


def quat_mul_q(
    p: tuple[Fraction, Fraction, Fraction, Fraction],
    q: tuple[Fraction, Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    return (
        p[0] * q[0] - p[1] * q[1] - p[2] * q[2] - p[3] * q[3],
        p[0] * q[1] + p[1] * q[0] + p[2] * q[3] - p[3] * q[2],
        p[0] * q[2] - p[1] * q[3] + p[2] * q[0] + p[3] * q[1],
        p[0] * q[3] + p[1] * q[2] - p[2] * q[1] + p[3] * q[0],
    )


def quat_dist_sq_q(
    p: tuple[Fraction, Fraction, Fraction, Fraction],
    q: tuple[Fraction, Fraction, Fraction, Fraction],
) -> Fraction:
    return sum(((x - y) * (x - y) for x, y in zip(p, q)), Fraction(0))


def cayley_su2_q(w: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    nsq = dot3_q(w, w)
    den = Fraction(1) + nsq
    return ((Fraction(1) - nsq) / den, (Fraction(2) * w[0]) / den, (Fraction(2) * w[1]) / den, (Fraction(2) * w[2]) / den)


def cayley_compose_q(
    a: tuple[Fraction, Fraction, Fraction],
    b: tuple[Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction]:
    na = dot3_q(a, a)
    nb = dot3_q(b, b)
    den = Fraction(1) + na * nb - Fraction(2) * dot3_q(a, b)
    require_ok(den > Fraction(0), "CAYLEY_DENOM_NONPOS", "Cayley composition hit antipodal pole")
    ca = Fraction(1) - nb
    cb = Fraction(1) - na
    cr = cross3_q(a, b)
    return (
        (ca * a[0] + cb * b[0] + Fraction(2) * cr[0]) / den,
        (ca * a[1] + cb * b[1] + Fraction(2) * cr[1]) / den,
        (ca * a[2] + cb * b[2] + Fraction(2) * cr[2]) / den,
    )


def strip_lean_comments_and_strings(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_str = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
        elif ch == '"':
            in_str = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1
    require_ok(depth == 0, "UNTERMINATED_BLOCK_COMMENT", "Unterminated Lean block comment")
    require_ok(not in_str, "UNTERMINATED_STRING_LITERAL", "Unterminated Lean string literal")
    return "".join(out)


def verify_thm1_chord_saturation_q(
    gap_fn: Any = None,
    tan_fn: Any = None,
    stereo_fn: Any = None,
    s_grid: tuple[Fraction, ...] = (Fraction(1, 20), Fraction(1, 5), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(5)),
    om_grid: tuple[Fraction, ...] = (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(8)),
) -> dict[str, Any]:
    if tan_fn is None:
        tan_fn = lambda s, om: (Fraction(2) * om * s) / (Fraction(1) + (Fraction(1) + Fraction(2) * om) * s * s)
    if gap_fn is None:
        gap_fn = lambda s, om: (Fraction(1) + s * s) / (s * (Fraction(1) + (Fraction(1) + Fraction(2) * om) * s * s))
    if stereo_fn is None:
        stereo_fn = lambda s: ((Fraction(1) - s * s) / (Fraction(1) + s * s), (Fraction(2) * s) / (Fraction(1) + s * s))

    pairs_checked = 0
    mono_steps = 0
    for s in s_grid:
        cos_t, sin_t = stereo_fn(s)
        require_ok(cos_t * cos_t + sin_t * sin_t == Fraction(1), "STEREO_CIRCLE_FAIL", "cos^2 + sin^2 != 1")
        prev_tan: Fraction | None = None
        for om in om_grid:
            t_rat = tan_fn(s, om)
            t_trig = (om * sin_t) / (Fraction(1) + om * (Fraction(1) - cos_t))
            require_ok(t_rat == t_trig, "TAN_ALPHA_LAW_FAIL", f"Trig != rational at {(s, om)}")
            gap = gap_fn(s, om)
            require_ok((Fraction(1) / s) - t_rat == gap, "SAT_GAP_IDENTITY_FAIL", "cot(theta/2) - tan(alpha) != gap")
            require_ok(gap > Fraction(0), "SAT_GAP_NONPOS", "Saturation gap must be strictly > 0")
            if prev_tan is not None:
                require_ok(t_rat > prev_tan, "OMEGA_MONO_FAIL", "tan(alpha) must strictly increase in omega")
                mono_steps += 1
            prev_tan = t_rat
            pairs_checked += 1

    require_ok(tan_fn(Fraction(1), Fraction(1)) == Fraction(1, 2), "WITNESS_90DEG_FAIL", "Expected tan_alpha(1,1) == 1/2")
    return {"grid_pairs_verified": pairs_checked, "strict_monotonicity_steps": mono_steps}


def _comp_int(
    x: tuple[int, int, int],
    dx: int,
    y: tuple[int, int, int],
    dy: int,
) -> tuple[tuple[int, int, int], int]:
    nx = x[0] * x[0] + x[1] * x[1] + x[2] * x[2]
    ny = y[0] * y[0] + y[1] * y[1] + y[2] * y[2]
    c1 = dx * (dy * dy - ny)
    c2 = dy * (dx * dx - nx)
    c3 = 2 * dx * dy
    cr = (x[1] * y[2] - x[2] * y[1], x[2] * y[0] - x[0] * y[2], x[0] * y[1] - x[1] * y[0])
    num = (
        c1 * x[0] + c2 * y[0] + c3 * cr[0],
        c1 * x[1] + c2 * y[1] + c3 * cr[1],
        c1 * x[2] + c2 * y[2] + c3 * cr[2],
    )
    den = dx * dx * dy * dy + nx * ny - 2 * dx * dy * (x[0] * y[0] + x[1] * y[1] + x[2] * y[2])
    return num, den


def verify_thm2_palindromic_strang_bch_q(
    right_defect_fn: Any = None,
    left_defect_fn: Any = None,
    su2_err_pair_fn: Any = None,
) -> dict[str, Any]:
    def _default_defects(
        t: int, s_scale: int, u: int, v: int, a: tuple[int, int, int], b: tuple[int, int, int]
    ) -> tuple[tuple[int, int, int], tuple[int, int, int]]:
        x = (-t * a[0], -t * a[1], -t * a[2])
        y = (t * b[0], t * b[1], t * b[2])
        nd, dd = _comp_int(x, s_scale, y, s_scale)
        und = (u * nd[0], u * nd[1], u * nd[2])
        nr, dr = _comp_int(y, s_scale, und, v * dd)
        nl, dl = _comp_int(und, v * dd, y, s_scale)
        ng = (t * ((v + u) * b[0] - u * a[0]), t * ((v + u) * b[1] - u * a[1]), t * ((v + u) * b[2] - u * a[2]))
        def_r = (v * s_scale * nr[0] - dr * ng[0], v * s_scale * nr[1] - dr * ng[1], v * s_scale * nr[2] - dr * ng[2])
        def_l = (v * s_scale * nl[0] - dl * ng[0], v * s_scale * nl[1] - dl * ng[1], v * s_scale * nl[2] - dl * ng[2])
        return def_r, def_l

    if right_defect_fn is None:
        right_defect_fn = lambda t, s, u, v, a, b: _default_defects(t, s, u, v, a, b)[0]
    if left_defect_fn is None:
        left_defect_fn = lambda t, s, u, v, a, b: _default_defects(t, s, u, v, a, b)[1]

    samples = (
        (1, 1, 1, (1, 0, 0), (0, 1, 0)),
        (2, 3, 5, (1, 2, -1), (-2, 1, 3)),
        (3, 1, 2, (2, -1, 4), (1, 3, -2)),
    )
    cubic_checks = 0
    for s_scale, u, v, a, b in samples:
        cr = (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])
        require_ok(right_defect_fn(0, s_scale, u, v, a, b) == (0, 0, 0), "STRANG_T0_FAIL", "DefR(0) != 0")
        for t in (2, 3, 5):
            dr_vec = right_defect_fn(t, s_scale, u, v, a, b)
            t3 = t * t * t
            for comp_val in dr_vec:
                require_ok(comp_val % t3 == 0, "STRANG_RIGHT_CUBIC_FAIL", f"Right Strang defect not divisible by t^3 at t={t}")
            dl_vec = left_defect_fn(t, s_scale, u, v, a, b)
            quad_coeff = -4 * (v * v) * u * (s_scale**9) * (t * t)
            rem_l = (dl_vec[0] - quad_coeff * cr[0], dl_vec[1] - quad_coeff * cr[1], dl_vec[2] - quad_coeff * cr[2])
            for comp_val in rem_l:
                require_ok(comp_val % t3 == 0, "STRANG_LEFT_QUAD_FAIL", f"Left defect minus quad not divisible by t^3 at t={t}")
            cubic_checks += 1

    if su2_err_pair_fn is None:
        def _default_err_pair(k: int) -> tuple[Fraction, Fraction]:
            lam = Fraction(1, 1 << k)
            w1 = (lam * Fraction(1, 5), Fraction(0), Fraction(0))
            wr = (Fraction(0), lam * Fraction(1, 4), Fraction(0))
            u1 = cayley_su2_q(w1)
            ur = cayley_su2_q(wr)
            du = quat_mul_q(quat_conj_q(u1), ur)
            u_right = quat_mul_q(ur, du)
            u_left = quat_mul_q(du, ur)
            w_lin = (Fraction(2) * wr[0] - w1[0], Fraction(2) * wr[1] - w1[1], Fraction(2) * wr[2] - w1[2])
            u_lin = cayley_su2_q(w_lin)
            return quat_dist_sq_q(u_lin, u_right), quat_dist_sq_q(u_lin, u_left)
        su2_err_pair_fn = _default_err_pair

    errs = [su2_err_pair_fn(k) for k in (0, 1, 2, 3)]
    for k_idx, (e_r, e_l) in enumerate(errs):
        require_ok(e_r > Fraction(0), "DYADIC_ER_NONPOS", f"Expected e_right > 0 at k={k_idx}")
        require_ok(e_r < e_l, "DYADIC_HIERARCHY_FAIL", f"Expected e_right < e_left at k={k_idx}")

    right_ratio = errs[2][0] / errs[3][0]
    left_ratio = errs[2][1] / errs[3][1]
    require_ok(right_ratio > Fraction(60), "RIGHT_HALVING_RATIO_LOW", f"Expected > 60x, got {right_ratio}")
    require_ok(Fraction(15) < left_ratio, "LEFT_HALVING_RATIO_LOW", f"Expected > 15x, got {left_ratio}")
    require_ok(left_ratio < Fraction(17), "LEFT_HALVING_RATIO_HIGH", f"Expected < 17x, got {left_ratio}")
    return {"cubic_divisibility_checks": cubic_checks, "dyadic_scales_verified": 4}


def verify_thm3_acute_ball_floors_q(
    spinor_denom_fn: Any = None,
    cayley_denom_fn: Any = None,
    acute_vectors: tuple[tuple[Fraction, Fraction, Fraction], ...] = (
        (Fraction(4, 5), Fraction(0), Fraction(0)),
        (Fraction(-4, 5), Fraction(0), Fraction(0)),
        (Fraction(2, 5), Fraction(3, 5), Fraction(-1, 5)),
        (Fraction(-3, 5), Fraction(0), Fraction(2, 5)),
        (Fraction(0), Fraction(0), Fraction(0)),
    ),
) -> dict[str, Any]:
    if spinor_denom_fn is None:
        spinor_denom_fn = lambda w1, wr: Fraction(1) + dot3_q(w1, wr)
    if cayley_denom_fn is None:
        cayley_denom_fn = lambda w1, wr: Fraction(1) + dot3_q(w1, w1) * dot3_q(wr, wr) + Fraction(2) * dot3_q(w1, wr)

    omegas = (Fraction(0), Fraction(1, 3), Fraction(4, 5), Fraction(1))
    checks = 0
    min_spinor = Fraction(100)
    min_cayley = Fraction(100)
    for w1 in acute_vectors:
        require_ok(dot3_q(w1, w1) <= Fraction(16, 25), "ACUTE_BALL_W1_OUT", "w1 outside 4/5 ball")
        for wr in acute_vectors:
            for om in omegas:
                sw1 = (om * w1[0], om * w1[1], om * w1[2])
                sd = spinor_denom_fn(sw1, wr)
                cd = cayley_denom_fn(sw1, wr)
                require_ok(sd >= Fraction(9, 25), "SPINOR_FLOOR_FAIL", f"1 + <om*w1, wr> = {sd} < 9/25")
                require_ok(cd >= Fraction(81, 625), "CAYLEY_FLOOR_FAIL", f"Cayley denom = {cd} < 81/625")
                if sd < min_spinor:
                    min_spinor = sd
                if cd < min_cayley:
                    min_cayley = cd
                checks += 1

    require_ok(min_spinor == Fraction(9, 25), "SPINOR_TIGHTNESS_FAIL", f"Expected tight 9/25, got {min_spinor}")
    require_ok(min_cayley == Fraction(81, 625), "CAYLEY_TIGHTNESS_FAIL", f"Expected tight 81/625, got {min_cayley}")
    return {
        "acute_ball_triples_verified": checks,
        "min_spinor_denom": "9/25",
        "min_cayley_denom": "81/625",
    }


def verify_thm4_commutative_collapse_q(
    compose_fn: Any = cayley_compose_q,
    cross_fn: Any = cross3_q,
    quat_mul_fn: Any = quat_mul_q,
) -> dict[str, Any]:
    axes = (
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(1, 3), Fraction(-2, 3), Fraction(2, 3)),
        (Fraction(-1, 2), Fraction(1, 4), Fraction(1, 5)),
    )
    scales = ((Fraction(1, 3), Fraction(-1, 2)), (Fraction(2, 5), Fraction(3, 7)))
    omegas = (Fraction(-1), Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3, 2))
    checks = 0
    for e in axes:
        for alpha, beta in scales:
            w1 = (alpha * e[0], alpha * e[1], alpha * e[2])
            wr = (beta * e[0], beta * e[1], beta * e[2])
            require_ok(cross_fn(w1, wr) == (Fraction(0), Fraction(0), Fraction(0)), "COLLINEAR_CROSS_NONZERO", "w1 x wr != 0")
            u1 = cayley_su2_q(w1)
            ur = cayley_su2_q(wr)
            require_ok(quat_mul_fn(u1, ur) == quat_mul_fn(ur, u1), "COMM_QUAT_FAIL", "C(w1)*C(wr) != C(wr)*C(w1)")
            nw1 = (-w1[0], -w1[1], -w1[2])
            w_delta = compose_fn(nw1, wr)
            for om in omegas:
                om_d = (om * w_delta[0], om * w_delta[1], om * w_delta[2])
                w_right = compose_fn(wr, om_d)
                w_left = compose_fn(om_d, wr)
                require_ok(w_right == w_left, "COMM_LEFT_RIGHT_MISMATCH", "Right != Left on collinear pair")
                if om == Fraction(1):
                    w_cayley_sum = compose_fn(compose_fn(wr, nw1), wr)
                    require_ok(w_right == w_cayley_sum, "COMM_CAYLEY_SUM_MISMATCH", "Right != Cayley-sum at omega=1")
                checks += 1
    return {"collinear_collapse_checks": checks}


def default_live_lean_runner(lean_dir: Path) -> dict[str, Any]:
    home = os.path.expanduser("~")
    elan_bin = str(Path(home) / ".elan" / "bin")
    env = {
        "PATH": f"{elan_bin}:/usr/bin:/bin",
        "HOME": home,
        "CUDA_VISIBLE_DEVICES": "",
        "OPENBLAS_NUM_THREADS": "1",
        "OMP_NUM_THREADS": "1",
        "PYTHONDONTWRITEBYTECODE": "1",
    }
    with tempfile.TemporaryDirectory() as td:
        tmp_lean = Path(td) / "lean"
        shutil.copytree(lean_dir, tmp_lean, ignore=shutil.ignore_patterns(".lake", "*.log"))
        r_build = subprocess.run(["lake", "build"], cwd=tmp_lean, env=env, capture_output=True, text=True, timeout=90, check=False)
        r_lc = subprocess.run(
            ["lake", "env", "leanchecker", "--fresh", "LoopCDStrang"],
            cwd=tmp_lean,
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        r_ax = subprocess.run(
            ["lake", "env", "lean", "AxiomAudit.lean"],
            cwd=tmp_lean,
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        return {
            "build_rc": r_build.returncode,
            "build_output": r_build.stdout + "\n" + r_build.stderr,
            "leanchecker_rc": r_lc.returncode,
            "leanchecker_output": r_lc.stdout + "\n" + r_lc.stderr,
            "axiom_rc": r_ax.returncode,
            "axiom_stdout": r_ax.stdout,
        }


def validate_axiom_audit_lines(axiom_lines: list[str], expected_count: int) -> dict[str, int]:
    non_empty = [ln.strip() for ln in axiom_lines if ln.strip()]
    require_ok(
        len(non_empty) == expected_count,
        "AXIOM_LINE_COUNT_FAIL",
        f"Expected {expected_count} #print axioms lines, got {len(non_empty)}",
    )
    propext_only = 0
    propext_quot = 0
    zero_ax = 0
    for ln in non_empty:
        if "does not depend on any axioms" in ln:
            zero_ax += 1
            continue
        require_ok("depends on axioms:" in ln, "UNRECOGNIZED_AXIOM_LINE", f"Unrecognized axiom line: {ln}")
        rhs = ln.split("depends on axioms:", 1)[1].strip()
        require_ok(rhs.startswith("["), "MALFORMED_AXIOM_LBRACKET", f"Missing '[': {ln}")
        require_ok(rhs.endswith("]"), "MALFORMED_AXIOM_RBRACKET", f"Missing ']': {ln}")
        axs = [a.strip() for a in rhs[1:-1].split(",") if a.strip()]
        for ax in axs:
            require_ok(ax in PURE_CONSTRUCTIVE_AXIOMS, "FORBIDDEN_AXIOM", f"Forbidden axiom {ax} in {ln}")
        if set(axs) == {"propext"}:
            propext_only += 1
        else:
            propext_quot += 1
    return {"zero_axiom_theorems": zero_ax, "propext_only_theorems": propext_only, "propext_quot_theorems": propext_quot}


def verify_lean_package(
    track_dir: Path,
    run_live_lean: bool = False,
    lean_runner: Any = None,
) -> dict[str, Any]:
    lean_dir = track_dir / "lean"
    require_ok(lean_dir.is_dir(), "MISSING_LEAN_DIR", "lean/ directory missing")

    toolchain = (lean_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    require_ok(toolchain == "leanprover/lean4:v4.36.0", "BAD_TOOLCHAIN", f"Unexpected toolchain: {toolchain}")

    manifest = json.loads((lean_dir / "lake-manifest.json").read_text(encoding="utf-8"))
    require_ok(manifest.get("packages") == [], "NONEMPTY_LAKE_PACKAGES", "lake-manifest.json packages must be []")

    lean_files = sorted(lean_dir.rglob("*.lean"))
    require_ok(len(lean_files) == 5, "LEAN_FILE_COUNT_FAIL", f"Expected 5 .lean files, found {len(lean_files)}")

    total_loc = 0
    pub_thms: list[str] = []
    for lf in lean_files:
        src = lf.read_text(encoding="utf-8")
        total_loc += len(src.splitlines())
        cleaned = strip_lean_comments_and_strings(src)
        require_ok(
            _FORBIDDEN_LEAN_CODE_RE.search(cleaned) is None,
            "LEAN_STATIC_ESCAPE",
            f"Forbidden tactic/axiom/escape in {lf.name}",
        )
        for m_imp in _ANY_IMPORT_RE.finditer(cleaned):
            mod = m_imp.group(1).strip()
            require_ok(
                _VALID_IMPORT_MOD_RE.fullmatch(mod) is not None,
                "FORBIDDEN_IMPORT",
                f"Non-Init / non-project import {mod} in {lf.name}",
            )
        if lf.parent.name == "LoopCDStrang":
            pub_thms.extend(_PUB_THM_RE.findall(cleaned))

    audit_cleaned = strip_lean_comments_and_strings((lean_dir / "AxiomAudit.lean").read_text(encoding="utf-8"))
    audited_thms = _PRINT_AXIOMS_RE.findall(audit_cleaned)
    require_ok(
        len(pub_thms) == EXPECTED_PUBLIC_THEOREMS,
        "PUB_THM_COUNT_FAIL",
        f"Expected {EXPECTED_PUBLIC_THEOREMS} public theorems, found {len(pub_thms)}",
    )
    require_ok(set(pub_thms) == set(audited_thms), "AXIOM_AUDIT_SET_MISMATCH", "AxiomAudit.lean != public theorems")
    require_ok(
        len(audited_thms) == EXPECTED_PUBLIC_THEOREMS,
        "AXIOM_AUDIT_DUP_OR_LEN",
        f"Expected {EXPECTED_PUBLIC_THEOREMS} #print axioms, got {len(audited_thms)}",
    )

    if run_live_lean or lean_runner is not None:
        runner = lean_runner if lean_runner is not None else default_live_lean_runner
        run_res = runner(lean_dir)
        require_ok(run_res["build_rc"] == 0, "LAKE_BUILD_FAIL", "lake build exited non-zero")
        require_ok("warning:" not in run_res["build_output"].lower(), "LAKE_BUILD_WARNING", "lake build emitted warning")
        require_ok(run_res["leanchecker_rc"] == 0, "LEANCHECKER_FAIL", "leanchecker --fresh failed")
        require_ok(run_res["axiom_rc"] == 0, "AXIOM_AUDIT_EXEC_FAIL", "AxiomAudit.lean failed")
        ax_counts = validate_axiom_audit_lines(run_res["axiom_stdout"].splitlines(), EXPECTED_PUBLIC_THEOREMS)
    else:
        log_path = lean_dir / "axiom_audit.log"
        require_ok(log_path.is_file(), "MISSING_AXIOM_LOG", "lean/axiom_audit.log missing")
        ax_counts = validate_axiom_audit_lines(log_path.read_text(encoding="utf-8").splitlines(), EXPECTED_PUBLIC_THEOREMS)

    return {
        "lean_toolchain": toolchain,
        "lean_files": len(lean_files),
        "lean_loc": total_loc,
        "public_theorems_audited": len(pub_thms),
        "axiom_breakdown": ax_counts,
    }


def run_verification(
    track_dir: Path | None = None,
    run_live_lean: bool = False,
    lean_runner: Any = None,
) -> dict[str, Any]:
    base = track_dir if track_dir is not None else Path(__file__).resolve().parent
    t1 = verify_thm1_chord_saturation_q()
    t2 = verify_thm2_palindromic_strang_bch_q()
    t3 = verify_thm3_acute_ball_floors_q()
    t4 = verify_thm4_commutative_collapse_q()
    lean_info = verify_lean_package(base, run_live_lean=run_live_lean, lean_runner=lean_runner)

    payload: dict[str, Any] = {
        "schema_version": "aletheia.s130_loopcd_strang_lean436.v1",
        "track": "S130",
        "queue_id": "EXP-Q26b-Part2",
        "thm1_chord_saturation": t1,
        "thm2_palindromic_strang_bch": t2,
        "thm3_acute_ball_floors": t3,
        "thm4_commutative_collapse": t4,
        "lean_verification": lean_info,
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["payload_sha256"] = hashlib.sha256(canon).hexdigest()
    return payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S130 LoopCDStrang Pure-Q + Lean 4.36.0 Verifier.")
    parser.add_argument("--live-lean", action="store_true", help="Run cold lake build + leanchecker --fresh + AxiomAudit.")
    args = parser.parse_args(argv)
    res = run_verification(run_live_lean=args.live_lean)
    sys.stdout.write(json.dumps(res, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
