#!/usr/bin/env python3
"""Clean-room exact-Q, finite-field, AST/tracer, Weber-8, and 40-digit Decimal oracle
for EXP-P388-JACOBI-DFT-LEAN.

Verifies completely independently of Lean 4 (zero shared code, pure Python stdlib):
  1. 0M+8S squaring-only extended Jacobi quartic doubling vs canonical affine/projective
     group law across 8 prime fields F_p (100% exhaustive over every curve point, including
     identity (0, 1), 2-torsion (0, -1), and 4-torsion / Z'=0 edge cases), plus exact-Q
     characteristic-0 rational verification and 5 R5 single-fault negative controls.
  2. Dual operation-count audit (static Python AST walk + dynamic TrackedElem runtime tape)
     certifying M = 0 variable-variable multiplications and S = 8 squarings (plus R5
     negative control detecting an injected 1M+7S multiplication).
  3. Exact Weber-8 CM quadratic-form congruences (4n - t^2 = D v^2 => 8|v, 16|M_+- ,
     64|M_- M_+, mod-64 refinements, and D = 3 mod 8 sharpness counterexamples).
  4. Exact rational Newton-Vieta trigonometric sums (cot^2, csc^2, csc^4) and 3-way
     40+-digit Decimal certification of Dirichlet L(3, chi_{-p}) for p in {3, 7, 11, 19, 23}
     (closed-form generalized Bernoulli B_{3,chi} vs independent Euler-Maclaurin direct
     series vs finite cot*csc^2 sum, plus R5 sign-flip negative control) and short-Weierstrass
     Vieta collinearity check x_1 + x_2 + x_3 = m^2 (mod p).

Strict CPU-only (zero PyTorch/NumPy/SciPy, zero bare asserts, LF-only UTF-8,
3x -I bit-identical stdout with zero timing/RSS on stdout).
"""

from __future__ import annotations

import argparse
import ast
from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import inspect
import json
import math
import os
from pathlib import Path
import re
import resource
import sys
import textwrap
import time
from typing import Any


RSS_CAP_MIB = 100.0
TEST_PRIMES_JACOBI: tuple[int, ...] = (17, 23, 29, 43, 61, 83, 101, 131)
DIRICHLET_PRIMES: tuple[int, ...] = (3, 7, 11, 19, 23)
VIETA_PRIMES: tuple[int, ...] = (3, 5, 7, 11, 13, 17, 19, 23)
# Standard public SEC 2 secp256k1 group order (verified n = 1 mod 64).
SECP256K1_GROUP_ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141


def require(cond: bool, msg: str, code: str) -> None:
    if not cond:
        raise RuntimeError(f"[{code}] {msg}")


def get_peak_rss_mib() -> float:
    """Read exact process peak RSS (VmHWM if available, else ru_maxrss) in MiB."""
    try:
        fd = os.open("/proc/self/status", os.O_RDONLY | os.O_CLOEXEC)
        try:
            raw = os.read(fd, 65536).decode("utf-8", errors="replace")
        finally:
            os.close(fd)
        for line in raw.splitlines():
            if line.startswith("VmHWM:"):
                parts = line.split()
                if len(parts) >= 2:
                    return float(int(parts[1])) / 1024.0
    except OSError:
        pass
    return float(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss) / 1024.0


def read_utf8_nofollow(path: Path) -> str:
    flags = os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW
    if hasattr(os, "O_NONBLOCK"):
        flags |= os.O_NONBLOCK
    fd = os.open(str(path), flags)
    try:
        st = os.fstat(fd)
        require((st.st_mode & 0o170000) == 0o100000, f"Not a regular file: {path.name}", "NOT_REG_FILE")
        chunks: list[bytes] = []
        while True:
            buf = os.read(fd, 65536)
            if not buf:
                break
            chunks.append(buf)
        raw = b"".join(chunks)
    finally:
        os.close(fd)
    require(b"\r" not in raw, f"CR byte found in {path.name}", "CRLF_REJECTED")
    return raw.decode("utf-8")


def write_utf8_atomic(path: Path, text: str) -> None:
    raw = text.encode("utf-8")
    require(b"\r" not in raw, f"CR byte generated for {path.name}", "CRLF_REJECTED")
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = path.parent / f".{path.name}.tmp.{os.getpid()}"
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC
    fd = os.open(str(tmp_path), flags, 0o644)
    try:
        view = memoryview(raw)
        written = 0
        while written < len(raw):
            n = os.write(fd, view[written:])
            require(n > 0, "Short write failure", "SHORT_WRITE")
            written += n
        os.fsync(fd)
    except Exception:
        os.close(fd)
        try:
            os.unlink(str(tmp_path))
        except OSError:
            pass
        raise
    os.close(fd)
    os.replace(str(tmp_path), str(path))


def canonical_json_bytes(obj: Any) -> bytes:
    text = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n"
    return text.encode("utf-8")


def strict_json_loads(raw: str) -> Any:
    def _no_dups(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            require(k not in out, f"Duplicate JSON key: {k}", "JSON_DUP_KEY")
            out[k] = v
        return out

    def _reject_const(token: str) -> Any:
        raise RuntimeError(f"[JSON_BAD_CONST] Disallowed JSON constant: {token}")

    def _parse_float(token: str) -> float:
        val = float(token)
        require(math.isfinite(val), f"Non-finite float overflow in JSON: {token}", "JSON_FLOAT_OVERFLOW")
        if val == 0.0:
            mantissa = token.lstrip("+-").split("e", 1)[0].split("E", 1)[0]
            require(all(ch in "0." for ch in mantissa), f"Float underflow to 0.0 in JSON: {token}", "JSON_FLOAT_UNDERFLOW")
        return val

    return json.loads(raw, object_pairs_hook=_no_dups, parse_constant=_reject_const, parse_float=_parse_float)


# =============================================================================
# Section 1: 0M+8S Doubling Kernel + Static AST & Dynamic Tape Auditors
# =============================================================================


def sq_op(x: Any) -> Any:
    """Primitive squaring operator S (counted as 1S, 0M)."""
    return x * x


def dbl_0m8s_kernel(a: Any, c_a: Any, X: Any, Y: Any, Z: Any, XX: Any, ZZ: Any) -> tuple[Any, Any, Any, Any, Any]:
    """Exact 0M+8S squaring-only extended Jacobi quartic doubling kernel.

    Curve: E_a : Y^2 = X^4 + 2*a*X^2*Z^2 + Z^4, with precomputed curve constant
    c_a = 8*(1 - a^2).
    Inputs:  (X, Y, Z, XX=X^2, ZZ=Z^2).
    Outputs: (X3, Y3, Z3, XX3=X3^2, ZZ3=Z3^2) with projective scale lambda = 4.
    Exact op count: 0M (zero variable-variable multiplications), 8S (8 sq_op calls),
    3D (curve-constant multiplications by a and c_a).
    """
    U = sq_op(XX)                       # S1: X^4
    V = sq_op(ZZ)                       # S2: Z^4
    B = sq_op(X + Z)                    # S3: (X + Z)^2
    E = B - XX - ZZ                     # 2 X Z
    E2 = sq_op(E)                       # S4: 4 X^2 Z^2
    W2 = 2 * (U + V) + a * E2           # 2 Y^2
    F = sq_op(E + Y)                    # S5: (2 X Z + Y)^2
    X3 = 2 * F - 2 * E2 - W2            # 8 X Y Z = 4 * X_canon
    Z3 = 4 * (V - U)                    # 4 (Z^4 - X^4) = 4 * Z_canon
    XX3 = sq_op(X3)                     # S6: X3^2
    ZZ3 = sq_op(Z3)                     # S7: Z3^2
    E4 = sq_op(E2)                      # S8: 16 X^4 Z^4
    Y3 = ZZ3 + a * XX3 + c_a * E4       # 16 * Y_canon
    return (X3, Y3, Z3, XX3, ZZ3)


def _r5_1m7s_bad_kernel(a: Any, c_a: Any, X: Any, Y: Any, Z: Any, XX: Any, ZZ: Any) -> tuple[Any, Any, Any, Any, Any]:
    """R5 negative-control kernel with an injected variable-variable multiplication E * Y."""
    U = sq_op(XX)
    V = sq_op(ZZ)
    B = sq_op(X + Z)
    E = B - XX - ZZ
    E2 = sq_op(E)
    X3 = 4 * (E * Y)                    # INJECTED 1M (variable * variable)!
    Z3 = 4 * (V - U)
    XX3 = sq_op(X3)
    ZZ3 = sq_op(Z3)
    E4 = sq_op(E2)
    Y3 = ZZ3 + a * XX3 + c_a * E4
    return (X3, Y3, Z3, XX3, ZZ3)


def audit_kernel_ast(fn: Any) -> dict[str, Any]:
    """Static Python AST audit counting S (sq_op), M (var*var), D (curve_const*var),
    small-integer shifts, and add/sub operations."""
    src = textwrap.dedent(inspect.getsource(fn))
    tree = ast.parse(src)
    func_defs = [node for node in tree.body if isinstance(node, ast.FunctionDef)]
    require(len(func_defs) == 1, f"Expected 1 FunctionDef in {fn.__name__}", "AST_FUNC_COUNT")
    fdef = func_defs[0]

    curve_consts = {"a", "c_a"}
    small_ints = {2, 4, 8}
    counts = {
        "S_squarings": 0,
        "M_var_var_muls": 0,
        "D_curve_const_muls": 0,
        "small_int_shifts": 0,
        "add_sub_ops": 0,
        "forbidden_ops": 0,
    }
    squaring_targets: list[str] = []
    var_mul_sites: list[str] = []

    for node in ast.walk(fdef):
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "sq_op":
                require(len(node.args) == 1 and len(node.keywords) == 0, "sq_op must take 1 positional arg", "AST_SQ_ARITY")
                counts["S_squarings"] += 1
                squaring_targets.append(ast.unparse(node.args[0]))
            else:
                counts["forbidden_ops"] += 1
        elif isinstance(node, ast.BinOp):
            if isinstance(node.op, (ast.Add, ast.Sub)):
                counts["add_sub_ops"] += 1
            elif isinstance(node.op, ast.Mult):
                left, right = node.left, node.right
                is_small_l = isinstance(left, ast.Constant) and type(left.value) is int and left.value in small_ints
                is_small_r = isinstance(right, ast.Constant) and type(right.value) is int and right.value in small_ints
                is_const_l = isinstance(left, ast.Name) and left.id in curve_consts
                is_const_r = isinstance(right, ast.Name) and right.id in curve_consts
                if is_const_l or is_const_r:
                    counts["D_curve_const_muls"] += 1
                elif is_small_l or is_small_r:
                    counts["small_int_shifts"] += 1
                else:
                    counts["M_var_var_muls"] += 1
                    var_mul_sites.append(ast.unparse(node))
            elif isinstance(
                node.op,
                (ast.Pow, ast.Div, ast.FloorDiv, ast.Mod, ast.LShift, ast.RShift, ast.BitOr, ast.BitXor, ast.BitAnd, ast.MatMult),
            ):
                counts["forbidden_ops"] += 1
        elif isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Invert):
            counts["forbidden_ops"] += 1
        elif isinstance(node, ast.AugAssign):
            counts["forbidden_ops"] += 1

    return {
        "function": fn.__name__,
        "counts": counts,
        "squaring_targets": squaring_targets,
        "var_mul_sites": var_mul_sites,
    }


class _TapeCounter:
    def __init__(self, modulus: int) -> None:
        self.p = modulus
        self.S = 0
        self.M = 0
        self.D = 0
        self.small_const_mul = 0
        self.add_sub = 0


class _TrackedVal:
    def __init__(self, val: int, tape: _TapeCounter, is_curve_const: bool = False) -> None:
        self.val = val % tape.p
        self.tape = tape
        self.is_curve_const = is_curve_const

    def __add__(self, other: Any) -> _TrackedVal:
        require(isinstance(other, _TrackedVal), "Unexpected add operand", "TAPE_ADD")
        self.tape.add_sub += 1
        return _TrackedVal(self.val + other.val, self.tape, False)

    def __sub__(self, other: Any) -> _TrackedVal:
        require(isinstance(other, _TrackedVal), "Unexpected sub operand", "TAPE_SUB")
        self.tape.add_sub += 1
        return _TrackedVal(self.val - other.val, self.tape, False)

    def __mul__(self, other: Any) -> _TrackedVal:
        if type(other) is int:
            self.tape.small_const_mul += 1
            return _TrackedVal(self.val * other, self.tape, False)
        require(isinstance(other, _TrackedVal), "Unexpected mul operand", "TAPE_MUL")
        if self is other:
            self.tape.S += 1
        elif self.is_curve_const or other.is_curve_const:
            self.tape.D += 1
        else:
            self.tape.M += 1
        return _TrackedVal(self.val * other.val, self.tape, False)

    def __rmul__(self, other: Any) -> _TrackedVal:
        if type(other) is int:
            self.tape.small_const_mul += 1
            return _TrackedVal(other * self.val, self.tape, False)
        raise RuntimeError("[TAPE_RMUL] Unexpected rmul operand")


def run_opcount_audit() -> dict[str, Any]:
    ast_main = audit_kernel_ast(dbl_0m8s_kernel)
    c = ast_main["counts"]
    require(c["M_var_var_muls"] == 0, f"Expected 0M, got {c['M_var_var_muls']}M", "AST_M_NONZERO")
    require(c["S_squarings"] == 8, f"Expected 8S, got {c['S_squarings']}S", "AST_S_NOT_8")
    require(c["D_curve_const_muls"] == 3, f"Expected 3D, got {c['D_curve_const_muls']}D", "AST_D_NOT_3")
    require(c["forbidden_ops"] == 0, f"Forbidden ops in kernel: {c['forbidden_ops']}", "AST_FORBIDDEN")

    # R5 AST negative control: injected 1M must be caught immediately.
    ast_r5 = audit_kernel_ast(_r5_1m7s_bad_kernel)
    require(ast_r5["counts"]["M_var_var_muls"] == 1, "R5 AST control failed to detect 1M", "R5_AST_MISS")
    require(ast_r5["counts"]["S_squarings"] == 7, "R5 AST control expected 7S", "R5_AST_S")

    # Dynamic tape execution on a valid non-trivial curve point mod 101 (a = 2, x != 0, z = 1).
    p = 101
    a_int = 2
    c_a_int = (8 * (1 - a_int * a_int)) % p
    tape = _TapeCounter(p)
    a_t = _TrackedVal(a_int, tape, is_curve_const=True)
    ca_t = _TrackedVal(c_a_int, tape, is_curve_const=True)
    # Find a non-trivial affine point (x != 0) on y^2 = x^4 + 2*a*x^2 + 1 (mod 101).
    sample_pt: tuple[int, int] | None = None
    for x in range(1, p):
        rhs = (pow(x, 4, p) + 2 * a_int * x * x + 1) % p
        for y in range(1, p):
            if (y * y) % p == rhs:
                sample_pt = (x, y)
                break
        if sample_pt is not None:
            break
    require(sample_pt is not None, "No non-trivial point found mod 101", "TAPE_NO_PT")
    sx, sy = sample_pt
    X_t = _TrackedVal(sx, tape)
    Y_t = _TrackedVal(sy, tape)
    Z_t = _TrackedVal(1, tape)
    XX_t = _TrackedVal((sx * sx) % p, tape)
    ZZ_t = _TrackedVal(1, tape)
    _ = dbl_0m8s_kernel(a_t, ca_t, X_t, Y_t, Z_t, XX_t, ZZ_t)
    require(tape.M == 0, f"Dynamic tape recorded M={tape.M} != 0", "TAPE_M_NONZERO")
    require(tape.S == 8, f"Dynamic tape recorded S={tape.S} != 8", "TAPE_S_NOT_8")
    require(tape.D == 3, f"Dynamic tape recorded D={tape.D} != 3", "TAPE_D_NOT_3")

    # R5 dynamic tape negative control: injected 1M must be caught dynamically.
    tape_r5 = _TapeCounter(p)
    _ = _r5_1m7s_bad_kernel(
        _TrackedVal(a_int, tape_r5, is_curve_const=True),
        _TrackedVal(c_a_int, tape_r5, is_curve_const=True),
        _TrackedVal(sx, tape_r5),
        _TrackedVal(sy, tape_r5),
        _TrackedVal(1, tape_r5),
        _TrackedVal((sx * sx) % p, tape_r5),
        _TrackedVal(1, tape_r5),
    )
    require(tape_r5.M == 1 and tape_r5.S == 7, "R5 dynamic tape control failed to detect 1M+7S", "R5_TAPE_MISS")

    return {
        "ast_audit": ast_main,
        "dynamic_tape": {
            "prime": p,
            "curve_a": a_int,
            "sample_point": [sx, sy],
            "M": tape.M,
            "S": tape.S,
            "D": tape.D,
            "small_const_mul": tape.small_const_mul,
            "add_sub": tape.add_sub,
        },
        "r5_negative_controls": {
            "ast_detected_1m7s": True,
            "ast_r5_var_mul_sites": ast_r5["var_mul_sites"],
            "tape_detected_1m7s": True,
            "tape_r5_M": tape_r5.M,
            "tape_r5_S": tape_r5.S,
        },
        "pass": True,
    }


# =============================================================================
# Section 2: Exhaustive Finite-Field F_p & Exact-Q Jacobi Quartic Oracle
# =============================================================================


def fp_on_curve(a: int, X: int, Y: int, Z: int, p: int) -> bool:
    lhs = (Y * Y) % p
    X2 = (X * X) % p
    Z2 = (Z * Z) % p
    rhs = (X2 * X2 + 2 * a * X2 * Z2 + Z2 * Z2) % p
    return lhs == rhs


def fp_dbl_canon_projective(X: int, Y: int, Z: int, p: int) -> tuple[int, int, int]:
    X4 = pow(X, 4, p)
    Z4 = pow(Z, 4, p)
    X3 = (2 * X * Y * Z) % p
    Z3 = (Z4 - X4) % p
    Y3 = (2 * Y * Y * (X4 + Z4) - Z3 * Z3) % p
    return (X3, Y3, Z3)


def fp_dbl_canon_affine(x: int, y: int, p: int) -> tuple[int, int] | None:
    """Canonical affine Jacobi quartic doubling on y^2 = x^4 + 2*a*x^2 + 1 (mod p).
    Returns None when denominator 1 - x^4 == 0 (mod p) (4-torsion / infinity)."""
    x4 = pow(x, 4, p)
    denom = (1 - x4) % p
    if denom == 0:
        return None
    inv_d = pow(denom, p - 2, p)
    x_out = (2 * x * y * inv_d) % p
    y_num = (2 * y * y * (1 + x4) - denom * denom) % p
    y_out = (y_num * inv_d * inv_d) % p
    return (x_out, y_out)


def fp_add_canon_projective(a: int, P: tuple[int, int, int], Q: tuple[int, int, int], p: int) -> tuple[int, int, int]:
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    XZ1 = (X1 * Z1) % p
    XZ2 = (X2 * Z2) % p
    ZZ12 = (Z1 * Z1 * Z2 * Z2) % p
    XX12 = (X1 * X1 * X2 * X2) % p
    X3 = (XZ1 * Y2 + Y1 * XZ2) % p
    Z3 = (ZZ12 - XX12) % p
    Y3 = (
        (ZZ12 + XX12) * (Y1 * Y2 + 2 * a * XZ1 * XZ2)
        + 2 * XZ1 * XZ2 * (X1 * X1 * Z2 * Z2 + Z1 * Z1 * X2 * X2)
    ) % p
    return (X3, Y3, Z3)


def fp_dbl_0m8s(a: int, P: tuple[int, int, int, int, int], p: int) -> tuple[int, int, int, int, int]:
    X, Y, Z, XX, ZZ = P
    c_a = (8 * (1 - a * a)) % p
    X3, Y3, Z3, XX3, ZZ3 = dbl_0m8s_kernel(a, c_a, X, Y, Z, XX, ZZ)
    return (X3 % p, Y3 % p, Z3 % p, XX3 % p, ZZ3 % p)


def fp_proj_eq(P: tuple[int, int, int], Q: tuple[int, int, int], p: int) -> bool:
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    return ((X1 * Z2 - X2 * Z1) % p == 0) and ((Y1 * Z2 * Z2 - Y2 * Z1 * Z1) % p == 0)


def _dbl_0m8s_mutated(
    a: int, P: tuple[int, int, int, int, int], p: int, fault: str
) -> tuple[int, int, int, int, int]:
    """Single-fault R5 mutants of the 0M+8S doubling kernel."""
    X, Y, Z, XX, ZZ = P
    if fault == "R5_BROKEN_INVARIANT_XX":
        XX = (XX + 1) % p
    c_a = (8 * (1 - a * a)) % p
    if fault == "R5_COEFF_Y3_7":
        c_a = (7 * (1 - a * a)) % p
    U = sq_op(XX)
    V = sq_op(ZZ)
    B = sq_op(X + Z)
    E = B - XX - ZZ
    E2 = sq_op(E)
    W2 = 2 * (U + V) + a * E2
    F = sq_op(E + Y)
    if fault == "R5_COEFF_X3_DROP_W2":
        X3 = 2 * F - E2 - W2
    else:
        X3 = 2 * F - 2 * E2 - W2
    if fault == "R5_SIGN_FLIP_Z3":
        Z3 = 4 * (U - V)
    else:
        Z3 = 4 * (V - U)
    XX3 = sq_op(X3)
    ZZ3 = sq_op(Z3)
    E4 = sq_op(E2)
    if fault == "R5_SIGN_FLIP_Y3":
        Y3 = ZZ3 + a * XX3 - c_a * E4
    else:
        Y3 = ZZ3 + a * XX3 + c_a * E4
    return (X3 % p, Y3 % p, Z3 % p, XX3 % p, ZZ3 % p)


def run_jacobi_finite_field_and_exact_q_oracle(fast_mode: bool = False) -> dict[str, Any]:
    primes = TEST_PRIMES_JACOBI[:4] if fast_mode else TEST_PRIMES_JACOBI
    per_prime_summary: list[dict[str, Any]] = []
    total_curves = 0
    total_affine_points = 0
    total_projective_checks = 0
    total_edge_4torsion_points = 0
    total_birational_checks = 0
    total_iterated_doublings = 0

    for p in primes:
        # Test a = 0 (always nonsingular since 0^2 != 1) plus 4 distinct nonsingular a values.
        cand_a = [0, 2, 3, 5, 7, p - 2, p - 3]
        a_list: list[int] = []
        for a_val in cand_a:
            a_mod = a_val % p
            if (a_mod * a_mod) % p != 1 and a_mod not in a_list:
                a_list.append(a_mod)
            if len(a_list) == (3 if fast_mode else 5):
                break

        prime_pts = 0
        prime_edge = 0
        prime_proj = 0
        for a in a_list:
            total_curves += 1
            # Exhaustively enumerate all affine points (x, y) in F_p^2 on y^2 = x^4 + 2*a*x^2 + 1.
            affine_pts: list[tuple[int, int]] = []
            sq_roots: dict[int, list[int]] = {}
            for y in range(p):
                y2 = (y * y) % p
                sq_roots.setdefault(y2, []).append(y)
            for x in range(p):
                x2 = (x * x) % p
                rhs = (x2 * x2 + 2 * a * x2 + 1) % p
                for y in sq_roots.get(rhs, ()):
                    affine_pts.append((x, y))

            # Verify identity (0, 1) and order-2 point (0, p - 1) are present.
            require((0, 1) in affine_pts, f"Identity (0,1) missing for p={p}, a={a}", "ID_MISSING")
            require((0, p - 1) in affine_pts, f"Order-2 (0,-1) missing for p={p}, a={a}", "ORD2_MISSING")

            # Verify identity & 2-torsion collapse explicitly.
            id_out = fp_dbl_0m8s(a, (0, 1, 1, 0, 1), p)
            require(id_out == (0, 16 % p, 4 % p, 0, 16 % p), f"Identity collapse failed p={p}, a={a}", "ID_FAIL")
            ord2_out = fp_dbl_0m8s(a, (0, p - 1, 1, 0, 1), p)
            require(ord2_out == (0, 16 % p, 4 % p, 0, 16 % p), f"2-torsion collapse failed p={p}, a={a}", "ORD2_FAIL")

            scales = (1, 2, p - 1) if fast_mode else (1, 2, 3, p - 1)
            for (x, y) in affine_pts:
                prime_pts += 1
                total_affine_points += 1
                aff_ref = fp_dbl_canon_affine(x, y, p)
                if aff_ref is None:
                    prime_edge += 1
                    total_edge_4torsion_points += 1

                # Birational map to Weierstrass cubic W^2 = 2*(S + a)*(S^2 - 1) when x != 0.
                if x != 0:
                    inv_x2 = pow((x * x) % p, p - 2, p)
                    inv_x3 = (inv_x2 * pow(x, p - 2, p)) % p
                    S_val = ((y + 1) * inv_x2) % p
                    W_val = (2 * (y + 1 + a * x * x) * inv_x3) % p
                    require(
                        (W_val * W_val) % p == (2 * (S_val + a) * (S_val * S_val - 1)) % p,
                        f"Birational forward map failed p={p}, a={a}, pt=({x},{y})",
                        "BIRAT_FWD_FAIL",
                    )
                    if (S_val * S_val - 1) % p != 0:
                        inv_d = pow((S_val * S_val - 1) % p, p - 2, p)
                        x_back = (W_val * inv_d) % p
                        y_back = ((S_val * S_val + 2 * a * S_val + 1) * inv_d) % p
                        require(
                            x_back == x and y_back == y,
                            f"Birational inverse map failed p={p}, a={a}, pt=({x},{y})",
                            "BIRAT_INV_FAIL",
                        )
                    total_birational_checks += 1

                # Test projective rescalings k in scales.
                for k in scales:
                    X = (k * x) % p
                    Y = (k * k * y) % p
                    Z = k % p
                    XX = (X * X) % p
                    ZZ = (Z * Z) % p
                    Q_ext = fp_dbl_0m8s(a, (X, Y, Z, XX, ZZ), p)
                    X3, Y3, Z3, XX3, ZZ3 = Q_ext
                    # 1. Exact curve closure & auxiliary invariant preservation
                    require(fp_on_curve(a, X3, Y3, Z3, p), f"Curve closure failed p={p}, a={a}", "CURVE_CLOSE_FAIL")
                    require(XX3 == (X3 * X3) % p and ZZ3 == (Z3 * Z3) % p, "Aux XX/ZZ invariant failed", "AUX_INV_FAIL")
                    # 2. Exact scale-4 match vs canonical projective doubling AND unified add_canon(P, P)
                    Xc, Yc, Zc = fp_dbl_canon_projective(X, Y, Z, p)
                    require(
                        X3 == (4 * Xc) % p and Y3 == (16 * Yc) % p and Z3 == (4 * Zc) % p,
                        f"Exact scale-4 match failed p={p}, a={a}",
                        "SCALE4_FAIL",
                    )
                    Xa, Ya, Za = fp_add_canon_projective(a, (X, Y, Z), (X, Y, Z), p)
                    require((Xa, Ya, Za) == (Xc, Yc, Zc), "add_canon(P, P) != dbl_canon(P)", "ADD_SELF_FAIL")
                    # 3. Exact match vs canonical affine doubling (including Z'=0 edge cases)
                    if aff_ref is None:
                        require(Z3 == 0, f"Expected Z3 == 0 on 4-torsion edge case p={p}, a={a}", "EDGE_Z3_NONZERO")
                    else:
                        require(Z3 != 0, f"Unexpected Z3 == 0 on affine point p={p}, a={a}", "AFF_Z3_ZERO")
                        inv_Z3 = pow(Z3, p - 2, p)
                        x3_aff = (X3 * inv_Z3) % p
                        y3_aff = (Y3 * inv_Z3 * inv_Z3) % p
                        require(
                            (x3_aff, y3_aff) == aff_ref,
                            f"Affine mismatch p={p}, a={a}, pt=({x},{y}): got {(x3_aff, y3_aff)}, expected {aff_ref}",
                            "AFF_MATCH_FAIL",
                        )
                    # 4. Exact negation equivariance
                    neg_out = fp_dbl_0m8s(a, ((-X) % p, Y, Z, XX, ZZ), p)
                    require(
                        neg_out == ((-X3) % p, Y3, Z3, XX3, ZZ3),
                        "Negation equivariance failed",
                        "NEG_EQUIV_FAIL",
                    )
                    prime_proj += 1
                    total_projective_checks += 1

            # Iterated 8-step doubling chain (2^k P) using ONLY extended 0M+8S vs affine doubling.
            for (x, y) in affine_pts[: min(16, len(affine_pts))]:
                cur_ext = (x, y, 1, (x * x) % p, 1)
                cur_aff: tuple[int, int] | None = (x, y)
                for _ in range(8):
                    cur_ext = fp_dbl_0m8s(a, cur_ext, p)
                    X3, Y3, Z3, XX3, ZZ3 = cur_ext
                    require(fp_on_curve(a, X3, Y3, Z3, p), "Iterated curve closure failed", "ITER_CURVE_FAIL")
                    require(XX3 == (X3 * X3) % p and ZZ3 == (Z3 * Z3) % p, "Iterated XX/ZZ failed", "ITER_AUX_FAIL")
                    if cur_aff is not None:
                        cur_aff = fp_dbl_canon_affine(cur_aff[0], cur_aff[1], p)
                        if cur_aff is None:
                            require(Z3 == 0, "Iterated edge case Z3 != 0", "ITER_EDGE_FAIL")
                        else:
                            require(Z3 != 0, "Iterated affine Z3 == 0", "ITER_Z3_ZERO")
                            inv_Z3 = pow(Z3, p - 2, p)
                            require(
                                ((X3 * inv_Z3) % p, (Y3 * inv_Z3 * inv_Z3) % p) == cur_aff,
                                "Iterated doubling mismatch",
                                "ITER_MISMATCH",
                            )
                    total_iterated_doublings += 1

        per_prime_summary.append(
            {
                "prime": p,
                "p_mod_4": p % 4,
                "curves_tested": a_list,
                "affine_points_verified": prime_pts,
                "edge_4torsion_points": prime_edge,
                "projective_checks_verified": prime_proj,
                "mismatches": 0,
            }
        )

    # Exact-Q (characteristic 0, fractions.Fraction) rational verification via birational lift.
    exact_q_cases: list[dict[str, Any]] = []
    # Exact integer/rational points on y^2 = x^4 + 2*a*x^2 + 1 plus parametric birational lifts
    # from (a, S, W) satisfying W^2 = 2*(S + a)*(S^2 - 1) via W = 2*u*(S^2 - 1), a = 2*u^2*(S^2 - 1) - S.
    q_seeds: list[tuple[Fraction, Fraction, Fraction]] = [
        (Fraction(8), Fraction(1, 2), Fraction(9, 4)),
        (Fraction(7), Fraction(1, 1), Fraction(4, 1)),
        (Fraction(0), Fraction(0, 1), Fraction(1, 1)),
        (Fraction(0), Fraction(0, 1), Fraction(-1, 1)),
    ]
    for (S_q, u_q) in ((Fraction(2), Fraction(1)), (Fraction(3), Fraction(1)), (Fraction(5, 2), Fraction(2, 3))):
        # W = 2*u*(S^2 - 1), then W^2 = 2*(S + a)*(S^2 - 1) => S + a = 2*u^2*(S^2 - 1)
        d_q = S_q * S_q - 1
        a_q = 2 * u_q * u_q * d_q - S_q
        W_q = 2 * u_q * d_q
        x_q = W_q / d_q
        y_q = (S_q * S_q + 2 * a_q * S_q + 1) / d_q
        q_seeds.append((a_q, x_q, y_q))

    for (a_q, x_q, y_q) in q_seeds:
        require(y_q * y_q == x_q**4 + 2 * a_q * x_q * x_q + 1, f"Invalid exact-Q seed {(a_q, x_q, y_q)}", "Q_SEED_BAD")
        c_a_q = 8 * (1 - a_q * a_q)
        X3, Y3, Z3, XX3, ZZ3 = dbl_0m8s_kernel(a_q, c_a_q, x_q, y_q, Fraction(1), x_q * x_q, Fraction(1))
        require(XX3 == X3 * X3 and ZZ3 == Z3 * Z3, "Exact-Q auxiliary invariant failed", "Q_AUX_FAIL")
        require(Y3 * Y3 == X3**4 + 2 * a_q * X3 * X3 * Z3 * Z3 + Z3**4, "Exact-Q curve closure failed", "Q_CURVE_FAIL")
        denom = 1 - x_q**4
        if denom == 0:
            require(Z3 == 0, "Exact-Q edge 4-torsion expected Z3 == 0", "Q_EDGE_FAIL")
            aff_status = "point_at_infinity_Z3_eq_0"
        else:
            x_ref = (2 * x_q * y_q) / denom
            y_ref = (2 * y_q * y_q * (1 + x_q**4) - denom * denom) / (denom * denom)
            require(X3 / Z3 == x_ref and Y3 / (Z3 * Z3) == y_ref, "Exact-Q affine mismatch", "Q_AFF_FAIL")
            aff_status = f"({x_ref}, {y_ref})"
        exact_q_cases.append(
            {
                "a": str(a_q),
                "x": str(x_q),
                "y": str(y_q),
                "doubled_affine": aff_status,
                "curve_closure_exact": True,
            }
        )

    # R5 Single-Fault Negative Controls over F_61 (a = 2, nonsingular).
    r5_p = 61
    r5_a = 2
    r5_pts: list[tuple[int, int]] = []
    for x in range(r5_p):
        rhs = (pow(x, 4, r5_p) + 2 * r5_a * x * x + 1) % r5_p
        for y in range(r5_p):
            if (y * y) % r5_p == rhs:
                r5_pts.append((x, y))
    r5_faults = (
        "R5_SIGN_FLIP_Y3",
        "R5_COEFF_Y3_7",
        "R5_SIGN_FLIP_Z3",
        "R5_COEFF_X3_DROP_W2",
        "R5_BROKEN_INVARIANT_XX",
    )
    r5_results: list[dict[str, Any]] = []
    for fault in r5_faults:
        curve_fails = 0
        affine_fails = 0
        for (x, y) in r5_pts:
            X3, Y3, Z3, _, _ = _dbl_0m8s_mutated(r5_a, (x, y, 1, (x * x) % r5_p, 1), r5_p, fault)
            if not fp_on_curve(r5_a, X3, Y3, Z3, r5_p):
                curve_fails += 1
            aff_ref = fp_dbl_canon_affine(x, y, r5_p)
            if aff_ref is not None:
                if Z3 == 0:
                    affine_fails += 1
                else:
                    inv_Z3 = pow(Z3, r5_p - 2, r5_p)
                    if ((X3 * inv_Z3) % r5_p, (Y3 * inv_Z3 * inv_Z3) % r5_p) != aff_ref:
                        affine_fails += 1
        require(
            curve_fails > 0 or affine_fails > 0,
            f"R5 mutant {fault} unexpectedly passed all checks!",
            "R5_JACOBI_UNDETECTED",
        )
        r5_results.append(
            {
                "fault": fault,
                "prime": r5_p,
                "curve_a": r5_a,
                "points_tested": len(r5_pts),
                "curve_closure_failures": curve_fails,
                "affine_mismatch_failures": affine_fails,
                "detected": True,
            }
        )

    return {
        "primes_tested": list(primes),
        "total_curves": total_curves,
        "total_affine_points": total_affine_points,
        "total_edge_4torsion_points": total_edge_4torsion_points,
        "total_projective_checks": total_projective_checks,
        "total_birational_checks": total_birational_checks,
        "total_iterated_doublings": total_iterated_doublings,
        "total_mismatches": 0,
        "per_prime": per_prime_summary,
        "exact_q_cases": exact_q_cases,
        "r5_negative_controls": r5_results,
        "pass": True,
    }


# =============================================================================
# Section 3: Weber-8 CM Quadratic Form 4n - t^2 = D v^2 & Multi-Base Hazard
# =============================================================================


def run_weber8_and_multibase_oracle(fast_mode: bool = False) -> dict[str, Any]:
    # Exhaustively find all integer solutions (n, t, D, v) with n = 1 mod 16 (and mod 64),
    # D = 7 mod 8, 4n - t^2 = D v^2, t >= 0, v >= 1, up to max_n.
    max_n = 4097 if fast_mode else 16385
    max_D = 63 if fast_mode else 127
    mod16_solutions = 0
    mod64_v_div16_solutions = 0
    mod64_v_mod16_8_solutions = 0
    sample_witnesses: list[dict[str, int]] = []

    for D in range(7, max_D + 1, 8):
        for n in range(1, max_n + 1, 16):
            four_n = 4 * n
            v_lim = math.isqrt(four_n // D)
            for v in range(1, v_lim + 1):
                rem = four_n - D * v * v
                if rem < 0:
                    continue
                t = math.isqrt(rem)
                if t * t != rem:
                    continue
                mod16_solutions += 1
                M_minus = n + 1 - t
                M_plus = n + 1 + t
                require(v % 8 == 0, f"8 !| v for (n={n}, t={t}, D={D}, v={v})", "WEBER8_V8")
                require(t % 4 == 2, f"t != 2 mod 4 for (n={n}, t={t}, D={D}, v={v})", "WEBER8_T4")
                require(
                    (M_minus % 16 == 0 and M_plus % 16 == 4) or (M_plus % 16 == 0 and M_minus % 16 == 4),
                    f"16 | M_+- split failed for (n={n}, t={t}, D={D}, v={v})",
                    "WEBER8_M16",
                )
                require((M_minus * M_plus) % 64 == 0, "64 !| M_- M_+", "WEBER8_PROD64")
                if n % 64 == 1:
                    if v % 16 == 0:
                        mod64_v_div16_solutions += 1
                        require(M_minus % 64 == 0 or M_plus % 64 == 0, "64 !| M_+- when 16|v", "WEBER8_M64")
                    else:
                        require(v % 16 == 8, "Expected v = 8 mod 16", "WEBER8_V8MOD16")
                        mod64_v_mod16_8_solutions += 1
                        require(
                            (M_minus % 32 == 16 and M_plus % 16 == 4)
                            or (M_plus % 32 == 16 and M_minus % 16 == 4),
                            "Exact v_2 = 4 refinement failed",
                            "WEBER8_V2_EQ4",
                        )
                    if len(sample_witnesses) < 6:
                        sample_witnesses.append(
                            {"n": n, "t": t, "D": D, "v": v, "M_minus": M_minus, "M_plus": M_plus}
                        )

    require(mod16_solutions > 0, "No Weber-8 solutions found", "WEBER8_EMPTY")
    require(mod64_v_div16_solutions > 0 and mod64_v_mod16_8_solutions > 0, "Missing mod-64 branches", "WEBER8_M64_EMPTY")

    # R5 sharpness negative control: D = 3 (mod 8) breaks 16 | M_+-.
    r5_d3_failures = 0
    for D in (3, 11, 19):
        for n in range(1, 2049, 64):
            four_n = 4 * n
            for v in range(1, math.isqrt(four_n // D) + 1):
                rem = four_n - D * v * v
                t = math.isqrt(rem)
                if t * t == rem:
                    if (n + 1 - t) % 16 != 0 and (n + 1 + t) % 16 != 0:
                        r5_d3_failures += 1
    require(r5_d3_failures > 0, "R5 D=3 mod 8 negative control failed to produce counterexamples", "R5_WEBER8_MISS")

    # Exact public SEC 2 secp256k1 group order mod-64 congruence check.
    secp_n_mod64 = SECP256K1_GROUP_ORDER % 64
    require(secp_n_mod64 == 1, "secp256k1 order n != 1 mod 64", "SECP_MOD64")

    # Exact rational multi-base cross-hazard sequence h(K) = (K - 1) / (2K).
    hazards = [Fraction(K - 1, 2 * K) for K in (1, 2, 3, 4, 8, 16, 64, 162, 163)]
    for i in range(len(hazards) - 1):
        require(hazards[i] < hazards[i + 1] < Fraction(1, 2), "Multi-base hazard monotonicity failed", "HAZARD_MONO")

    return {
        "max_n": max_n,
        "max_D": max_D,
        "mod16_solutions_verified": mod16_solutions,
        "mod64_v_div16_solutions_verified": mod64_v_div16_solutions,
        "mod64_v_mod16_eq8_solutions_verified": mod64_v_mod16_8_solutions,
        "secp256k1_n_mod_64": secp_n_mod64,
        "sample_mod64_witnesses": sample_witnesses,
        "r5_D_mod8_eq3_counterexamples": r5_d3_failures,
        "multibase_hazard_K162": str(Fraction(161, 324)),
        "multibase_hazard_K163": str(Fraction(162, 326)),
        "pass": True,
    }


# =============================================================================
# Section 4: Exact Rational Vieta Sums, 40-Digit Decimal Dirichlet L(3, chi_{-p})
#            & Short-Weierstrass Vieta Collinearity Check
# =============================================================================


def dec_atan_inv(m: int, guard_prec: int) -> Decimal:
    """Compute arctan(1/m) to guard_prec digits via alternating Taylor series."""
    with localcontext() as ctx:
        ctx.prec = guard_prec
        m2 = m * m
        term = Decimal(1) / Decimal(m)
        total = term
        k = 1
        eps = Decimal(10) ** (-(guard_prec - 4))
        while True:
            term = -term / m2
            contrib = term / Decimal(2 * k + 1)
            if abs(contrib) < eps:
                break
            total += contrib
            k += 1
        return total


def dec_pi(guard_prec: int) -> Decimal:
    """Compute pi via Machin's identity pi/4 = 4*atan(1/5) - atan(1/239)."""
    with localcontext() as ctx:
        ctx.prec = guard_prec
        return Decimal(4) * (Decimal(4) * dec_atan_inv(5, guard_prec) - dec_atan_inv(239, guard_prec))


def dec_sin_cos(x: Decimal, guard_prec: int) -> tuple[Decimal, Decimal]:
    """Compute (sin(x), cos(x)) for 0 <= x <= pi via exact Taylor series."""
    with localcontext() as ctx:
        ctx.prec = guard_prec
        x2 = x * x
        eps = Decimal(10) ** (-(guard_prec - 4))
        # sin(x)
        s_term = x
        s_sum = s_term
        k = 1
        while True:
            s_term = -s_term * x2 / Decimal((2 * k) * (2 * k + 1))
            if abs(s_term) < eps:
                break
            s_sum += s_term
            k += 1
        # cos(x)
        c_term = Decimal(1)
        c_sum = c_term
        k = 1
        while True:
            c_term = -c_term * x2 / Decimal((2 * k - 1) * (2 * k))
            if abs(c_term) < eps:
                break
            c_sum += c_term
            k += 1
        return (s_sum, c_sum)


def exact_bernoulli_even(max_k: int) -> list[Fraction]:
    """Compute exact rational Bernoulli numbers B_0, B_2, ..., B_{2*max_k} via Akiyama-Tanigawa."""
    n_max = 2 * max_k
    a: list[Fraction] = []
    b_all: list[Fraction] = []
    for m in range(n_max + 1):
        a.append(Fraction(1, m + 1))
        for j in range(m, 0, -1):
            a[j - 1] = j * (a[j - 1] - a[j])
        b_all.append(a[0])
    # Akiyama-Tanigawa produces B_1 = +1/2; all even B_{2k} are identical under both conventions.
    return [b_all[2 * k] for k in range(max_k + 1)]


def legendre_symbol(a: int, p: int) -> int:
    a_mod = a % p
    if a_mod == 0:
        return 0
    r = pow(a_mod, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def dec_hurwitz_zeta3(p: int, a: int, bern_even: list[Fraction], cutoff_M: int, guard_prec: int) -> Decimal:
    """Independent Euler-Maclaurin evaluation of sum_{m=0}^{inf} (m*p + a)^{-3} to >60 digits
    (80-digit guard precision, with explicit first-omitted-term bound check < 1e-60).

    For f(x) = (p*x + a)^{-3}:
      integral_M^inf f(x) dx = 1 / (2 * p * (p*M + a)^2)
      f^{(2k-1)}(M) = -((2k + 1)! / 2) * p^{2k-1} * (p*M + a)^{-(2k+2)}
      Euler-Maclaurin: sum_{m=0}^{M-1} f(m) + integral + (1/2) f(M)
                       - sum_{k=1}^{K} (B_{2k} / (2k)!) * f^{(2k-1)}(M)
      Note: -(B_{2k}/(2k)!) * (-((2k+1)!/2) * p^{2k-1} / (p*M+a)^{2k+2})
          = + (B_{2k} * (2k + 1) / 2) * p^{2k-1} / (p*M + a)^{2k+2}.
    The final entry bern_even[-1] (k = K + 1) is NOT added to the sum; it certifies the
    first-omitted-term remainder bound (|R_K| <= |T_{K+1}| < 1e-60) since f^{(m)} is monotonic.
    """
    require(len(bern_even) >= 3, "Need at least 2 Bernoulli terms plus omitted-term sentinel", "EM_BERN_LEN")
    with localcontext() as ctx:
        ctx.prec = guard_prec
        total = Decimal(0)
        for m in range(cutoff_M):
            u = Decimal(m * p + a)
            total += Decimal(1) / (u * u * u)
        uM = Decimal(cutoff_M * p + a)
        # Integral + endpoint half-term
        total += Decimal(1) / (Decimal(2 * p) * uM * uM)
        total += Decimal(1) / (Decimal(2) * uM * uM * uM)
        # Asymptotic Bernoulli correction terms k = 1..K (leaving len(bern_even) - 1 as k = K + 1 sentinel)
        p_dec = Decimal(p)
        uM2 = uM * uM
        p2 = p_dec * p_dec
        p_pow = p_dec          # p^{2k-1} for k=1
        u_pow = uM2 * uM2      # uM^{2k+2} for k=1
        for k in range(1, len(bern_even) - 1):
            b2k = bern_even[k]
            coeff = b2k * Fraction(2 * k + 1, 2)
            term = (Decimal(coeff.numerator) / Decimal(coeff.denominator)) * (p_pow / u_pow)
            total += term
            p_pow *= p2
            u_pow *= uM2
        # Explicit analytic Euler-Maclaurin remainder check via first omitted term k = K + 1
        k_next = len(bern_even) - 1
        coeff_next = bern_even[k_next] * Fraction(2 * k_next + 1, 2)
        omitted_term = (Decimal(coeff_next.numerator) / Decimal(coeff_next.denominator)) * (p_pow / u_pow)
        require(
            abs(omitted_term) < Decimal("1e-60"),
            f"Euler-Maclaurin first omitted term k={k_next} too large for p={p}, a={a}: {omitted_term}",
            "EM_REMAINDER_BOUND",
        )
        return total


def run_vieta_and_dirichlet_oracle(fast_mode: bool = False) -> dict[str, Any]:
    guard_prec = 80
    pi_dec = dec_pi(guard_prec)
    # Compute K=26 (+1 omitted-term sentinel k=27) in full mode, K=20 (+1 sentinel k=21) in fast mode.
    bern_even = exact_bernoulli_even(21 if fast_mode else 27)
    cutoff_M = 80 if fast_mode else 120

    # 1. Exact rational Vieta sums vs 80-digit Decimal trig sums for odd primes.
    vieta_rows: list[dict[str, Any]] = []
    max_vieta_err = Decimal(0)
    with localcontext() as ctx:
        ctx.prec = guard_prec
        for p in VIETA_PRIMES:
            m = (p - 1) // 2
            cot2_sum = Decimal(0)
            csc2_sum = Decimal(0)
            csc4_sum = Decimal(0)
            max_poly_resid = Decimal(0)
            for k in range(1, p):
                theta = pi_dec * Decimal(k) / Decimal(p)
                s_val, c_val = dec_sin_cos(theta, guard_prec)
                cot_val = c_val / s_val
                csc_val = Decimal(1) / s_val
                cot2 = cot_val * cot_val
                csc2 = csc_val * csc_val
                cot2_sum += cot2
                csc2_sum += csc2
                csc4_sum += csc2 * csc2
                if k <= m:
                    # Evaluate cotangent polynomial P_m(cot^2(pi*k/p)) = sum_{j=0}^m (-1)^j C(p, 2j+1) X^{m-j}
                    p_val = Decimal(0)
                    for j in range(m + 1):
                        coeff = math.comb(p, 2 * j + 1)
                        if j % 2 == 1:
                            coeff = -coeff
                        p_val = p_val * cot2 + Decimal(coeff)
                    if abs(p_val) > max_poly_resid:
                        max_poly_resid = abs(p_val)

            exact_cot2 = Fraction((p - 1) * (p - 2), 3)
            exact_csc2 = Fraction(p * p - 1, 3)
            exact_csc4 = Fraction((p * p - 1) * (p * p + 11), 45)
            err_cot2 = abs(cot2_sum - Decimal(exact_cot2.numerator) / Decimal(exact_cot2.denominator))
            err_csc2 = abs(csc2_sum - Decimal(exact_csc2.numerator) / Decimal(exact_csc2.denominator))
            err_csc4 = abs(csc4_sum - Decimal(exact_csc4.numerator) / Decimal(exact_csc4.denominator))
            tol = Decimal("1e-50")
            require(err_cot2 < tol, f"Vieta cot^2 error too large for p={p}: {err_cot2}", "VIETA_COT2_ERR")
            require(err_csc2 < tol, f"Vieta csc^2 error too large for p={p}: {err_csc2}", "VIETA_CSC2_ERR")
            require(err_csc4 < tol, f"Vieta csc^4 error too large for p={p}: {err_csc4}", "VIETA_CSC4_ERR")
            require(max_poly_resid < Decimal("1e-42"), f"Cotangent poly root resid p={p}: {max_poly_resid}", "VIETA_POLY_ERR")
            max_vieta_err = max(max_vieta_err, err_cot2, err_csc2, err_csc4)
            vieta_rows.append(
                {
                    "p": p,
                    "exact_cot2_sum": str(exact_cot2),
                    "exact_csc2_sum": str(exact_csc2),
                    "exact_csc4_sum": str(exact_csc4),
                    "max_abs_err_le_1e50": True,
                    "poly_root_resid_le_1e42": True,
                }
            )

    # 2. Three-way 40+-digit Dirichlet L(3, chi_{-p}) certification for p in {3, 7, 11, 19, 23}.
    dirichlet_rows: list[dict[str, Any]] = []
    max_series_err = Decimal(0)
    max_trig_err = Decimal(0)
    with localcontext() as ctx:
        ctx.prec = guard_prec
        pi3 = pi_dec * pi_dec * pi_dec
        for p in DIRICHLET_PRIMES:
            require(p % 4 == 3, f"Expected p = 3 mod 4, got {p}", "DIRICHLET_PMOD4")
            chis = [legendre_symbol(a, p) for a in range(p)]
            # Verify oddness chi(p - a) = -chi(a)
            for a in range(1, p):
                require(chis[p - a] == -chis[a], f"Legendre symbol not odd for p={p}", "CHI_NOT_ODD")
            S0 = sum(chis[a] for a in range(1, p))
            S1 = sum(chis[a] * a for a in range(1, p))
            S2 = sum(chis[a] * a * a for a in range(1, p))
            S3 = sum(chis[a] * a * a * a for a in range(1, p))
            require(S0 == 0, f"S0 != 0 for p={p}", "S0_NONZERO")
            require(S2 == p * S1, f"S2 != p*S1 for p={p}", "S2_MISMATCH")
            B3_num = S3 - p * p * S1
            if p > 3:
                require(B3_num % 6 == 0, f"6 !| (S3 - p^2 S1) for p={p}", "B3_DIV6_FAIL")
            # Oracle 1: Exact rational generalized Bernoulli formula L(3, chi_{-p}) = R_3(p) * pi^3 / sqrt(p)
            R3_q = Fraction(2 * B3_num, 3 * p * p * p)
            sqrt_p = Decimal(p).sqrt()
            L3_exact = (Decimal(R3_q.numerator) / Decimal(R3_q.denominator)) * (pi3 / sqrt_p)

            # Oracle 2: Independent Euler-Maclaurin direct series sum_{n=1}^{inf} chi_{-p}(n) / n^3
            L3_series = Decimal(0)
            for a in range(1, p):
                L3_series += Decimal(chis[a]) * dec_hurwitz_zeta3(p, a, bern_even, cutoff_M, guard_prec)

            # Oracle 3: Exact finite cot*csc^2 trigonometric sum: (pi^3 / (2 p^3)) * sum chi(a) cot(pi a/p) csc^2(pi a/p)
            trig_sum = Decimal(0)
            for a in range(1, p):
                theta = pi_dec * Decimal(a) / Decimal(p)
                s_val, c_val = dec_sin_cos(theta, guard_prec)
                trig_sum += Decimal(chis[a]) * (c_val / (s_val * s_val * s_val))
            L3_trig = trig_sum * pi3 / Decimal(2 * p * p * p)

            # Naive direct partial sum cross-check (2000 terms -> ~1e-7 sanity bound)
            naive_sum = Decimal(0)
            for n in range(1, 2001):
                c_n = chis[n % p]
                if c_n != 0:
                    naive_sum += Decimal(c_n) / Decimal(n * n * n)

            err_series = abs(L3_series - L3_exact)
            err_trig = abs(L3_trig - L3_exact)
            err_naive = abs(naive_sum - L3_exact)
            require(err_series < Decimal("1e-45"), f"Series err too large p={p}: {err_series}", "L3_SERIES_ERR")
            require(err_trig < Decimal("1e-45"), f"Trig err too large p={p}: {err_trig}", "L3_TRIG_ERR")
            require(err_naive < Decimal("1e-5"), f"Naive partial sum mismatch p={p}: {err_naive}", "L3_NAIVE_ERR")

            max_series_err = max(max_series_err, err_series)
            max_trig_err = max(max_trig_err, err_trig)

            # Format exact 40-digit decimal string (truncated/rounded cleanly at 40 decimal places)
            L3_40d_exact = f"{L3_exact:.40f}"
            L3_40d_series = f"{L3_series:.40f}"
            L3_40d_trig = f"{L3_trig:.40f}"
            require(
                L3_40d_exact == L3_40d_series == L3_40d_trig,
                f"40-digit strings differ for p={p}: {L3_40d_exact} vs {L3_40d_series} vs {L3_40d_trig}",
                "L3_40D_MISMATCH",
            )
            dirichlet_rows.append(
                {
                    "p": p,
                    "S1": S1,
                    "S2": S2,
                    "S3": S3,
                    "S3_minus_p2_S1": B3_num,
                    "exact_rational_R3": str(R3_q),
                    "L3_40digits": L3_40d_exact,
                    "all_3_oracles_40digit_identical": True,
                    "series_err_lt_1e45": True,
                    "trig_err_lt_1e45": True,
                }
            )

        # R5 negative control on L(3, chi_{-7}): flipping chi_{-7}(1) -> -1 must break agreement.
        p_r5 = 7
        chis_bad = [legendre_symbol(a, p_r5) for a in range(p_r5)]
        chis_bad[1] = -chis_bad[1]
        S1_bad = sum(chis_bad[a] * a for a in range(1, p_r5))
        S3_bad = sum(chis_bad[a] * a * a * a for a in range(1, p_r5))
        R3_bad = Fraction(2 * (S3_bad - p_r5 * p_r5 * S1_bad), 3 * p_r5**3)
        L3_bad = (Decimal(R3_bad.numerator) / Decimal(R3_bad.denominator)) * (pi3 / Decimal(p_r5).sqrt())
        L3_good_7 = Decimal(dirichlet_rows[1]["L3_40digits"])
        r5_l3_delta = abs(L3_bad - L3_good_7)
        require(r5_l3_delta > Decimal("0.1"), f"R5 L(3) sign-flip control too small: {r5_l3_delta}", "R5_L3_MISS")

    # 3. Exact Short-Weierstrass Vieta collinearity x1 + x2 + x3 = m^2 (mod p) on y^2 = x^3 + b (b=3 for p=7; b=7 for p in {11, 19, 23}).
    vieta_curve_checks = 0
    for p in (7, 11, 19, 23):
        if p == 7:
            b_coeff = 3  # y^2 = x^3 + 3 (nonsingular mod 7 since 27*9 != 0)
        else:
            b_coeff = 7
        pts: list[tuple[int, int]] = []
        for x in range(p):
            rhs = (x * x * x + b_coeff) % p
            for y in range(p):
                if (y * y) % p == rhs:
                    pts.append((x, y))
        for i, (x1, y1) in enumerate(pts):
            for (x2, y2) in pts[i + 1 :]:
                if x1 == x2:
                    continue
                m_slope = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
                x3 = (m_slope * m_slope - x1 - x2) % p
                y3 = (m_slope * (x1 - x3) - y1) % p
                require((y3 * y3) % p == (x3 * x3 * x3 + b_coeff) % p, "SW addition off-curve", "SW_ADD_FAIL")
                require((x1 + x2 + x3) % p == (m_slope * m_slope) % p, "Vieta collinearity failed", "VIETA_COL_FAIL")
                vieta_curve_checks += 1

    return {
        "working_precision_digits": guard_prec,
        "certified_digits": 40,
        "vieta_trig_sums": vieta_rows,
        "dirichlet_L3_chi_neg_p": dirichlet_rows,
        "r5_dirichlet_p7_sign_flip_detected": True,
        "r5_dirichlet_p7_abs_delta_gt_0p1": True,
        "short_weierstrass_vieta_collinearity_checks": vieta_curve_checks,
        "pass": True,
    }


# =============================================================================
# Section 5: Programmatic REPORT.md <-> results.json Parity Verifier
# =============================================================================


def _parse_markdown_tables(report_text: str) -> list[dict[str, Any]]:
    lines = report_text.splitlines()
    sep_re = re.compile(r"^\|(?:\s*:?-+:?\s*\|)+\s*$")
    tables: list[dict[str, Any]] = []
    i = 0
    while i < len(lines):
        line = lines[i].strip()
        if line.startswith("|") and line.endswith("|") and i + 1 < len(lines) and sep_re.match(lines[i + 1].strip()):
            headers = [c.strip() for c in line[1:-1].split("|")]
            i += 2
            rows: list[list[str]] = []
            while i < len(lines):
                rline = lines[i].strip()
                if not (rline.startswith("|") and rline.endswith("|")):
                    break
                cells = [c.strip() for c in rline[1:-1].split("|")]
                require(len(cells) == len(headers), f"Markdown table column count mismatch: {cells}", "REPORT_TABLE_COLS")
                rows.append(cells)
                i += 1
            tables.append({"headers": headers, "rows": rows})
        else:
            i += 1
    return tables


def verify_report_parity(results: dict[str, Any], report_path: Path) -> dict[str, int]:
    report_text = read_utf8_nofollow(report_path)
    tokens_checked = 0

    op = results["opcount_audit"]
    jac = results["jacobi_oracle"]
    web = results["weber8_oracle"]
    vd = results["vieta_dirichlet_oracle"]

    # 1. Scalar & summary parity checks.
    required_tokens: list[str] = [
        results["canonical_sha256"],
        f"`{results['novelty_tier']}`",
        f"`{results['execution_regime']}`",
        f"`{op['ast_audit']['counts']['M_var_var_muls']}M+{op['ast_audit']['counts']['S_squarings']}S`",
        f"`{jac['total_curves']}`",
        f"`{jac['total_affine_points']}`",
        f"`{jac['total_projective_checks']}`",
        f"`{jac['total_edge_4torsion_points']}`",
        f"`{jac['total_birational_checks']}`",
        f"`{jac['total_iterated_doublings']}`",
        f"`{len(jac['exact_q_cases'])}`",
        f"`{web['mod16_solutions_verified']}`",
        f"`{web['mod64_v_div16_solutions_verified']}`",
        f"`{web['mod64_v_mod16_eq8_solutions_verified']}`",
        f"`{web['r5_D_mod8_eq3_counterexamples']}`",
        f"`{vd['short_weierstrass_vieta_collinearity_checks']}`",
        f"{RSS_CAP_MIB:.1f} MiB",
    ]
    for qcase in jac["exact_q_cases"]:
        if qcase["doubled_affine"] == "point_at_infinity_Z3_eq_0":
            required_tokens.append("Z3=0")
        else:
            required_tokens.append(qcase["doubled_affine"])

    for tok in required_tokens:
        require(tok in report_text, f"Missing required parity token in REPORT.md: {tok}", "REPORT_PARITY_MISSING")
        tokens_checked += 1

    # 2. Row-by-row, cell-by-cell positional Markdown table parity.
    tables = _parse_markdown_tables(report_text)

    def _find_unique_table(label: str, pred: Any) -> dict[str, Any]:
        matches = [t for t in tables if pred(t["headers"])]
        require(len(matches) == 1, f"Expected 1 {label} table in REPORT.md, found {len(matches)}", "REPORT_TABLE_MISSING")
        return matches[0]

    # Table 2.1: Operation-count audit
    op_tbl = _find_unique_table("op-count", lambda h: h[0] == "Audit Channel")
    require(len(op_tbl["rows"]) == 2, f"Expected 2 rows in op-count table, found {len(op_tbl['rows'])}", "REPORT_OP_ROWS")
    ast_c = op["ast_audit"]["counts"]
    dyn = op["dynamic_tape"]
    r5_op = op["r5_negative_controls"]
    op_row0 = op_tbl["rows"][0]
    op_row1 = op_tbl["rows"][1]
    require(
        op_row0[1:7]
        == [
            f"`{ast_c['M_var_var_muls']}`",
            f"`{ast_c['S_squarings']}`",
            f"`{ast_c['D_curve_const_muls']}`",
            f"`{ast_c['small_int_shifts']}`",
            f"`{ast_c['add_sub_ops']}`",
            f"`{ast_c['forbidden_ops']}`",
        ],
        f"Static AST op-count table mismatch: {op_row0}",
        "REPORT_OP_AST_ROW",
    )
    require(
        f"M={r5_op['tape_r5_M']}" in op_row0[7] and f"S={r5_op['tape_r5_S']}" in op_row0[7],
        f"Static AST R5 cell mismatch: {op_row0[7]}",
        "REPORT_OP_AST_R5",
    )
    require(
        f"F_{dyn['prime']}" in op_row1[0]
        and f"a={dyn['curve_a']}" in op_row1[0]
        and f"({dyn['sample_point'][0]}, {dyn['sample_point'][1]})" in op_row1[0],
        f"Dynamic tape channel metadata mismatch: {op_row1[0]}",
        "REPORT_OP_DYN_META",
    )
    require(
        op_row1[1:7]
        == [
            f"`{dyn['M']}`",
            f"`{dyn['S']}`",
            f"`{dyn['D']}`",
            f"`{dyn['small_const_mul']}`",
            f"`{dyn['add_sub']}`",
            "`0`",
        ],
        f"Dynamic tape op-count table mismatch: {op_row1}",
        "REPORT_OP_DYN_ROW",
    )
    require(
        f"M={r5_op['tape_r5_M']}" in op_row1[7] and f"S={r5_op['tape_r5_S']}" in op_row1[7],
        f"Dynamic tape R5 cell mismatch: {op_row1[7]}",
        "REPORT_OP_DYN_R5",
    )
    tokens_checked += 14

    # Table 2.2a: Per-prime finite-field verification
    jac_tbl = _find_unique_table("per-prime Jacobi", lambda h: h[0] == "Prime `p`" and len(h) == 7)
    require(
        len(jac_tbl["rows"]) == len(jac["per_prime"]),
        f"Expected {len(jac['per_prime'])} rows in per-prime table, found {len(jac_tbl['rows'])}",
        "REPORT_JAC_ROWS",
    )
    for parsed_row, row in zip(jac_tbl["rows"], jac["per_prime"]):
        expected_row = [
            f"`{row['prime']}`",
            f"`{row['p_mod_4']}`",
            f"`{len(row['curves_tested'])}`",
            f"`{row['affine_points_verified']}`",
            f"`{row['edge_4torsion_points']}`",
            f"`{row['projective_checks_verified']}`",
            f"`{row['mismatches']}`",
        ]
        require(parsed_row == expected_row, f"Per-prime table row mismatch: {parsed_row} != {expected_row}", "REPORT_JAC_ROW")
        tokens_checked += len(expected_row)

    # Table 2.2b: R5 Jacobi single-fault negative controls
    r5_tbl = _find_unique_table("R5 Jacobi", lambda h: h[0] == "Mutant ID")
    r5_list = jac["r5_negative_controls"]
    require(
        len(r5_tbl["rows"]) == len(r5_list),
        f"Expected {len(r5_list)} rows in R5 table, found {len(r5_tbl['rows'])}",
        "REPORT_R5_ROWS",
    )
    r5_hdr_token = f"\\mathbb{{F}}_{{{r5_list[0]['prime']}}}$ (`a = {r5_list[0]['curve_a']}`, `{r5_list[0]['points_tested']}` points)"
    require(r5_hdr_token in report_text, f"Missing R5 parameter token: {r5_hdr_token}", "REPORT_R5_HDR")
    tokens_checked += 1
    for parsed_row, r5 in zip(r5_tbl["rows"], r5_list):
        require(parsed_row[0] == f"`{r5['fault']}`", f"R5 fault mismatch: {parsed_row[0]}", "REPORT_R5_FAULT")
        require(
            parsed_row[2:5]
            == [
                f"`{r5['curve_closure_failures']}`",
                f"`{r5['affine_mismatch_failures']}`",
                f"`{r5['detected']}`",
            ],
            f"R5 numeric counts mismatch for {r5['fault']}: {parsed_row[2:5]}",
            "REPORT_R5_COUNTS",
        )
        tokens_checked += 4

    # Table 2.4a: Vieta trig sums
    vieta_tbl = _find_unique_table("Vieta trig sums", lambda h: h[0] == "Odd Prime `p`" and len(h) == 4)
    require(
        len(vieta_tbl["rows"]) == len(vd["vieta_trig_sums"]),
        f"Expected {len(vd['vieta_trig_sums'])} rows in Vieta table, found {len(vieta_tbl['rows'])}",
        "REPORT_VIETA_ROWS",
    )
    for parsed_row, row in zip(vieta_tbl["rows"], vd["vieta_trig_sums"]):
        expected_row = [
            f"`{row['p']}`",
            f"`{row['exact_cot2_sum']}`",
            f"`{row['exact_csc2_sum']}`",
            f"`{row['exact_csc4_sum']}`",
        ]
        require(parsed_row == expected_row, f"Vieta table row mismatch: {parsed_row} != {expected_row}", "REPORT_VIETA_ROW")
        tokens_checked += len(expected_row)

    # Table 2.4b: Dirichlet L(3, chi_{-p})
    dir_tbl = _find_unique_table("Dirichlet L(3, chi_{-p})", lambda h: h[0] == "Prime `p`" and len(h) == 5)
    require(
        len(dir_tbl["rows"]) == len(vd["dirichlet_L3_chi_neg_p"]),
        f"Expected {len(vd['dirichlet_L3_chi_neg_p'])} rows in Dirichlet table, found {len(dir_tbl['rows'])}",
        "REPORT_DIRICHLET_ROWS",
    )
    for parsed_row, row in zip(dir_tbl["rows"], vd["dirichlet_L3_chi_neg_p"]):
        expected_row = [
            f"`{row['p']}`",
            f"`{row['S1']}`",
            f"`{row['S3_minus_p2_S1']}`",
            f"`{row['exact_rational_R3']}`",
            f"`{row['L3_40digits']}`",
        ]
        require(parsed_row == expected_row, f"Dirichlet table row mismatch: {parsed_row} != {expected_row}", "REPORT_DIRICHLET_ROW")
        tokens_checked += len(expected_row)

    canon_sha = results["canonical_sha256"]
    sha_hits = len(re.findall(re.escape(canon_sha), report_text))
    require(sha_hits >= 2, f"Expected canonical_sha256 >= 2 times in REPORT.md, found {sha_hits}", "REPORT_SHA_COUNT")

    # 3. Verify results.json on disk matches canonical payload + telemetry schema if present alongside REPORT.md.
    json_sibling = report_path.parent / "results.json"
    if json_sibling.exists():
        disk_obj = strict_json_loads(read_utf8_nofollow(json_sibling))
        require(
            isinstance(disk_obj, dict) and set(disk_obj.keys()) == set(results.keys()),
            "On-disk results.json top-level key set differs from live re-derivation",
            "RESULTS_JSON_KEYS_MISMATCH",
        )
        require(
            disk_obj.get("canonical_sha256") == canon_sha,
            "On-disk results.json canonical_sha256 differs from live re-derivation",
            "RESULTS_JSON_SHA_MISMATCH",
        )
        canonical_keys = (
            "schema",
            "mode",
            "novelty_tier",
            "license_quarantine",
            "execution_regime",
            "pure_stdlib_only",
            "opcount_audit",
            "jacobi_oracle",
            "weber8_oracle",
            "vieta_dirichlet_oracle",
            "overall_pass",
        )
        for k in canonical_keys:
            require(
                canonical_json_bytes(disk_obj.get(k)) == canonical_json_bytes(results.get(k)),
                f"On-disk results.json section '{k}' differs from live re-derivation",
                "RESULTS_JSON_FIELD_MISMATCH",
            )
        rt = disk_obj.get("runtime_telemetry")
        require(
            isinstance(rt, dict) and set(rt.keys()) == {"wall_seconds", "peak_rss_mib", "rss_cap_mib"},
            "On-disk results.json runtime_telemetry schema mismatch",
            "RESULTS_JSON_TELEMETRY_SCHEMA",
        )
        for tk in ("wall_seconds", "peak_rss_mib", "rss_cap_mib"):
            tv = rt.get(tk)
            require(
                type(tv) in (int, float) and math.isfinite(float(tv)) and float(tv) > 0.0,
                f"Invalid telemetry value for '{tk}': {tv}",
                "RESULTS_JSON_TELEMETRY_VAL",
            )
        require(float(rt["peak_rss_mib"]) <= RSS_CAP_MIB, "On-disk peak_rss_mib exceeds cap", "RESULTS_JSON_RSS_CAP")
    return {"tokens_checked": tokens_checked, "sha_hits": sha_hits}


# =============================================================================
# CLI Entrypoint (Bit-Identical 3x -I stdout, Telemetry on stderr Only)
# =============================================================================


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Clean-room exact-Q, finite-field, AST/tape, Weber-8, and 40-digit Dirichlet verifier for EXP-P388-JACOBI-DFT-LEAN."
    )
    parser.add_argument("--selftest", action="store_true", help="Fast reduced-grid selftest mode.")
    parser.add_argument("--write-json", type=str, default="", help="Write verified results.json atomically.")
    parser.add_argument("--check-report", type=str, default="", help="Verify programmatic parity with REPORT.md.")
    parser.add_argument("--show-telemetry", action="store_true", help="Print non-deterministic wall/RSS telemetry to stderr.")
    args = parser.parse_args(argv)

    # Strict CPU-only & pure-stdlib invariant.
    for mod in ("torch", "numpy", "scipy"):
        require(mod not in sys.modules, f"Unexpected third-party module loaded: {mod}", "UNEXPECTED_MODULE")

    t0 = time.perf_counter()
    opcount = run_opcount_audit()
    jacobi = run_jacobi_finite_field_and_exact_q_oracle(fast_mode=args.selftest)
    weber8 = run_weber8_and_multibase_oracle(fast_mode=args.selftest)
    vieta_dir = run_vieta_and_dirichlet_oracle(fast_mode=args.selftest)
    wall_s = time.perf_counter() - t0
    peak_rss_mib = get_peak_rss_mib()

    require(peak_rss_mib <= RSS_CAP_MIB, f"Peak RSS {peak_rss_mib:.2f} MiB > cap {RSS_CAP_MIB:.1f} MiB", "RSS_CAP_EXCEEDED")

    canonical_payload = {
        "schema": "p388_jacobi_dft_lean.v1",
        "mode": "selftest" if args.selftest else "full",
        "novelty_tier": "N0",
        "license_quarantine": "clean_room_zero_reuse",
        "execution_regime": "CPU_ONLY",
        "pure_stdlib_only": True,
        "opcount_audit": opcount,
        "jacobi_oracle": jacobi,
        "weber8_oracle": weber8,
        "vieta_dirichlet_oracle": vieta_dir,
        "overall_pass": True,
    }
    canon_sha = hashlib.sha256(canonical_json_bytes(canonical_payload)).hexdigest()

    full_output = dict(canonical_payload)
    full_output["canonical_sha256"] = canon_sha
    full_output["runtime_telemetry"] = {
        "wall_seconds": round(wall_s, 4),
        "peak_rss_mib": round(peak_rss_mib, 3),
        "rss_cap_mib": RSS_CAP_MIB,
    }

    if args.write_json:
        out_text = json.dumps(full_output, indent=2, sort_keys=True, allow_nan=False) + "\n"
        write_utf8_atomic(Path(args.write_json), out_text)

    if args.check_report:
        require(not args.selftest, "--check-report requires full mode", "CHECK_REPORT_SELFTEST")
        parity = verify_report_parity(full_output, Path(args.check_report))
        if args.show_telemetry:
            print(
                f"REPORT_PARITY_OK tokens={parity['tokens_checked']} sha_hits={parity['sha_hits']}",
                file=sys.stderr,
            )

    print(
        f"PASS mode={canonical_payload['mode']} ops=0M+8S "
        f"curves={jacobi['total_curves']} aff_pts={jacobi['total_affine_points']} "
        f"proj_checks={jacobi['total_projective_checks']} edge4={jacobi['total_edge_4torsion_points']} "
        f"weber8_sols={weber8['mod16_solutions_verified']} "
        f"dirichlet_40d=5/5 vieta_col={vieta_dir['short_weierstrass_vieta_collinearity_checks']} "
        f"r5_controls=8/8 rss_within_cap=True canonical_sha256={canon_sha}"
    )
    if args.show_telemetry:
        print(
            f"TELEMETRY rss_mib={peak_rss_mib:.3f} rss_cap_mib={RSS_CAP_MIB:.1f} wall_s={wall_s:.4f}",
            file=sys.stderr,
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
