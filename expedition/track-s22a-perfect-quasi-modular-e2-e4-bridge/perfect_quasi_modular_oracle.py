#!/usr/bin/env python3
"""Track S22a (AUDIT-122A): Exact Quasi-Modular E_2 <-> E_4 (E_8 Theta Series)
Convolution Operator, Euclid-Euler / Lucas-Lehmer Mersenne Certificates, and
Exact Aliquot Dynamics & Guy-Selfridge Driver Classification.

100% pure Python 3 stdlib (int, fractions.Fraction). ZERO floating-point
arithmetic, ZERO bare assert statements, ZERO RNG calls, ZERO external deps.

Honest Law-4 Novelty: N1 (clean-room zero-float exact Z/Q verification engine,
perfect-defect E_8-shell operator characterization, complete algebraic prime-power
driver classification proof, and hardened Zone-B certificate verifier; all
classical theorems quarantined as N0 in PERFECT_QUASI_MODULAR_REPORT.md).
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import stat
from typing import Any

CERT_SCHEMA = "aletheia.track_s22a.perfect_quasi_modular.certificate.v1"
CERT_TRACK_ID = "TRACK-S22A-AUDIT-122A"
MAX_JSON_BYTES = 1_048_576
MAX_JSON_DEPTH = 64
MAX_INT_DIGITS = 1000
MAX_INT_BITS = 4000
MAX_SERIES_DEGREE = 64
MAX_LL_EXP = 521
MAX_ALIQUOT_STEPS = 64
_HEX_LOWER = frozenset("0123456789abcdef")
_CERT_KEYS = frozenset({"schema", "track_id", "payload_sha256", "certificate_sha256", "payload"})

# First 12 Mersenne prime exponents (up to Lucas's landmark M_127 = 2^127 - 1)
MERSENNE_PRIME_EXPONENTS_12: tuple[int, ...] = (2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127)

# Five prime-exponent composite Mersenne counterexamples with exact prime factorizations
COMPOSITE_MERSENNE_WITNESSES: tuple[tuple[int, tuple[int, ...]], ...] = (
    (11, (23, 89)),
    (23, (47, 178481)),
    (29, (233, 1103, 2089)),
    (37, (223, 616318177)),
    (67, (193707721, 761838257287)),
)

# Classical amicable pairs (order-2 aliquot cycles)
AMICABLE_PAIRS: tuple[tuple[int, int], ...] = (
    (220, 284),
    (1184, 1210),
    (2620, 2924),
    (5020, 5564),
    (6232, 6368),
)


class PerfectModularError(ValueError):
    """Typed fail-closed error for Track S22a domain, algebraic, and Zone-B checks."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.detail = message


# ============================================================================
# 1. Strict Domain, Type, Serialization, and Zone-B I/O Guards
# ============================================================================

def require_exact_int(
    val: Any,
    name: str,
    lo: int | None = None,
    hi: int | None = None,
) -> int:
    if type(val) is not int:
        raise PerfectModularError("INVALID_INT_TYPE", f"{name} must be exact int")
    if val.bit_length() > MAX_INT_BITS:
        raise PerfectModularError("INT_BIT_LIMIT", f"{name} exceeds {MAX_INT_BITS}-bit cap")
    if lo is not None:
        if type(lo) is not int:
            raise PerfectModularError("INVALID_BOUND_TYPE", f"lo bound for {name} must be exact int")
        if val < lo:
            raise PerfectModularError("INT_OUT_OF_RANGE", f"{name} must be >= {lo}")
    if hi is not None:
        if type(hi) is not int:
            raise PerfectModularError("INVALID_BOUND_TYPE", f"hi bound for {name} must be exact int")
        if val > hi:
            raise PerfectModularError("INT_OUT_OF_RANGE", f"{name} must be <= {hi}")
    return val


def require_bool(val: Any, name: str) -> bool:
    if type(val) is not bool:
        raise PerfectModularError("INVALID_BOOL_TYPE", f"{name} must be exact bool")
    return val


def require_str(val: Any, name: str) -> str:
    if type(val) is not str:
        raise PerfectModularError("INVALID_STR_TYPE", f"{name} must be exact str")
    for ch in val:
        cp = ord(ch)
        if cp == 0 or (0xD800 <= cp <= 0xDFFF):
            raise PerfectModularError("INVALID_STR_CHAR", f"{name} contains NUL or UTF-16 surrogate")
    return val


def require_hex64_lower_ascii(val: Any, name: str) -> str:
    if type(val) is not str or len(val) != 64:
        raise PerfectModularError("INVALID_HEX64", f"{name} must be 64-char lowercase ASCII hex")
    for ch in val:
        if ch not in _HEX_LOWER:
            raise PerfectModularError("INVALID_HEX64", f"{name} contains non-hex-lowercase char")
    return val


def format_rational(q: Fraction) -> str:
    if type(q) is not Fraction:
        raise PerfectModularError("INVALID_FRACTION", "expected exact Fraction")
    if q.numerator.bit_length() > MAX_INT_BITS or q.denominator.bit_length() > MAX_INT_BITS:
        raise PerfectModularError("RATIONAL_BIT_LIMIT", "Fraction exceeds bit cap")
    if q.denominator == 1:
        return str(q.numerator)
    return f"{q.numerator}/{q.denominator}"


def canonical_json_bytes(obj: Any) -> bytes:
    _validate_json_tree_iterative(obj)
    text = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)
    return text.encode("utf-8")


def _validate_json_tree_iterative(root: Any) -> None:
    stack: list[tuple[Any, int]] = [(root, 0)]
    while stack:
        node, depth = stack.pop()
        if depth > MAX_JSON_DEPTH:
            raise PerfectModularError("JSON_DEPTH_EXCEEDED", f"JSON nesting exceeds {MAX_JSON_DEPTH}")
        t = type(node)
        if t is dict:
            for k, v in node.items():
                require_str(k, "json_key")
                stack.append((v, depth + 1))
        elif t is list:
            for item in node:
                stack.append((item, depth + 1))
        elif t is int:
            if node.bit_length() > MAX_INT_BITS:
                raise PerfectModularError("INT_BIT_LIMIT", "JSON integer exceeds bit cap")
        elif t is str:
            require_str(node, "json_str")
        elif t is bool or node is None:
            continue
        else:
            raise PerfectModularError("FORBIDDEN_JSON_TYPE", f"Disallowed JSON value type: {t.__name__}")


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        require_str(k, "json_key")
        if k in out:
            raise PerfectModularError("DUPLICATE_KEY", f"Duplicate JSON key: {k}")
        out[k] = v
    return out


def _parse_bounded_int(raw: str) -> int:
    digits = raw[1:] if raw.startswith("-") else raw
    if len(digits) > MAX_INT_DIGITS:
        raise PerfectModularError("INT_DIGIT_LIMIT", f"Integer literal exceeds {MAX_INT_DIGITS} digits")
    return int(raw)


def _forbid_float(raw: str) -> Any:
    raise PerfectModularError("FLOAT_FORBIDDEN", f"Floating-point literal forbidden: {raw}")


def _forbid_constant(raw: str) -> Any:
    raise PerfectModularError("NONFINITE_CONSTANT", f"Non-finite JSON constant forbidden: {raw}")


def parse_strict_json_text(text: str, *, require_object: bool = True) -> Any:
    require_str(text, "json_text")
    require_bool(require_object, "require_object")
    if text.startswith("\ufeff"):
        raise PerfectModularError("BOM_FORBIDDEN", "UTF-8 BOM is forbidden")
    if len(text.encode("utf-8")) > MAX_JSON_BYTES:
        raise PerfectModularError("JSON_TOO_LARGE", f"JSON exceeds {MAX_JSON_BYTES} bytes")
    try:
        parsed = json.loads(
            text,
            object_pairs_hook=_reject_dup_keys,
            parse_int=_parse_bounded_int,
            parse_float=_forbid_float,
            parse_constant=_forbid_constant,
        )
    except PerfectModularError:
        raise
    except (json.JSONDecodeError, RecursionError, ValueError, TypeError) as exc:
        raise PerfectModularError("JSON_PARSE_ERROR", f"Malformed JSON: {exc}") from exc
    _validate_json_tree_iterative(parsed)
    if require_object and type(parsed) is not dict:
        raise PerfectModularError("JSON_ROOT_NOT_OBJECT", "Top-level JSON must be an object")
    return parsed


_CONCRETE_PATH_TYPE = type(Path())


def require_concrete_path(path: Any, name: str) -> Path:
    if type(path) is not _CONCRETE_PATH_TYPE:
        raise PerfectModularError("INVALID_PATH_TYPE", f"{name} must be concrete pathlib.Path")
    require_str(str(path), name)
    return path


def _check_chain_no_symlinks(base: Path) -> None:
    cur = base
    while True:
        try:
            st = os.lstat(cur)
        except FileNotFoundError:
            pass
        except OSError as exc:
            raise PerfectModularError("PATH_STAT_ERROR", f"Cannot stat path component: {exc}") from exc
        else:
            if stat.S_ISLNK(st.st_mode):
                raise PerfectModularError("SYMLINK_FORBIDDEN", f"Symlink component rejected: {cur.name}")
        parent = cur.parent
        if parent == cur:
            break
        cur = parent


def reject_symlinks_lexical(path: Path) -> None:
    require_concrete_path(path, "path")

    # 1. Walk raw unnormalized lexical components BEFORE any '..' collapse
    parts = path.parts
    if path.is_absolute():
        cur = Path(parts[0])
        start_idx = 1
    else:
        cwd = Path.cwd()
        _check_chain_no_symlinks(cwd)
        pwd_env = os.environ.get("PWD", "")
        if pwd_env:
            pwd_path = Path(pwd_env)
            try:
                same_dir = pwd_path.is_absolute() and os.path.samefile(pwd_path, cwd)
            except OSError:
                same_dir = False
            if same_dir:
                _check_chain_no_symlinks(pwd_path)
        cur = cwd
        start_idx = 0

    for part in parts[start_idx:]:
        cur = cur / part
        try:
            st = os.lstat(cur)
        except FileNotFoundError:
            continue
        except OSError as exc:
            raise PerfectModularError("PATH_STAT_ERROR", f"Cannot stat path component: {exc}") from exc
        if stat.S_ISLNK(st.st_mode):
            raise PerfectModularError("SYMLINK_FORBIDDEN", f"Symlink component rejected: {part}")


def read_regular_utf8_file(path: Path) -> str:
    require_concrete_path(path, "path")
    reject_symlinks_lexical(path)
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(str(path), flags)
    except OSError as exc:
        raise PerfectModularError("FILE_READ_ERROR", f"Cannot open file safely: {exc}") from exc
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise PerfectModularError("NOT_A_REGULAR_FILE", "Target path is not a regular file")
        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            total += len(chunk)
            if total > MAX_JSON_BYTES:
                raise PerfectModularError("FILE_TOO_LARGE", f"File exceeds {MAX_JSON_BYTES} bytes")
            chunks.append(chunk)
    except PerfectModularError:
        raise
    except OSError as exc:
        raise PerfectModularError("FILE_READ_ERROR", f"Error reading file: {exc}") from exc
    finally:
        os.close(fd)
    raw = b"".join(chunks)
    if raw.startswith(b"\xef\xbb\xbf"):
        raise PerfectModularError("BOM_FORBIDDEN", "UTF-8 BOM is forbidden")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise PerfectModularError("INVALID_UTF8", f"Invalid UTF-8 encoding: {exc}") from exc


def write_regular_utf8_file(path: Path, text: str) -> None:
    require_concrete_path(path, "path")
    require_str(text, "text")
    reject_symlinks_lexical(path)
    try:
        st = os.lstat(path)
    except FileNotFoundError:
        pass
    except OSError as exc:
        raise PerfectModularError("FILE_WRITE_ERROR", f"Cannot stat output target: {exc}") from exc
    else:
        if not stat.S_ISREG(st.st_mode):
            raise PerfectModularError("NOT_A_REGULAR_FILE", "Output target exists and is not a regular file")
    flags = (
        os.O_WRONLY
        | os.O_CREAT
        | os.O_TRUNC
        | getattr(os, "O_NOFOLLOW", 0)
        | getattr(os, "O_NONBLOCK", 0)
    )
    try:
        fd = os.open(str(path), flags, 0o644)
    except OSError as exc:
        raise PerfectModularError("FILE_WRITE_ERROR", f"Cannot open output file safely: {exc}") from exc
    try:
        data = text.encode("utf-8")
        view = memoryview(data)
        written = 0
        while written < len(data):
            n = os.write(fd, view[written:])
            written += n
    except OSError as exc:
        raise PerfectModularError("FILE_WRITE_ERROR", f"Failed writing output file: {exc}") from exc
    finally:
        os.close(fd)


# ============================================================================
# 2. Exact Integer Factorization, Divisor-Sum Operators, & Truncated q-Series
# ============================================================================

def is_prime_exact(n: int) -> bool:
    n = require_exact_int(n, "n", lo=0)
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    limit = math.isqrt(n)
    d = 5
    while d <= limit:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def factorize_exact(n: int) -> dict[int, int]:
    """Deterministic exact trial-division prime factorization for n >= 1."""
    n = require_exact_int(n, "n", lo=1, hi=10**14)
    factors: dict[int, int] = {}
    rem = n
    e2 = 0
    while rem % 2 == 0:
        rem //= 2
        e2 += 1
    if e2 > 0:
        factors[2] = e2
    d = 3
    while d * d <= rem:
        if rem % d == 0:
            cnt = 0
            while rem % d == 0:
                rem //= d
                cnt += 1
            factors[d] = cnt
        d += 2
    if rem > 1:
        factors[rem] = 1
    return factors


def sigma_k(n: int, k: int) -> int:
    """Exact divisor power sum sigma_k(n) = sum_{d | n} d^k for n >= 1, k >= 0."""
    n = require_exact_int(n, "n", lo=1, hi=10**14)
    k = require_exact_int(k, "k", lo=0, hi=11)
    factors = factorize_exact(n)
    prod = 1
    for p, e in factors.items():
        if k == 0:
            prod *= e + 1
        else:
            pk = p**k
            prod *= (pk ** (e + 1) - 1) // (pk - 1)
    return prod


def aliquot_s(n: int) -> int:
    """Exact aliquot sum s(n) = sigma_1(n) - n."""
    n = require_exact_int(n, "n", lo=1, hi=10**14)
    return sigma_k(n, 1) - n


def perfect_defect(n: int) -> int:
    """Exact perfect defect delta_perf(n) = sigma_1(n) - 2*n (= 0 iff n is perfect)."""
    n = require_exact_int(n, "n", lo=1, hi=10**14)
    return sigma_k(n, 1) - 2 * n


def qseries_mul(a: list[int], b: list[int], deg: int) -> list[int]:
    deg = require_exact_int(deg, "deg", lo=0, hi=MAX_SERIES_DEGREE)
    if len(a) < deg + 1 or len(b) < deg + 1:
        raise PerfectModularError("SERIES_LENGTH", "q-series length shorter than deg + 1")
    out = [0] * (deg + 1)
    for i in range(deg + 1):
        ai = a[i]
        if ai != 0:
            for j in range(deg + 1 - i):
                out[i + j] += ai * b[j]
    return out


def qseries_theta(a: list[int]) -> list[int]:
    """Exact Ramanujan derivation operator theta = q d/dq: [q^n](theta f) = n * [q^n](f)."""
    return [n * c for n, c in enumerate(a)]


def eisenstein_e2(deg: int) -> list[int]:
    deg = require_exact_int(deg, "deg", lo=1, hi=MAX_SERIES_DEGREE)
    return [1] + [-24 * sigma_k(n, 1) for n in range(1, deg + 1)]


def eisenstein_e4(deg: int) -> list[int]:
    deg = require_exact_int(deg, "deg", lo=1, hi=MAX_SERIES_DEGREE)
    return [1] + [240 * sigma_k(n, 3) for n in range(1, deg + 1)]


def eisenstein_e6(deg: int) -> list[int]:
    deg = require_exact_int(deg, "deg", lo=1, hi=MAX_SERIES_DEGREE)
    return [1] + [-504 * sigma_k(n, 5) for n in range(1, deg + 1)]


def eisenstein_e8(deg: int) -> list[int]:
    deg = require_exact_int(deg, "deg", lo=1, hi=MAX_SERIES_DEGREE)
    return [1] + [480 * sigma_k(n, 7) for n in range(1, deg + 1)]


def ramanujan_delta_product(deg: int) -> list[int]:
    """Exact Euler product Delta(q) = q * prod_{m=1..deg} (1 - q^m)^24 truncated to q^deg."""
    deg = require_exact_int(deg, "deg", lo=1, hi=MAX_SERIES_DEGREE)
    # First compute prod_{m=1..deg} (1 - q^m)
    eta1 = [0] * (deg + 1)
    eta1[0] = 1
    for m in range(1, deg + 1):
        for k in range(deg, m - 1, -1):
            eta1[k] -= eta1[k - m]
    # Raise to 24th power via exact binary exponentiation: 24 = 16 + 8
    p2 = qseries_mul(eta1, eta1, deg)
    p4 = qseries_mul(p2, p2, deg)
    p8 = qseries_mul(p4, p4, deg)
    p16 = qseries_mul(p8, p8, deg)
    p24 = qseries_mul(p16, p8, deg)
    # Multiply by q
    return [0] + p24[:deg]


# ============================================================================
# 3. Theorem 1: Quasi-Modular E_2 <-> E_4 (E_8) Convolution & Leech Bridge
# ============================================================================

def certify_theorem1_quasi_modular_bridge(deg: int = 36) -> dict[str, Any]:
    deg = require_exact_int(deg, "deg", lo=28, hi=MAX_SERIES_DEGREE)
    e2 = eisenstein_e2(deg)
    e4 = eisenstein_e4(deg)
    e6 = eisenstein_e6(deg)
    e8 = eisenstein_e8(deg)

    e2_sq = qseries_mul(e2, e2, deg)
    e2_e4 = qseries_mul(e2, e4, deg)
    e2_e6 = qseries_mul(e2, e6, deg)
    e4_sq = qseries_mul(e4, e4, deg)
    e4_cu = qseries_mul(e4_sq, e4, deg)
    e6_sq = qseries_mul(e6, e6, deg)

    th_e2 = qseries_theta(e2)
    th_e4 = qseries_theta(e4)
    th_e6 = qseries_theta(e6)

    # Ramanujan's three quasi-modular differential identities over Z[q]/(q^{deg+1})
    ode1_ok = all(12 * th_e2[n] == e2_sq[n] - e4[n] for n in range(deg + 1))
    ode2_ok = all(3 * th_e4[n] == e2_e4[n] - e6[n] for n in range(deg + 1))
    ode3_ok = all(2 * th_e6[n] == e2_e6[n] - e4_sq[n] for n in range(deg + 1))
    e4_sq_eq_e8 = all(e4_sq[n] == e8[n] for n in range(deg + 1))

    # Direct convolution law: 5*sigma_3(n) + (1 - 6n)*sigma_1(n) = 12 * sum_{k=1}^{n-1} sigma_1(k)*sigma_1(n-k)
    # Equivalent perfect-defect operator law:
    #   5*sigma_3(n) - 2n(6n-1) - 12*conv(n) == (6n - 1) * delta_perf(n)
    # Hence n is perfect <=> LHS == 0 (since 6n - 1 >= 5 > 0 for all n >= 1).
    s1 = [0] + [sigma_k(n, 1) for n in range(1, deg + 1)]
    s3 = [0] + [sigma_k(n, 3) for n in range(1, deg + 1)]
    conv_ok = True
    defect_law_ok = True
    perfect_detected: list[int] = []
    spot_witnesses: dict[str, dict[str, int]] = {}
    for n in range(1, deg + 1):
        conv = sum(s1[k] * s1[n - k] for k in range(1, n))
        lhs_ram = 5 * s3[n] + (1 - 6 * n) * s1[n]
        if lhs_ram != 12 * conv:
            conv_ok = False
        lhs_perf = 5 * s3[n] - 2 * n * (6 * n - 1) - 12 * conv
        d_perf = s1[n] - 2 * n
        if lhs_perf != (6 * n - 1) * d_perf:
            defect_law_ok = False
        if lhs_perf == 0:
            perfect_detected.append(n)
        if n in (1, 6, 10, 12, 28):
            spot_witnesses[f"n_{n}"] = {
                "sigma_1": s1[n],
                "sigma_3": s3[n],
                "r_E8_shell_240_sigma3": 240 * s3[n],
                "conv_sigma1": conv,
                "delta_perf": d_perf,
                "perfect_operator_residual": lhs_perf,
                "missing_modular_anomaly_if_E2_dropped": 5 * s3[n] - 12 * conv,
            }

    # Ramanujan Delta(q) = (E4^3 - E6^2) / 1728 == q * prod (1 - q^m)^24
    delta_divisible_1728 = all((e4_cu[n] - e6_sq[n]) % 1728 == 0 for n in range(deg + 1))
    delta_from_e = [(e4_cu[n] - e6_sq[n]) // 1728 for n in range(deg + 1)]
    delta_prod = ramanujan_delta_product(deg)
    delta_identity_ok = all((delta_divisible_1728, delta_from_e == delta_prod))

    # Hecke multiplicativity & prime-square recurrence checks on tau(n)
    hecke_mult_ok = all((
        delta_from_e[6] == delta_from_e[2] * delta_from_e[3],
        delta_from_e[10] == delta_from_e[2] * delta_from_e[5],
        delta_from_e[15] == delta_from_e[3] * delta_from_e[5],
    ))
    hecke_p2_ok = all((
        delta_from_e[4] == delta_from_e[2] ** 2 - 2**11,
        delta_from_e[9] == delta_from_e[3] ** 2 - 3**11,
        delta_from_e[25] == delta_from_e[5] ** 2 - 5**11,
    ))

    # Leech lattice theta series: Theta_{Lambda_24} = E_4^3 - 720 * Delta = (7*E_4^3 + 5*E_6^2) / 12
    leech_from_delta = [e4_cu[n] - 720 * delta_from_e[n] for n in range(deg + 1)]
    leech_div12_ok = all((7 * e4_cu[n] + 5 * e6_sq[n]) % 12 == 0 for n in range(deg + 1))
    leech_from_e46 = [(7 * e4_cu[n] + 5 * e6_sq[n]) // 12 for n in range(deg + 1)]
    leech_identity_ok = all((
        leech_div12_ok,
        leech_from_delta == leech_from_e46,
        leech_from_delta[:5] == [1, 0, 196560, 16773120, 398034000],
    ))

    # Negative control: dropping the quasi-modular anomaly (1-6n)*sigma_1(n) fails at n=1 and n=6
    naive_modular_fails = all((
        spot_witnesses["n_1"]["missing_modular_anomaly_if_E2_dropped"] == 5,
        spot_witnesses["n_6"]["missing_modular_anomaly_if_E2_dropped"] == 420,
    ))

    all_passed = all((
        ode1_ok,
        ode2_ok,
        ode3_ok,
        e4_sq_eq_e8,
        conv_ok,
        defect_law_ok,
        perfect_detected == [6, 28],
        delta_identity_ok,
        hecke_mult_ok,
        hecke_p2_ok,
        leech_identity_ok,
        naive_modular_fails,
    ))
    return {
        "degree_verified": deg,
        "ode1_12thetaE2_eq_E2sq_minus_E4": ode1_ok,
        "ode2_3thetaE4_eq_E2E4_minus_E6": ode2_ok,
        "ode3_2thetaE6_eq_E2E6_minus_E4sq": ode3_ok,
        "e4_sq_equals_e8": e4_sq_eq_e8,
        "ramanujan_sigma1_sigma3_convolution_exact": conv_ok,
        "perfect_defect_operator_law_exact": defect_law_ok,
        "perfect_numbers_detected_up_to_deg": perfect_detected,
        "spot_witnesses": spot_witnesses,
        "delta_exact_divisible_1728_and_matches_euler_product": delta_identity_ok,
        "tau_first_6": delta_from_e[1:7],
        "hecke_multiplicativity_ok": hecke_mult_ok,
        "hecke_prime_square_recurrence_ok": hecke_p2_ok,
        "leech_theta_first_5": leech_from_delta[:5],
        "leech_theta_exact_bridge_ok": leech_identity_ok,
        "naive_modular_anomaly_drop_refuted": naive_modular_fails,
        "all_passed": all_passed,
    }


# ============================================================================
# 4. Theorem 2: Euclid-Euler Classification & Lucas-Lehmer Certificates
# ============================================================================

def lucas_lehmer_certificate(p: int) -> dict[str, Any]:
    """Pure-Z Lucas-Lehmer primality / compositeness certificate for M_p = 2^p - 1."""
    p = require_exact_int(p, "p", lo=2, hi=MAX_LL_EXP)
    if not is_prime_exact(p):
        raise PerfectModularError("NOT_PRIME_EXPONENT", f"Exponent p={p} is not prime")
    mp = (1 << p) - 1
    if p == 2:
        # M_2 = 3 is prime directly (Lucas-Lehmer iteration is defined for odd prime p >= 3)
        return {
            "p": 2,
            "mersenne_str": "3",
            "lucas_lehmer_steps": 0,
            "final_residue_str": "0",
            "is_mersenne_prime": True,
            "even_perfect_str": "6",
            "euclid_euler_identity_ok": True,
        }
    s = 4
    for _ in range(p - 2):
        s = (s * s - 2) % mp
    is_mp_prime = s == 0
    if is_mp_prime:
        even_perf: int | None = (1 << (p - 1)) * mp
        ee_ok = all((
            math.gcd(1 << (p - 1), mp) == 1,
            ((1 << p) - 1) * (mp + 1) == 2 * even_perf,
        ))
    else:
        even_perf = None
        ee_ok = False
    return {
        "p": p,
        "mersenne_str": str(mp),
        "lucas_lehmer_steps": p - 2,
        "final_residue_str": str(s),
        "is_mersenne_prime": is_mp_prime,
        "even_perfect_str": str(even_perf) if even_perf is not None else None,
        "euclid_euler_identity_ok": ee_ok,
    }


def verify_z_sqrt3_lucas_invariant(p: int, s0: int = 4) -> bool:
    """Verify s_k == (omega^{2^k} + omega_bar^{2^k}) mod M_p in Z[sqrt(3)] for odd prime p <= 13."""
    p = require_exact_int(p, "p", lo=3, hi=13)
    s0 = require_exact_int(s0, "s0", lo=0, hi=1000)
    if not is_prime_exact(p):
        raise PerfectModularError("NOT_PRIME_EXPONENT", f"Exponent p={p} is not prime")
    mp = (1 << p) - 1
    # Maintain (a, b) representing omega^{2^k} = a + b*sqrt(3) mod M_p; start at k=0: omega = 2 + 1*sqrt(3)
    a, b = 2, 1
    s = s0
    for _ in range(p - 2):
        if (2 * a) % mp != s:
            return False
        a, b = (a * a + 3 * b * b) % mp, (2 * a * b) % mp
        s = (s * s - 2) % mp
    return (2 * a) % mp == s


def verify_mersenne_factor_euler(p: int, q: int) -> bool:
    """Verify Euler's divisor laws for a prime factor q | (2^p - 1): q prime, 2p | (q-1), q == +-1 mod 8."""
    p = require_exact_int(p, "p", lo=3, hi=MAX_LL_EXP)
    q = require_exact_int(q, "q", lo=2, hi=10**14)
    return is_prime_exact(q) and ((q - 1) % (2 * p) == 0) and (q % 8 in (1, 7))


def sieve_perfect_numbers_up_to(limit: int) -> list[int]:
    """Exhaustive exact integer divisor-sum sieve finding all perfect n in [1, limit]."""
    limit = require_exact_int(limit, "limit", lo=1, hi=20_000)
    sig = [0] * (limit + 1)
    for d in range(1, limit + 1):
        for m in range(d, limit + 1, d):
            sig[m] += d
    return [n for n in range(1, limit + 1) if sig[n] == 2 * n]


def certify_theorem2_mersenne_and_euclid_euler() -> dict[str, Any]:
    prime_certs = [lucas_lehmer_certificate(p) for p in MERSENNE_PRIME_EXPONENTS_12]
    all_12_prime = all(all((c["is_mersenne_prime"], c["euclid_euler_identity_ok"])) for c in prime_certs)

    # Independent brute-force divisor-sum verification on first 5 even perfect numbers (p in {2,3,5,7,13})
    direct_sigma_ok = True
    for p in (2, 3, 5, 7, 13):
        n_perf = (1 << (p - 1)) * ((1 << p) - 1)
        if perfect_defect(n_perf) != 0:
            direct_sigma_ok = False

    # Z[sqrt(3)] trace invariant on odd primes p in {3, 5, 7, 11, 13} (both prime & composite M_11!)
    z_sqrt3_ok = all(verify_z_sqrt3_lucas_invariant(p) for p in (3, 5, 7, 11, 13))

    # Exhaustive integer sieve up to 10,000
    sieve_10k = sieve_perfect_numbers_up_to(10_000)
    sieve_ok = sieve_10k == [6, 28, 496, 8128]

    # Five composite prime-exponent Mersenne counterexamples (exact factorization + Euler mod 2p & mod 8)
    comp_records: list[dict[str, Any]] = []
    all_comp_ok = True
    for p, factors in COMPOSITE_MERSENNE_WITNESSES:
        ll = lucas_lehmer_certificate(p)
        mp = (1 << p) - 1
        prod = 1
        factors_prime_and_euler = True
        for q in factors:
            prod *= q
            if not verify_mersenne_factor_euler(p, q):
                factors_prime_and_euler = False
        ok = all((not ll["is_mersenne_prime"], prod == mp, factors_prime_and_euler, len(factors) >= 2))
        if not ok:
            all_comp_ok = False
        comp_records.append({
            "p": p,
            "mersenne_str": str(mp),
            "prime_factors_str": [str(q) for q in factors],
            "product_exact": prod == mp,
            "euler_factor_congruences_ok": factors_prime_and_euler,
            "ll_nonzero_residue_str": ll["final_residue_str"],
            "certified_composite": ok,
        })

    all_passed = all((all_12_prime, direct_sigma_ok, z_sqrt3_ok, sieve_ok, all_comp_ok))
    return {
        "mersenne_prime_exponents_certified": list(MERSENNE_PRIME_EXPONENTS_12),
        "first_12_all_lucas_lehmer_prime_and_euclid_euler": all_12_prime,
        "direct_factorization_sigma_first_5_ok": direct_sigma_ok,
        "z_sqrt3_trace_invariant_ok": z_sqrt3_ok,
        "exhaustive_sieve_up_to_10000": sieve_10k,
        "exhaustive_sieve_ok": sieve_ok,
        "m127_even_perfect_str": prime_certs[-1]["even_perfect_str"],
        "composite_mersenne_counterexamples": comp_records,
        "all_composite_counterexamples_certified": all_comp_ok,
        "all_passed": all_passed,
    }


# ============================================================================
# 5. Theorem 3: Exact Aliquot Dynamics, Guy-Selfridge Drivers, & Lehmer-5 276
# ============================================================================

def trace_aliquot_cycle_exact(start: int, expected_period: int) -> dict[str, Any]:
    """Certify an exact aliquot cycle of period >= 1 starting at `start`."""
    start = require_exact_int(start, "start", lo=2, hi=10**10)
    expected_period = require_exact_int(expected_period, "expected_period", lo=1, hi=MAX_ALIQUOT_STEPS)
    orbit: list[int] = [start]
    cur = start
    for _ in range(expected_period):
        cur = aliquot_s(cur)
        orbit.append(cur)
    closes = orbit[-1] == start
    distinct_ok = len(set(orbit[:-1])) == expected_period
    return {
        "start": start,
        "period": expected_period,
        "closes_exact": closes,
        "all_vertices_distinct": distinct_ok,
        "verified": closes and distinct_ok,
        "min_vertex": min(orbit[:-1]),
        "max_vertex": max(orbit[:-1]),
    }


def is_guy_selfridge_driver_condition(a: int, v: int) -> bool:
    """Check the two exact Guy-Selfridge (1975) driver divisibility laws for d = 2^a * v (v odd):
      (i)  v | (2^(a+1) - 1)
      (ii) 2^(a-1) | sigma_1(v).
    """
    a = require_exact_int(a, "a", lo=1, hi=64)
    v = require_exact_int(v, "v", lo=1, hi=10**14)
    if v % 2 == 0:
        raise PerfectModularError("EVEN_ODD_PART", "v must be odd")
    cond1 = ((1 << (a + 1)) - 1) % v == 0
    cond2 = sigma_k(v, 1) % (1 << (a - 1)) == 0
    return cond1 and cond2


def verify_prime_power_driver_classification_bound(max_a: int = 24) -> dict[str, Any]:
    """Verify both the exact infinite-domain algebraic identities for k in {1,2,3,4}
    and direct exhaustive enumeration over 1 <= a <= max_a showing that every prime-power
    driver d = 2^a * v (v = 1 or v = p^e) is in {2, 24} U {even perfect numbers}.
    """
    max_a = require_exact_int(max_a, "max_a", lo=4, hi=30)
    # 1. Exact algebraic identities proving k=2 and k=3 impossible for ALL a >= 1,
    #    and k=1 forces p | 3 => (p=3, a=3, d=24) uniquely:
    #    - k=1: (2^(a+1) - 1) - 4*(2^(a-1) - 1) == 3
    #    - k=2: (2^(a+1) - 1) - 2*(2^a - 1) == 1
    #    - k=3: 3*(2^(a+1) - 1) - 4*(3*2^(a-1) - 1) == 1
    #    - e>=3 odd: p^3 - 4p - 3 == (p-3)(p^2 + 3p + 5) + 12 >= 12 > 0 for all odd p >= 3.
    k_identities_ok = all(
        all((
            ((1 << (a + 1)) - 1) - 4 * ((1 << (a - 1)) - 1) == 3,
            ((1 << (a + 1)) - 1) - 2 * ((1 << a) - 1) == 1,
            3 * ((1 << (a + 1)) - 1) - 4 * (3 * (1 << (a - 1)) - 1) == 1,
        ))
        for a in range(1, max_a + 1)
    )
    higher_power_obstruction_ok = all(
        all((
            p**3 - 4 * p - 3 == (p - 3) * (p * p + 3 * p + 5) + 12,
            p**3 - 4 * p - 3 >= 12,
        ))
        for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    )

    # 2. Direct exhaustive check over all a in 1..max_a and all prime-power divisors p^e | (2^(a+1) - 1)
    non_perfect_found: list[int] = []
    perfect_found: list[int] = []
    for a in range(1, max_a + 1):
        if is_guy_selfridge_driver_condition(a, 1):
            non_perfect_found.append(1 << a)
        m = (1 << (a + 1)) - 1
        facs = factorize_exact(m)
        m_is_prime = is_prime_exact(m)
        for p, e_max in facs.items():
            pe = 1
            for _ in range(e_max):
                pe *= p
                if is_guy_selfridge_driver_condition(a, pe):
                    d = (1 << a) * pe
                    if m_is_prime:
                        perfect_found.append(d)
                    else:
                        non_perfect_found.append(d)

    # 3. Also certify the three classical composite 3-perfect drivers (120, 672, 523776)
    #    and the non-driver guide 12 = 2^2 * 3 (fails 3 | 2^3 - 1 = 7)
    comp_3perf_specs = ((3, 15, 120), (5, 21, 672), (9, 1023, 523776))
    comp_3perf_ok = all(
        all((
            (1 << a) * v == d,
            is_guy_selfridge_driver_condition(a, v),
            sigma_k(d, 1) == 3 * d,
        ))
        for a, v, d in comp_3perf_specs
    )
    guide_12_not_driver = not is_guy_selfridge_driver_condition(2, 3)

    return {
        "max_a_enumerated": max_a,
        "k1_k2_k3_algebraic_identities_ok": k_identities_ok,
        "odd_prime_cube_obstruction_ok": higher_power_obstruction_ok,
        "non_perfect_prime_power_drivers_found": sorted(non_perfect_found),
        "even_perfect_drivers_found_count": len(perfect_found),
        "composite_3perfect_drivers_120_672_523776_ok": comp_3perf_ok,
        "guide_12_correctly_rejected_as_driver": guide_12_not_driver,
        "verified": all((
            k_identities_ok,
            higher_power_obstruction_ok,
            sorted(non_perfect_found) == [2, 24],
            comp_3perf_ok,
            guide_12_not_driver,
        )),
    }


def classify_aliquot_driver_tag(n: int, v2: int) -> str:
    """Classify an aliquot term by its exact Guy-Selfridge prime-power driver."""
    if n % 28 == 0 and v2 == 2:
        return "driver_28_perfect"
    if n % 24 == 0 and v2 == 3:
        return "driver_24_abundant"
    if v2 == 1:
        return "downdriver_2"
    return "transition"


def trace_lehmer276_driver_trajectory(steps: int = 25) -> dict[str, Any]:
    """Compute exact 276 aliquot trajectory a_0..a_{steps} with exact 2-adic/3-adic/7-adic driver analysis."""
    steps = require_exact_int(steps, "steps", lo=10, hi=25)
    n = 276
    terms: list[int] = []
    v2_seq: list[int] = []
    driver_tags: list[str] = []
    for _ in range(steps + 1):
        terms.append(n)
        facs = factorize_exact(n)
        v2 = facs.get(2, 0)
        v2_seq.append(v2)
        driver_tags.append(classify_aliquot_driver_tag(n, v2))
        n = aliquot_s(n)

    # Exact driver-lock observations on 276:
    # - k=2 hits 696 = 2^3 * 3 * 29 (driver 24)
    # - k=5..7 hits 3770 -> 3790 -> 3050 (downdriver 2)
    # - k=8..25 locks onto even-perfect driver 28 = 2^2 * 7 with exact v_2 == 2 for ALL 18 steps!
    hits_24_at_k2 = all((terms[2] == 696, driver_tags[2] == "driver_24_abundant"))
    hits_downdriver2_k5_to_k7 = all((
        terms[5:8] == [3770, 3790, 3050],
        all(t == "downdriver_2" for t in driver_tags[5:8]),
    ))
    locks_28_from_k8 = all(t == "driver_28_perfect" for t in driver_tags[8:])
    # Exact algebraic persistence check on k=8..19 where gcd(m, 14) == 1:
    # s(28*m) = 28*(2*sigma_1(m) - m) with 2*sigma_1(m) - m odd!
    exact_28_formula_ok = True
    for k in range(8, min(steps, 19)):
        m = terms[k] // 28
        if math.gcd(m, 14) != 1:
            exact_28_formula_ok = False
        elif terms[k + 1] != 28 * (2 * sigma_k(m, 1) - m):
            exact_28_formula_ok = False

    # Also verify exact first aliquot step for all 5 Lehmer-Five seeds: 276, 552, 564, 660, 966
    lehmer5_first_steps = {str(seed): aliquot_s(seed) for seed in (276, 552, 564, 660, 966)}
    lehmer5_abundancies = {
        str(seed): format_rational(Fraction(sigma_k(seed, 1), seed))
        for seed in (276, 552, 564, 660, 966)
    }
    all_lehmer5_abundant = all(aliquot_s(seed) > seed for seed in (276, 552, 564, 660, 966))

    return {
        "steps": steps,
        "a0": terms[0],
        "a_final": terms[-1],
        "first_10_terms": terms[:10],
        "hits_driver_24_at_k2": hits_24_at_k2,
        "hits_downdriver_2_k5_to_k7": hits_downdriver2_k5_to_k7,
        "locks_driver_28_perfect_k8_to_final": locks_28_from_k8,
        "consecutive_driver_28_steps": len(driver_tags) - 8,
        "exact_28_persistence_identity_k8_to_k18": exact_28_formula_ok,
        "lehmer5_first_steps": lehmer5_first_steps,
        "lehmer5_abundancies": lehmer5_abundancies,
        "all_lehmer5_abundant": all_lehmer5_abundant,
        "verified": all((
            hits_24_at_k2,
            hits_downdriver2_k5_to_k7,
            locks_28_from_k8,
            exact_28_formula_ok,
            all_lehmer5_abundant,
            terms[10] == 5964,
        )),
    }


def certify_theorem3_aliquot_and_drivers() -> dict[str, Any]:
    perfect_cycles = [trace_aliquot_cycle_exact(n, 1) for n in (6, 28, 496, 8128)]
    amicable_cycles = [trace_aliquot_cycle_exact(a, 2) for a, _b in AMICABLE_PAIRS]
    amicable_pair_match = all(
        all((aliquot_s(a) == b, aliquot_s(b) == a, a != b)) for a, b in AMICABLE_PAIRS
    )
    poulet_5 = trace_aliquot_cycle_exact(12496, 5)
    poulet_28 = trace_aliquot_cycle_exact(14316, 28)

    # Terminating control: 12 -> 16 -> 15 -> 9 -> 4 -> 3 -> 1 -> 0
    term_seq = [12]
    cur = 12
    while cur > 0:
        cur = aliquot_s(cur)
        term_seq.append(cur)
    terminating_control_ok = term_seq == [12, 16, 15, 9, 4, 3, 1, 0]

    # Aspiring number control: 95 -> 25 -> 6 -> 6 (converges to perfect fixed point 6 without being perfect)
    aspiring_ok = all((aliquot_s(95) == 25, aliquot_s(25) == 6, aliquot_s(6) == 6))

    drivers = verify_prime_power_driver_classification_bound(24)
    lehmer276 = trace_lehmer276_driver_trajectory(25)

    all_passed = all((
        all(c["verified"] for c in perfect_cycles),
        all(c["verified"] for c in amicable_cycles),
        amicable_pair_match,
        poulet_5["verified"],
        poulet_28["verified"],
        terminating_control_ok,
        aspiring_ok,
        drivers["verified"],
        lehmer276["verified"],
    ))
    return {
        "perfect_fixed_points_ok": all(c["verified"] for c in perfect_cycles),
        "amicable_pairs_certified": len(amicable_cycles),
        "amicable_all_ok": all((all(c["verified"] for c in amicable_cycles), amicable_pair_match)),
        "poulet_5_cycle": poulet_5,
        "poulet_28_cycle": poulet_28,
        "terminating_12_orbit": term_seq,
        "terminating_control_ok": terminating_control_ok,
        "aspiring_95_25_6_ok": aspiring_ok,
        "guy_selfridge_driver_classification": drivers,
        "lehmer_276_driver_trajectory": lehmer276,
        "all_passed": all_passed,
    }


# ============================================================================
# 6. Canonical Certificate Construction & Strict Fail-Closed Verification
# ============================================================================

def build_certificate() -> dict[str, Any]:
    t1 = certify_theorem1_quasi_modular_bridge(36)
    t2 = certify_theorem2_mersenne_and_euclid_euler()
    t3 = certify_theorem3_aliquot_and_drivers()
    all_ok = all((t1["all_passed"], t2["all_passed"], t3["all_passed"]))
    payload: dict[str, Any] = {
        "audit_id": "AUDIT-122A",
        "oracle_class": "exact",
        "honest_novelty_grade": "N1",
        "theorem1_quasi_modular_e2_e4_leech": t1,
        "theorem2_mersenne_lucas_lehmer_euclid_euler": t2,
        "theorem3_aliquot_dynamics_drivers_lehmer276": t3,
        "all_passed": all_ok,
    }
    payload_sha = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    envelope = {
        "schema": CERT_SCHEMA,
        "track_id": CERT_TRACK_ID,
        "payload_sha256": payload_sha,
        "payload": payload,
    }
    cert_sha = hashlib.sha256(canonical_json_bytes(envelope)).hexdigest()
    return {
        "schema": CERT_SCHEMA,
        "track_id": CERT_TRACK_ID,
        "payload_sha256": payload_sha,
        "certificate_sha256": cert_sha,
        "payload": payload,
    }


def validate_certificate_payload(cert_obj: Any) -> dict[str, Any]:
    if type(cert_obj) is not dict:
        raise PerfectModularError("CERT_NOT_DICT", "Certificate root must be a JSON object")
    if set(cert_obj.keys()) != _CERT_KEYS:
        raise PerfectModularError("CERT_KEYS_MISMATCH", "Certificate top-level keys mismatch")
    if cert_obj["schema"] != CERT_SCHEMA:
        raise PerfectModularError("CERT_SCHEMA_MISMATCH", "Certificate schema mismatch")
    if cert_obj["track_id"] != CERT_TRACK_ID:
        raise PerfectModularError("CERT_TRACK_MISMATCH", "Certificate track_id mismatch")
    given_p_sha = require_hex64_lower_ascii(cert_obj["payload_sha256"], "payload_sha256")
    given_c_sha = require_hex64_lower_ascii(cert_obj["certificate_sha256"], "certificate_sha256")
    payload = cert_obj["payload"]
    if type(payload) is not dict:
        raise PerfectModularError("PAYLOAD_NOT_DICT", "Certificate payload must be a JSON object")
    _validate_json_tree_iterative(payload)

    recomputed_p_sha = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    if not hmac.compare_digest(given_p_sha, recomputed_p_sha):
        raise PerfectModularError("PAYLOAD_SHA_MISMATCH", "payload_sha256 does not match payload")

    envelope = {
        "schema": CERT_SCHEMA,
        "track_id": CERT_TRACK_ID,
        "payload_sha256": given_p_sha,
        "payload": payload,
    }
    recomputed_c_sha = hashlib.sha256(canonical_json_bytes(envelope)).hexdigest()
    if not hmac.compare_digest(given_c_sha, recomputed_c_sha):
        raise PerfectModularError("CERT_SHA_MISMATCH", "certificate_sha256 does not match envelope")

    expected = build_certificate()
    if not hmac.compare_digest(given_c_sha, expected["certificate_sha256"]):
        raise PerfectModularError("CANONICAL_CERT_MISMATCH", "certificate_sha256 differs from live oracle")

    return {
        "status": "PASS",
        "valid": True,
        "schema": CERT_SCHEMA,
        "track_id": CERT_TRACK_ID,
        "payload_sha256": expected["payload_sha256"],
        "certificate_sha256": expected["certificate_sha256"],
    }


def verify_certificate_file(path: Path) -> dict[str, Any]:
    text = read_regular_utf8_file(path)
    parsed = parse_strict_json_text(text, require_object=True)
    res = validate_certificate_payload(parsed)
    canonical_text = canonical_json_bytes(parsed).decode("utf-8") + "\n"
    if text != canonical_text:
        raise PerfectModularError("NONCANONICAL_CERT_BYTES", "Certificate file is not canonical LF-terminated JSON")
    return res
