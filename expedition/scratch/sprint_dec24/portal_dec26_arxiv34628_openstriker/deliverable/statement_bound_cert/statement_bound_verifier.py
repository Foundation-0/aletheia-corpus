#!/usr/bin/env python3
"""Statement-bound exact LP optimality verifier (Python 3.9+, stdlib only).

The target theta is a manifest file whose canonical SHA-256 digest is supplied
separately by the caller. The witness is untrusted. Both files are decoded by
a strict JSON reader, the witness statement is compared with theta entry by
entry, and only then is the primal-dual argument checked in exact arithmetic.

theta asserts: max { c.x : A x <= b, x >= 0 } = bound.

Statuses are checked in this order and never merged:
  SCHEMA_REJECT     the bytes do not encode an admissible manifest or witness
  BINDING_MISMATCH  well formed, but about a different statement than theta
  MATH_REJECT       about theta, but the primal-dual argument fails
  ACCEPT            about theta and the argument holds
  EXEC_ERROR        the check did not run to completion; says nothing about it

Usage:
  statement_bound_verifier.py --manifest M.json --pin SHA256 --witness W.json
  statement_bound_verifier.py --print-digest M.json
"""

import argparse
import hashlib
import json
import re
import sys
from fractions import Fraction

ACCEPT = "ACCEPT"
MATH_REJECT = "MATH_REJECT"
SCHEMA_REJECT = "SCHEMA_REJECT"
BINDING_MISMATCH = "BINDING_MISMATCH"
EXEC_ERROR = "EXEC_ERROR"
# 1 and 2 are left out: an uncaught exception exits 1 and a usage error exits 2.
EXIT_CODES = {ACCEPT: 0, MATH_REJECT: 10, SCHEMA_REJECT: 11,
              BINDING_MISMATCH: 12, EXEC_ERROR: 13}

MAX_BYTES = 1 << 20
MAX_DEPTH = 16
MAX_DIGITS = 4000  # below the 4300 digit default limit of int(str)
MAX_DIM = 256

RATIONAL = re.compile(r"-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?")
LABEL = re.compile(r"[A-Za-z0-9_.:^*/ -]{1,64}")
DIGEST = re.compile(r"[0-9a-f]{64}")

MANIFEST_KEYS = {"schema", "variables", "order", "A", "b", "c", "sense",
                 "bound", "units", "sha256"}
WITNESS_REQUIRED = {"A", "b", "c", "primal_x", "dual_y", "claimed_optimum"}
WITNESS_OPTIONAL = {"problem", "variables", "order", "sense", "units",
                    "statement_sha256"}


class Verdict(Exception):
    def __init__(self, status, reason):
        super().__init__(reason)
        self.status = status
        self.reason = reason


def schema(reason):
    return Verdict(SCHEMA_REJECT, reason)


# --- strict decoding ---------------------------------------------------------

def _refuse_number(token):
    raise schema("non-integer JSON number " + token[:40])


def _exact_int(token):
    if len(token.lstrip("-")) > MAX_DIGITS:
        raise schema("integer token too long")
    return int(token)


def _unique_object(pairs):
    out = {}
    for key, value in pairs:
        if key in out:
            raise schema("duplicate JSON key")
        out[key] = value
    return out


def _check_depth(text):
    depth, in_string, escaped = 0, False, False
    for ch in text:
        if in_string:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_string = False
        elif ch == '"':
            in_string = True
        elif ch in "[{":
            depth += 1
            if depth > MAX_DEPTH:
                raise schema("nesting too deep")
        elif ch in "]}":
            depth -= 1


def _check_text(value):
    if isinstance(value, str):
        try:
            value.encode("utf-8")
        except UnicodeEncodeError:
            raise schema("unpaired surrogate") from None
    elif isinstance(value, list):
        for item in value:
            _check_text(item)
    elif isinstance(value, dict):
        for key, item in value.items():
            _check_text(key)
            _check_text(item)


def decode(raw):
    if len(raw) > MAX_BYTES:
        raise schema("file too large")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        raise schema("not UTF-8") from None
    _check_depth(text)
    try:
        data = json.loads(text, parse_float=_refuse_number,
                          parse_constant=_refuse_number, parse_int=_exact_int,
                          object_pairs_hook=_unique_object)
    except json.JSONDecodeError:
        raise schema("invalid JSON") from None
    if type(data) is not dict:
        raise schema("top level must be an object")
    _check_text(data)
    return data


def rational(value, where):
    # type() and not isinstance(): bool is a subclass of int.
    if type(value) is int:
        return Fraction(value)
    if type(value) is not str or RATIONAL.fullmatch(value) is None:
        raise schema(where + ": need an integer or a string p/q with q > 0")
    num, _, den = value.partition("/")
    if len(num.lstrip("-")) > MAX_DIGITS or len(den) > MAX_DIGITS:
        raise schema(where + ": too many digits")
    return Fraction(int(num), int(den) if den else 1)


def vector(value, where):
    if type(value) is not list or not 1 <= len(value) <= MAX_DIM:
        raise schema(where + ": need a non-empty list")
    return [rational(v, where) for v in value]


def matrix(value, rows, cols):
    if type(value) is not list or len(value) != rows:
        raise schema("A: wrong number of rows")
    out = [vector(row, "A") for row in value]
    if any(len(row) != cols for row in out):
        raise schema("A: wrong row length")
    return out


def label(value, where):
    if type(value) is not str or LABEL.fullmatch(value) is None:
        raise schema(where + ": bad label")
    return value


def labels(value, where, count):
    if type(value) is not list or len(value) != count:
        raise schema(where + ": wrong number of labels")
    out = [label(v, where) for v in value]
    if len(set(out)) != count:
        raise schema(where + ": repeated label")
    return out


def digest_text(value, where):
    if type(value) is not str or DIGEST.fullmatch(value) is None:
        raise schema(where + ": need 64 lowercase hex digits")
    return value


# --- statement ---------------------------------------------------------------

def canonical_digest(theta):
    """SHA-256 of sorted-key compact ASCII JSON, rationals in lowest terms."""
    body = {
        "schema": "theta-v1",
        "variables": theta["variables"],
        "order": theta["order"],
        "A": [[str(v) for v in row] for row in theta["A"]],
        "b": [str(v) for v in theta["b"]],
        "c": [str(v) for v in theta["c"]],
        "sense": theta["sense"],
        "bound": str(theta["bound"]),
        "units": theta["units"],
    }
    text = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return hashlib.sha256(text.encode("ascii")).hexdigest()


def parse_manifest(raw, need_digest=True):
    data = decode(raw)
    keys = set(data)
    if keys != MANIFEST_KEYS and (need_digest or keys != MANIFEST_KEYS - {"sha256"}):
        raise schema("manifest keys differ from theta-v1")
    if data["schema"] != "theta-v1":
        raise schema("unknown manifest schema")
    if data["sense"] != "max":
        raise schema("sense: only max is supported")
    b = vector(data["b"], "b")
    c = vector(data["c"], "c")
    theta = {
        "variables": labels(data["variables"], "variables", len(c)),
        "order": labels(data["order"], "order", len(b)),
        "A": matrix(data["A"], len(b), len(c)),
        "b": b, "c": c, "sense": "max",
        "bound": rational(data["bound"], "bound"),
        "units": label(data["units"], "units"),
    }
    theta["digest"] = canonical_digest(theta)
    if "sha256" in data:
        theta["embedded"] = digest_text(data["sha256"], "sha256")
    return theta


def parse_witness(raw):
    data = decode(raw)
    keys = set(data)
    if not WITNESS_REQUIRED <= keys or not keys <= WITNESS_REQUIRED | WITNESS_OPTIONAL:
        raise schema("witness keys")
    b = vector(data["b"], "b")
    c = vector(data["c"], "c")
    wit = {
        "A": matrix(data["A"], len(b), len(c)), "b": b, "c": c,
        "x": vector(data["primal_x"], "primal_x"),
        "y": vector(data["dual_y"], "dual_y"),
        "claimed": rational(data["claimed_optimum"], "claimed_optimum"),
    }
    if len(wit["x"]) != len(c) or len(wit["y"]) != len(b):
        raise schema("witness vector length")
    if "problem" in data and type(data["problem"]) is not str:
        raise schema("problem: need a string")
    if "variables" in data:
        wit["variables"] = labels(data["variables"], "variables", len(c))
    if "order" in data:
        wit["order"] = labels(data["order"], "order", len(b))
    for key in ("sense", "units"):
        if key in data:
            wit[key] = label(data[key], key)
    if "statement_sha256" in data:
        wit["digest"] = digest_text(data["statement_sha256"], "statement_sha256")
    return wit


def check_binding(theta, wit, pin):
    if theta["embedded"] != theta["digest"]:
        raise Verdict(BINDING_MISMATCH, "manifest digest does not match its content")
    if theta["digest"] != pin:
        raise Verdict(BINDING_MISMATCH, "manifest is not the pinned statement")
    for key in ("A", "b", "c"):
        if wit[key] != theta[key]:
            raise Verdict(BINDING_MISMATCH, key + " differs from the pinned statement")
    if wit["claimed"] != theta["bound"]:
        raise Verdict(BINDING_MISMATCH, "claimed_optimum differs from the pinned bound")
    for key in ("variables", "order", "sense", "units", "digest"):
        if key in wit and wit[key] != theta[key]:
            raise Verdict(BINDING_MISMATCH, key + " differs from the pinned statement")


def dot(u, v):
    return sum((p * q for p, q in zip(u, v)), Fraction(0))


def check_optimality(A, b, c, bound, x, y):
    if any(v < 0 for v in x):
        raise Verdict(MATH_REJECT, "negative primal entry")
    if any(dot(row, x) > rhs for row, rhs in zip(A, b)):
        raise Verdict(MATH_REJECT, "primal constraint violated")
    if any(v < 0 for v in y):
        raise Verdict(MATH_REJECT, "negative dual entry")
    if any(dot(col, y) < cost for col, cost in zip(zip(*A), c)):
        raise Verdict(MATH_REJECT, "dual constraint violated")
    if dot(c, x) != bound or dot(b, y) != bound:
        raise Verdict(MATH_REJECT, "objective values do not meet the bound")


def verify(manifest_raw, pin, witness_raw, bind=True):
    """Return {status, reason, statement}. bind=False is the parser-only arm."""
    digest = None
    try:
        if bind:
            digest_text(pin, "pin")
            theta = parse_manifest(manifest_raw)
            wit = parse_witness(witness_raw)
            check_binding(theta, wit, pin)
            digest = theta["digest"]
        else:
            wit = parse_witness(witness_raw)
        check_optimality(wit["A"], wit["b"], wit["c"], wit["claimed"], wit["x"], wit["y"])
    except Verdict as exc:
        return {"status": exc.status, "reason": exc.reason, "statement": digest}
    except Exception as exc:
        return {"status": EXEC_ERROR, "reason": type(exc).__name__, "statement": None}
    return {"status": ACCEPT, "reason": "primal and dual meet the bound", "statement": digest}


# --- enclosures --------------------------------------------------------------

def _need_int(*values):
    if any(type(v) is not int for v in values):
        raise ValueError("scaled endpoints must be integers")


def mul_outward(a_lo, a_hi, b_lo, b_hi, base):
    """Enclose the product of two independent base-scaled intervals."""
    _need_int(a_lo, a_hi, b_lo, b_hi, base)
    if base <= 0:
        raise ValueError("base must be positive")
    if a_lo > a_hi or b_lo > b_hi:
        raise ValueError("reversed interval")
    corners = (a_lo * b_lo, a_lo * b_hi, a_hi * b_lo, a_hi * b_hi)
    return min(corners) // base, -((-max(corners)) // base)


def _outward(lo, hi, base):
    lo, hi = lo * base, hi * base
    return lo.numerator // lo.denominator, -((-hi.numerator) // hi.denominator)


def log1p_enclosure(t, order, base):
    """Base-scaled integer bracket of log(1+t) for a Fraction t, |t| < 1.

    |sum_{j>N} (-1)^(j+1) t^j / j| <= |t|^(N+1) / ((N+1)(1-|t|)).
    """
    _need_int(order, base)
    t = Fraction(t)
    if order < 1 or base <= 0 or abs(t) >= 1:
        raise ValueError("need order >= 1, base > 0 and |t| < 1")
    total, power = Fraction(0), Fraction(1)
    for j in range(1, order + 1):
        power *= t
        total += Fraction(power if j % 2 else -power, j)
    tail = Fraction(abs(t) ** (order + 1), (order + 1) * (1 - abs(t)))
    return _outward(total - tail, total + tail, base)


def exp_enclosure(x, order, base):
    """Base-scaled integer bracket of exp(x) for a Fraction x, |x| <= 1.

    For 0 <= u <= 1: S_N(u) <= e^u <= S_N(u) + 3 u^(N+1)/(N+1)!.
    Negative arguments take reciprocals, which swaps the two bounds.
    """
    _need_int(order, base)
    x = Fraction(x)
    if order < 1 or base <= 0 or abs(x) > 1:
        raise ValueError("need order >= 1, base > 0 and |x| <= 1")
    u, total, term = abs(x), Fraction(1), Fraction(1)
    for k in range(1, order + 1):
        term *= u * Fraction(1, k)
        total += term
    lo, hi = total, total + 3 * term * u * Fraction(1, order + 1)
    if x < 0:
        lo, hi = Fraction(1, hi), Fraction(1, lo)
    return _outward(lo, hi, base)


def main(argv=None):
    ap = argparse.ArgumentParser(description="Statement-bound exact LP verifier")
    ap.add_argument("--manifest")
    ap.add_argument("--pin", help="expected statement SHA-256, from a trusted channel")
    ap.add_argument("--witness")
    ap.add_argument("--print-digest", metavar="MANIFEST",
                    help="print the canonical digest of a manifest, sha256 key optional")
    args = ap.parse_args(argv)
    try:
        if args.print_digest:
            with open(args.print_digest, "rb") as handle:
                print(parse_manifest(handle.read(), need_digest=False)["digest"])
            return 0
        if not (args.manifest and args.pin and args.witness):
            ap.error("--manifest, --pin and --witness are all required")
        with open(args.manifest, "rb") as handle:
            manifest_raw = handle.read(MAX_BYTES + 1)
        with open(args.witness, "rb") as handle:
            witness_raw = handle.read(MAX_BYTES + 1)
        result = verify(manifest_raw, args.pin, witness_raw)
    except Verdict as exc:
        result = {"status": exc.status, "reason": exc.reason, "statement": None}
    except OSError as exc:
        result = {"status": EXEC_ERROR, "reason": type(exc).__name__, "statement": None}
    print(json.dumps(result, sort_keys=True))
    return EXIT_CODES[result["status"]]


if __name__ == "__main__":
    raise SystemExit(main())
