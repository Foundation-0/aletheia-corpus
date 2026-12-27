#!/usr/bin/env python3
"""Independent decision procedure for the theta-v1 statement format.

Written from the format description only. It shares no code with
statement_bound_verifier.py and avoids its building blocks: a hand-written
recursive-descent JSON reader instead of the json module, integer arithmetic on
a common denominator instead of Fraction, and a complementary-slackness test
instead of comparing two objective values.
"""

import hashlib

LIMIT_BYTES = 1048576
LIMIT_NESTING = 16
LIMIT_DIGITS = 4000
LIMIT_SIDE = 256
DIGITS = "0123456789"
LABEL_CHARS = frozenset("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_.:^*/ -")


class Malformed(Exception):
    pass


class OtherStatement(Exception):
    pass


class Disproved(Exception):
    pass


class Token:
    """An integer literal, kept apart from Python int so bool cannot mix in."""

    def __init__(self, value):
        self.value = value


TRUE, FALSE, NULL = object(), object(), object()


class Reader:
    def __init__(self, text):
        self.s = text
        self.i = 0

    def peek(self):
        return self.s[self.i] if self.i < len(self.s) else ""

    def space(self):
        while self.i < len(self.s) and self.s[self.i] in " \t\r\n":
            self.i += 1

    def expect(self, ch):
        if self.peek() != ch:
            raise Malformed("expected " + ch)
        self.i += 1

    def document(self):
        self.space()
        value = self.value(0)
        self.space()
        if self.i != len(self.s):
            raise Malformed("trailing data")
        return value

    def value(self, depth):
        ch = self.peek()
        if ch == '"':
            return self.string()
        if ch == "{" or ch == "[":
            if depth >= LIMIT_NESTING:
                raise Malformed("nesting")
            return self.object(depth + 1) if ch == "{" else self.array(depth + 1)
        if ch and (ch == "-" or ch in DIGITS):
            return self.integer()
        for word, value in (("true", TRUE), ("false", FALSE), ("null", NULL)):
            if self.s.startswith(word, self.i):
                self.i += len(word)
                return value
        raise Malformed("value")

    def object(self, depth):
        self.expect("{")
        out = {}
        self.space()
        if self.peek() == "}":
            self.i += 1
            return out
        while True:
            self.space()
            key = self.string()
            if key in out:
                raise Malformed("repeated key")
            self.space()
            self.expect(":")
            self.space()
            out[key] = self.value(depth)
            self.space()
            if self.peek() == ",":
                self.i += 1
                continue
            self.expect("}")
            return out

    def array(self, depth):
        self.expect("[")
        out = []
        self.space()
        if self.peek() == "]":
            self.i += 1
            return out
        while True:
            self.space()
            out.append(self.value(depth))
            self.space()
            if self.peek() == ",":
                self.i += 1
                continue
            self.expect("]")
            return out

    def integer(self):
        negative = self.peek() == "-"
        if negative:
            self.i += 1
        start = self.i
        while self.peek() and self.peek() in DIGITS:
            self.i += 1
        digits = self.s[start:self.i]
        if not digits or (digits[0] == "0" and len(digits) > 1):
            raise Malformed("integer")
        if self.peek() and self.peek() in ".eE":
            raise Malformed("not an integer literal")
        return Token(natural(digits) * (-1 if negative else 1))

    def hex4(self):
        chunk = self.s[self.i:self.i + 4]
        if len(chunk) != 4:
            raise Malformed("escape")
        value = 0
        for ch in chunk:
            pos = "0123456789abcdef".find(ch.lower()) if ch.isascii() else -1
            if pos < 0:
                raise Malformed("escape")
            value = value * 16 + pos
        self.i += 4
        return value

    def string(self):
        self.expect('"')
        out = []
        while True:
            ch = self.peek()
            if not ch or ord(ch) < 32:
                raise Malformed("string")
            self.i += 1
            if ch == '"':
                return "".join(out)
            if ch != "\\":
                out.append(ch)
                continue
            esc = self.peek()
            self.i += 1
            if esc and esc in '"\\/':
                out.append(esc)
            elif esc and esc in "bfnrt":
                out.append({"b": "\b", "f": "\f", "n": "\n", "r": "\r", "t": "\t"}[esc])
            elif esc == "u":
                unit = self.hex4()
                if 0xD800 <= unit < 0xDC00:
                    if self.s[self.i:self.i + 2] != "\\u":
                        raise Malformed("surrogate")
                    self.i += 2
                    low = self.hex4()
                    if not 0xDC00 <= low < 0xE000:
                        raise Malformed("surrogate")
                    unit = 0x10000 + (unit - 0xD800) * 1024 + (low - 0xDC00)
                elif 0xDC00 <= unit < 0xE000:
                    raise Malformed("surrogate")
                out.append(chr(unit))
            else:
                raise Malformed("escape")


def natural(digits):
    if len(digits) > LIMIT_DIGITS:
        raise Malformed("too many digits")
    value = 0
    for ch in digits:
        value = value * 10 + DIGITS.index(ch)
    return value


def gcd(a, b):
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def number(node):
    """Return (p, q) in lowest terms with q > 0."""
    if isinstance(node, Token):
        return node.value, 1
    if not isinstance(node, str):
        raise Malformed("not a rational")
    body = node[1:] if node.startswith("-") else node
    parts = body.split("/")
    if len(parts) > 2:
        raise Malformed("rational")
    for part in parts:
        if not part or any(ch not in DIGITS for ch in part):
            raise Malformed("rational")
        if part[0] == "0" and len(part) > 1:
            raise Malformed("leading zero")
    p = natural(parts[0]) * (-1 if node.startswith("-") else 1)
    q = natural(parts[1]) if len(parts) == 2 else 1
    if q == 0:
        raise Malformed("zero denominator")
    g = gcd(p, q)
    return p // g, q // g


def numbers(node):
    if not isinstance(node, list) or not node or len(node) > LIMIT_SIDE:
        raise Malformed("vector")
    return [number(item) for item in node]


def table(node, rows, cols):
    if not isinstance(node, list) or len(node) != rows:
        raise Malformed("rows")
    out = [numbers(row) for row in node]
    for row in out:
        if len(row) != cols:
            raise Malformed("columns")
    return out


def name(node):
    if not isinstance(node, str) or not 0 < len(node) < 65 or set(node) - LABEL_CHARS:
        raise Malformed("label")
    return node


def names(node, count):
    if not isinstance(node, list) or len(node) != count:
        raise Malformed("labels")
    out = [name(item) for item in node]
    if len(frozenset(out)) < count:
        raise Malformed("repeated label")
    return out


def hexdigest(node):
    if not isinstance(node, str) or len(node) != 64 or set(node) - set("0123456789abcdef"):
        raise Malformed("digest")
    return node


def read(raw):
    if len(raw) > LIMIT_BYTES:
        raise Malformed("size")
    try:
        text = str(raw, "utf-8")
    except UnicodeError:
        raise Malformed("encoding") from None
    top = Reader(text).document()
    if not isinstance(top, dict):
        raise Malformed("top level")
    return top


def show(pq):
    return '"%d"' % pq[0] if pq[1] == 1 else '"%d/%d"' % pq


def statement_digest(st):
    def row(items):
        return "[" + ",".join(items) + "]"

    def quoted(items):
        return row('"' + item + '"' for item in items)

    text = (
        '{"A":' + row(row(map(show, r)) for r in st["A"])
        + ',"b":' + row(map(show, st["b"]))
        + ',"bound":' + show(st["bound"])
        + ',"c":' + row(map(show, st["c"]))
        + ',"order":' + quoted(st["order"])
        + ',"schema":"theta-v1","sense":"max","units":"' + st["units"]
        + '","variables":' + quoted(st["variables"]) + "}"
    )
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def read_statement(raw):
    top = read(raw)
    if sorted(top) != ["A", "b", "bound", "c", "order", "schema", "sense",
                       "sha256", "units", "variables"]:
        raise Malformed("manifest keys")
    if top["schema"] != "theta-v1" or top["sense"] != "max":
        raise Malformed("schema or sense")
    b, c = numbers(top["b"]), numbers(top["c"])
    return {
        "A": table(top["A"], len(b), len(c)), "b": b, "c": c,
        "bound": number(top["bound"]), "units": name(top["units"]), "sense": "max",
        "variables": names(top["variables"], len(c)), "order": names(top["order"], len(b)),
        "sha256": hexdigest(top["sha256"]),
    }


def read_witness(raw):
    top = read(raw)
    left = dict(top)
    try:
        b, c = numbers(left.pop("b")), numbers(left.pop("c"))
        out = {"b": b, "c": c, "A": table(left.pop("A"), len(b), len(c)),
               "x": numbers(left.pop("primal_x")), "y": numbers(left.pop("dual_y")),
               "bound": number(left.pop("claimed_optimum"))}
    except KeyError:
        raise Malformed("missing key") from None
    if len(out["x"]) != len(c) or len(out["y"]) != len(b):
        raise Malformed("length")
    if not isinstance(left.pop("problem", ""), str):
        raise Malformed("problem")
    readers = {"variables": lambda v: names(v, len(c)), "order": lambda v: names(v, len(b)),
               "sense": name, "units": name, "statement_sha256": hexdigest}
    for key, node in left.items():
        if key not in readers:
            raise Malformed("unknown key")
        out[key] = readers[key](node)
    return out


def scale(values):
    """Integers over one common positive denominator."""
    common = 1
    for _, q in values:
        common = common // gcd(common, q) * q
    return [p * (common // q) for p, q in values], common


def optimal(w):
    m, n = len(w["b"]), len(w["c"])
    x, dx = scale(w["x"])
    y, dy = scale(w["y"])
    flat, d = scale([v for row in w["A"] for v in row] + w["b"] + w["c"] + [w["bound"]])
    A = [flat[i * n:(i + 1) * n] for i in range(m)]
    b, c, bound = flat[m * n:m * n + m], flat[m * n + m:-1], flat[-1]
    row_slack = [b[i] * dx - sum(A[i][j] * x[j] for j in range(n)) for i in range(m)]
    col_slack = [sum(A[i][j] * y[i] for i in range(m)) - c[j] * dy for j in range(n)]
    if min(x) < 0 or min(y) < 0 or min(row_slack) < 0 or min(col_slack) < 0:
        raise Disproved("infeasible")
    # All products are nonnegative, so the duality gap vanishes iff each one does.
    if any(p and q for p, q in zip(y, row_slack)) or any(p and q for p, q in zip(x, col_slack)):
        raise Disproved("complementary slackness fails")
    if sum(p * q for p, q in zip(c, x)) != bound * dx or d < 1:
        raise Disproved("value differs from the bound")


def decide(manifest_raw, pin, witness_raw, bind=True):
    try:
        if bind:
            hexdigest(pin)
            st = read_statement(manifest_raw)
        w = read_witness(witness_raw)
        if bind:
            digest = statement_digest(st)
            if not digest == st["sha256"] == pin:
                raise OtherStatement("digest")
            if any(w[k] != st[k] for k in ("A", "b", "c", "bound")):
                raise OtherStatement("coefficients or bound")
            if any(k in w and w[k] != st[k] for k in ("variables", "order", "sense", "units")):
                raise OtherStatement("labels")
            if w.get("statement_sha256", digest) != digest:
                raise OtherStatement("witness digest")
        optimal(w)
    except Malformed:
        return "SCHEMA_REJECT"
    except OtherStatement:
        return "BINDING_MISMATCH"
    except Disproved:
        return "MATH_REJECT"
    except Exception:
        return "EXEC_ERROR"
    return "ACCEPT"


# --- enclosures by other routes ------------------------------------------------

def floor_div(p, q):
    quotient, _ = divmod(p, q)
    return quotient


def ceil_div(p, q):
    quotient, remainder = divmod(p, q)
    return quotient + (1 if remainder else 0)


def mul_by_signs(a, b, c, d, base):
    """Product of [a,b] and [c,d] by the nine sign cases."""
    if base < 1 or a > b or c > d:
        raise ValueError("bad interval")
    if a >= 0:
        lo, hi = (a * c, b * d) if c >= 0 else (b * c, a * d) if d <= 0 else (b * c, b * d)
    elif b <= 0:
        lo, hi = (a * d, b * c) if c >= 0 else (b * d, a * c) if d <= 0 else (a * d, a * c)
    elif c >= 0:
        lo, hi = a * d, b * d
    elif d <= 0:
        lo, hi = b * c, a * c
    else:
        lo, hi = min(a * d, b * c), max(a * c, b * d)
    return floor_div(lo, base), ceil_div(hi, base)


def log1p_termwise(p, q, order, base):
    """log(1 + p/q), rounding every term outward in integers. Needs |p| < q."""
    if q < 1 or abs(p) >= q or order < 1 or base < 1:
        raise ValueError("domain")
    lo = hi = 0
    for j in range(1, order + 1):
        num, den = (p ** j if j % 2 else -(p ** j)) * base, j * q ** j
        lo += floor_div(num, den)
        hi += ceil_div(num, den)
    # |t|^(N+1) / ((N+1)(1-|t|)) = |p|^(N+1) / ((N+1) q^N (q-|p|))
    tail = ceil_div(abs(p) ** (order + 1) * base, (order + 1) * q ** order * (q - abs(p)))
    return lo - tail, hi + tail


def exp_termwise(p, q, order, base):
    """exp(p/q) for either sign from a geometric tail. Needs |p| <= q."""
    if q < 1 or abs(p) > q or order < 1 or base < 1:
        raise ValueError("domain")
    lo = hi = base
    fact = 1
    for k in range(1, order + 1):
        fact *= k
        lo += floor_div(p ** k * base, fact * q ** k)
        hi += ceil_div(p ** k * base, fact * q ** k)
    # tail <= u^(N+1)/(N+1)! * 1/(1 - u/(N+2)) with u = |p|/q
    n = order
    tail = ceil_div(abs(p) ** (n + 1) * base * (n + 2) * q,
                    fact * (n + 1) * q ** (n + 1) * ((n + 2) * q - abs(p)))
    return lo - tail, hi + tail
