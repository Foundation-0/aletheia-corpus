"""Exact check of the tabulated certificates of Appendix B (proof of the corner inequalities).

Run with Python 3 (standard library only), from this directory:

    python3 -I check_certificates.py                      # check, and compare the paper's tables
    python3 -I check_certificates.py --write-tex FILE     # check, then (re)write the LaTeX tables

The certificates are read from corner_certificates.json next to this script; the
"format" field of that file documents its layout. For every certificate the script

  (a) adds the rows with their weights and checks, identically in a, that the sum is
      the stated result (every term T_i cancels; the coefficient of P = F(D) and the
      constant and a-parts agree);
  (b) re-expands every row from its source (a merge, a reflection, eq. (win-scale), a
      bracket, ...) as a linear form in values of F, and checks that the row is exactly
      that expansion; every side condition of the source is affine in a and is checked
      at both endpoints of the range of a, hence holds on the whole range;
  (c) evaluates the final bound at the endpoints of the range, at the listed kinks and
      at the listed extra points, and compares it with the target;
  (d) checks that the target is coefP * B exactly, and that (D, B, e)/L is the corner of
      the certificate's row (encoded once below, in ROWS) or a low corner (t_m, B_m).

Then, for the case analysis as a whole (the "cases" of the JSON, printed as the coverage
table of the paper), it checks that
  (e) the reduction excludes every N >= excl in each row ("Bounding N"), and the rows have
      exactly the cases N = 2, ..., excl - 1;
  (f) in each case, the ranges of its certificates (converted to the units L of the case),
      the ranges of its case splits and the ranges proved in the text cover the whole range
      [D/(N+1), D/N] of a; every non-intermediate certificate is in exactly one case; the
      ranges proved in the text are exactly those fixed in the script (TEXT_RANGES);
  (g) for each case split, the certificates of every branch cover the range of the split
      exactly (so both branches cover the same range) and use the hypothesis of the branch;
      every hypothesis used by a certificate is the case of its branch or a fact listed as
      established in the text.

Times are affine in a: c + k*a (rescaled units, a stands for A = La). F(t) = 0 for
t <= a (Lemma win-slices), so a value F(t) with t <= a on the whole range is replaced by
0 in every expansion ("vanishing values"; they are listed under the terms table). The
script checks the linear algebra and the side conditions; the validity of each kind of
primitive inequality is proved in the text (Section 6 and Appendix B). The natural-form
column of the tables is descriptive: it is generated from the source unless a row gives
its own text, and such hand-written texts are listed, each next to a description of the
checked source, at the end of the output (they are not compared by machine).

Without --write-tex, the script prints the SHA-256 of the LaTeX tables it generates and,
when the paper source is present (../sec/appB_certtables.tex, as in the full arXiv source),
checks that this file is byte-identical to them, so the tables in the paper are the JSON;
it then also compares ROWS with the staircase table and the table of corners of the paper.
The certificates themselves are checked from the JSON alone.
"""
if not __debug__:
    raise RuntimeError("Enable assertions (do not run with -O).")

import json
import hashlib
import os
import re
import sys
from fractions import Fraction as Q

HERE = os.path.dirname(os.path.abspath(__file__))
JSON_PATH = os.path.join(HERE, "corner_certificates.json")
TEX_PATH = os.path.join(HERE, os.pardir, "sec", "appB_certtables.tex")


class CertError(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise CertError(msg)


# ----------------------------------------------------------------------------
# Numbers, times, linear forms
# ----------------------------------------------------------------------------

def num(x):
    if isinstance(x, bool):
        raise CertError("boolean where a number was expected")
    if isinstance(x, (int, Q)):
        return Q(x)
    if isinstance(x, str) and re.fullmatch(r"\s*-?\d+(\s*/\s*\d+)?\s*", x):
        return Q(x.replace(" ", ""))
    raise CertError("not a rational number (use an integer or a string 'p/q'): %r" % (x,))


_TOK = re.compile(r"\s*([+-])?\s*(\d+(?:/\d+)?)?\s*(a)?\s*")


def tm(x):
    """A time c + k*a, given as a number, a string like '243-3a', '3a-66', 'a/2'? (no: '1/2a'),
    or a pair [c, k]. Returns (c, k) with Fractions."""
    if isinstance(x, (list, tuple)):
        need(len(x) == 2, "time pair must have two entries: %r" % (x,))
        return (num(x[0]), num(x[1]))
    if isinstance(x, int) and not isinstance(x, bool):
        return (Q(x), Q(0))
    need(isinstance(x, str) and x.strip(), "bad time %r" % (x,))
    s = x.replace(" ", "")
    pos, c, k = 0, Q(0), Q(0)
    first = True
    while pos < len(s):
        m = _TOK.match(s, pos)
        need(m and m.end() > pos, "cannot parse time %r" % (x,))
        sign, n, a = m.groups()
        need(sign or first, "cannot parse time %r" % (x,))
        need(n or a, "cannot parse time %r" % (x,))
        v = Q(n) if n else Q(1)
        if sign == "-":
            v = -v
        if a:
            k += v
        else:
            c += v
        pos = m.end()
        first = False
    return (c, k)


def tadd(*ts):
    return (sum((t[0] for t in ts), Q(0)), sum((t[1] for t in ts), Q(0)))


def tsub(s, t):
    return (s[0] - t[0], s[1] - t[1])


def tmul(n, t):
    return (Q(n) * t[0], Q(n) * t[1])


class Lin:
    """Linear form: keys ('F', c, k) for F(c + k a), '1' (constant), 'a'."""

    def __init__(self, d=None):
        self.d = {k: Q(v) for k, v in (d or {}).items() if v}

    def __add__(self, o):
        o = aslin(o)
        d = dict(self.d)
        for k, v in o.d.items():
            d[k] = d.get(k, Q(0)) + v
        return Lin(d)

    __radd__ = __add__

    def __neg__(self):
        return self * -1

    def __sub__(self, o):
        return self + (-aslin(o))

    def __rsub__(self, o):
        return aslin(o) + (-self)

    def __mul__(self, c):
        return Lin({k: v * Q(c) for k, v in self.d.items()})

    __rmul__ = __mul__

    def __eq__(self, o):
        return self.d == aslin(o).d

    def atoms(self):
        return [k for k in self.d if isinstance(k, tuple)]


def aslin(o):
    return o if isinstance(o, Lin) else Lin({"1": Q(o)})


def tlin(t):
    return Lin({"1": t[0], "a": t[1]})


def Fv(t):
    return Lin({("F", t[0], t[1]): 1})


# ----------------------------------------------------------------------------
# A certificate's range and its affine side conditions
# ----------------------------------------------------------------------------

class Ctx:
    def __init__(self, cert):
        self.id = cert["id"]
        self.L = num(cert["L"])
        self.D = num(cert["D"])
        self.B = num(cert["B"])
        self.e = num(cert["e"]) if "e" in cert else None
        self.N = int(cert["N"])
        lo, hi = cert["a_range"]
        self.lo, self.hi = num(lo), num(hi)
        need(self.lo < self.hi, "empty range")
        self.conds = 0           # number of affine side conditions checked
        self.hyps = []           # conditions taken from the text, not machine-checked
        self.zeros = set()       # vanishing values met in expansions
        self.by_id = {}          # all certificates (for sources of kind "cert")

    def ev(self, t):
        return (t[0] + t[1] * self.lo, t[0] + t[1] * self.hi)

    def le(self, s, t, what=""):
        """s <= t on the whole range (affine, so: at both endpoints)."""
        d = tsub(t, s)
        self.conds += 1
        need(min(self.ev(d)) >= 0,
             "side condition fails: %s <= %s %s on [%s, %s]" % (tstr(s), tstr(t), what, self.lo, self.hi))

    def sign(self, t, what):
        e = self.ev(t)
        self.conds += 1
        if min(e) >= 0:
            return 1
        need(max(e) <= 0, "%s changes sign on [%s, %s]; split the range" % (what, self.lo, self.hi))
        return -1

    def bigger(self, s, t, what):
        """max(s, t), decided on the whole range."""
        return s if self.sign(tsub(s, t), what) > 0 else t

    def pos(self, t, what):
        return t if self.sign(t, what) > 0 else (Q(0), Q(0))

    # F with the vanishing rule F(t) = 0 for t <= a
    def F(self, t):
        if max(self.ev(tsub(t, (Q(0), Q(1))))) <= 0:
            self.conds += 1
            self.zeros.add(t)
            return Lin()
        return Fv(t)

    def W(self, t, k=1):
        return self.F(t) - self.F(tsub(t, (Q(0), Q(k))))


def tstr(t):
    """Plain text of a time."""
    c, k = t
    if k == 0:
        return str(c)
    ka = ("" if k == 1 else "-" if k == -1 else str(k)) + "a"
    if c == 0:
        return ka
    if k > 0 and c < 0:
        return "%s-%s" % (ka, -c)
    return "%s%s%s" % (c, "+" if k > 0 else "", ka)


def ints(x, lo, what):
    need(isinstance(x, int) and not isinstance(x, bool) and x >= lo, "%s must be an integer >= %d" % (what, lo))
    return x


# ----------------------------------------------------------------------------
# Primitive sources. Each returns (expansion, relation) with the row read as
# "expansion <= 0" (relation '<=') or "expansion = 0" (relation '=').
# ----------------------------------------------------------------------------

def src_merge(c, s):
    """Superadditivity of the window of the clock k*a (Theorem window (d), in rescaled form):
    W_{ka}(u) + W_{ka}(v) <= W_{ka}(u+v) for u, v >= 0, u + v <= L + k a."""
    u, v, k = tm(s["u"]), tm(s["v"]), ints(s.get("clock", 1), 1, "clock")
    c.le((0, 0), u, "(merge u >= 0)")
    c.le((0, 0), v, "(merge v >= 0)")
    c.le(tadd(u, v), (c.L, Q(k)), "(merge u+v <= L+ka)")
    return c.W(u, k) + c.W(v, k) - c.W(tadd(u, v), k), "<="


def _z1(c, ts, k):
    for t in ts:
        c.le((0, 0), t, "(Z1 t_i >= 0)")
    tot = tadd(*ts)
    rhs = c.bigger((Q(0), Q(k)), tsub(tot, (c.L, Q(0))), "eq:Z1 max(ka, sum t_i - L)")
    return sum((c.W(t, k) for t in ts), Lin()) - tlin(rhs), "<="


def src_Z1(c, s):
    """eq:Z1 for the clock k*a: sum_i W_{ka}(t_i) <= max(ka, sum_i t_i - L), t_i >= 0;
    the max is decided on the whole range."""
    return _z1(c, [tm(t) for t in s["t"]], ints(s.get("clock", 1), 1, "clock"))


def src_bracket(c, s):
    """Bracket [b_0 ... b_{N-1}]: eq:Z1 with b_i copies of D - i a (clock a)."""
    b = s["b"]
    if isinstance(b, str):
        need(re.fullmatch(r"\d+", b), "bracket string must be digits")
        b = [int(ch) for ch in b]
    need(len(b) == c.N, "bracket must have N = %d entries" % c.N)
    ts = []
    for i, bi in enumerate(b):
        ts += [(c.D, Q(-i))] * ints(bi, 0, "bracket entry")
    need(ts, "empty bracket")
    return _z1(c, ts, 1)


def src_reflection(c, s):
    """Reflection F(x) = x - L/2 + F(L - x), valid for every real x (Lemma win-slices (i))."""
    x = tm(s["x"])
    return c.F(x) - tlin(tsub(x, (c.L / 2, Q(0)))) - c.F(tsub((c.L, Q(0)), x)), "="


def src_scale(c, s):
    """eq:win-scale: n(F(y) - F(x)) <= F(ny + ma) - F(nx + ma), x <= y, n >= 1, m >= 0."""
    n, m = ints(s["n"], 1, "n"), ints(s.get("m", 0), 0, "m")
    x, y = tm(s["x"]), tm(s["y"])
    c.le(x, y, "(win-scale x <= y)")
    sh = (Q(0), Q(m))
    return (n * (c.F(y) - c.F(x)) - c.F(tadd(tmul(n, y), sh)) + c.F(tadd(tmul(n, x), sh))), "<="


def src_zero(c, s):
    """F(t) = 0 for t <= a. (With the vanishing rule this row expands to 0; kept for clarity.)"""
    t = tm(s["t"])
    c.le(t, (Q(0), Q(1)), "(zero: t <= a)")
    return c.F(t), "="


def src_lipschitz(c, s):
    """F(y) - F(x) <= y - x for x <= y (F is 1-Lipschitz)."""
    x, y = tm(s["x"]), tm(s["y"])
    c.le(x, y, "(Lipschitz x <= y)")
    return c.F(y) - c.F(x) - tlin(tsub(y, x)), "<="


def src_monotone(c, s):
    """F(x) <= F(y) for x <= y (F is nondecreasing)."""
    x, y = tm(s["x"]), tm(s["y"])
    c.le(x, y, "(monotone x <= y)")
    return c.F(x) - c.F(y), "<="


def src_anchor(c, s):
    """Anchor (r, r') on (u, v): eq:win-slice for [ra, u], [r'a, v]:
    F(u) - F(ra) + F(v) - F(r'a) <= F(u+v) - F((r+r')a); needs ra <= u, r'a <= v."""
    r, r2 = ints(s["r"], 0, "r"), ints(s["r2"], 0, "r2")
    u, v = tm(s["u"]), tm(s["v"])
    c.le((Q(0), Q(r)), u, "(anchor ra <= u)")
    c.le((Q(0), Q(r2)), v, "(anchor r'a <= v)")
    return (c.F(u) - c.F((Q(0), Q(r))) + c.F(v) - c.F((Q(0), Q(r2)))
            - c.F(tadd(u, v)) + c.F((Q(0), Q(r + r2)))), "<="


def src_slice(c, s):
    """eq:win-slice: sum_j (F(y_j) - F(x_j)) <= F(sum y_j) - F(sum x_j), each [x_j, y_j]
    containing a time of X: either k a for a stated integer k >= 0 (checked), or by a
    hypothesis of the case, e.g. F(y_j) > F(x_j) (taken from the text)."""
    need(len(s["intervals"]) >= 2, "slice needs at least two intervals")
    xs, ys, e = [], [], Lin()
    for iv in s["intervals"]:
        x, y = tm(iv["x"]), tm(iv["y"])
        c.le(x, y, "(slice x <= y)")
        if "contains" in iv:
            k = ints(iv["contains"], 0, "contains")
            c.le(x, (Q(0), Q(k)), "(slice: contains ka)")
            c.le((Q(0), Q(k)), y, "(slice: contains ka)")
        else:
            need("hypothesis" in iv, "slice interval needs 'contains' or 'hypothesis'")
            c.hyps.append("slice [%s, %s]: %s" % (tstr(x), tstr(y), iv["hypothesis"]))
        xs.append(x)
        ys.append(y)
        e = e + c.F(y) - c.F(x)
    return e - c.F(tadd(*ys)) + c.F(tadd(*xs)), "<="


def src_centre(c, s):
    """Centre bound (Lemma win-center): for a point of X with time t0 and n >= 2,
    c = (L - t0)/n, F(v) - F(u) <= max(c - u, v - c) for u <= v (the max decided on the range).
    The point is k a (k >= 0, 'point_k') or a time given with a hypothesis from the text."""
    u, v, n = tm(s["u"]), tm(s["v"]), ints(s["n"], 2, "n")
    c.le(u, v, "(centre u <= v)")
    if "point" in s:
        t0 = tm(s["point"])
        need("hypothesis" in s, "centre with a general point needs a 'hypothesis'")
        c.hyps.append("centre point %s: %s" % (tstr(t0), s["hypothesis"]))
    else:
        t0 = (Q(0), Q(ints(s.get("point_k", 0), 0, "point_k")))
    cc = tmul(Q(1, n), tsub((c.L, Q(0)), t0))
    rhs = c.bigger(tsub(cc, u), tsub(v, cc), "centre max(c-u, v-c)")
    return c.F(v) - c.F(u) - tlin(rhs), "<="


def src_Z2(c, s):
    """eq:Z2 (Lemma win-avg (c)): p(p - (p-1)/N) F(x) <= F(px) - F(pu) + p F(u), with
    N a <= x <= (N+1) a, a <= u <= x - (N-1) a, p x <= L. Default x = D, N = the certificate's N."""
    p = ints(s["p"], 1, "p")
    x = tm(s.get("x", [c.D, 0]))
    N = ints(s.get("N", c.N), 2, "N")
    u = tm(s["u"])
    c.le((Q(0), Q(N)), x, "(Z2 Na <= x)")
    c.le(x, (Q(0), Q(N + 1)), "(Z2 x <= (N+1)a)")
    c.le((Q(0), Q(1)), u, "(Z2 a <= u)")
    c.le(u, tsub(x, (Q(0), Q(N - 1))), "(Z2 u <= x-(N-1)a)")
    c.le(tmul(p, x), (c.L, Q(0)), "(Z2 px <= L)")
    return (p * (p - Q(p - 1, N)) * c.F(x) - c.F(tmul(p, x)) + c.F(tmul(p, u)) - p * c.F(u)), "<="


def src_low_corner(c, s):
    """Lemma win-low: F(L t_m) <= L B_m, t_m = (m+3)/((m+1)(m+2)), B_m = 1/((m+1)(m+2)), m >= 4."""
    m = ints(s["m"], 4, "m")
    d = (m + 1) * (m + 2)
    return c.F((c.L * Q(m + 3, d), Q(0))) - c.L * Q(1, d), "<="


def src_seam(c, s):
    """F(e) <= B: the matching at the seams in the reduction (Section app-corners-reduction)."""
    need(c.e is not None, "seam needs the certificate field e")
    return c.F((c.e, Q(0))) - c.B, "<="


def src_cert(c, s):
    """The result of an intermediate certificate (field "intermediate": true) of the same
    L, D, N whose range of a contains this one: a combination proved by its own table."""
    o = c.by_id.get(s["id"])
    need(o is not None, "cert source: unknown certificate %r" % (s["id"],))
    need(o.get("intermediate"), "cert source %s: not an intermediate certificate" % s["id"])
    need((num(o["L"]), num(o["D"]), int(o["N"])) == (c.L, c.D, c.N),
         "cert source %s: different L, D or N" % s["id"])
    need(num(o["a_range"][0]) <= c.lo and c.hi <= num(o["a_range"][1]),
         "cert source %s: its range does not contain [%s, %s]" % (s["id"], c.lo, c.hi))
    names = term_times(o)
    e = Lin()
    for n, v in o["result"]["coef"].items():
        e = e + num(v) * c.F(names[n])
    c0, c1 = o["result"]["const"]
    return e + tlin((num(c0), num(c1))), "<="


def src_case(c, s):
    """An inequality taken from the case analysis of the text, not a combination of window
    inequalities: sum_i coef_i F(t_i) + c0 + c1 a <= 0 (or = 0). Used in Appendix B, Rows 4-6
    with N = 2 (sec:app-corners-two) for the case hypothesis F(D - a) <= F(c) of Row 5, and for
    F(17) <= F(12) in Row 4, which holds as X has no time in [12, 17] (shown there by a choice
    of clock and the centre bound). The hypothesis is reported among the items not machine-checked."""
    need(s.get("hypothesis"), "a case inequality needs a 'hypothesis' (the case of the text)")
    rel = s.get("rel", "<=")
    need(rel in ("<=", "="), "case relation must be '<=' or '='")
    e = Lin()
    for coef, t in s["F"]:
        e = e + num(coef) * c.F(tm(t))
    c0, c1 = s.get("const", (0, 0))
    e = e + tlin((num(c0), num(c1)))
    c.hyps.append("case inequality: %s" % s["hypothesis"])
    return e, rel


def src_sum(c, s):
    """A nonnegative combination of other sources (all expanded): sum_i w_i (part_i)."""
    tot, rel = Lin(), "="
    for part in s["parts"]:
        w = num(part.get("weight", 1))
        e, r = expand(c, part["source"])
        if r == "<=":
            need(w >= 0, "negative weight on an inequality inside a sum")
            rel = "<="
        tot = tot + w * e
    return tot, rel


KINDS = {
    "merge": src_merge, "Z1": src_Z1, "bracket": src_bracket, "reflection": src_reflection,
    "win-scale": src_scale, "zero": src_zero, "lipschitz": src_lipschitz,
    "monotone": src_monotone, "anchor": src_anchor, "slice": src_slice, "centre": src_centre,
    "Z2": src_Z2, "low-corner": src_low_corner, "seam": src_seam, "sum": src_sum,
    "cert": src_cert, "case": src_case,
}
# Kinds whose validity is a cited result of the text rather than an expansion of
# Lemma win-slices / win-center / win-avg / Theorem window (d).
CITED = {"low-corner": "Lemma win-low", "seam": "matching at the seams (F(e) <= B)",
         "case": "inequality of a case of the text"}


def expand(c, s):
    need(s.get("kind") in KINDS, "unknown source kind %r" % (s.get("kind"),))
    e, rel = KINDS[s["kind"]](c, s)
    for x in s.get("reflect", []):
        # Replace F(x) by x - L/2 + F(L - x) (reflection at x, valid for every x).
        t = tm(x)
        key = ("F", t[0], t[1])
        need(key in e.d, "reflect at %s: F(%s) does not occur" % (tstr(t), tstr(t)))
        coef = e.d[key]
        e = e - coef * (src_reflection(c, {"x": [t[0], t[1]]})[0])
    return e, rel


def kinds_of(s, acc):
    acc.append(s["kind"])
    if s["kind"] == "sum":
        for p in s["parts"]:
            kinds_of(p["source"], acc)
    if s.get("reflect"):
        acc.append("reflection")
    return acc


# ----------------------------------------------------------------------------
# Checking one certificate
# ----------------------------------------------------------------------------

def term_times(cert):
    names = {"P": (num(cert["D"]), Q(0))}
    for t in cert["terms"]:
        need(t["name"] not in names, "duplicate term name %s" % t["name"])
        names[t["name"]] = (num(t["alpha"]), num(t["beta"]))
    times = list(names.values())
    need(len(set(times)) == len(times), "two terms denote the same value of F")
    return names


def row_lin(names, coef, const):
    d = {}
    for n, v in coef.items():
        need(n in names, "unknown term %s" % n)
        t = names[n]
        d[("F", t[0], t[1])] = num(v)
    c0, c1 = const if const else (0, 0)
    d["1"] = num(c0)
    d["a"] = num(c1)
    return Lin(d)


def lin_to_json(names, e):
    inv = {("F",) + t: n for n, t in names.items()}
    coef = {}
    for k, v in e.d.items():
        if isinstance(k, tuple):
            coef[inv.get(k, "F(%s)" % tstr((k[1], k[2])))] = fstr(v)
    return {"coef": coef, "const": [fstr(e.d.get("1", Q(0))), fstr(e.d.get("a", Q(0)))]}


def fstr(q):
    return str(q.numerator) if q.denominator == 1 else "%d/%d" % (q.numerator, q.denominator)


def check_cert(cert, by_id):
    c = Ctx(cert)
    c.by_id = by_id
    names = term_times(cert)
    need(c.D / (c.N + 1) <= c.lo and c.hi <= c.D / c.N,
         "a_range must lie in [D/(N+1), D/N] (N windows)")
    expanded, from_text = [], []
    total = Lin()
    for row in cert["rows"]:
        lab = row["label"]
        try:
            e, rel = expand(c, row["source"])
        except CertError as ex:
            raise CertError("row %s: %s" % (lab, ex))
        need(row["rel"] == rel, "row %s: relation should be %r" % (lab, rel))
        for k in e.atoms():
            need(("F",) + (k[1], k[2]) in [("F",) + t for t in names.values()],
                 "row %s: F(%s) is neither P nor a term; expansion %s"
                 % (lab, tstr((k[1], k[2])), json.dumps(lin_to_json(names, e))))
        given = row_lin(names, row["coef"], row.get("const"))
        need(given == e, "row %s differs from the expansion of its source; expansion is %s"
             % (lab, json.dumps(lin_to_json(names, e))))
        w = num(row["weight"])
        need(w != 0, "row %s: zero weight" % lab)
        if rel == "<=":
            need(w > 0, "row %s: inequality with negative weight" % lab)
        total = total + w * given
        ks = kinds_of(row["source"], [])
        (from_text if any(k in CITED for k in ks) else expanded).append(ks)
    res = cert["result"]
    rl = row_lin(names, res["coef"], res["const"])
    need(total == rl, "(a) the weighted sum of the rows is %s, not the stated result"
         % json.dumps(lin_to_json(names, total)))
    if cert.get("intermediate"):
        # An intermediate inequality (its terms need not cancel); used by later
        # certificates through sources of kind "cert". No target, no evaluation.
        need("target" not in cert, "an intermediate certificate has no target")
        for n, t in names.items():
            need(t not in c.zeros, "term %s = F(%s) vanishes on the range; drop it" % (n, tstr(t)))
        return c, expanded, from_text, []
    for n in res["coef"]:
        need(n == "P", "the result may only involve P")
    tgt = cert["target"]
    cP = num(tgt["coefP"])
    need(num(res["coef"].get("P", 0)) == cP and cP > 0, "result and target disagree on the coefficient of P")
    bound = num(tgt["bound"])
    need(bound == cP * c.B, "the target %sP %s %s is not %sB = %s (B = %s)"
         % (cP, "<" if tgt.get("strict") else "<=", bound, cP, cP * c.B, c.B))
    pts = sorted({c.lo, c.hi} | {num(k) for k in cert.get("kinks", [])}
                 | {num(k) for k in cert.get("evaluate_at", [])})
    vals = []
    for x in pts:
        need(c.lo <= x <= c.hi, "evaluation point %s outside the range" % x)
        v = -(rl.d.get("1", Q(0)) + rl.d.get("a", Q(0)) * x)
        if tgt.get("strict"):
            need(v < bound, "(c) bound %s at a = %s is not < %s" % (v, x, bound))
        else:
            need(v <= bound, "(c) bound %s at a = %s exceeds %s" % (v, x, bound))
        vals.append((x, v))
    # Vanishing values must not be declared as terms.
    for n, t in names.items():
        need(t not in c.zeros, "term %s = F(%s) vanishes on the range; drop it" % (n, tstr(t)))
    return c, expanded, from_text, vals


# ----------------------------------------------------------------------------
# LaTeX
# ----------------------------------------------------------------------------

def tex_q(q, plus=False):
    """A rational in math mode."""
    s = "-" if q < 0 else ("+" if plus else "")
    a = abs(q)
    if a.denominator == 1:
        return s + str(a.numerator)
    return s + "\\tfrac{%d}{%d}" % (a.numerator, a.denominator)


def tex_time(t):
    c, k = t
    def ka(k, lead):
        a = abs(k)
        coef = "" if a == 1 else tex_q(a)
        sg = "-" if k < 0 else ("" if lead else "+")
        return sg + coef + "a"
    if k == 0:
        return tex_q(c)
    if c == 0:
        return ka(k, True)
    if k > 0 and c < 0:
        return ka(k, True) + tex_q(c)
    return tex_q(c) + ka(k, False)


def tex_affine_rhs(c0, c1):
    """LaTeX of c0 + c1 a."""
    return tex_time((c0, c1))


def tex_weight(w):
    if w == 1:
        return ""
    if w.denominator == 1:
        return "$%s\\times{}$ " % (("(%d)" % w.numerator) if w < 0 else str(w.numerator))
    s = "\\tfrac{%d}{%d}" % (abs(w.numerator), w.denominator)
    return "$%s\\times{}$ " % (("(-%s)" % s) if w < 0 else s)


def tex_list(ts):
    return ", ".join(tex_time(tm(t)) for t in ts)


def source_text(c, s):
    """Description of a source, sums and case inequalities included, generated from the
    source itself (used to list hand-written natural forms next to what was checked)."""
    if s["kind"] == "sum":
        d = "sum of [" + "; ".join("%s x %s" % (fstr(num(p.get("weight", 1))), source_text(c, p["source"]))
                                   for p in s["parts"]) + "]"
        if s.get("reflect"):
            d += ", refl. " + tex_list(s["reflect"])
        return d
    if s["kind"] == "case":
        return "case inequality (%s)" % s["hypothesis"]
    return natural(c, s)


def natural(c, s):
    """Default description of a source in the natural-form column."""
    k = s["kind"]
    if k == "merge":
        d = "merge $(%s)$" % tex_list([s["u"], s["v"]])
        if s.get("clock", 1) != 1:
            d += ", clock $%da$" % s["clock"]
    elif k == "Z1":
        d = "\\eqref{eq:Z1} for $(%s)$" % tex_list(s["t"])
        if s.get("clock", 1) != 1:
            d += ", clock $%da$" % s["clock"]
    elif k == "bracket":
        b = s["b"] if isinstance(s["b"], str) else "".join(map(str, s["b"]))
        d = "bracket $[%s]$" % b
    elif k == "reflection":
        d = "reflection at $%s$" % tex_time(tm(s["x"]))
    elif k == "win-scale":
        d = "\\eqref{eq:win-scale}, $n=%d$, $m=%d$, $[%s]$" % (s["n"], s.get("m", 0), tex_list([s["x"], s["y"]]))
    elif k == "zero":
        d = "$F(%s)=0$" % tex_time(tm(s["t"]))
    elif k == "lipschitz":
        d = "Lipschitz, $[%s]$" % tex_list([s["x"], s["y"]])
    elif k == "monotone":
        d = "monotone, $[%s]$" % tex_list([s["x"], s["y"]])
    elif k == "anchor":
        d = "anchor $(%d,%d)$ on $(%s)$" % (s["r"], s["r2"], tex_list([s["u"], s["v"]]))
    elif k == "slice":
        d = "\\eqref{eq:win-slice}, " + ", ".join("$[%s]$" % tex_list([iv["x"], iv["y"]]) for iv in s["intervals"])
    elif k == "centre":
        d = "centre, $[%s]$" % tex_list([s["u"], s["v"]])
    elif k == "Z2":
        d = "\\eqref{eq:Z2}, $p=%d$, $u=%s$" % (s["p"], tex_time(tm(s["u"])))
    elif k == "low-corner":
        d = "\\cref{lem:win-low}, $m=%d$" % s["m"]
    elif k == "seam":
        d = "$F(e)\\le B$"
    elif k == "cert":
        d = "\\cref{tab:cert-%s}" % s["id"]
    else:
        raise CertError("give a 'natural' text for a source of kind %s" % k)
    if s.get("reflect"):
        d += ", refl.\\ $%s$" % tex_list(s["reflect"])
    return d


def tex_zero_note(zs, cert):
    """The vanishing values under a terms table (see the comment in the body)."""
    ulo, uhi = cert.get("_urange", (num(cert["a_range"][0]), num(cert["a_range"][1])))
    always, cond = [], []
    for z in zs:
        c0, k = z
        if c0 + k * ulo <= ulo and c0 + k * uhi <= uhi:
            always.append(z)
        else:
            x = c0 / (1 - k)          # t(a) = a; t <= a for a >= x if k < 1, a <= x if k > 1
            cond.append("$F(%s)=0$ for $a%s %s$" % (tex_time(z), "\\ge" if k < 1 else "\\le", tex_q(x)))
    parts = []
    if always:
        parts.append("$%s=0$ (arguments $\\le a$ on %s)" % ("=".join("F(%s)" % tex_time(z) for z in always),
                     "every range" if "_urange" in cert else "the range"))
    return "; ".join(parts + cond)


def tex_row_cells(row, names, tnames, ctx, label=None, note=""):
    """Cells of one weighted row of a tabulation table."""
    w = num(row["weight"])
    g = row_lin(names, row["coef"], row.get("const")) * w
    cells = []
    for n in ["P"] + tnames:
        t = names[n]
        v = g.d.get(("F", t[0], t[1]), Q(0))
        cells.append("$%s$" % tex_q(v) if v else "")
    for key in ("1", "a"):
        v = g.d.get(key, Q(0))
        cells.append("$%s$" % tex_q(v) if v else "")
    nat = row.get("natural") or natural(ctx, row["source"])
    rel = "" if row["rel"] == "<=" else " $(=)$"
    cells.append(tex_weight(w) + nat + rel + note)
    cells.append(row["label"] if label is None else label)
    return " & ".join(cells) + " \\\\"


def tex_bound(cert):
    """(c0, c1, cP, LaTeX of cP P <= -c0 - c1 a) of a certificate's result."""
    names = term_times(cert)
    res = cert["result"]
    rl = row_lin(names, res["coef"], res["const"])
    c0, c1 = rl.d.get("1", Q(0)), rl.d.get("a", Q(0))
    cP = num(res["coef"].get("P", 0))
    return c0, c1, cP, "$%sP\\le %s$" % (tex_q(cP) if cP != 1 else "", tex_affine_rhs(-c0, -c1))


def tex_range(cert):
    return "$%s\\le a\\le %s$" % (tex_q(num(cert["a_range"][0])), tex_q(num(cert["a_range"][1])))


def prime(label):
    """Label of the alternative row of a variant: (7) -> (7')."""
    return label[:-1] + "$'$)" if label.endswith(")") else label + "$'$"


def tex_variant_pair(base, var, by_id, ctxs):
    """One tabulation table for a certificate and its variant (field "variant_of"): the
    common rows, the two alternative rows (each with its range of a) and two sum rows."""
    bid, vid = base["id"], var["id"]
    names = term_times(base)
    tnames = [t["name"] for t in base["terms"]]
    owner = base.get("terms_from", bid)
    i = var["_diff"]
    k = len(tnames)
    out = []
    b0, b1, bP, btex = tex_bound(base)
    v0, v1, vP, vtex = tex_bound(var)
    lab_b, lab_v = base["rows"][i]["label"], prime(base["rows"][i]["label"])
    out.append("\\certfloat{\\certcaption{Proof by tabulation of %s on %s (with row~%s) and of %s on %s "
               "(with row~%s instead), with terms from \\cref{tab:cert-%s-terms}.}\\label{tab:cert-%s}\\label{tab:cert-%s}}{%%"
               % (btex, tex_range(base), lab_b, vtex, tex_range(var), lab_v, owner, bid, vid))
    out.append("\\begin{tabular}{%s}" % ("@{}" + "r" * (k + 3) + "@{\\qquad}l@{\\quad}r@{}"))
    out.append("\\toprule")
    out.append(" & ".join(["$P$"] + ["$T_{%s}$" % n[1:] for n in tnames] + ["$1$", "$a$", "", ""]) + " \\\\")
    out.append("\\midrule")
    for j, row in enumerate(base["rows"]):
        if j == i:
            out.append(tex_row_cells(row, names, tnames, ctxs[bid], note=", " + tex_range(base)))
            out.append(tex_row_cells(var["rows"][i], names, tnames, ctxs[vid], label=lab_v,
                                     note=", " + tex_range(var)))
        else:
            out.append(tex_row_cells(row, names, tnames, ctxs[bid]))
    out.append("\\midrule")
    for c0, c1, cP, btx, cert, lab in ((b0, b1, bP, btex, base, lab_b), (v0, v1, vP, vtex, var, lab_v)):
        cells = ["$%s$" % tex_q(cP)] + [""] * k
        cells += ["$%s$" % tex_q(c0) if c0 else "", "$%s$" % tex_q(c1) if c1 else ""]
        cells += ["%s, sum with %s, %s" % (btx, lab, tex_range(cert)), ""]
        out.append(" & ".join(cells) + " \\\\")
    out.append("\\bottomrule")
    out.append("\\end{tabular}}%")
    return out


def tex_ineq(row, names):
    """A row as an inequality in natural form: sum coef F(t) rel -(c0 + c1 a)."""
    terms = []
    for n, v in row["coef"].items():
        v = num(v)
        if v == 0:
            continue
        t = names[n]
        f = "P" if n == "P" else "F(%s)" % tex_time(t)
        a = abs(v)
        co = "" if a == 1 else tex_q(a)
        terms.append(((0 if n == "P" else 1), ("-" if v < 0 else "+") + co + f))
    terms.sort(key=lambda x: x[0])
    lhs = "".join(t for _, t in terms)
    lhs = lhs[1:] if lhs.startswith("+") else lhs
    c0, c1 = row.get("const") or (0, 0)
    rhs = tex_affine_rhs(-num(c0), -num(c1))
    return "$%s %s %s$" % (lhs, "\\le" if row["rel"] == "<=" else "=", rhs)


def tex_piecewise(group, by_id, ctxs):
    """A piecewise table: certificates with at most two rows, one block of lines each."""
    gid = group["id"]
    out = []
    labels = "".join("\\label{tab:cert-%s}" % m for m in group["members"])
    labels += "".join("\\label{tab:cert-%s-terms}" % m for m in group["members"]
                      if "terms_from" not in by_id[m])
    out.append("%% ---- piecewise table %s ----" % gid)
    out.append("\\expandafter\\def\\csname certtables@%s\\endcsname{%%" % gid)
    capidx = len(out)
    out.append("\\certfloat{\\certcaption{Piecewise proof for %s. On each range of $a$, the weighted sum of "
               "the inequalities is the bound (every other value of $F$ cancels); below the bound are "
               "its right-hand side at the ends of the range and, in parentheses, the target.}\\label{tab:cert-%s}%s}{%%" % (group["title"], gid, labels))
    out.append("\\begin{tabular}{@{}lllll@{}}")
    out.append("\\toprule")
    out.append("range of $a$ & weight & inequality & source & bound; values \\\\")
    zeros = {}
    for j, m in enumerate(group["members"]):
        cert = by_id[m]
        names = term_times(cert)
        ctx = ctxs[m]
        out.append("\\midrule")
        c0, c1, cP, btex = tex_bound(cert)
        tgt = cert["target"]
        pts = cert["_pts"]
        vals = ",\\ ".join(tex_q(-(c0 + c1 * x)) for x in pts)
        vcell = "$%s$ ($%s %s$)" % (vals, "<" if tgt.get("strict") else "\\le", tex_q(num(tgt["bound"])))
        bcells = [btex, vcell] + [""] * max(0, len(cert["rows"]) - 2)
        rng = tex_range(cert)
        if group.get("lines", {}).get(m):
            rng = group["lines"][m] + ", " + rng
        for r, row in enumerate(cert["rows"]):
            w = num(row["weight"])
            wt = "$%s$" % tex_q(w)
            nat = row.get("natural") or natural(ctx, row["source"])
            cells = [rng if r == 0 else "", wt, tex_ineq(row, names), nat, bcells[r]]
            out.append(" & ".join(cells) + " \\\\")
        if len(cert["rows"]) == 1:
            out.append(" & & & & %s \\\\" % vcell)
        for t in cert["_zeros"]:
            zeros[t] = True
    if any(z[1] != 1 for z in zeros):
        zs = []
        for z in sorted(zeros, key=lambda t: (t[1], t[0])):
            c0, k = z
            if k == 1:                       # t = c0 + a, c0 <= 0: plainly t <= a; not listed
                continue
            x = c0 / (1 - k)
            zs.append("$F(%s)=0$ ($a %s %s$)" % (tex_time(z), "\\ge" if k < 1 else "\\le", tex_q(x)))
        # listed in the caption, which wraps (a footer line could be wider than the table)
        out[capidx] = out[capidx].replace("the target.}", "the target. Vanishing values ($F(t)=0$ for $t\\le a$): %s.}"
                                          % "; ".join(zs), 1)
    out.append("\\bottomrule")
    out.append("\\end{tabular}}%")
    out.append("}")
    return "\n".join(out)


def tex_cert(cert, by_id, ctx, ctxs=None):
    cid = cert["id"]
    names = term_times(cert)
    tnames = [t["name"] for t in cert["terms"]]
    owner = cert.get("terms_from", cid)
    out = []
    out.append("%% ---- certificate %s ----" % cid)
    out.append("\\expandafter\\def\\csname certtables@%s\\endcsname{%%" % cid)
    if cert.get("_part_of"):
        # a variant or a member of a piecewise table: typeset with that table
        out[-1] = ("\\expandafter\\def\\csname certtables@%s\\endcsname{\\PackageError{certtables}"
                   "{Certificate %s is typeset in the table of %s}{}}" % (cid, cid, cert["_part_of"]))
        return "\n".join(out)
    if owner == cid:
        # terms table
        cells = [("$P$", "$F(%s)$" % tex_time(names["P"]), "")]
        for t in cert["terms"]:
            cells.append(("$T_{%s}$" % t["name"][1:], "$F(%s)$" % tex_time(names[t["name"]]),
                          t.get("note", "")))
        withnote = any(n for _, _, n in cells)
        ncols = 1 if len(cells) <= 6 or withnote else (2 if len(cells) <= 14 else 3)
        rows_per = -(-len(cells) // ncols)
        spec = "@{}" + "@{\\qquad}".join(["ll" + ("l" if withnote else "")] * ncols) + "@{}"
        out.append("\\certfloat{\\certcaption{Terms of the certificate for %s.}\\label{tab:cert-%s-terms}}{%%"
                   % (cert["title"], cid))
        out.append("\\begin{tabular}{%s}" % spec)
        out.append("\\toprule")
        for r in range(rows_per):
            line = []
            for col in range(ncols):
                i = col * rows_per + r
                if i < len(cells):
                    line += list(cells[i][:3 if withnote else 2])
                else:
                    line += [""] * (3 if withnote else 2)
            out.append(" & ".join(line) + " \\\\")
        zs = cert.get("_zeros", [])
        if zs:
            # A shared terms table serves several ranges; a value that vanishes on only
            # some of them is listed with the part of the union where its argument is <= a.
            out.append("\\midrule")
            out.append("\\multicolumn{%d}{@{}l@{}}{%s.} \\\\"
                       % (ncols * (3 if withnote else 2), tex_zero_note(zs, cert)))
        out.append("\\bottomrule")
        out.append("\\end{tabular}}%")
    if cert.get("_variant"):
        out += tex_variant_pair(cert, cert["_variant"], by_id, ctxs)
        out.append("}")
        return "\n".join(out)
    # tabulation table
    k = len(tnames)
    res = cert["result"]
    rl = row_lin(names, res["coef"], res["const"])
    c0, c1 = rl.d.get("1", Q(0)), rl.d.get("a", Q(0))
    cP = num(res["coef"].get("P", 0))
    lo, hi = num(cert["a_range"][0]), num(cert["a_range"][1])
    if cert.get("intermediate"):
        result_tex = "%s on $%s\\le a\\le %s$" % (res["caption"], tex_q(lo), tex_q(hi))
    else:
        result_tex = "$%sP\\le %s$ on $%s\\le a\\le %s$" % (
            tex_q(cP) if cP != 1 else "", tex_affine_rhs(-c0, -c1), tex_q(lo), tex_q(hi))
    out.append("\\certfloat{\\certcaption{Proof by tabulation of %s, with terms from \\cref{tab:cert-%s-terms}.}"
               "\\label{tab:cert-%s}}{%%" % (result_tex, owner, cid))
    spec = "@{}" + "r" * (k + 3) + "@{\\qquad}l@{\\quad}r@{}"
    out.append("\\begin{tabular}{%s}" % spec)
    out.append("\\toprule")
    out.append(" & ".join(["$P$"] + ["$T_{%s}$" % n[1:] for n in tnames] + ["$1$", "$a$", "", ""]) + " \\\\")
    out.append("\\midrule")
    for row in cert["rows"]:
        out.append(tex_row_cells(row, names, tnames, ctx))
    out.append("\\midrule")
    if cert.get("intermediate"):
        cells = []
        for n in ["P"] + tnames:
            t = names[n]
            v = rl.d.get(("F", t[0], t[1]), Q(0))
            cells.append("$%s$" % tex_q(v) if v else "")
    else:
        cells = ["$%s$" % tex_q(cP)] + [""] * k
    cells += ["$%s$" % tex_q(c0) if c0 else "", "$%s$" % tex_q(c1) if c1 else ""]
    cells += [res.get("natural") if cert.get("intermediate") else res.get("natural") or "$%sP\\le %s$" % (tex_q(cP) if cP != 1 else "", tex_affine_rhs(-c0, -c1)), ""]
    out.append(" & ".join(cells) + " \\\\")
    out.append("\\bottomrule")
    out.append("\\end{tabular}}%")
    out.append("}")
    return "\n".join(out)


TEX_HEADER = r"""% Generated by anc/check_certificates.py --write-tex from anc/corner_certificates.json.
% Do not edit by hand: change the JSON and regenerate.
% \certtables{<id>} typesets the terms table (if the certificate owns it) and the
% tabulation table of certificate <id>. The tables are not floating, so that they
% stay at their place in the argument; each is typeset at \normalsize if it fits the
% line width, else at \small, else at \footnotesize with narrower columns.
\makeatletter
\newsavebox\cert@box
\newcommand\certcaption{\def\@captype{table}\caption}
\newcommand\certfloat[2]{%
  \par\begingroup\centering
  \sbox\cert@box{#2}%
  \ifdim\wd\cert@box>\linewidth\sbox\cert@box{\small #2}\fi
  \ifdim\wd\cert@box>\linewidth\sbox\cert@box{\footnotesize\setlength\tabcolsep{3pt}#2}\fi
  \typeout{certtable width: \the\wd\cert@box\space of \the\linewidth}%
  \medskip #1\par\nopagebreak\smallskip
  \usebox\cert@box\par\medskip
  \endgroup}
\newcommand\certtables[1]{%
  \@ifundefined{certtables@#1}{\PackageError{certtables}{Unknown certificate #1}{}}%
  {\csname certtables@#1\endcsname}}
\makeatother
"""


def write_tex(certs, ctxs, groups=(), data=None):
    parts = [TEX_HEADER]
    by_id = {c["id"]: c for c in certs}
    for cert in certs:
        parts.append(tex_cert(cert, by_id, ctxs[cert["id"]], ctxs))
    for g in groups:
        parts.append(tex_piecewise(g, by_id, ctxs))
    if data is not None:
        parts.append(tex_coverage(data, by_id))
    return "\n".join(parts) + "\n"


def check_layout(data, by_id):
    """Checks of the two ways of merging tables (they change only the typesetting; every
    certificate is checked in full by check_cert):
      variant_of: the certificate equals the named one except in exactly one row (same L, D, N,
        terms and labels; the ranges are adjacent); both are typeset as one table.
      piecewise_tables: [{"id", "title", "members": [ids], "lines": {id: label}}]: certificates
        with at most two rows (not intermediate), typeset as the lines of one table."""
    for cert in data["certificates"]:
        if "variant_of" not in cert:
            continue
        vid = cert["id"]
        b = by_id.get(cert["variant_of"])
        need(b is not None and "variant_of" not in b and not b.get("_variant"),
             "%s: variant_of must name a certificate that is not itself a variant or already has one" % vid)
        need((b["L"], b["D"], b["N"]) == (cert["L"], cert["D"], cert["N"]), "%s: variant with other L, D, N" % vid)
        need(term_times(b) == term_times(cert) and [t["name"] for t in b["terms"]] == [t["name"] for t in cert["terms"]],
             "%s: a variant needs the same terms" % vid)
        need(num(b["a_range"][1]) == num(cert["a_range"][0]), "%s: the ranges must be adjacent" % vid)
        need(len(b["rows"]) == len(cert["rows"]), "%s: a variant has as many rows" % vid)
        diff = [i for i, (r, s) in enumerate(zip(b["rows"], cert["rows"]))
                if json.dumps(r, sort_keys=True) != json.dumps(s, sort_keys=True)]
        need(len(diff) == 1, "%s: a variant differs from %s in exactly one row (here %d)" % (vid, b["id"], len(diff)))
        need(b["rows"][diff[0]]["label"] == cert["rows"][diff[0]]["label"], "%s: keep the label of the row" % vid)
        need(not b.get("intermediate") and not cert.get("intermediate"), "%s: no intermediate variants" % vid)
        cert["_diff"] = diff[0]
        cert["_part_of"] = b["id"]
        b["_variant"] = cert
    groups = data.get("piecewise_tables", [])
    seen = set()
    for g in groups:
        need(re.fullmatch(r"[A-Za-z0-9-]+", g["id"]) and g["id"] not in by_id, "piecewise id %r" % g["id"])
        for m in g["members"]:
            c = by_id.get(m)
            need(c is not None, "piecewise %s: unknown member %s" % (g["id"], m))
            need(m not in seen, "%s is in two piecewise tables" % m)
            seen.add(m)
            need(len(c["rows"]) <= 2 and not c.get("intermediate") and "variant_of" not in c
                 and not c.get("_variant"), "piecewise %s: %s must have at most two rows" % (g["id"], m))
            c["_part_of"] = g["id"]
        ld = {(by_id[m]["L"], by_id[m]["D"]) for m in g["members"]}
        need(len(ld) == 1 or all(g.get("lines", {}).get(m) for m in g["members"]),
             "piecewise %s: members with different L, D need line labels" % g["id"])
    for cert in data["certificates"]:
        o = cert.get("terms_from")
        if o:
            need(not by_id[o].get("_part_of") or by_id[o]["_part_of"] == cert.get("_part_of")
                 or by_id[o].get("_variant") is cert,
                 "%s: its terms table belongs to %s, which is typeset elsewhere" % (cert["id"], o))
    return groups


# ----------------------------------------------------------------------------
# Corners, the excluded N, coverage of the cases and the case splits
# ----------------------------------------------------------------------------

# The six rows of the staircase table (tab:S-intervals, tab:app-corners-map), in units of 1:
# the row [e, f] and its corner (D, B); m with s = 1 - pD <= t_m, p = floor(1/D) (used to
# bound N); "excl": the reduction excludes every N >= excl; "sec": the subsection treating
# each remaining N (tab:app-corners-map).
ROWS = {
    1: {"e": "1/4", "f": "2/7", "D": "79/280", "B": "1/20", "m": 5, "excl": 3,
        "sec": {2: "sec:app-corners-r123"}},
    2: {"e": "2/7", "f": "3/10", "D": "921/3080", "B": "3/56", "m": 9, "excl": 4,
        "sec": {2: "sec:app-corners-r123", 3: "sec:app-corners-r123"}},
    3: {"e": "3/10", "f": "1/3", "D": "67/220", "B": "3/55", "m": 10, "excl": 5,
        "sec": {2: "sec:app-corners-r123", 3: "sec:app-corners-r123", 4: "sec:app-corners-r123"}},
    4: {"e": "1/3", "f": "2/5", "D": "23/60", "B": "1/12", "m": 4, "excl": 5,
        "sec": {2: "sec:app-corners-two", 3: "sec:app-corners-three", 4: "sec:app-corners-reduction"}},
    5: {"e": "2/5", "f": "3/7", "D": "59/140", "B": "1/10", "m": 6, "excl": 4,
        "sec": {2: "sec:app-corners-two", 3: "sec:app-corners-three"}},
    6: {"e": "3/7", "f": "1/2", "D": "37/84", "B": "3/28", "m": 7, "excl": 5,
        "sec": {2: "sec:app-corners-two", 3: "sec:app-corners-three", 4: "sec:app-corners-four"}},
}
LOW_SECTION = "sec:app-corners-low"
STAIRCASE_TEX = os.path.join(HERE, os.pardir, "sec", "03_staircases.tex")
CORNERS_TEX = os.path.join(HERE, os.pardir, "sec", "appB_corners.tex")


def t_low(m):
    return Q(m + 3, (m + 1) * (m + 2))


def B_low(m):
    return Q(1, (m + 1) * (m + 2))


def check_exclusion():
    """'Bounding N' (sec:app-corners-reduction): with p = floor(1/D), s = 1 - pD <= t_m,
    p(p - (p-1)/N) P <= pD - 1/2 + min((s - pD/(N+1))_+, B_m); so N is excluded when the slack
    p(p - (p-1)/N) B - pD + 1/2 is at least that minimum. The slack increases with N, so once
    it reaches B_m every larger N is excluded too. Returns {row: first N where B_m suffices}."""
    out = {}
    for r, R in sorted(ROWS.items()):
        D, B, m = num(R["D"]), num(R["B"]), R["m"]
        p = (1 / D).numerator // (1 / D).denominator
        s = 1 - p * D
        need(s <= t_low(m), "Row %d: s = %s exceeds t_%d" % (r, s, m))
        N = R["excl"]
        while True:
            slack = p * (p - Q(p - 1, N)) * B - p * D + Q(1, 2)
            first = max(s - p * D / (N + 1), Q(0))
            need(slack >= min(first, B_low(m)), "Row %d: N = %d is not excluded by the comparison" % (r, N))
            if slack >= B_low(m):
                break
            N += 1
        out[r] = N
    return out


def check_corner(cert):
    """(D, B, e) / L of a certificate is the corner of its row (tab:S-intervals, with e the left
    end of the row), or, for a certificate of sec:app-corners-low (no row, no e), a low corner
    (t_m, B_m), m = D/B - 3 >= 4; its section is the one of tab:app-corners-map."""
    L, D, B = num(cert["L"]), num(cert["D"]), num(cert["B"])
    N = int(cert["N"])
    if "row" in cert:
        R = ROWS.get(cert["row"])
        need(R is not None, "unknown row %r" % (cert["row"],))
        need((D / L, B / L) == (num(R["D"]), num(R["B"])),
             "(D, B)/L = (%s, %s) is not the corner (%s, %s) of Row %d" % (D / L, B / L, R["D"], R["B"], cert["row"]))
        need("e" in cert and num(cert["e"]) / L == num(R["e"]),
             "e/L is not the left end %s of Row %d" % (R["e"], cert["row"]))
        need(cert.get("section") == R["sec"].get(N),
             "Row %d with N = %d is treated in %s (tab:app-corners-map), not %s"
             % (cert["row"], N, R["sec"].get(N), cert.get("section")))
        return ("row", cert["row"])
    need(cert.get("section") == LOW_SECTION and "e" not in cert,
         "a certificate without a row must be one of the low corners (%s)" % LOW_SECTION)
    m = D / B - 3
    need(m.denominator == 1 and m >= 4 and (D / L, B / L) == (t_low(int(m)), B_low(int(m))),
         "(D, B)/L = (%s, %s) is not a low corner (t_m, B_m)" % (D / L, B / L))
    return ("low", int(m))


def check_paper_tables():
    """When the paper source is present: ROWS agrees with tab:S-intervals and tab:app-corners-map."""
    if not (os.path.exists(STAIRCASE_TEX) and os.path.exists(CORNERS_TEX)):
        return False
    fr = r"([0-9]+(?:/[0-9]+)?)"
    with open(STAIRCASE_TEX, encoding="utf-8") as f:
        s = f.read()
    with open(CORNERS_TEX, encoding="utf-8") as f:
        t = f.read()
    for r, R in sorted(ROWS.items()):
        want = tuple(num(R[k]) for k in ("e", "f", "D", "B"))
        m = re.search(r"^\$%d\$ & \$\[%s,%s\]\$ & \$%s\$ & \$%s\$ &" % (r, fr, fr, fr, fr), s, re.M)
        need(m and tuple(Q(x) for x in m.groups()) == want,
             "Row %d of tab:S-intervals (sec/03_staircases.tex) differs from ROWS" % r)
        m = re.search(r"^\$%d\$ & \$\[%s,%s\]\$ & \$\(%s,%s\)\$ & (.*) & (.*) & (.*) \\\\" % (r, fr, fr, fr, fr), t, re.M)
        need(m and tuple(Q(x) for x in m.groups()[:4]) == want,
             "Row %d of tab:app-corners-map (sec/appB_corners.tex) differs from ROWS" % r)
        for N, cell in zip((2, 3, 4), m.groups()[4:]):
            sec = R["sec"].get(N)
            need(cell.strip() == ("\\cref{%s}" % sec if sec else "--"),
                 "tab:app-corners-map, Row %d, N = %d: %r, expected %s" % (r, N, cell, sec))
    return True


def first_gap(ivs, lo, hi):
    """The first gap of [lo, hi] not covered by the closed intervals ivs, or None."""
    x = lo
    for a, b in sorted(ivs):
        if a > x:
            return (x, a)
        x = max(x, b)
    return (x, hi) if x < hi else None


# The sub-ranges of a proved in the text (units L of the case), fixed here so that an edit of
# the JSON cannot widen them: case id -> list of ranges; each is proved where the JSON says
# (Cases 2 and 4 of the proof of lem:win-low; [22] and the initial ranges of
# sec:app-corners-r123; eq:Z4 with (k, j) = (3, 1) in sec:app-corners-two).
TEXT_RANGES = {
    "case-low-n7": [("3", "7/2")],
    "case-low-n8": [("10/3", "4")],
    "case-low-n9": [("16/5", "11/3"), ("11/3", "9/2")],
    "case-r1-n2": [("79/3", "28")],
    "case-r2-n2": [("307", "330")],
    "case-r3-n2": [("67/3", "24")],
    "case-r4-n2": [("25/3", "75/8")],
}


def check_cases(data, by_id, ctxs, corners):
    """Coverage. Each case (a row of tab:S-intervals or a low corner, and N) declares its range
    [D/(N+1), D/N] of a (units L of the case), and its pieces: certificates, case splits and
    sub-ranges proved in the text. Checked: the range is [D/(N+1), D/N] for the corner; every
    non-intermediate certificate belongs to exactly one case, with the same corner and N (ranges
    converted to the units of the case); the pieces cover the range without a gap; for each case
    split, the certificates of every branch cover the range of the split exactly (so all branches
    cover the same range), each of them uses the hypothesis of its branch, and every certificate
    using that hypothesis is in the branch; the cases of each row are exactly N = 2, ..., excl - 1."""
    cases = data.get("cases")
    need(cases, "the JSON must list the cases")
    owner, lines, rows_N, markers, branch_of = {}, [], {}, [], {}
    ntext = 0
    for case in cases:
        cid = case["id"]
        need(re.fullmatch(r"[A-Za-z0-9-]+", cid) and cid not in by_id, "case id %r" % cid)
        N = ints(case["N"], 2, "N")
        L = num(case["L"])
        if "row" in case:
            R = ROWS.get(case["row"])
            need(R is not None and "low_m" not in case, "case %s: bad row" % cid)
            D, B, e = L * num(R["D"]), L * num(R["B"]), L * num(R["e"])
            key = ("row", case["row"])
            need((case["row"], N) not in rows_N, "case %s: Row %d, N = %d twice" % (cid, case["row"], N))
            rows_N[(case["row"], N)] = cid
            name = "Row %d, N = %d" % (case["row"], N)
        else:
            m = ints(case["low_m"], 4, "low_m")
            D, B, e = L * t_low(m), L * B_low(m), None
            key = ("low", m)
            name = "low corner m = %d (n = %d), N = %d" % (m, m + 3, N)
        lo, hi = D / (N + 1), D / N
        need((num(case["range"][0]), num(case["range"][1])) == (lo, hi),
             "case %s: the range must be [D/(N+1), D/N] = [%s, %s]" % (cid, lo, hi))

        def take(x):
            cert = by_id.get(x)
            need(cert is not None, "case %s: unknown certificate %s" % (cid, x))
            need(not cert.get("intermediate"), "case %s: %s is intermediate" % (cid, x))
            need(x not in owner, "certificate %s is in two cases (%s, %s)" % (x, owner.get(x), cid))
            owner[x] = cid
            need(corners[x] == key and int(cert["N"]) == N, "case %s: %s has another corner or N" % (cid, x))
            f = L / num(cert["L"])
            need(num(cert["D"]) * f == D and num(cert["B"]) * f == B,
                 "case %s: %s is not in the units of the case up to a factor" % (cid, x))
            a, b = num(cert["a_range"][0]) * f, num(cert["a_range"][1]) * f
            need(lo <= a < b <= hi, "case %s: %s lies outside the range" % (cid, x))
            return (a, b)

        pieces, desc = [], []
        for x in case.get("certificates", []):
            a, b = take(x)
            pieces.append((a, b))
            desc.append((a, b, "%s [%s, %s]" % (x, a, b)))
        for sp in case.get("splits", []):
            sl, sh = num(sp["range"][0]), num(sp["range"][1])
            need(lo <= sl < sh <= hi, "case %s: split outside the range" % cid)
            need(len(sp["branches"]) >= 2, "case %s: a split needs two branches" % cid)
            bd = []
            for br in sp["branches"]:
                need(br.get("marker") and br.get("certificates"), "case %s: a branch needs a marker and certificates" % cid)
                ivs = [take(x) for x in br["certificates"]]
                need(all(sl <= a and b <= sh for a, b in ivs) and first_gap(ivs, sl, sh) is None,
                     "case %s: the branch '%s' does not cover the range [%s, %s] of the split exactly"
                     " (gap %s)" % (cid, br["marker"], sl, sh, "(%s, %s)" % first_gap(ivs, sl, sh)
                                    if first_gap(ivs, sl, sh) else "none, but a certificate leaves the split"))
                for x in br["certificates"]:
                    need(any(br["marker"] in h for h in ctxs[x].hyps),
                         "case %s: %s does not use the hypothesis '%s' of its branch" % (cid, x, br["marker"]))
                markers.append((br["marker"], set(br["certificates"]), cid))
                for x in br["certificates"]:
                    branch_of[x] = br["marker"]
                bd.append("%s: %s" % (br["marker"], ", ".join(br["certificates"])))
            pieces.append((sl, sh))
            desc.append((sl, sh, "split [%s, %s] {%s}, each branch covering [%s, %s]" % (sl, sh, "; ".join(bd), sl, sh)))
        for tx in case.get("text", []):
            a, b = num(tx["range"][0]), num(tx["range"][1])
            need(lo <= a < b <= hi and tx.get("proof"), "case %s: bad text-proved range" % cid)
            need((a, b) in [(num(u), num(v)) for u, v in TEXT_RANGES.get(cid, [])],
                 "case %s: [%s, %s] is not a range proved in the text (TEXT_RANGES)" % (cid, a, b))
            pieces.append((a, b))
            desc.append((a, b, "text [%s, %s]" % (a, b)))
            ntext += 1
        g = first_gap(pieces, lo, hi)
        need(g is None, "case %s (%s): the pieces leave the gap (%s, %s) of [%s, %s] uncovered" % (cid, name, g and g[0], g and g[1], lo, hi))
        lines.append("case %s: %s, units L = %s: [%s, %s] covered by %s"
                     % (cid, name, L, lo, hi, " + ".join(d for _, _, d in sorted(desc, key=lambda t: (t[0], t[1])))))
    for cert in data["certificates"]:
        if not cert.get("intermediate"):
            need(cert["id"] in owner, "certificate %s belongs to no case" % cert["id"])
    for mk, members, cid in markers:
        for x, c in ctxs.items():
            if any(mk in h for h in c.hyps):
                need(x in members, "%s uses the hypothesis '%s' but is not in that branch of case %s" % (x, mk, cid))
    # Every hypothesis taken from the text is either the case of the branch containing the
    # certificate, or a fact established in the text (listed in the JSON with its reason).
    est = data.get("established_hypotheses", [])
    for x, c in ctxs.items():
        for h in c.hyps:
            need((x in branch_of and branch_of[x] in h) or any(e["marker"] in h for e in est),
                 "%s uses the hypothesis '%s', which is neither the case of a branch containing it"
                 " nor listed in established_hypotheses" % (x, h))
    for r, R in sorted(ROWS.items()):
        have = sorted(N for (rr, N) in rows_N if rr == r)
        need(have == list(range(2, R["excl"])),
             "Row %d: cases N = %s, but the reduction leaves N = %s" % (r, have, list(range(2, R["excl"]))))
    return lines, ntext, sum(len(c.get("splits", [])) for c in cases)


def tex_coverage(data, by_id):
    """The coverage table (tab:app-corners-cover), generated from the cases."""
    def iv(a, b):
        return "$[%s,%s]$" % (tex_q(a), tex_q(b))
    def lab(x):
        return "tab:cert-" + (by_id[x].get("_part_of") or x)
    out = ["%% ---- coverage of the cases ----",
           "\\expandafter\\def\\csname certtables@coverage\\endcsname{%",
           "\\begin{table}[htbp]",
           "\\centering\\small",
           "\\renewcommand{\\arraystretch}{1.1}",
           "\\caption{%s}\\label{tab:app-corners-cover}" % data["coverage_caption"],
           "\\begin{tabular}{@{}cccl>{\\raggedright\\arraybackslash}p{0.6\\linewidth}@{}}",
           "\\toprule",
           "Row & $N$ & $L$ & range of $a$ & pieces of the range \\\\",
           "\\midrule"]
    prev = None
    for case in data["cases"]:
        N, L = int(case["N"]), num(case["L"])
        if prev is not None and ("row" in case) != ("row" in prev):
            out.append("\\midrule")
        prev = case
        f = lambda x: L / num(by_id[x]["L"])
        items = []        # (lo, hi, text, table label or None)
        for x in case.get("certificates", []):
            a, b = num(by_id[x]["a_range"][0]) * f(x), num(by_id[x]["a_range"][1]) * f(x)
            note = "" if f(x) == 1 else " (table in units $L=%s$)" % num(by_id[x]["L"])
            items.append([a, b, note, lab(x)])
        for sp in case.get("splits", []):
            parts = []
            for br in sp["branches"]:
                labs = []
                for x in br["certificates"]:
                    if lab(x) not in labs:
                        labs.append(lab(x))
                parts.append("case %s, \\cref{%s}" % (br["tex"], ",".join(labs)))
            items.append([num(sp["range"][0]), num(sp["range"][1]),
                          " split into " + ", and ".join(parts), None])
        for tx in case.get("text", []):
            items.append([num(tx["range"][0]), num(tx["range"][1]), " in the text (%s)" % tx["proof"], None])
        items.sort(key=lambda t: (t[0], t[1]))
        merged = []
        for it in items:
            if merged and it[3] and merged[-1][3] == it[3] and merged[-1][1] == it[0] and merged[-1][2] == it[2]:
                merged[-1][1] = it[1]
            else:
                merged.append(list(it))
        cells = []
        for a, b, text, l in merged:
            cells.append(iv(a, b) + (" \\cref{%s}%s" % (l, text) if l else text))
        corner = "$%d$" % case["row"] if "row" in case else "$(t_{%d},B_{%d})$" % (case["low_m"], case["low_m"])
        out.append("%s & $%d$ & $%s$ & %s & %s \\\\"
                   % (corner, N, tex_q(L), iv(num(case["range"][0]), num(case["range"][1])), "; ".join(cells)))
    out += ["\\bottomrule", "\\end{tabular}", "\\end{table}}"]
    return "\n".join(out)


# ----------------------------------------------------------------------------

def main(argv):
    with open(JSON_PATH) as f:
        data = json.load(f)
    certs = data["certificates"]
    ids = [c["id"] for c in certs]
    need(len(set(ids)) == len(ids), "duplicate certificate ids")
    for cid in ids:
        need(re.fullmatch(r"[A-Za-z0-9-]+", cid), "id %r: use letters, digits and '-'" % cid)
    by_id = {c["id"]: c for c in certs}
    ctxs = {}
    corners = {}
    not_checked = {}
    print("Certificates of Appendix B (%d), from %s" % (len(certs), os.path.basename(JSON_PATH)))
    for cert in certs:
        if "terms_from" in cert:
            o = by_id.get(cert["terms_from"])
            need(o is not None and "terms_from" not in o, "%s: bad terms_from" % cert["id"])
            need(o["terms"] == cert["terms"] and (o["L"], o["D"]) == (cert["L"], cert["D"]),
                 "%s: terms_from needs identical terms" % cert["id"])
        try:
            corners[cert["id"]] = check_corner(cert)
            c, expd, txt, vals = check_cert(cert, by_id)
        except CertError as ex:
            raise SystemExit("FAIL %s: %s" % (cert["id"], ex))
        ctxs[cert["id"]] = c
        cert["_pts"] = [x for x, _ in vals]
        # The vanishing values shown under the terms table: those met in this
        # certificate and in the certificates sharing its terms table.
        # (values at arguments <= 0 on the whole range are not listed)
        cert["_zeros"] = sorted((t for t in c.zeros if max(c.ev(t)) > 0), key=lambda t: (t[1], t[0]))
        cnt = {}
        for ks in expd:
            for k in ks:
                cnt[k] = cnt.get(k, 0) + 1
        tcnt = {}
        for ks in txt:
            for k in ks:
                if k in CITED:
                    tcnt[k] = tcnt.get(k, 0) + 1
                    not_checked[k] = not_checked.get(k, 0) + 1
        for h in c.hyps:
            not_checked["hypothesis: " + h] = not_checked.get("hypothesis: " + h, 0) + 1
        if cert.get("intermediate"):
            print("ok %s: %d terms, %d rows; expanded %s; from the text %s; %d side conditions;"
                  " intermediate inequality (used by later certificates)"
                  % (cert["id"], len(cert["terms"]), len(cert["rows"]),
                     ", ".join("%s x%d" % kv for kv in sorted(cnt.items())) or "none",
                     ", ".join("%s x%d" % kv for kv in sorted(tcnt.items())) or "none", c.conds))
            continue
        cP = cert["target"]["coefP"]
        bnd = num(cert["target"]["bound"])
        bs = "%s = %sB" % (bnd, cP) if bnd == num(cP) * c.B else str(bnd)
        print("ok %s: %d terms, %d rows; expanded %s; from the text %s; %d side conditions;"
              " %sP <= %s at a = %s; target %sP %s %s"
              % (cert["id"], len(cert["terms"]), len(cert["rows"]),
                 ", ".join("%s x%d" % kv for kv in sorted(cnt.items())) or "none",
                 ", ".join("%s x%d" % kv for kv in sorted(tcnt.items())) or "none",
                 c.conds, cP, ", ".join(str(v) for _, v in vals),
                 ", ".join(str(x) for x, _ in vals), cP,
                 "<" if cert["target"].get("strict") else "<=", bs))
    # shared terms tables list the union of vanishing values
    for cert in certs:
        if "terms_from" in cert:
            o = by_id[cert["terms_from"]]
            o["_zeros"] = sorted(set(o["_zeros"]) | set(cert["_zeros"]), key=lambda t: (t[1], t[0]))
            lo0, hi0 = o.get("_urange", (num(o["a_range"][0]), num(o["a_range"][1])))
            o["_urange"] = (min(lo0, num(cert["a_range"][0])), max(hi0, num(cert["a_range"][1])))
    groups = check_layout(data, by_id)
    nvar = sum(1 for c in certs if "variant_of" in c)
    print("Layout: %d pairs typeset as one table (variant_of); %d piecewise tables with %d certificates."
          % (nvar, len(groups), sum(len(g["members"]) for g in groups)))
    # Coverage of the cases, the case splits and the excluded N
    try:
        cover, ntext, nsplit = check_cases(data, by_id, ctxs, corners)
    except CertError as ex:
        raise SystemExit("FAIL (coverage): %s" % ex)
    bm = check_exclusion()
    print("Reduction: for p = floor(1/D), s = 1 - pD <= t_m, the comparison excludes "
          + "; ".join("Row %d: N >= %d (B_m suffices from N = %d)" % (r, ROWS[r]["excl"], bm[r]) for r in sorted(ROWS)))
    print("Corners: every certificate has (D, B, e)/L equal to the corner of its row (or a low"
          " corner (t_m, B_m)), and every target bound equals coefP * B.")
    print("Coverage: %d cases (each N not excluded, and the low corners with tables); %d case splits,"
          " each branch covering the range of its split; %d sub-ranges proved in the text:"
          % (len(cover), nsplit, ntext))
    for line in cover:
        print("  " + line)
    not_checked["sub-ranges of a proved in the text (listed under Coverage)"] = ntext
    tex = write_tex(certs, ctxs, groups, data)
    if len(argv) >= 2 and argv[0] == "--write-tex":
        with open(argv[1], "w") as f:
            f.write(tex)
        print("wrote %s" % os.path.basename(argv[1]))
    else:
        need(not argv, "usage: check_certificates.py [--write-tex FILE]")
        # The certificates above are checked from the JSON alone.  The paper's tables are
        # tied to the JSON by the hash below; if the paper source is present (full arXiv
        # source), it is also compared byte for byte.  The note goes to stderr so that the
        # recorded output is the same with or without the paper source.
        print("SHA-256 of the LaTeX tables generated from the JSON: %s"
              % hashlib.sha256(tex.encode("utf-8")).hexdigest())
        if os.path.exists(TEX_PATH):
            with open(TEX_PATH, encoding="utf-8") as f:
                if f.read() != tex:
                    raise SystemExit("FAIL: ../sec/appB_certtables.tex differs from the JSON;"
                                     " regenerate with --write-tex")
            sys.stderr.write("../sec/appB_certtables.tex is identical to the generated tables.\n")
        else:
            sys.stderr.write("../sec/appB_certtables.tex not present: byte comparison skipped"
                             " (compare its SHA-256 with the line above).\n")
        # Likewise, if the paper source is present, the corners and subsections encoded in
        # ROWS are compared with tab:S-intervals and tab:app-corners-map (note on stderr).
        try:
            if check_paper_tables():
                sys.stderr.write("The corners and subsections in ROWS agree with tab:S-intervals and"
                                 " tab:app-corners-map of the paper source.\n")
        except CertError as ex:
            raise SystemExit("FAIL: %s" % ex)
    # The natural-form column is descriptive text. Where it is hand-written, list it next
    # to the description generated from the source that was actually expanded and checked,
    # so that the correspondence can be read off (it is not compared by machine).
    print("Natural-form column: hand-written texts (descriptive, not machine-checked),"
          " each followed by the source that was checked:")
    for cert in certs:
        for row in cert["rows"]:
            if row.get("natural"):
                print("  %s %s: %s" % (cert["id"], row["label"], row["natural"]))
                print("      checked source: %s" % source_text(ctxs[cert["id"]], row["source"]))
    nnat = sum(1 for cert in certs for row in cert["rows"] if row.get("natural"))
    if nnat:
        not_checked["hand-written natural-form texts (listed above)"] = nnat
    print("Not machine-checked (taken from the text):",
          "; ".join("%s x%d" % kv for kv in sorted(not_checked.items())) or "nothing")
    print("All %d certificates verified." % len(certs))


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except CertError as ex:
        raise SystemExit("FAIL: %s" % ex)
