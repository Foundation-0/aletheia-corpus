"""Pure-stdlib exact checker for Delsarte linear-programming certificates
for permutation codes in the conjugacy-class association scheme of S_n.

Statement checked for each certificate (n, d):
  every subset G of S_n with pairwise Hamming distance >= d has
  |G| <= B := sum_lambda y_lambda * chi_lambda(1),
where y is the exact rational dual vector stored in the certificate.

Arithmetic: int and fractions.Fraction only. No floats, no true division,
no assert statements. The character table is recomputed here from scratch
(Murnaghan-Nakayama rule) and checked against both orthogonality relations.
"""

import ast
import hashlib
import json
import os
import sys
from fractions import Fraction
from itertools import combinations

STDLIB_IMPORTS = {"ast", "hashlib", "json", "os", "sys", "fractions", "itertools"}


class CheckFailure(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise CheckFailure(msg)


# --------------------------------------------------------------------------
# Source self-audit
# --------------------------------------------------------------------------

def audit_source(path):
    with open(path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            raise CheckFailure("float literal in checker source")
        if isinstance(node, (ast.Div,)):
            raise CheckFailure("true division in checker source")
        if isinstance(node, ast.Assert):
            raise CheckFailure("assert statement in checker source")
        if isinstance(node, ast.Import):
            for a in node.names:
                require(a.name.split(".")[0] in STDLIB_IMPORTS, "non-allowlisted import")
        if isinstance(node, ast.ImportFrom):
            require((node.module or "").split(".")[0] in STDLIB_IMPORTS, "non-allowlisted import")
        if isinstance(node, ast.Name) and node.id == "float":
            raise CheckFailure("float() used in checker source")


# --------------------------------------------------------------------------
# Partitions and characters of S_n
# --------------------------------------------------------------------------

def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        return [()]
    out = []
    for first in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - first, first):
            out.append((first,) + rest)
    return out


def factorial(n):
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


def centralizer_order(mu):
    z = 1
    counts = {}
    for p in mu:
        counts[p] = counts.get(p, 0) + 1
    for p, m in counts.items():
        z *= (p ** m) * factorial(m)
    return z


def char_value(lam, mu, memo):
    """chi_lam(class of cycle type mu) via the Murnaghan-Nakayama rule,
    implemented on beta-sets (first-column hook lengths)."""
    key = (lam, mu)
    if key in memo:
        return memo[key]
    if len(mu) == 0:
        val = 1 if sum(lam) == 0 else 0
        memo[key] = val
        return val
    r = mu[0]
    rest = mu[1:]
    k = len(lam)
    beta = [lam[i] + (k - 1 - i) for i in range(k)]
    bset = set(beta)
    total = 0
    for b in beta:
        nb = b - r
        if nb < 0 or nb in bset:
            continue
        # sign = (-1)^(number of beta entries strictly between nb and b)
        between = sum(1 for c in beta if nb < c < b)
        newbeta = sorted([c for c in beta if c != b] + [nb], reverse=True)
        kk = len(newbeta)
        newlam = tuple(x for x in (newbeta[i] - (kk - 1 - i) for i in range(kk)) if x > 0)
        sgn = -1 if between % 2 else 1
        total += sgn * char_value(newlam, rest, memo)
    memo[key] = total
    return total


def character_table(n):
    parts = partitions(n)
    memo = {}
    table = {}
    for lam in parts:
        for mu in parts:
            table[(lam, mu)] = char_value(lam, mu, memo)
    nf = factorial(n)
    # Column orthogonality: sum_lam chi(mu) chi(nu) = delta * z_mu
    for mu in parts:
        for nu in parts:
            s = sum(table[(lam, mu)] * table[(lam, nu)] for lam in parts)
            require(s == (centralizer_order(mu) if mu == nu else 0), "column orthogonality fails")
    # Row orthogonality: sum_mu |C_mu| chi_lam chi_lam' = delta * n!
    for lam in parts:
        for lam2 in parts:
            s = sum((nf // centralizer_order(mu)) * table[(lam, mu)] * table[(lam2, mu)] for mu in parts)
            require(s == (nf if lam == lam2 else 0), "row orthogonality fails")
    return parts, table


def fixed_points(mu):
    return sum(1 for p in mu if p == 1)


# --------------------------------------------------------------------------
# Certificate parsing
# --------------------------------------------------------------------------

def parse_int_string(s, what):
    require(isinstance(s, str), what + " must be a decimal string")
    body = s[1:] if s.startswith("-") else s
    require(len(body) > 0 and body.isdigit() and body.isascii(), what + " is not a decimal integer string")
    return int(s)


def parse_frac(obj, what):
    require(isinstance(obj, dict) and set(obj.keys()) == {"num", "den"}, what + " must be {num, den}")
    num = parse_int_string(obj["num"], what + ".num")
    den = parse_int_string(obj["den"], what + ".den")
    require(den > 0, what + " denominator must be positive")
    return Fraction(num, den)


def check_code(n, d, words):
    require(isinstance(words, list) and len(words) > 0, "code must be a nonempty list")
    perms = []
    for w in words:
        require(isinstance(w, list) and len(w) == n, "codeword has wrong length")
        for x in w:
            require(type(x) is int, "codeword entry must be int")
        require(sorted(w) == list(range(n)), "codeword is not a permutation of 0..n-1")
        perms.append(tuple(w))
    require(len(set(perms)) == len(perms), "repeated codeword")
    mind = n + 1
    for a, b in combinations(perms, 2):
        dist = sum(1 for i in range(n) if a[i] != b[i])
        if dist < mind:
            mind = dist
    require(len(perms) == 1 or mind >= d, "code violates minimum distance")
    return len(perms), (mind if len(perms) > 1 else None)


def check_certificate(cert, tables):
    require(isinstance(cert, dict), "certificate must be an object")
    required = {"id", "scheme", "n", "d", "claimed_bound", "multipliers", "status", "known_upper_bound"}
    require(required.issubset(cert.keys()), "missing certificate fields")
    require(cert["scheme"] == "conjugacy-scheme-Sn-Delsarte-LP", "unknown scheme")
    n = cert["n"]
    d = cert["d"]
    require(type(n) is int and type(d) is int, "n, d must be int")
    require(2 <= n <= 10 and 1 <= d <= n, "n, d out of range")
    if n not in tables:
        tables[n] = character_table(n)
    parts, table = tables[n]
    ident = tuple([1] * n)
    triv = (n,)

    mults = cert["multipliers"]
    require(isinstance(mults, list), "multipliers must be a list")
    y = {}
    for entry in mults:
        require(isinstance(entry, dict) and set(entry.keys()) == {"partition", "value"}, "bad multiplier entry")
        lam = entry["partition"]
        require(isinstance(lam, list) and all(type(v) is int and v > 0 for v in lam), "bad partition")
        lam = tuple(lam)
        require(lam in parts, "not a partition of n")
        require(lam not in y, "duplicate multiplier for a partition")
        val = parse_frac(entry["value"], "multiplier")
        require(val >= 0, "negative multiplier")
        y[lam] = val
    require(set(y.keys()) == set(parts), "multipliers must list every partition of n exactly once")
    require(y[triv] == 1, "trivial-character multiplier must equal 1")

    # Constraint: P(mu) <= 0 for every non-identity class whose elements are at
    # Hamming distance >= d from the identity (distance = n - #fixed points).
    checked = 0
    for mu in parts:
        if mu == ident:
            continue
        dist = n - fixed_points(mu)
        if dist >= d:
            P = sum(y[lam] * table[(lam, mu)] for lam in parts)
            require(P <= 0, "dual inequality violated on class " + str(mu))
            checked += 1
    bound = sum(y[lam] * table[(lam, ident)] for lam in parts)
    claimed = parse_frac(cert["claimed_bound"], "claimed_bound")
    require(bound == claimed, "claimed bound does not equal sum y_lambda chi_lambda(1)")
    floor_bound = bound.numerator // bound.denominator

    U = cert["known_upper_bound"]
    require(type(U) is int, "known_upper_bound must be int")
    status = cert["status"]
    require(status in ("N0-tight", "N0-reference", "N1"), "unknown status")
    if status == "N1":
        require(bound < U, "N1 claim but bound is not strictly below the known upper bound")
    else:
        require(floor_bound >= U or status == "N0-tight", "N0-reference entry would actually improve U; re-tag")

    code_info = ""
    if "lower_bound_code" in cert:
        size, mind = check_code(n, d, cert["lower_bound_code"])
        require(size <= floor_bound, "code larger than proven bound: certificate inconsistent")
        if status == "N0-tight":
            require(size == floor_bound, "N0-tight requires an explicit code meeting the bound")
        code_info = " code_size=%d code_min_dist=%s" % (size, mind)
    else:
        require(status != "N0-tight", "N0-tight requires an explicit code")
    return "%s n=%d d=%d classes_checked=%d bound=%s floor=%d known_U=%d status=%s%s" % (
        cert["id"], n, d, checked, bound, floor_bound, U, status, code_info)


def reject_number(token):
    raise CheckFailure("non-integer JSON number rejected: " + token)


def main(argv):
    here = os.path.dirname(os.path.abspath(__file__))
    audit_source(os.path.abspath(__file__))
    cert_dir = argv[1] if len(argv) > 1 else os.path.join(here, "certificates")
    names = sorted(f for f in os.listdir(cert_dir) if f.endswith(".json"))
    require(len(names) > 0, "no certificates found")
    tables = {}
    lines = ["source-audit: PASS (no float literals, no true division, no assert, stdlib-only imports)"]
    for name in names:
        path = os.path.join(cert_dir, name)
        with open(path, "rb") as fh:
            raw = fh.read()
        digest = hashlib.sha256(raw).hexdigest()
        try:
            cert = json.loads(raw.decode("utf-8"), parse_float=reject_number, parse_constant=reject_number)
            msg = check_certificate(cert, tables)
        except (CheckFailure, ValueError, KeyError, TypeError) as exc:
            print("FAIL " + name + " sha256=" + digest + " : " + str(exc))
            return 1
        lines.append("PASS " + name + " sha256=" + digest + " : " + msg)
    for n in sorted(tables):
        lines.append("character-table S_%d: %d irreducibles, row+column orthogonality verified" % (n, len(tables[n][0])))
    lines.append("ALL %d CERTIFICATES VERIFIED" % len(names))
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
