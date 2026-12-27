#!/usr/bin/env python3
"""Experiment 1: stock vs parser-only vs parser-plus-binding on shared inputs.

Prints one JSON document and exits 0 only if every expectation holds.
Run from any directory:  python3 -I -B run_exp1_suite.py
"""

import copy
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product

HERE = os.path.dirname(os.path.abspath(__file__))
STATUSES = ("ACCEPT", "MATH_REJECT", "SCHEMA_REJECT", "BINDING_MISMATCH", "EXEC_ERROR")
FAILURES = []


def load(name, *parts):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, *parts))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


V = load("statement_bound_verifier", "statement_bound_verifier.py")
O = load("independent_oracle", "independent_oracle.py")
STOCK = load("verify_dual_stock", "baseline", "verify_dual_stock.py")
ROUND1 = load("verify_dual_round1", "baseline", "verify_dual_round1.py")


def expect(condition, message):
    if not condition:
        FAILURES.append(message)
    return bool(condition)


def dumps(obj):
    return json.dumps(obj).encode("utf-8")


with open(os.path.join(HERE, "baseline", "certificate.json"), "rb") as handle:
    BASE_RAW = handle.read()
BASE = json.loads(BASE_RAW.decode("utf-8"))


def manifest(cert, order=None):
    """Independently maintained statement for a certificate's intended target."""
    body = {
        "schema": "theta-v1",
        "variables": ["edge%d" % j for j in range(len(cert["c"]))],
        "order": order or ["vertex%d" % i for i in range(len(cert["b"]))],
        "A": cert["A"], "b": cert["b"], "c": cert["c"], "sense": "max",
        "bound": cert["claimed_optimum"], "units": "edge weight",
    }
    pin = V.parse_manifest(dumps(body), need_digest=False)["digest"]
    return dumps(dict(body, sha256=pin)), pin


THETA, PIN = manifest(BASE)


class Arms:
    """Runs one witness through every arm and records statuses."""

    def __init__(self, tmp):
        self.path = os.path.join(tmp, "witness.json")
        self.calls = 0
        self.disagreements = 0

    def upstream(self, module, raw):
        # Upstream has two outcomes only, so every failure is one bucket.
        with open(self.path, "wb") as out:
            out.write(raw)
        try:
            module.verify_certificate(module.Path(self.path))
        except Exception:
            return "REJECT_UNTYPED"
        return "ACCEPT"

    def ours(self, theta, pin, raw, bind=True):
        status = V.verify(theta, pin, raw, bind=bind)["status"]
        self.calls += 1
        if O.decide(theta, pin, raw, bind=bind) != status:
            self.disagreements += 1
        return status

    def all(self, theta, pin, raw):
        return {
            "stock_baseline": self.upstream(STOCK, raw),
            "round1_patch": self.upstream(ROUND1, raw),
            "parser_only": self.ours(theta, pin, raw, bind=False),
            "parser_plus_binding": self.ours(theta, pin, raw),
        }


def tally(rows):
    out = {}
    for row in rows:
        for arm, status in row.items():
            out.setdefault(arm, {}).setdefault(status, 0)
            out[arm][status] += 1
    return out


# --- A. row permutations -----------------------------------------------------

def permutation_cases(arms):
    paired, unpaired, controls = [], [], []
    excess = []
    for perm in permutations(range(5)):
        cert = copy.deepcopy(BASE)
        cert["A"] = [BASE["A"][i] for i in perm]
        cert["b"] = [BASE["b"][i] for i in perm]
        theta, pin = manifest(cert, ["vertex%d" % i for i in perm])
        # Unpaired: rows move, dual weights stay. The manifest moves with the
        # rows, so binding holds and only the mathematics can reject.
        row = arms.all(theta, pin, dumps(cert))
        y = [F(v) for v in cert["dual_y"]]
        gap = [sum(F(cert["A"][i][j]) * y[i] for i in range(5)) - F(cert["c"][j]) for j in range(5)]
        if any(gap):
            unpaired.append(row)
            excess.append(sum(abs(g) for g in gap))
        else:
            controls.append(row)
        cert["dual_y"] = [BASE["dual_y"][i] for i in perm]
        paired.append(arms.all(theta, pin, dumps(cert)))
    expect(len(paired) == 120 and len(unpaired) == 118 and len(controls) == 2, "permutation counts")
    expect(all(r["parser_plus_binding"] == "ACCEPT" for r in paired), "paired permutations accept")
    expect(all(r["parser_plus_binding"] == "MATH_REJECT" for r in unpaired), "unpaired reject")
    expect(all(r["parser_plus_binding"] == "ACCEPT" for r in controls), "unchanged controls accept")
    return {
        "paired": tally(paired), "unmatched": tally(unpaired), "unchanged_controls": tally(controls),
        "unmatched_dual_residual_l1": {"min": str(min(excess)), "max": str(max(excess))},
    }


# --- B. encoding perturbations -------------------------------------------------

class Raw(str):
    """A literal JSON token to splice into the output."""


def render(value):
    if isinstance(value, Raw):
        return str(value)
    if isinstance(value, list):
        return "[" + ", ".join(render(v) for v in value) + "]"
    if isinstance(value, dict):
        return "{" + ", ".join(json.dumps(k) + ": " + render(v) for k, v in value.items()) + "}"
    return json.dumps(value)


def splice(where, token):
    cert = copy.deepcopy(BASE)
    if len(where) == 1:
        cert[where[0]] = Raw(token)
    elif len(where) == 2:
        cert[where[0]][where[1]] = Raw(token)
    else:
        cert[where[0]][where[1]][where[2]] = Raw(token)
    return render(cert).encode("utf-8")


SCALARS = ([("c", j) for j in range(5)] + [("primal_x", j) for j in range(5)]
           + [("dual_y", i) for i in range(5)] + [("claimed_optimum",)])


def base_value(where):
    value = BASE[where[0]]
    return F(value if len(where) == 1 else value[where[1]])


def decimal_token(value, suffix=""):
    whole, rest = divmod(value, 1)
    return "%d.%s%s" % (whole, "5" if rest else "0", suffix)


def perturbations():
    cases = []
    for where in SCALARS:
        value = base_value(where)
        # Off by 1e-17 or 5e-17, invisible after rounding to binary64.
        cases.append(("rounded_decimal", splice(where, decimal_token(value, "0" * 15 + "1"))))
        cases.append(("equal_decimal", splice(where, decimal_token(value))))
        cases.append(("scientific", splice(where, "%de-1" % (value * 10))))
    ones = [("A", i, j) for i in range(5) for j in range(5) if BASE["A"][i][j] == "1"][:5]
    zeros = [("A", i, j) for i in range(5) for j in range(5) if BASE["A"][i][j] == "0"][:3]
    for where in ones + [("b", i) for i in range(5)] + [("primal_x", 0), ("dual_y", 0), ("claimed_optimum",)]:
        cases.append(("boolean", splice(where, "true")))
    for where in zeros:
        cases.append(("boolean", splice(where, "false")))
    text = render(BASE)
    wrong = {"problem": '"other"', "A": "[]", "b": '["9"]', "c": '["9"]',
             "primal_x": '["9"]', "dual_y": '["9"]', "claimed_optimum": '"9"'}
    for key in BASE:  # last value wins in the default decoder
        cases.append(("duplicate_key", ("{%s: %s, " % (json.dumps(key), wrong[key]) + text[1:]).encode()))
        cases.append(("duplicate_key", ("{%s: %s, " % (json.dumps(key), render(BASE[key])) + text[1:]).encode()))
    cases.append(("duplicate_key", ('{"\\u0063": ["9"], ' + text[1:]).encode()))
    cases.append(("duplicate_key", ('{"dual\\u005fy": ["9"], ' + text[1:]).encode()))
    for form in ("1/0", "0/0", "1/-2", "-1/-2", "1/2/1", " 1/2", "1/2 ", "1 /2", "1/2\n",
                 "0.5", "5e-1", "1_0/20", "+1/2", "\u0661/2", "", "01/2"):
        cases.append(("rational_string", splice(("primal_x", 0), json.dumps(form))))
    return cases


def perturbation_cases(arms):
    cases = perturbations()
    expect(len(cases) == 96, "96 perturbations")
    expect(len({raw for _, raw in cases}) == 96, "perturbations distinct")
    kinds, rows = {}, []
    for kind, raw in cases:
        row = arms.all(THETA, PIN, raw)
        rows.append(row)
        kinds.setdefault(kind, []).append(row)
        expect(row["parser_plus_binding"] == "SCHEMA_REJECT" and row["parser_only"] == "SCHEMA_REJECT",
               "perturbation not SCHEMA_REJECT: " + kind)
    return {"all": tally(rows), "by_kind": {k: tally(v) for k, v in kinds.items()},
            "by_kind_count": {k: len(v) for k, v in kinds.items()}}


# --- C. valid certificates for other objectives -----------------------------------

def shifted_cases(arms):
    original, own = [], []
    for k in range(1, 33):
        cert = copy.deepcopy(BASE)
        y = [F(v) for v in BASE["dual_y"]]
        y[0] += k
        cert["dual_y"] = [str(v) for v in y]
        cert["c"] = [str(sum(F(BASE["A"][i][j]) * y[i] for i in range(5))) for j in range(5)]
        cert["claimed_optimum"] = str(sum(y))
        raw = dumps(cert)
        original.append(arms.all(THETA, PIN, raw))
        theta, pin = manifest(cert)
        own.append(arms.all(theta, pin, raw))
    expect(all(r["parser_plus_binding"] == "BINDING_MISMATCH" for r in original), "shifted vs original")
    expect(all(r["parser_plus_binding"] == "ACCEPT" for r in own), "shifted vs own manifest")
    expect(all(r["parser_only"] == "ACCEPT" for r in own), "parser-only over-restricts")
    return {"against_original_theta": tally(original), "against_own_theta": tally(own)}


# --- D. edge battery, CLI and fault handling ----------------------------------------

def edge_battery(arms):
    nested = json.dumps(BASE)[:-1] + ', "problem2": ' + "[" * 40 + "]" * 40 + "}"
    good = dict(BASE, statement_sha256=PIN, sense="max", units="edge weight")
    tokens = copy.deepcopy(BASE)
    tokens["A"] = [[int(v) for v in row] for row in BASE["A"]]
    tokens["b"], tokens["c"] = [1] * 5, [7, 5, 6, 5, 8]
    false_bound = dict(BASE, claimed_optimum="30999/2000")
    false_theta, false_pin = manifest(false_bound)
    head = THETA.decode("utf-8")
    # Small LPs in which the sign condition is the only one that fails.
    signed_dual = {"A": [["1"], ["1"]], "b": ["1", "1"], "c": ["1"], "primal_x": ["1"],
                   "dual_y": ["2", "-1"], "claimed_optimum": "1"}
    signed_primal = {"A": [["1", "1"]], "b": ["1"], "c": ["1", "1"], "primal_x": ["2", "-1"],
                     "dual_y": ["1"], "claimed_optimum": "1"}
    witness = [
        ("stock certificate", BASE_RAW, "ACCEPT"),
        ("integer tokens", dumps(tokens), "ACCEPT"),
        ("unreduced fraction 14/2", splice(("c", 0), '"14/2"'), "ACCEPT"),
        ("integer token -0 for a zero entry", splice(("A", 0, 1), "-0"), "ACCEPT"),
        ("string -0 for a zero entry", splice(("A", 0, 1), '"-0"'), "ACCEPT"),
        ("optional labels and digest agree", dumps(good), "ACCEPT"),
        ("optional digest differs", dumps(dict(good, statement_sha256="0" * 64)), "BINDING_MISMATCH"),
        ("sense min declared", dumps(dict(good, sense="min")), "BINDING_MISMATCH"),
        ("units differ", dumps(dict(good, units="kg")), "BINDING_MISMATCH"),
        ("claimed value differs", dumps(false_bound), "BINDING_MISMATCH"),
        ("off by 1e-16 as p/q", splice(("claimed_optimum",), '"155000000000000001/10000000000000000"'), "BINDING_MISMATCH"),
        ("dual entry lowered", splice(("dual_y", 0), '"10/2"'), "MATH_REJECT"),
        ("dual feasible, not optimal", splice(("dual_y", 0), '"6"'), "MATH_REJECT"),
        ("primal feasible, not optimal", splice(("primal_x", 0), "0"), "MATH_REJECT"),
        ("negative dual", splice(("dual_y", 1), '"-1/2"'), "MATH_REJECT"),
        ("NaN", splice(("claimed_optimum",), "NaN"), "SCHEMA_REJECT"),
        ("Infinity", splice(("claimed_optimum",), "Infinity"), "SCHEMA_REJECT"),
        ("-Infinity", splice(("claimed_optimum",), "-Infinity"), "SCHEMA_REJECT"),
        ("-0.0", splice(("A", 0, 1), "-0.0"), "SCHEMA_REJECT"),
        ("1e2", splice(("c", 0), "1e2"), "SCHEMA_REJECT"),
        ("null", splice(("c", 0), "null"), "SCHEMA_REJECT"),
        ("leading zero token", splice(("c", 0), "07"), "SCHEMA_REJECT"),
        ("5000 digit token", splice(("c", 0), "1" * 5000), "SCHEMA_REJECT"),
        ("5000 digit string", splice(("c", 0), '"' + "1" * 5000 + '"'), "SCHEMA_REJECT"),
        ("exponent string", splice(("c", 0), '"1e999999999"'), "SCHEMA_REJECT"),
        ("40 levels of nesting", nested.encode(), "SCHEMA_REJECT"),
        ("unterminated nesting", b"[" * 200000, "SCHEMA_REJECT"),
        ("unpaired surrogate", splice(("problem",), '"\\ud800"'), "SCHEMA_REJECT"),
        ("byte order mark", b"\xef\xbb\xbf" + BASE_RAW, "SCHEMA_REJECT"),
        ("invalid UTF-8", b"\xff" + BASE_RAW, "SCHEMA_REJECT"),
        ("trailing data", BASE_RAW + b"{}", "SCHEMA_REJECT"),
        ("empty file", b"", "SCHEMA_REJECT"),
        ("top level list", b"[]", "SCHEMA_REJECT"),
        ("ragged matrix", splice(("A", 0), '["1"]'), "SCHEMA_REJECT"),
        ("row as string", splice(("A", 0), '"10001"'), "SCHEMA_REJECT"),
        ("unknown key", dumps(dict(BASE, note="x")), "SCHEMA_REJECT"),
        ("missing key", dumps({k: v for k, v in BASE.items() if k != "dual_y"}), "SCHEMA_REJECT"),
    ]
    statement = [
        ("false bound, matching witness", false_theta, false_pin, dumps(false_bound), "MATH_REJECT"),
        ("wrong pin", THETA, "0" * 64, BASE_RAW, "BINDING_MISMATCH"),
        ("swapped manifest, original pin", false_theta, PIN, dumps(false_bound), "BINDING_MISMATCH"),
        ("edited manifest, stale digest", head.replace("edge weight", "kg").encode(), PIN, BASE_RAW, "BINDING_MISMATCH"),
        ("pinned content, wrong embedded digest", head.replace(PIN, "0" * 64).encode(), PIN, BASE_RAW, "BINDING_MISMATCH"),
        ("only y >= 0 fails",) + manifest(signed_dual) + (dumps(signed_dual), "MATH_REJECT"),
        ("only x >= 0 fails",) + manifest(signed_primal) + (dumps(signed_primal), "MATH_REJECT"),
        ("uppercase pin", THETA, PIN.upper(), BASE_RAW, "SCHEMA_REJECT"),
        ("missing pin", THETA, None, BASE_RAW, "SCHEMA_REJECT"),
        ("manifest duplicate bound", ('{"bound": "9", ' + head[1:]).encode(), PIN, BASE_RAW, "SCHEMA_REJECT"),
        ("manifest boolean", head.replace('"max"', "true").encode(), PIN, BASE_RAW, "SCHEMA_REJECT"),
        ("manifest decimal bound", head.replace('"31/2"', "15.5").encode(), PIN, BASE_RAW, "SCHEMA_REJECT"),
        ("manifest sense min", head.replace('"max"', '"min"').encode(), PIN, BASE_RAW, "SCHEMA_REJECT"),
        ("manifest without digest", dumps({k: v for k, v in json.loads(head).items() if k != "sha256"}), PIN, BASE_RAW, "SCHEMA_REJECT"),
        ("repeated variable label", head.replace("edge1", "edge0").encode(), PIN, BASE_RAW, "SCHEMA_REJECT"),
    ]
    counts = {}
    for name, raw, want in witness:
        got = arms.ours(THETA, PIN, raw)
        counts[got] = counts.get(got, 0) + 1
        expect(got == want, "edge battery %s: %s" % (name, got))
    for name, theta, pin, raw, want in statement:
        got = arms.ours(theta, pin, raw)
        counts[got] = counts.get(got, 0) + 1
        expect(got == want, "statement battery %s: %s" % (name, got))
    expect(V.verify(None, PIN, BASE_RAW)["status"] == "EXEC_ERROR"
           and O.decide(None, PIN, BASE_RAW) == "EXEC_ERROR", "internal fault is EXEC_ERROR")
    return {"cases": len(witness) + len(statement), "statuses": counts}


def classify_exit(code):
    for status, value in V.EXIT_CODES.items():
        if value == code:
            return status
    return "EXEC_ERROR"


def cli_checks(tmp):
    flags = ["-I", "-B"] + (["-O"] if sys.flags.optimize else [])
    if "error" in sys.warnoptions:
        flags += ["-W", "error"]
    theta, good, bad, other, junk = (os.path.join(tmp, n) for n in
                                     ("theta.json", "good.json", "bad.json", "other.json", "junk.json"))
    for path, raw in ((theta, THETA), (good, BASE_RAW), (bad, splice(("dual_y", 0), '"10/2"')),
                      (other, splice(("claimed_optimum",), '"16"')), (junk, splice(("c", 0), "7.0"))):
        with open(path, "wb") as out:
            out.write(raw)
    script = [sys.executable] + flags + [os.path.join(HERE, "statement_bound_verifier.py")]
    head = script + ["--manifest", theta, "--pin", PIN, "--witness"]
    killed = [sys.executable] + flags + ["-c", "import os, signal; os.kill(os.getpid(), signal.SIGKILL)"]
    crashed = [sys.executable] + flags + ["-c", "raise RuntimeError"]
    plan = [
        ("valid", head + [good], "ACCEPT"), ("wrong dual", head + [bad], "MATH_REJECT"),
        ("other bound", head + [other], "BINDING_MISMATCH"), ("decimal", head + [junk], "SCHEMA_REJECT"),
        ("missing file", head + [os.path.join(tmp, "absent")], "EXEC_ERROR"),
        ("no pin given", script + ["--manifest", theta, "--witness", good], "EXEC_ERROR"),
        ("uncaught exception", crashed, "EXEC_ERROR"), ("killed by signal", killed, "EXEC_ERROR"),
    ]
    out = {}
    for name, cmd, want in plan:
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        got = classify_exit(proc.returncode)
        out[name] = got
        expect(got == want, "cli %s: %s" % (name, got))
        if want != "EXEC_ERROR":
            expect(json.loads(proc.stdout.decode())["status"] == want, "cli stdout " + name)
    return out


def fuzz(arms, rounds):
    """Seeded byte edits. Only agreement of the two implementations is asserted."""
    alphabet = b'0123456789"\\/-+.eE,:[]{} \t\ntfnu\x00\x7f\xc3\xff'
    state = 20261226
    counts = {}

    def draw(limit):
        nonlocal state
        state = (state * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return (state >> 33) % limit

    before = arms.disagreements
    for _ in range(rounds):
        raw = bytearray(BASE_RAW)
        for _ in range(1 + draw(2)):
            at, kind = draw(len(raw)), draw(4)
            if kind == 0:
                raw[at] = alphabet[draw(len(alphabet))]
            elif kind == 1:
                del raw[at]
            elif kind == 2:
                raw.insert(at, alphabet[draw(len(alphabet))])
            else:
                raw[at:at] = raw[at:at + 1 + draw(12)]
        for bind in (True, False):
            status = arms.ours(THETA, PIN, bytes(raw), bind=bind)
            counts[status] = counts.get(status, 0) + 1
    expect(arms.disagreements == before, "fuzz disagreement")
    expect("EXEC_ERROR" not in counts, "fuzz crash")
    return {"mutants": rounds, "decisions": counts, "disagreements": arms.disagreements - before}


# --- E. odd cycle radius -------------------------------------------------------------

def solve(rows, rhs):
    """Exact solution of a square system, or None if singular."""
    n = len(rows)
    M = [[F(v) for v in row] + [F(r)] for row, r in zip(rows, rhs)]
    for col in range(n):
        pivot = next((r for r in range(col, n) if M[r][col]), None)
        if pivot is None:
            return None
        M[col], M[pivot] = M[pivot], M[col]
        inv = F(1, M[col][col])
        M[col] = [v * inv for v in M[col]]
        for r in range(n):
            if r != col and M[r][col]:
                factor = M[r][col]
                M[r] = [a - factor * b for a, b in zip(M[r], M[col])]
    return [row[-1] for row in M]


def cycle_vertices(n):
    """All vertices of {x >= 0, x_(i-1) + x_i <= 1} by enumerating bases."""
    rows = [[1 if j in (i, (i - 1) % n) else 0 for j in range(n)] for i in range(n)]
    rhs = [1] * n
    unit = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    found = set()
    for pick in combinations(range(2 * n), n):
        x = solve([(rows + unit)[k] for k in pick], [(rhs + [0] * n)[k] for k in pick])
        if x is not None and min(x) >= 0 and all(sum(a * b for a, b in zip(r, x)) <= 1 for r in rows):
            found.add(tuple(x))
    return sorted(found)


def maximizers(vertices, c):
    values = [sum(a * b for a, b in zip(c, x)) for x in vertices]
    best = max(values)
    return best, [x for x, v in zip(vertices, values) if v == best]


def dual_of(c):
    n = len(c)
    return [F(sum((-1) ** j * c[(i + j) % n] for j in range(n)), 2) for i in range(n)]


def odd_cycle():
    # Edge i joins vertices i and i+1, the ordering of the round 1 statement.
    # The certificate orders edges the same way: column j meets rows j and j+1.
    c = [7, 5, 6, 5, 8]
    verts = cycle_vertices(5)
    half = (F(1, 2),) * 5
    expect(half in verts and len(verts) == 12, "C5 polytope: 11 matchings and the half vector")
    y = dual_of(c)
    expect(y == [F(v) for v in BASE["dual_y"]], "alternating formula gives the released dual")
    i0 = y.index(min(y))
    rho = F(2 * min(y), 5)
    expect(rho == F(3, 5) and i0 == 1, "rho = 3/5 at vertex 1")
    critical = [0] * 5
    for j in range(5):
        critical[(i0 + j) % 5] = -((-1) ** j)
    m1 = tuple(F(1 if e in ((i0 + 1) % 5, (i0 + 3) % 5) else 0) for e in range(5))
    out = {"vertices": len(verts), "rho": str(rho), "critical_direction": critical, "radii": {}}
    for eps, want in ((F(59, 100), "unique"), (F(3, 5), "tie"), (F(61, 100), "beaten")):
        unique, tied, beaten, lead = 0, [], [], F(0)
        for signs in product((-1, 1), repeat=5):
            cc = [a + eps * s for a, s in zip(c, signs)]
            best, arg = maximizers(verts, cc)
            if arg == [half]:
                unique += 1
            elif half in arg:
                tied.append(signs)
                expect(sorted(arg) == sorted([half, m1]), "tie is with M_1 only")
            else:
                beaten.append(signs)
                lead = best - F(sum(cc), 2)
                expect(arg == [m1], "M_1 is the strict winner")
        out["radii"][str(eps)] = {"unique_all_half": unique, "ties": len(tied),
                                  "beaten": len(beaten), "lead_of_M1": str(lead)}
        other = tied if want == "tie" else beaten if want == "beaten" else []
        expect(unique == (32 if want == "unique" else 31), "corner count at %s" % eps)
        expect(want == "unique" or other == [tuple(critical)], "only the critical corner changes")
        expect(want != "beaten" or lead == F(1, 40), "lead 1/40")
    # The general formula, against brute-force vertices, for every weight in {1,2,3}^n.
    general = {}
    for n in (3, 5, 7):
        vs, tested, skipped = cycle_vertices(n), 0, 0
        h = (F(1, 2),) * n
        for w in product((1, 2, 3), repeat=n):
            yy = dual_of(w)
            if min(yy) <= 0:
                # The formula is stated for y > 0 only; outside it all-half is not unique.
                skipped += 1
                expect(maximizers(vs, w)[1] != [h], "all-half unique without y > 0")
                continue
            tested += 1
            i = yy.index(min(yy))
            r = F(2 * min(yy), n)
            step = [0] * n
            for j in range(n):
                step[(i + j) % n] = -((-1) ** j)
            inside = [a + r * F(99, 100) * s for a, s in zip(w, step)]
            at = [a + r * s for a, s in zip(w, step)]
            past = [a + r * F(101, 100) * s for a, s in zip(w, step)]
            expect(maximizers(vs, inside)[1] == [h], "unique inside")
            tie = maximizers(vs, at)[1]
            expect(h in tie and len(tie) > 1, "tie at rho")
            expect(h not in maximizers(vs, past)[1], "beaten outside")
        general["C%d" % n] = {"vertices": len(vs), "y_positive": tested, "outside_hypothesis": skipped}
    out["general_formula"] = general
    return out


# --- F. signed intervals ----------------------------------------------------------

def intervals():
    grid = list(combinations_with_replacement(range(-8, 9), 2))
    out, pairs, clash = {}, 0, 0
    for base in (1, 3, 16, 2 ** 80):
        wrong = wrong_nonneg = nonneg = four = 0
        for (a, b), (c, d) in product(grid, repeat=2):
            pairs += 1
            lo, hi = V.mul_outward(a, b, c, d, base)
            clash += (lo, hi) != O.mul_by_signs(a, b, c, d, base)
            if base == 1:
                inner = [p * q for p in range(a, b + 1) for q in range(c, d + 1)]
            else:
                inner = [a * c, a * d, b * c, b * d]
            small, large = min(inner), max(inner)
            # Containment and tightness: less than one unit is lost at each end.
            four += not (lo * base <= small < (lo + 1) * base and (hi - 1) * base < large <= hi * base)
            same_lo, same_hi = (a * c) // base, -((-b * d) // base)
            bad = same_lo * base > small or same_hi * base < large
            wrong += bad
            if a >= 0 and c >= 0:
                nonneg += 1
                wrong_nonneg += bad
        out[str(base)] = {"same_endpoint_rule_wrong": wrong, "nonnegative_pairs": nonneg,
                          "nonnegative_wrong": wrong_nonneg, "four_corner_wrong": four}
        expect(four == 0 and wrong_nonneg == 0, "intervals at scale %d" % base)
    refused = 0
    guards = [(1, 0, 0, 1, 16), (0, 1, 0, 1, 0), (0, 1, 0, 1, -16)]
    for fn in (V.mul_outward, O.mul_by_signs):
        for args in guards:
            try:
                fn(*args)
            except ValueError:
                refused += 1
    expect(refused == 6, "reversed intervals and nonpositive scales are refused")
    expect(pairs == 93636 and clash == 0, "interval count or disagreement")
    return {"pairs": pairs, "implementations_disagree": clash, "scales": out, "bad_inputs_refused": refused}


# --- G. log and exp enclosures ----------------------------------------------------

def reference_log(t):
    """log(1+t) = 2 atanh(t/(2+t)), a third route with a sign-free tail."""
    z = F(t, 2 + t)
    total, power = F(0), z
    for k in range(40):
        total += F(power, 2 * k + 1)
        power *= z * z
    tail = F(abs(power), 81 * (1 - z * z))
    return 2 * (total - tail), 2 * (total + tail)


def reference_exp(x):
    """exp(x) = exp(x/8)^8 with a geometric tail at order 40."""
    u, total, term = F(x, 8), F(1), F(1)
    for k in range(1, 41):
        term *= F(u, k)
        total += term
    tail = abs(term * u) * F(1, 40)
    return (total - tail) ** 8, (total + tail) ** 8


def series():
    base = 2 ** 80
    checks = {"log": 0, "exp": 0, "log_exp_roundtrip": 0}
    clash = misses = alternating_fails = alternating_positive_fails = negative = positive = 0
    for j in range(-16, 17):
        t = F(j, 64)
        log_lo, log_hi = reference_log(t)
        exp_lo, exp_hi = reference_exp(t)
        partial, power = [F(0)], F(1)
        for k in range(1, 26):
            power *= t
            partial.append(partial[-1] + F(power if k % 2 else -power, k))
        for order in range(1, 25):
            a = V.log1p_enclosure(t, order, base)
            b = O.log1p_termwise(t.numerator, t.denominator, order, base)
            checks["log"] += 1
            misses += not all(lo <= log_lo * base and log_hi * base <= hi for lo, hi in (a, b))
            clash += max(a[0], b[0]) > min(a[1], b[1])
            a = V.exp_enclosure(t, order, base)
            b = O.exp_termwise(t.numerator, t.denominator, order, base)
            checks["exp"] += 1
            misses += not all(lo <= exp_lo * base and exp_hi * base <= hi for lo, hi in (a, b))
            clash += max(a[0], b[0]) > min(a[1], b[1])
            # The playbook claim: consecutive partial sums bracket log(1+t).
            low, high = sorted((partial[order], partial[order + 1]))
            brackets = low <= log_hi and log_lo <= high
            if j < 0:
                negative += 1
                alternating_fails += not brackets
            elif j > 0:
                positive += 1
                alternating_positive_fails += not brackets
        lo, hi = V.log1p_enclosure(t, 24, base)
        low = V.exp_enclosure(F(lo, base), 24, base)[0]
        high = V.exp_enclosure(F(hi, base), 24, base)[1]
        checks["log_exp_roundtrip"] += 1
        misses += not low <= (1 + t) * base <= high
    t = F(-1, 4)
    sums = [sum((F(t ** k if k % 2 else -(t ** k), k) for k in range(1, n + 1)), F(0)) for n in range(1, 25)]
    monotone = all(p > q for p, q in zip(sums, sums[1:])) and sums[-1] > reference_log(t)[1]
    expect(sums[:3] == [F(-1, 4), F(-9, 32), F(-55, 192)], "first three sums")
    expect(monotone, "partial sums at -1/4 decrease and stay above the limit")
    expect(misses == 0 and clash == 0, "series enclosures")
    expect(checks["log"] == 792 and checks["exp"] == 792, "792 cells")
    expect(alternating_fails == negative and alternating_positive_fails == 0, "alternating claim by sign")
    refused = 0
    for fn, args in ((V.log1p_enclosure, (F(1), 4, base)), (V.log1p_enclosure, (F(-1), 4, base)),
                     (V.log1p_enclosure, (F(1, 4), 0, base)), (V.exp_enclosure, (F(2), 4, base)),
                     (V.exp_enclosure, (F(1, 4), 4, -1)), (O.log1p_termwise, (1, 1, 4, base)),
                     (O.exp_termwise, (2, 1, 4, base))):
        try:
            fn(*args)
        except ValueError:
            refused += 1
    expect(refused == 7, "series domain guards")
    return {"checks": checks, "enclosure_misses": misses, "implementations_disjoint": clash,
            "alternating_bracket_fails": {"t<0": [alternating_fails, negative], "t>0": [alternating_positive_fails, positive]},
            "minus_quarter_sums": [str(s) for s in sums[:3]], "minus_quarter_decreasing_above_limit": monotone}


def main():
    with tempfile.TemporaryDirectory() as tmp:
        arms = Arms(tmp)
        report = {
            "statement_sha256": PIN,
            "permutations": permutation_cases(arms),
            "encoding_perturbations": perturbation_cases(arms),
            "shifted_objectives": shifted_cases(arms),
            "edge_battery": edge_battery(arms),
            "fuzz": fuzz(arms, 10000),
            "cli_exit_classes": cli_checks(tmp),
        }
        expect(O.statement_digest(O.read_statement(THETA)) == PIN, "digest agreement")
        report["verifier_vs_oracle"] = {"decisions": arms.calls, "disagreements": arms.disagreements}
        expect(arms.disagreements == 0, "verifier and oracle disagree")
    report["odd_cycle"] = odd_cycle()
    report["signed_intervals"] = intervals()
    report["series"] = series()
    report["failures"] = FAILURES
    report["result"] = "FAIL" if FAILURES else "PASS"
    print(json.dumps(report, indent=1, sort_keys=True))
    return 1 if FAILURES else 0


if __name__ == "__main__":
    raise SystemExit(main())
