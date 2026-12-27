#!/usr/bin/env python3
"""Runs every certificate in certificates.json and compares the verdicts with the Lean kernel.

  python3 -I -B verify_rigidity_collapse.py             run all checks, print a report, exit 0 if all pass
  python3 -I -B verify_rigidity_collapse.py --receipt   run the checks in three interpreter modes, write receipt.json
  python3 -I -B verify_rigidity_collapse.py --render    write lean/RigidityCollapse/Suite.lean and Suite/*.lean

The Lean suite is rendered from certificates.json, so both checkers judge the same numbers. In Lean the verdict on
every certificate is a theorem.
"""

import ast
import copy
import hashlib
import importlib.util
import itertools
import json
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE / "lean" / "RigidityCollapse"
CHECKER = "rigidity_collapse_cert_checker.py"
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def load_checker():
    spec = importlib.util.spec_from_file_location("cert_checker", HERE / CHECKER)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


cc = load_checker()


# ---------------------------------------------------------------------------------------------------------------
# Certificates as Lean source
# ---------------------------------------------------------------------------------------------------------------

LEAN_TYPE = {
    "rigidity": "RigidityCert", "prestress": "PrestressCert", "global": "GlobalCert", "column": "ColumnCert",
    "cusp": "CuspCert", "trajectory": "TrajectoryCert", "mirror": "MirrorCert", "oneSided": "OneSidedCert",
    "release": "ReleaseCert", "counterCut": "CounterCutCert", "delay": "DelayCert", "latest": "LatestCert"}
WIDTH = 118


def group(left, parts, right, indent):
    """One line if it fits, otherwise filled lines."""
    line = left + ", ".join(parts) + right
    if len(line) + indent <= WIDTH:
        return line
    pad = "\n" + " " * (indent + 2)
    out, column = left, indent + len(left)
    for i, part in enumerate(parts):
        last = part.rsplit("\n", 1)[-1]
        if i and ("\n" in part or column + len(part) + 3 > WIDTH):
            out += "," + pad + part
            column = indent + 2 + len(last) if "\n" not in part else len(last)
        else:
            out += (", " if i else "") + part
            column = column + len(part) + 2 if "\n" not in part else len(last)
    return out + right


def zero_text(shape, size):
    if shape == "q":
        return "0"
    return "#v[" + ", ".join([zero_text(shape[2], size)] * size[shape[1]]) + "]"


def lean_text(value, shape, size, indent, atom=False):
    """Lean term for a parsed value. `atom` asks for parentheses around fractions."""
    if shape in ("q", "nat", "int"):
        text = str(value)
        return "(" + text + ")" if atom and not text.isdigit() else text
    if shape == "bool":
        return "true" if value else "false"
    if shape == "member":
        return "." + value
    tag = shape[0]
    if tag == "fin":
        return str(value)
    if tag in ("vec", "fixed"):
        return group("#v[", [lean_text(x, shape[2], size, indent + 2) for x in value], "]", indent)
    if tag == "pair":
        return group("(", [lean_text(x, s, size, indent + 2) for x, s in zip(value, shape[1:])], ")", indent)
    if tag == "list":
        return group("[", [lean_text(x, shape[1], size, indent + 2) for x in value], "]", indent)
    if tag == "upper":
        rows = [group("#v[", [zero_text(shape[2], size) if x is None else lean_text(x, shape[2], size, indent + 4)
                              for x in row], "]", indent + 2) for row in value]
        return group("#v[", rows, "]", indent)
    if tag == "option":
        return "none" if value is None else "some " + lean_text(value, shape[1], size, indent + 5)
    if tag == "record":
        parts = [name + " := " + lean_text(value[name], s, size, indent + 4) for name, s in shape[1]]
        pad = "\n" + " " * (indent + 2)
        line = "{ " + ", ".join(parts) + " }"
        return line if len(line) + indent <= WIDTH else "{" + pad + pad.join(parts) + " }"
    case, fields = value
    return " ".join(["." + case] + [lean_text(fields[name], s, size, indent + 2, True) for name, s in shape[1][case]])


def lean_certificate(item):
    kind, size, data = cc.parse_certificate(item)
    letters, fields = cc.SCHEMA[kind]
    name = item["name"]
    head = " ".join([LEAN_TYPE[kind]] + [str(size[x]) for x in letters])
    lines = ["/-- " + item["note"] + " -/", "def " + name + " : " + head + " where"]
    lines += ["  " + field + " := " + lean_text(data[field], shape, size, 4) for field, shape in fields]
    tags = "[" + ", ".join("." + tag for tag in item["expect"]) + "]"
    lines.append("theorem " + name + "_faults : " + name + ".faults = " + tags + " := by decide +kernel")
    if not item["expect"]:
        lines.append("theorem " + name + "_claim : " + name + ".Claim := " + name + ".sound " + name + "_faults")
    return "\n".join(lines)


PILLARS = (1, 2, 3, 4)
MODULES = {"Counting": "flexes and self-stresses in the plane", "CountingSpace": "flexes and self-stresses in space",
           "Prestress": "prestress", "Buckling": "columns and the cusp", "Falling": "falling frames"}


def lean_module(item):
    """Certificates in space take the kernel longest, so they have a module of their own."""
    if item["pillar"] == 1:
        return "CountingSpace" if item["size"]["d"] == 3 else "Counting"
    return {2: "Prestress", 3: "Buckling", 4: "Falling"}[item["pillar"]]


def lean_suite(items):
    """Suite.lean and the modules it imports, as {path below lean/RigidityCollapse: text}."""
    note = "Rendered from certificates.json by verify_rigidity_collapse.py --render. Do not edit by hand."
    files = {"Suite.lean": "\n".join(
        ["import RigidityCollapse.Suite." + module for module in MODULES] + [
            "/-", note, "",
            "For every certificate `c` the kernel evaluates the checker. The theorem `c_faults` states the verdict. A genuine",
            "certificate has no fault, and the theorem `c_claim` states what it proves. A tampered certificate has exactly the",
            "listed faults.", "-/"]) + "\n"}
    for module, title in MODULES.items():
        out = ["import RigidityCollapse.Checker", "/-", "Certificates about " + title + ".", note, "-/",
               "namespace RigidityCollapse.Suite", ""]
        for item in items:
            if lean_module(item) == module:
                out += [lean_certificate(item), ""]
        files["Suite/" + module + ".lean"] = "\n".join(out + ["end RigidityCollapse.Suite"]) + "\n"
    return files


# ---------------------------------------------------------------------------------------------------------------
# Second opinion: the claim of an accepted certificate, decided again by another method from the raw data
# ---------------------------------------------------------------------------------------------------------------

def total(items):
    return sum(items, Fraction(0))


def determinant(rows):
    """Elimination with row exchanges."""
    rows, value = [list(r) for r in rows], Fraction(1)
    for c in range(len(rows)):
        pivot = next((r for r in range(c, len(rows)) if rows[r][c] != 0), None)
        if pivot is None:
            return Fraction(0)
        if pivot != c:
            rows[c], rows[pivot] = rows[pivot], rows[c]
            value = -value
        value *= rows[c][c]
        for r in range(c + 1, len(rows)):
            f = rows[r][c] / rows[c][c]
            if f:
                rows[r] = [x - f * y for x, y in zip(rows[r], rows[c])]
    return value


def rank(rows):
    rows, done = [list(r) for r in rows], 0
    for c in range(len(rows[0]) if rows else 0):
        pivot = next((r for r in range(done, len(rows)) if rows[r][c] != 0), None)
        if pivot is None:
            continue
        rows[done], rows[pivot] = rows[pivot], rows[done]
        for r in range(done + 1, len(rows)):
            f = rows[r][c] / rows[done][c]
            if f:
                rows[r] = [x - f * y for x, y in zip(rows[r], rows[done])]
        done += 1
    return done


def minors(matrix, leading):
    """Leading principal minors, or all principal minors."""
    n = len(matrix)
    picks = [range(k) for k in range(1, n + 1)] if leading else \
        [p for k in range(1, n + 1) for p in itertools.combinations(range(n), k)]
    return [determinant([[matrix[i][j] for j in p] for i in p]) for p in picks]


def raw_rows(ends, pos):
    """Rigidity matrix written joint by joint."""
    rows = []
    for a, b in ends:
        row = [[Fraction(0)] * len(p) for p in pos]
        for c in range(len(pos[0])):
            row[a][c] += pos[a][c] - pos[b][c]
            row[b][c] += pos[b][c] - pos[a][c]
        rows.append([x for joint in row for x in joint])
    return rows


def balanced(ends, pos, weight):
    """Forces summed joint by joint."""
    net = [[Fraction(0)] * len(p) for p in pos]
    for (a, b), w in zip(ends, weight):
        for c in range(len(pos[a])):
            net[a][c] += w * (pos[b][c] - pos[a][c])
            net[b][c] += w * (pos[a][c] - pos[b][c])
    return not any(x for joint in net for x in joint)


def affine_rank(pos):
    return rank([[Fraction(1)] + list(p) for p in pos])


def second_rigidity(size, c):
    d, n, e = size["d"], size["n"], size["e"]
    r = rank(raw_rows(c["ends"], c["pos"]))
    # Trivial motions of a set of affine rank q (dimension q - 1) in d dimensions.
    q = affine_rank(c["pos"]) - 1
    trivial = d * (d + 1) // 2 - (d - q) * (d - q - 1) // 2
    return c["flexes"] == d * n - r - trivial and c["stresses"] == e - r


def second_prestress(size, c):
    frame = c["frame"]
    ends, n, d = frame["ends"], size["n"], size["d"]
    omega = [[Fraction(0)] * n for _ in range(n)]
    for (a, b), w in zip(ends, c["prestress"]):
        for i, j, x in ((a, a, w), (b, b, w), (a, b, -w), (b, a, -w)):
            omega[i][j] += x
    sign = 1 if c["stable"] else -1
    table = [[sign * total(u[i][x] * omega[i][j] * v[j][x] for i in range(n) for j in range(n) for x in range(d))
              for v in frame["flex"]] for u in frame["flex"]]
    return second_rigidity(size, frame) and frame["flexes"] > 0 \
        and balanced(ends, frame["pos"], c["prestress"]) and all(x > 0 for x in minors(table, True))


def second_global(size, c):
    ends, pos, weight, n, d = c["ends"], c["pos"], c["prestress"], size["n"], size["d"]
    omega = [[total(-w for (a, b), w in zip(ends, weight) if a != b and {a, b} == {i, j}) if i != j else
              total(w for (a, b), w in zip(ends, weight) if a != b and i in (a, b)) for j in range(n)]
             for i in range(n)]
    products = [[(pos[a][x] - pos[b][x]) * (pos[a][y] - pos[b][y]) for x in range(d) for y in range(x, d)]
                for (a, b), w in zip(ends, weight) if w != 0]
    return balanced(ends, pos, weight) and all(x >= 0 for x in minors(omega, False)) \
        and rank(omega) == n - affine_rank(pos) and rank(products) == d * (d + 1) // 2


def second_column(size, c):
    n, k, link, load = size["n"], c["spring"], c["link"], c["load"]
    case, v = c["evidence"]
    a = [[Fraction(2 if i == j else -1 if abs(i - j) == 1 else 0) for j in range(n)] for i in range(n)]
    h = [[k / (2 * link ** 2) * total(a[i][b] * a[b][j] for b in range(n)) - load / (2 * link) * a[i][j]
          for j in range(n)] for i in range(n)]
    if case == "stable":
        return all(x > 0 for x in minors(h, True))
    energy = total(x * h[i][j] * y for i, x in enumerate(v["shape"]) for j, y in enumerate(v["shape"]))
    if case == "critical":
        return determinant(h) == 0 and all(x >= 0 for x in minors(h, False)) and energy == 0
    return energy < 0


def roots_between(a, b, lo, hi):
    """Number of different real roots of x^3 - a x - b in (lo, hi], by Sturm's theorem. None means infinity."""
    chain = [[Fraction(1), Fraction(0), -a, -b], [Fraction(3), Fraction(0), -a]]
    while True:
        top, low = list(chain[-2]), chain[-1]
        while len(top) >= len(low):
            f = top[0] / low[0]
            top = [x - f * y for x, y in itertools.zip_longest(top, low, fillvalue=Fraction(0))][1:]
        while top and top[0] == 0:
            top.pop(0)
        if not top:
            break
        chain.append([-x for x in top])

    def changes(point, side):
        values = []
        for poly in chain:
            if point is None:
                values.append(poly[0] * (side if len(poly) % 2 == 0 else 1))
            else:
                y = Fraction(0)
                for x in poly:
                    y = y * point + x
                values.append(y)
        signs = [x > 0 for x in values if x != 0]
        return sum(x != y for x, y in zip(signs, signs[1:]))

    return changes(lo, -1) - changes(hi, 1)


def second_cusp(size, c):
    a, b = c["a"], c["b"]
    case, v = c["evidence"]
    count = roots_between(a, b, None, None)
    if case == "single":
        return count == 1 == roots_between(a, b, v["lo"], v["hi"])
    if case == "fold":
        r = v["r"]
        return count == 2 and r > 0 and (a, b) == (3 * r * r, 2 * r ** 3) and v["jump"] == 3 * r \
            and v["release"] == Fraction(27, 4) * r ** 4
    if case == "wells":
        x, y, z = v["x"], v["y"], v["z"]
        return count == 3 and x < y < z and x + y + z == 0 and (x * y + y * z + z * x, x * y * z) == (-a, b) \
            and v["left"] == (y - x) ** 3 * z / 4 and v["right"] == (z - y) ** 3 * -x / 4
    t = [v["t0"], v["t1"], v["t2"], v["t3"]]
    return count == 3 and all(roots_between(a, b, p, q) == 1 for p, q in zip(t, t[1:]))


def second_trajectory(size, c):
    """Only the recorded states and reactions are used, not the step rule."""
    mass = c["mass"]
    states = [(c["pos"], c["vel"])] + [(t["pos"], t["vel"]) for t in c["steps"]]
    across = [total(m * v[0] for m, v in zip(mass, vel)) for _, vel in states]
    up = [total(m * v[1] for m, v in zip(mass, vel)) for _, vel in states]
    middle = [total(m * p[0] for m, p in zip(mass, pos)) for pos, _ in states]
    # With zero horizontal momentum the angular momentum about the centre of mass is the one about (cx, 0).
    turn = [total(m * ((p[0] - x / total(mass)) * v[1] - p[1] * v[0]) for m, p, v in zip(mass, pos, vel))
            for (pos, vel), x in zip(states, middle)]
    fall = all(after == before + t["dt"] * (total(r[1] for r in t["reaction"]) - total(mass) * c["gravity"])
               for before, after, t in zip(up, up[1:], c["steps"]))
    return not any(across) and not any(turn) and len(set(middle)) == 1 and fall


def second_mirror(size, c):
    """Run the schedule once with a force law that respects the mirror, and watch the balance."""
    mass, ends, partner = c["mass"], c["ends"], c["swapMember"]
    pos, vel, dt = c["pos"], c["vel"], Fraction(1, 4)
    good = True
    for members, supports in c["schedule"] + [([False] * size["e"], [False] * size["n"])]:
        push = [[-x[0], 7 - x[1]] if on else [Fraction(0)] * 2 for on, x in zip(supports, pos)]
        for j, (a, b) in enumerate(ends):
            if members[j]:
                gap = [x - y for x, y in zip(pos[a], pos[b])]
                pull = (1 + min(j, partner[j])) * (gap[0] ** 2 + gap[1] ** 2 - 3) / 4
                for x in range(2):
                    push[a][x] -= pull * gap[x]
                    push[b][x] += pull * gap[x]
        vel = [[v[0] + dt * f[0] / m, v[1] + dt * (f[1] / m - 10)] for v, f, m in zip(vel, push, mass)]
        pos = [[p[x] + dt * v[x] for x in range(2)] for p, v in zip(pos, vel)]
        good = good and total(m * p[0] for m, p in zip(mass, pos)) == 0 \
            and total(m * v[0] for m, v in zip(mass, vel)) == 0 \
            and total(m * (p[0] * v[1] - p[1] * v[0]) for m, p, v in zip(mass, pos, vel)) == 0
    return good


def second_one_sided(size, c):
    carried = total(c["reaction"])
    return c["moment"] >= c["arm"] * carried and c["mass"] * (c["gravity"] - c["sink"]) == carried \
        and (c["moment"] == 0) == (c["sink"] == c["gravity"])


def second_release(size, c):
    m, i, g, d = c["mass"], c["inertia"], c["gravity"], c["arm"]
    h, side = c["held"] or (Fraction(0), Fraction(0))
    alpha = m * g * d / (i + m * (d * d + h * h))
    return c["spinUp"] == alpha > 0 and c["reaction"] == m * g - m * d * alpha and side == -m * h * alpha \
        and (c["held"] is not None or 0 < c["reaction"] < m * g)


def second_counter_cut(size, c):
    """The least total takes the columns with the longest arm first."""
    left = total(x * f for x, f in zip(c["offset"], c["force"]))
    sign = 1 if left >= 0 else -1
    left, best = abs(left), Fraction(0)
    for x, f in sorted(((sign * x, f) for x, f in zip(c["offset"], c["force"])), reverse=True):
        if left > 0 and x > 0:
            part = min(f, left / x)
            best, left = best + part, left - part * x
    return left == 0 and best == c["total"] == total(c["cut"])


def turn_steps(inertia, dt, moments):
    speed, angle, history = Fraction(0), Fraction(0), []
    for moment in moments:
        speed += dt * moment / inertia
        angle += dt * speed
        history.append((speed, angle))
    return history


def second_delay(size, c):
    p, q = c["wait"], c["hold"]
    if p + q > 500:
        return False
    history = turn_steps(c["inertia"], c["dt"], [c["moment"]] * p + [-c["counter"]] * q)
    return history[-1][0] <= 0 and all(speed > 0 for speed, _ in history[:-1]) and history[-1][1] == c["tilt"]


def second_latest(size, c):
    def tilt(p):
        history = turn_steps(c["inertia"], c["dt"], [c["moment"]] * p + [Fraction(0)] * c["fall"])
        return history[-1][1] if history else Fraction(0)
    return c["delay"] + c["fall"] <= 500 and tilt(c["delay"]) <= c["limit"] < tilt(c["delay"] + 1)


SECOND = {
    "rigidity": second_rigidity, "prestress": second_prestress, "global": second_global, "column": second_column,
    "cusp": second_cusp, "trajectory": second_trajectory, "mirror": second_mirror, "oneSided": second_one_sided,
    "release": second_release, "counterCut": second_counter_cut, "delay": second_delay, "latest": second_latest}


def second_opinion(item):
    kind, size, data = cc.parse_certificate(item)
    return SECOND[kind](size, data)


# ---------------------------------------------------------------------------------------------------------------
# Single edits
# ---------------------------------------------------------------------------------------------------------------

def edits(value, path=()):
    """Every way to change one leaf: a fraction or a count goes up by one, a switch flips, a member changes kind."""
    if isinstance(value, dict):
        for name, item in value.items():
            if name != "case":
                yield from edits(item, path + (name,))
    elif isinstance(value, list):
        for i, item in enumerate(value):
            yield from edits(item, path + (i,))
    elif isinstance(value, bool):
        yield path, not value
    elif isinstance(value, int):
        yield path, value + 1
    elif isinstance(value, str):
        kinds = cc.KINDS_OF_MEMBER
        yield path, kinds[(kinds.index(value) + 1) % 3] if value in kinds else str(Fraction(value) + 1)


def sweep(items):
    counts = {"accepted": 0, "rejected": 0, "refused": 0}
    wrong = []
    for item in items:
        work = {name: copy.deepcopy(item[name]) for name in ("kind", "size", "data")}
        for path, new in edits(item["data"]):
            spot = work["data"]
            for step in path[:-1]:
                spot = spot[step]
            old, spot[path[-1]] = spot[path[-1]], new
            verdict = cc.check(work)["verdict"]
            counts[verdict] += 1
            if verdict == "accepted" and not second_opinion(work):
                wrong.append(item["name"] + ":" + ".".join(map(str, path)))
            spot[path[-1]] = old
    return counts, wrong


# ---------------------------------------------------------------------------------------------------------------
# The report
# ---------------------------------------------------------------------------------------------------------------

def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def lean_tags():
    text = (LEAN / "Checker.lean").read_text(encoding="utf-8")
    body = re.search(r"inductive Tag where(.*?)deriving", text, re.S)
    return set(body.group(1).replace("|", " ").split()) if body else set()


def replay_problems(items):
    """The saved Lean log must be about these sources and must list every suite theorem with standard axioms only."""
    path = HERE / "lean_replay.txt"
    if not path.is_file():
        return ["lean_replay.txt is missing"]
    text = path.read_text(encoding="utf-8")
    problems = []
    logged = {name: digest for digest, name in re.findall(r"^([0-9a-f]{64})  (\S+)$", text, re.M)}
    lean = HERE / "lean"
    present = {p.relative_to(lean).as_posix(): sha256(p) for p in sorted(lean.rglob("*.lean"))
               if ".lake" not in p.relative_to(lean).parts}
    if logged != present:
        problems.append("the log is about other sources")
    axioms = {}
    for name, listed in re.findall(r"^'(\S+)' depends on axioms: \[([^\]]*)\]$", text, re.M):
        axioms[name] = {x.strip() for x in listed.split(",")}
    for name in re.findall(r"^'(\S+)' does not depend on any axioms$", text, re.M):
        axioms[name] = set()
    for name, used in axioms.items():
        if not used <= AXIOMS:
            problems.append(name + " uses another axiom")
    for item in items:
        for ending in ("_faults",) if item["expect"] else ("_faults", "_claim"):
            if "RigidityCollapse.Suite." + item["name"] + ending not in axioms:
                problems.append(item["name"] + ending + " is not in the log")
    if not text.rstrip().endswith("all checks passed"):
        problems.append("the log does not end in success")
    return problems


def run():
    suite = cc.load(cc.read_file(HERE / "certificates.json"))
    items, malformed = suite["certificates"], suite["malformed"]
    genuine = [x for x in items if not x["expect"]]
    tampered = [x for x in items if x["expect"]]
    checks = []

    def record(name, count, problems):
        checks.append({"check": name, "count": count, "ok": not problems, "problems": problems[:10]})

    names = [x["name"] for x in items]
    record("certificate names are unique", len(names), [] if len(set(names)) == len(names) else ["repeated name"])
    record("genuine certificates are accepted", len(genuine),
           [x["name"] for x in genuine if cc.check(x)["verdict"] != "accepted"])
    record("tampered certificates are rejected with exactly the expected faults", len(tampered),
           [x["name"] for x in tampered if cc.check(x) != {"verdict": "rejected", "faults": x["expect"]}])
    record("malformed inputs are refused for the expected reason", len(malformed),
           [x["name"] for x in malformed if cc.check_text(x["text"]).get("reason") != x["expect"]])
    seen = {tag for x in tampered for tag in x["expect"]}
    record("every fault name of the Lean checker occurs", len(seen), sorted(seen ^ lean_tags()))
    record("a second method confirms every accepted claim", len(genuine),
           [x["name"] for x in genuine if not second_opinion(x)])
    counts, wrong = sweep(genuine)
    record("single edits: whatever is still accepted is confirmed by the second method", sum(counts.values()), wrong)
    rendered = {LEAN / name: text for name, text in lean_suite(items).items()}
    present = {path: path.read_text(encoding="utf-8") for path in [LEAN / "Suite.lean", *(LEAN / "Suite").glob("*")]
               if path.is_file()}
    record("the Lean suite states the same certificates and verdicts", len(items),
           [path.name + " differs" for path in sorted(rendered.keys() | present.keys())
            if rendered.get(path) != present.get(path)])
    record("the Lean log covers every verdict with standard axioms only", len(items) + len(genuine),
           replay_problems(items))
    scripts = [CHECKER, Path(__file__).name]
    record("the scripts contain no assert statement", len(scripts),
           [name for name in scripts if any(isinstance(node, ast.Assert)
                                            for node in ast.walk(ast.parse((HERE / name).read_bytes())))])
    by_pillar = {str(p): {"genuine": sum(x["pillar"] == p for x in genuine),
                          "tampered": sum(x["pillar"] == p for x in tampered)} for p in PILLARS}
    return {"ok": all(x["ok"] for x in checks), "pillars": by_pillar, "single edits": counts, "checks": checks}


def receipt():
    command = [sys.executable]
    jobs = [subprocess.Popen(command + list(flags) + [str(Path(__file__).resolve())], stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE) for flags in MODES]
    results = [(job.communicate(), job.returncode) for job in jobs]
    modes = [{"flags": " ".join(flags), "exit": code, "stdout_sha256": hashlib.sha256(out).hexdigest(),
              "stdout_bytes": len(out), "stderr_bytes": len(err)}
             for flags, ((out, err), code) in zip(MODES, results)]
    outputs = [out for (out, _), _ in results]
    good = all(x["exit"] == 0 and x["stderr_bytes"] == 0 for x in modes) and len(set(outputs)) == 1
    files = [CHECKER, Path(__file__).name, "certificates.json", "lean_replay.txt"]
    document = {"ok": good, "python": ".".join(map(str, sys.version_info[:3])), "identical_output": len(set(outputs)) == 1,
                "modes": modes, "files": {name: sha256(HERE / name) for name in files},
                "report": json.loads(outputs[0]) if good else None}
    (HERE / "receipt.json").write_text(json.dumps(document, indent=1) + "\n", encoding="utf-8")
    print(json.dumps({"ok": good, "modes": modes}, indent=1))
    return 0 if good else 1


def main(argv):
    if argv[1:] == ["--render"]:
        (LEAN / "Suite").mkdir(exist_ok=True)
        for name, text in lean_suite(cc.load(cc.read_file(HERE / "certificates.json"))["certificates"]).items():
            (LEAN / name).write_text(text, encoding="utf-8")
        return 0
    if argv[1:] == ["--receipt"]:
        return receipt()
    if argv[1:]:
        sys.stderr.write("usage: verify_rigidity_collapse.py [--receipt | --render]\n")
        return 2
    report = run()
    print(json.dumps(report, indent=1))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
