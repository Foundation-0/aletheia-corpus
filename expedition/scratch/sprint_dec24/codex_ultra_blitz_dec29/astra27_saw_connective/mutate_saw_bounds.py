"""Arithmetic audit and semantic negative controls. Does not modify the files."""
import ast
import json


DIR = __file__.rsplit("/", 1)[0] + "/" if "/" in __file__ else ""
FILE = DIR + "verify_saw_bounds.py"


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def audit(source, verifier):
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, (ast.Div, ast.Assert)):
            raise ValueError("forbidden operator")
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            raise ValueError("inexact constant")
        if isinstance(node, (ast.Name, ast.Attribute)):
            identifier = node.id if isinstance(node, ast.Name) else node.attr
            if identifier in ("float", "complex", "truediv", "__truediv__", "pow"):
                raise ValueError("inexact builtin")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            e = node.right
            literal = isinstance(e, ast.Constant) and type(e.value) is int and e.value >= 0
            # validate() requires 1 < r <= 128.
            if not literal and ast.unparse(e) not in ("r", "r - 1", "2 * r"):
                raise ValueError("unchecked exponent")
        if verifier and isinstance(node, (ast.ImportFrom, ast.Import)):
            names = [node.module] if isinstance(node, ast.ImportFrom) else [a.name for a in node.names]
            if any(n not in ("fractions", "json", "hashlib", "math") for n in names):
                raise ValueError("unexpected import")


SOURCE = read(FILE)


def load(source):
    env = {"__file__": FILE, "__name__": "checker"}
    exec(compile(source, FILE, "exec"), env)
    return env


def changed(old, new, occurrences=1):
    if SOURCE.count(old) != occurrences or old == new:
        raise RuntimeError("mutation anchor mismatch " + old)
    return load(SOURCE.replace(old, new))


tried = set()
killed = {}
survivors = []


def reject(category, label, expected, func, *args):
    key = category + " " + label
    if key in tried:
        raise RuntimeError("duplicate test " + key)
    tried.add(key)
    try:
        func(*args)
    except ValueError as exc:
        if str(exc) not in expected.split("|"):
            raise RuntimeError("unexpected rejection for " + key) from exc
        killed[category] = killed.get(category, 0) + 1
    else:
        survivors.append(key)


def arithmetic():
    audit(SOURCE, True)
    audit(read(__file__), False)
    for snippet, reason in (("x = 2 / 3", "forbidden operator"),
                            ("x /= 2", "forbidden operator"),
                            ("assert ok", "forbidden operator"),
                            ("x = 0.0", "inexact constant"),
                            ("x = 2j", "inexact constant"),
                            ("float(2)", "inexact builtin"),
                            ("x = 2 ** -1", "unchecked exponent"),
                            ("import numpy", "unexpected import")):
        reject("AST", snippet, reason, audit, snippet, True)


def parameters(check, data):
    for name in data:
        for field, value, why in (("p", 0, "positive integers"), ("q", 0, "positive integers"),
                                  ("states", -1, "positive integers"),
                                  ("edges", True, "positive integers"),
                                  ("k", 33, "packing radius")):
            bad = dict(data)
            bad[name] = dict(data[name], **{field: value})
            reject("parameters", name + " " + field, why, check["validate"], bad)
    for key in ("1.0", "1e3", "NaN", "Infinity", "-Infinity"):
        reject("JSON", key, "noninteger input",
               lambda s: json.loads(s, parse_float=check["bad_number"],
                                    parse_constant=check["bad_number"]), key)
    reject("JSON", "duplicate", "duplicate key", check["unique"], [("p", 1), ("p", 2)])
    h, t = data["honeycomb"], data["kagome"]
    for pair in ((1, 2), (1, 1), (h["below"], h["den"]), (0, 1)):
        reject("radical", "upper " + str(pair), "honeycomb upper", check["above_h"], *pair)
    for pair in ((2, 1), (h["above"], h["den"]), (1, 2)):
        reject("radical", "lower " + str(pair), "honeycomb lower", check["below_h"], *pair)
    for field, value, why in (("b", 1, "contact penalty"), ("B", 2*t["B"], "contact penalty"),
                              ("P", 2*t["P"], "moment convergence"),
                              ("Q", 1, "moment convergence"), ("p", 2*t["q"], "moment convergence"),
                              ("r", 1, "moment parameters"), ("states", 1, "shared spine")):
        bad = dict(data, kagome=dict(t, **{field: value}))
        reject("spine", field, why, check["validate"], bad)
    for old, new, why in (("u*u > 2*q**4", "u*u < 2*q**4", "honeycomb upper"),
                          ("u*u < 2*q**4", "u*u > 2*q**4", "honeycomb lower"),
                          ("left < right", "left >= right", "moment convergence"),
                          ("p*(p+2*q)", "p*(p+3*q)", "contact penalty")):
        reject("source", old, why, changed(old, new)["validate"], data)


def weight_faults(name, v, run):
    for i, replacement in ((0, 0), (1, -1), (4, 0), (8, -7)):
        prev = v[i]
        v[i] = replacement
        reject("sign", name + str(i), "nonpositive row weight", run)
        v[i] = prev
    for i in (0, 1, 2, 4, 7, 12, 21, 34):
        prev = v[i]
        if prev < 2:
            raise RuntimeError("need a positive perturbation")
        v[i] = prev//2
        reject("one-entry", name + str(i), "Collatz-Wielandt", run)
        v[i] = prev
    old = v[1]
    v[1] = old*2
    reject("one-entry", name + " increase", "Collatz-Wielandt", run)
    v[1] = old


def controls(check, data):
    for name in check["NAMES"][:3]:
        row = data[name]
        v = check["vector"](name, row)
        policy = check["read_bytes"](name, ".keep")
        run = check["memory"]
        weight_faults(name, v, lambda: run(name, row, v, policy))
        reject("tighten", name, "Collatz-Wielandt", run, name,
               dict(row, p=row["q"]), v, policy)
        for desc, raw, why in (("none", b"", "missing move"), ("long", b"\x02", "prefix length"),
                               ("cut", b"\x00", "short mask"),
                               ("empty", bytes(4), "site mask"),
                               ("outside", bytes([0, 3, 0, 0]), "site mask")):
            reject("policy", name + desc, why, run, name, row, v, raw)
        mutant = changed("if d in pos:", "if False and d in pos:", 2)
        reject("source", name + " allow revisits", "Collatz-Wielandt|prefix length",
               mutant["memory"], name, row, v, policy)
        mutant = changed("total += v[j]", "total += 2*v[j]", 2)
        reject("source", name + " edge duplication", "Collatz-Wielandt",
               mutant["memory"], name, row, v, policy)
    for name in check["NAMES"][:4]:
        mutant = changed("d = len(steps)\n    order =", "steps = steps[:-1]\n    d = len(steps)\n    order =")
        reject("source", name + " missing direction", "degree", mutant["geometry"], name)
        mutant = changed("require(len(group)", "group.pop()\n    require(len(group)")
        reject("source", name + " missing symmetry", "group order", mutant["geometry"], name)
    mutant = changed("for a in edge:", "for a in edge[:1]:")
    reject("source", "half Kagome", "short SAW counts", mutant["short_test"], "kagome")
    mutant = changed("if y not in seen:", "if y in seen:")
    reject("source", "reversed avoidance", "short SAW counts", mutant["short_test"], "honeycomb")
    mutant = changed("if third != out and third not in edges:", "if third != out:")
    reject("source", "reused detour", "Kagome lift", mutant["lift_test"])
    reject("policy", "illegal chord", "nonadjacent shortcut", check["shorten"],
           bytes(2), [0, 1, 2], 5, {1: bytes(1)}, {})
    h, t = data["honeycomb"], data["kagome"]
    v = check["vector"]("honeycomb", h)
    w = check["vector"]("kagome", t)
    run = check["honey"]
    for name, vec in (("honeycomb", v), ("kagome", w)):
        weight_faults(name, vec, lambda: run(h, t, v, w))
    reject("tighten", "honeycomb", "Collatz-Wielandt", run, dict(h, p=h["q"]), t, v, w)
    reject("tighten", "weighted", "Collatz-Wielandt", run, h, dict(t, P=t["Q"]), v, w)
    mutant = changed("contacts = (others[0] in pos) + (others[1] in pos)", "contacts = 0")
    reject("source", "erase contact", "Collatz-Wielandt", mutant["honey"], h, t, v, w)


def main():
    arithmetic()
    check = load(SOURCE)
    data = check["spec"]()
    parameters(check, data)
    controls(check, data)
    print("AST audit passed")
    for name in sorted(killed):
        print(name, killed[name])
    print("attempts", len(tried), "killed", sum(killed.values()), "survivors", len(survivors))
    if survivors or len(tried) < 60 or sum(killed.values()) != len(tried):
        raise RuntimeError(str(survivors))
    print("PASS")


if __name__ == "__main__":
    main()
