"""CPU fault injection. Each mutant starts from a positive control and must be rejected."""

from pathlib import Path
import sys, os, importlib.util

if importlib.util.find_spec("numpy") is None:
    py = str(Path.home() / ".venvs/aletheia-gpu/bin/python3")
    if sys.executable == py:
        raise RuntimeError("missing NumPy")
    os.execv(py, [py] + sys.orig_argv[1:])
sys.path.insert(0, str(Path(__file__).resolve().parent))
from checks64 import *
from tables64 import get_tape
from calibrate64 import effect
from copy import deepcopy


def mutate():
    killed = []

    def test(name, fn):
        try:
            fn()
        except ValueError:
            need(name not in killed, "duplicate mutant")
            killed.append(name)
        else:
            raise RuntimeError("survived " + name)

    def mutate_key(name, fn, original, path, value):
        fn(original)
        x = deepcopy(original)
        node = x
        for k in path[:-1]:
            node = node[k]
        need(node[path[-1]] != value, "unchanged mutant " + name)
        node[path[-1]] = value
        test(name, lambda: fn(x))

    s = SEEDS[0]
    key = str(s)
    d = load("STAGE1_VERDICT.json")
    decisions(d)
    source = Path("models64.py").read_text()
    guard_call(source)
    for tag, old, replacement in [
        ("gold role offsets", "es = enc.encode(ss)", "es = enc.encode(gold)"),
        ("entity lookup", "es = enc.encode(ss)", "es = enc.encode(names(1,2))"),
        ("read future clause", "es = enc.encode(ss)", "es = enc.encode(ss[1:])"),
        ("future attention", "col <= col[:, None]", "col >= col[:, None]"),
        ("hidden state feature", "live if self.a != 2", "live if self.a != 1"),
        (
            "current batch in prior",
            "loss = F.cross_entropy(z, y)",
            "net.observe(aux, y)\n            loss = F.cross_entropy(z, y)",
        ),
        ("reverse confusion", "offsets[aux[0], :, vote]", "offsets[aux[0], vote, :]"),
    ]:
        need(source.count(old) == 1, tag)
        test(tag, lambda: guard_call(source.replace(old, replacement)))
    audit()
    forms = deepcopy(FORMS)
    forms[2][0][0] = forms[0][0][0]
    test("train test syntax collision", lambda: audit(forms))
    forms[2][0][0] = forms[1][0][0]
    test("validation test syntax collision", lambda: audit(forms))
    test(
        "name overlap",
        lambda: audit(namer=lambda seed, p: names(seed, p if p != 2 else 0)),
    )
    rows = list(pairs(s, 2))
    for tag, path, val in [
        ("pair substitution", [1, "text"], "Wrong."),
        ("crossing", [0, "live"], 1),
        ("prior substitution", [1, "prior", 0], "Alien"),
        ("unmatched triple", [2, "gold", 2], "Alien"),
        ("false update opportunity", [3, "prior", 2], rows[3]["gold"][2]),
    ]:
        mutate_key(tag, crossing, rows, path, val)
    t = get_tape(s, 2)
    text = rows[0]["text"]
    mutate_key(
        "unseen source operand", lambda q: provenance(text, q), t[text], [1, 0], "Alien"
    )
    mutate_key(
        "ledger leak Arm2", lambda q: provenance(text, q), t[text], [2, "2", 1, 0], 1000
    )
    x = load("CAUSALITY.json")[key]
    for path, value in [
        (["prefix_identical"], 83),
        (["future_sha"], "x"),
        (["renamed_exact"], 0),
        (["source_bound"], 503),
        (["abstain_counts", 0], 1),
        (["tests", "abstain"], False),
        (["tests", "frozen"], False),
    ]:
        mutate_key("causality " + str(path), validate_checks, x, path, value)
    lock = load("LOCK.json")
    val = load("VALIDATION.json")
    opened = load("TEST_OPEN.json")
    for path, value in [
        (["thresholds", key, 3, 0], 1000),
        (["primary"], 4 if lock["primary"] == 3 else 3),
        (["parameters", key, "pointer", "identical"], 383),
        (["parameters", key, "models", 4, "histogram", 1, 1, 1], -5),
        (["parameters", key, "models", 4, "initial"], "x"),
        (["parameters", key, "models", 1, "parameters"], 1),
    ]:
        mutate_key(
            "lock " + str(path), lambda q: check_lock(q, opened, val), lock, path, value
        )
    mutate_key(
        "premature opening",
        lambda q: check_lock(lock, q, val),
        opened,
        ["opened_ns"],
        0,
    )
    for j in range(6):
        mutate_key(
            "tamper G" + str(j + 1),
            decisions,
            d,
            ["per_seed", key, 3, "G", j],
            not d["per_seed"][key][3]["G"][j],
        )
    mutate_key(
        "premature escalation",
        decisions,
        d,
        ["stage2_authorized"],
        not d["stage2_authorized"],
    )
    # Exercise both the inclusive boundary and the immediately adjacent failure.
    boundary = [180, 16, 12, 85, 85, 10]
    need(all(gates(boundary, 100)), "inclusive constraints")
    for j, step in enumerate([-1, 1, 1, -1, -1, 1]):
        bad = boundary.copy()
        bad[j] += step
        test(
            "boundary " + str(j), lambda: need(all(gates(bad, 100)), "unsafe threshold")
        )
    need(g5(60, 59, 75, [15] * 4), "ceiling boundary")
    for j, vals in enumerate(
        [
            (60, 60, 75, [15] * 4),
            (59, 50, 75, [14, 15, 15, 15]),
            (60, 40, 75, [20, 0, 20, 20]),
            (60, 40, 75, [20, 20, 0, 20]),
            (60, 40, 75, [20, 20, 20, 0]),
        ]
    ):
        test(
            "retrieval boundary " + str(j),
            lambda: need(g5(*vals), "retrieval constraint"),
        )
    need(eligible([True] * 3, [[True] * 6] * 3), "valid promotion")
    for j in range(6):
        fake = [[True] * 6 for _ in SEEDS]
        fake[2][j] = False
        test(
            "one failed gate " + str(j),
            lambda: need(eligible([True] * 3, fake), "unsafe promotion"),
        )
    for j, vals in enumerate([[True, True], [True, True, False]]):
        test(
            "infeasible or missing seed " + str(j),
            lambda: need(eligible(vals, [[True] * 6] * 3), "unsafe promotion"),
        )
    # Transition semantics are checked against fixed facts, including absent-key masking.
    for k in (0, 1):
        r = rows[k]
        x, rel, y = r["gold"]
        op = [x, [rel], y, 0.25]
        v = effect(r, op, 1)
        need(v[5] == 1 and v[2] == v[7] == k, "unmasked A to R")
        test(
            "flip deletion " + str(k),
            lambda: need(v[2] == 1 - k, "deletion opportunity"),
        )
        test("hide retract label " + str(k), lambda: need(v[5] == 0, "raw retract"))
        for a in (2, 3):
            ledger = prior_ledger(r["prior"])
            before = ledger.packed()
            apply(ledger, op, a)
            need(before == ledger.packed(), "no-op")
            test(
                "no-op replaced by write " + str((k, a)),
                lambda: need(effect(r, op, 0)[6] == 0, "overwrite"),
            )
    g = load("GPU_TEARDOWN.json")
    for k, value in [
        ("allocated_bytes", 1),
        ("WEIGHTS", 1),
        ("post_mib", 50),
        ("guard", False),
    ]:
        mutate_key("teardown " + k, cleanup, g, [k], value)
    return dict(
        killed=len(killed), total=len(killed), survivors=0, crashes=0, cases=killed
    )


if __name__ == "__main__":
    os.chdir(ROOT)
    print(json.dumps(mutate(), sort_keys=True))
