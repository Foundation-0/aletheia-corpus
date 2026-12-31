"""Evaluation from clause score tapes. Annotation is used by the ceiling and the scorer."""

from design64 import (
    ARMS,
    SEEDS,
    OPS,
    GOLD,
    CLASSES,
    LENS,
    load,
    need,
    pin,
    state,
    prior_ledger,
    apply,
    choose,
    Ledger,
    sequence,
    pad,
    fillers,
    streams,
    pairs,
    gates,
    g5,
    eligible,
)
from calibrate64 import effect, exact_search, count
from collections import defaultdict
import random


def texts(seed, p):
    return list(
        dict.fromkeys(
            fillers(p)
            + [r["text"] for r in pairs(seed, p)]
            + [
                s
                for case in streams(seed, p)
                for s in [case["q"]] + [v[0] for v in case["rows"]]
            ]
        )
    )


def index_tape(tape, p):
    lens = {s: item[0] for s, item in tape.items()}
    by = defaultdict(list)
    for s in fillers(p):
        if 10 <= lens[s] <= 30:
            by[lens[s]].append(s)
    need(set(by) == set(range(10, 31)), "length coverage")
    return lens, by


def probes(seed, p, tape):
    rows = list(pairs(seed, p))
    lens, by = index_tape(tape, p)
    # Controlled initial state persists through neutral filler. Prove it is inert.
    need(not any(tape[t][1][2] for ts in by.values() for t in ts), "nonneutral prefix")
    prefix = []
    for row in rows[::2]:
        g = random.Random(seed * 391 + row["group"])
        seq = list(pad(g, row["length"] - lens[row["text"]], by))
        need(
            sum(lens[t] for t in seq) + lens[row["text"]] == row["length"],
            "matched context",
        )
        prefix.append(pin(seq + [row["text"]]))
    ops = [tape[t["text"]][1] for t in rows]
    ls = [state(prior_ledger(t["prior"]), o) for t, o in zip(rows, ops, strict=True)]
    z = [
        [tape[t["text"]][2][str(a)][l] for t, l in zip(rows, ls, strict=True)]
        for a in range(5)
    ]
    return rows, ops, ls, z, pin(prefix)


def search(seed, p, tape):
    data = probes(seed, p, tape)
    rows, ops, _, zz, seal = data
    result = []
    for z in zz:
        d = exact_search(rows, ops, z)
        if p == 2:
            for key in ("witness", "counts", "deficit", "correct_labels"):
                del d[key]
        result.append(d)
    return dict(contexts=seal, models=result)


def select(validation):
    def rank(a):
        ds = [validation[str(s)]["models"][a] for s in SEEDS]
        return (
            sum(int(d["feasible_cells"] > 0) for d in ds),
            -sum(d["deficit"] for d in ds),
            sum(d["correct_labels"] for d in ds),
            -a,
        )

    return max([3, 4], key=rank)


def trace(seq, lookup, a, cut, annot):
    tab = Ledger()
    answer = ""
    read = None
    events = []
    for s, v in zip(seq, lookup, strict=True):
        op = v[1]
        if not op[0]:
            continue
        l = state(tab, op)
        if not op[2]:
            _, answer = apply(tab, op, 3)
            read = op[:2]
            continue
        if a == 5:
            act = annot.get(s, 3)
        else:
            act = choose(v[2][str(a)][l], cut)
        code, _ = apply(tab, op, act)
        events.append([s, op, l, act, code])
        answer = ""
    need(len(tab.entries) <= 32, "ledger limit")
    return tab, answer, read, events


def replay(case, seq, lookup, a, cut):
    ann = {t: GOLD[c] for t, c, _ in case["rows"]} if a == 5 else None
    tab, ans, q, events = trace(seq, lookup, a, cut, ann)
    miss = next(
        (i + 1 for i, (x, r, y) in enumerate(case["path"]) if tab.query(x, [r]) != y), 0
    )
    actual = lookup[-1][1]
    query_ok = not actual[2] and actual[:2] == case["query"]
    ok = ans == case["target"] and bool(actual[0]) and not actual[2]
    return dict(
        hit=int(ok),
        answer=ans,
        query_exact=int(query_ok),
        first_broken=miss,
        path=int(miss == 0),
        events=events,
        ledger=pin(tab.packed().hex()),
    )


def test_seed(seed, tape, validation):
    data = probes(seed, 2, tape)
    rows, ops, ls, zz, seal = data
    val = validation["models"]
    lens, by = index_tape(tape, 2)
    cases = list(streams(seed, 2))
    sequences = [list(sequence(seed, c, lens, by)) for c in cases]
    for c, seq in zip(cases, sequences, strict=True):
        need(sum(lens[s] for s in seq) == c["length"], "retrieval context")
    out = []
    for a in range(6):
        cut = val[a]["witness"] if a != 5 else None
        acts = (
            [choose(z, cut) for z in zz[a]]
            if a != 5
            else [GOLD[t["cls"]] for t in rows]
        )
        effects = [effect(t, o, b) for t, o, b in zip(rows, ops, acts, strict=True)]
        counts = [sum(col) for col in zip(*effects, strict=True)]
        ret = [
            replay(c, seq, [tape[s] for s in seq], a, cut)
            for c, seq in zip(cases, sequences, strict=True)
        ]
        hops = [sum(r["hit"] for r in ret[h::4]) for h in range(4)]
        out.append(
            dict(
                cut=cut,
                counts=counts,
                hops=hops,
                correct=sum(hops),
                acts=acts,
                ret=ret,
                validation_ok=bool(a == 5 or val[a]["feasible_cells"]),
                effects=effects,
            )
        )
    for a, v in enumerate(out):
        v["gates"] = gates(v["counts"][:6], 72) + [
            g5(v["correct"], out[0]["correct"], out[5]["correct"], v["hops"])
        ]
    return out


def decision(results, primary, checks):
    per = {}
    for s in SEEDS:
        key = str(s)
        per[key] = []
        for a, u in enumerate(results[key]):
            tests = u["gates"] + [checks[key]["pass"]]
            per[key].append(
                dict(
                    name=ARMS[a],
                    validation=u["validation_ok"],
                    G=tests,
                    counts=u["counts"],
                    correct=u["correct"],
                    hops=u["hops"],
                    cut=u["cut"],
                )
            )

    def passes(a):
        return eligible(
            [ds[a]["validation"] for ds in per.values()],
            [ds[a]["G"] for ds in per.values()],
        )

    valid = all(ds[primary]["validation"] for ds in per.values())
    verdict = (
        "SHORT_GATE_PASS"
        if passes(primary)
        else "SHORT_GATE_FAIL"
        if valid
        else "SHORT_GATE_INFEASIBLE"
    )
    return dict(
        verdict=verdict,
        primary=ARMS[primary],
        stage2_authorized=passes(primary),
        per_seed=per,
        learned_pass={ARMS[a]: passes(a) for a in range(1, 5)},
    )
