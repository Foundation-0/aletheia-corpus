"""Validation selection and causal application. Uses ASTRA-64 integer deficits and grid axes."""

from design66 import *
from calibrate64 import effect
from design64 import choose
import numpy as np
import math


def probes(s, p, tape, name):
    rows = pairs(s, p)
    ops = [tape[t["text"]][1] for t in rows]
    states = [
        D.state(D.prior_ledger(t["prior"]), o) for t, o in zip(rows, ops, strict=True)
    ]
    zz = (
        [tape[t["text"]][2][name][l] for t, l in zip(rows, states, strict=True)]
        if name != "gold"
        else [None] * len(rows)
    )
    return rows, ops, states, zz


def runs(mask):
    indices = np.flatnonzero(mask)
    if len(indices):
        for v in np.split(indices, np.flatnonzero(np.diff(indices) > 1) + 1):
            yield int(v[0]), int(v[-1])


def center(w, r, optimal):
    # >= makes each cell (previous, current]. Split runs at holes, including on direction.
    # Optimize the specified activity envelope and conditional direction band in score units.
    best = None
    for first, last in runs(optimal.any(axis=1)):
        lo, hi = float(w[max(0, first - 1)]), float(w[last])
        for i in range(first, last + 1):
            left = math.nextafter(float(w[i - 1]), math.inf) if i else lo
            x = min(max((lo + hi) / 2, left), float(w[i]))
            for j, k in runs(optimal[i]):
                low, high = float(r[max(0, j - 1)]), float(r[k])
                y = max(math.nextafter(low, math.inf) if j else low, (low + high) / 2)
                ma, md = min(x - lo, hi - x), min(y - low, high - y)
                rank = (min(ma, md), ma + md, -abs(x) - abs(y), -x, -y)
                if best is None or rank > best:
                    best = rank
                    witness = dict(
                        cut=[x, y], band=[lo, hi, low, high], margins=[ma, md]
                    )
    need(best is not None, "optimum")
    return witness


def exact_search(rows, ops, zz):
    need(len(rows) == len(ops) == len(zz) and len(rows) % 14 == 0, "search dimensions")
    n = len(rows) // 14
    z = np.asarray(zz, np.float64)
    need(np.isfinite(z).all(), "finite logits")
    u = z[:, :2].max(1) - z[:, 2:].max(1)
    v = z[:, 0] - z[:, 1]

    # Compare >=. Include the empty tail, and zero to make vanilla argmax available.
    def cuts(x):
        return np.unique(np.r_[x, 0.0, math.nextafter(float(max(x)), math.inf)])

    w, r = cuts(u), cuts(v)
    i = np.searchsorted(w, u)
    j = np.searchsorted(r, v)
    shape = (len(w), len(r))
    e = np.array(
        [
            [effect(t, o, k) for k in (0, 1, 2 + int(zz[l][2] < zz[l][3]))]
            for l, (t, o) in enumerate(zip(rows, ops, strict=True))
        ],
        dtype=np.int32,
    )

    def grid(k):
        # no-op + I[u >= w]*(R-no-op) + I[u >= w, v >= r]*(W-R)
        t = e[:, :, k]
        g = np.zeros(shape, dtype=np.int32)
        np.add.at(g, (i, j), t[:, 0] - t[:, 1])
        np.add.at(g[:, -1], i, t[:, 1] - t[:, 2])
        g[-1, -1] += t[:, 2].sum()
        s = g[::-1, ::-1]
        np.cumsum(s, axis=0, out=s)
        np.cumsum(s, axis=1, out=s)
        return g

    a, f, d, b, c, ar, acc = map(grid, [0, 1, 2, 3, 4, 5, 9])
    m = np.minimum(b, c) * 2
    # Integer deficits in units of one missed A / (2*n), scaled by 300.
    loss = (
        np.maximum(0, 9 * 2 * n - 10 * a) * 30
        + np.maximum(0, 50 * f - 8 * n) * 3 // 2
        + np.maximum(0, 50 * d - 6 * n) * 2
        + np.maximum(0, 20 * ar - 2 * n) * 15
        + np.maximum(0, 17 * 2 * n - 20 * m) * 15
    )
    ok = loss == 0
    near = loss == loss.min()
    # Minimize total constraint excess, then maximize label accuracy, then minimize L1.
    near &= acc == acc[near].max()
    dist = np.abs(w[:, None]) + np.abs(r[None, :])
    h, k = np.unravel_index(np.where(near, dist, np.inf).argmin(), shape)
    orig = [float(w[h]), float(r[k])]
    choice = center(w, r, near)

    def measure(cut):
        acts = [D.choose(t, cut) for t in zz]
        result = [
            sum(v)
            for v in zip(
                *(effect(t, o, y) for t, o, y in zip(rows, ops, acts, strict=True)),
                strict=True,
            )
        ]
        return dict(cut=cut, counts=result[:6], labels=result[9])

    points = dict(
        original=measure(orig),
        margin=measure(choice["cut"]),
        argmax=measure([0.0, 0.0]),
    )
    for name in ["original", "margin"]:
        entry = points[name]
        need(
            entry["labels"] == int(acc[h, k])
            and all(D.gates(entry["counts"], n)) == bool(ok.any()),
            "plateau",
        )
        need(
            near[
                np.searchsorted(w, entry["cut"][0]), np.searchsorted(r, entry["cut"][1])
            ],
            "cut outside optimum",
        )
    return dict(
        grid=list(shape),
        feasible=int(ok.sum()),
        optimal=int(near.sum()),
        deficit=int(loss.min()),
        center=choice,
        points=points,
    )


def validate(s, tape):
    result = {}
    for name in HEADS:
        rows, ops, _, zz = probes(s, 1, tape, name)
        result[name] = exact_search(rows, ops, zz)
    return dict(
        contexts=contexts(s, 1, tape)[0],
        heads=result,
        tape_sha=sha(ROOT / tape_name(s, 1)),
    )


def locks(stats, val):
    entries = {}
    for i, a in enumerate(ARMS):
        name = MODEL[i]
        cut = (
            None
            if i == 6
            else val["heads"][name]["points"]["original" if i == 0 else "margin"]["cut"]
        )
        entries[a] = dict(
            head=name,
            model_sha=stats["models"][name]["final"] if i != 6 else pin(GOLD),
            cut=cut,
            cut_sha=pin(cut),
            feasible=(i == 6 or val["heads"][name]["feasible"] > 0),
        )
    return entries


def gate(i, state, raw):
    if raw == 1 and i in (4, 5) and state == 0:
        return 3
    return raw


def execute(i, state, gated):
    return 3 if i == 5 and state == 2 and gated == 1 else gated


def controlled(s, p, tape, i, cut):
    rows, ops, states, zz = probes(s, p, tape, MODEL[i])
    results = []
    for t, o, l, z in zip(rows, ops, states, zz, strict=True):
        c = t["cls"]
        raw = D.choose(z, cut) if i != 6 else GOLD[c]
        gated = gate(i, l, raw)
        action = execute(i, l, gated)
        e = effect(t, o, action)
        e[5] = int(c == 0 and raw == 1)
        e[9] = int(raw == GOLD[c])
        e[11] = int(c == 2 and not t["live"] and raw == 1)
        results.append(e + [int(gated != raw), int(action != gated)])
    return [sum(v) for v in zip(*results, strict=True)]


def trace(seq, values, i, cut, annot=None):
    ledger = Ledger()
    answer = ""
    events = []
    for t, (_, op, sc) in zip(seq, values, strict=True):
        if not op[0]:
            continue
        if not op[2]:
            _, answer = D.apply(ledger, op, 3)
            continue
        l = D.state(ledger, op)
        raw = annot.get(t, 3) if i == 6 else D.choose(sc[MODEL[i]][l], cut)
        gated = gate(i, l, raw)
        act = execute(i, l, gated)
        code, _ = D.apply(ledger, op, act)
        events.append([t, l, raw, gated, act, code])
        answer = ""
    return ledger, answer, events


def replay(c, seq, values, i, cut):
    ann = {t: GOLD[k] for t, k, _ in c["rows"]} if i == 6 else None
    l, ans, events = trace(seq, values, i, cut, ann)
    op = values[-1][1]
    first = next(
        (j + 1 for j, (x, r, y) in enumerate(c["path"]) if l.query(x, [r]) != y), 0
    )
    return dict(
        hit=int(bool(op[0]) and not op[2] and ans == c["target"]),
        answer=ans,
        first=first,
        query_ok=bool(not op[2] and op[:2] == c["query"]),
        ledger=pin(l.packed().hex()),
        events=events,
    )


def test(s, p, tape, locked, checks):
    prefix, seqs = contexts(s, p, tape)
    cs = cases(s, p)
    out = {}
    for i, a in enumerate(ARMS):
        cut = locked[a]["cut"]
        counts = controlled(s, p, tape, i, cut)
        retrieval = [
            replay(c, seq, [tape[t] for t in seq], i, cut)
            for c, seq in zip(cs, seqs, strict=True)
        ]
        hops = [sum(v["hit"] for v in retrieval[j::4]) for j in range(4)]
        out[a] = dict(
            cut=cut,
            counts=counts,
            correct=sum(hops),
            hops=hops,
            validation=locked[a]["feasible"],
        )
        archive(f"paths_{key(s, p)}_{a}.json.gz", retrieval)
    for a, v in out.items():
        v["G"] = D.gates(v["counts"][:6], 72) + [
            D.g5(v["correct"], out["0a"]["correct"], out["4"]["correct"], v["hops"]),
            all(checks.values()),
        ]
    return dict(
        arms=out,
        contexts=prefix,
        streams=pin(seqs),
        tape_sha=sha(ROOT / tape_name(s, p)),
    )


def decision(results):
    need(set(results) == {key(s, p) for p in (2, 3) for s in SEEDS}, "dual holdout")
    passed = [
        ARMS[i]
        for i in PRIORITY
        if all(
            v["arms"][ARMS[i]]["validation"] and all(v["arms"][ARMS[i]]["G"])
            for v in results.values()
        )
    ]
    next_arms = passed[:1]
    if next_arms and next_arms[0].startswith("3R") and "0b" in passed:
        next_arms.append("0b")
    return dict(
        verdict="SHORT_GATE_PASS" if passed else "SHORT_GATE_INFEASIBLE",
        qualifying=passed,
        stage2=next_arms,
        batteries=results,
    )
