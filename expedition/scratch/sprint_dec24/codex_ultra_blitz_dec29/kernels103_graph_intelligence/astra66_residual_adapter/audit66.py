"""CPU audit. Independent grid, ledger, and decision implementations. No import of the GPU worker or evaluator."""

import ast, math, struct, hashlib, bisect, itertools
import numpy as np
from design66 import *
from collections import Counter


def same(actual, expected, why):
    need(actual == expected, why)


def schema(item, t):
    n, (x, r, y, pr), z = item
    words = re.findall("[A-Za-z]+", t)
    need(
        type(n) is int and 0 < n <= 256 and math.isfinite(pr) and pr >= 0, "span limits"
    )
    need(all(not v or v in words for v in (x, y)), "source binding")
    need(
        (not x and not y and not r)
        or (bool(x) and (len(r) == 1 if y else 1 <= len(r) <= 4)),
        "pointer shape",
    )
    need(all(v in range(3) for v in r), "invalid relation")
    need(
        set(z) == set(HEADS)
        and all(
            len(block) == 3
            and all(
                len(logits) == 4 and all(map(math.isfinite, logits)) for logits in block
            )
            for block in z.values()
        ),
        "score shape",
    )
    for name in ("probe", "noledger"):
        a, b, c = z[name]
        need(a == b == c, "ledger dependence")


def crossing(rows):
    need(len(rows) == 1008, "matched sample size")
    need(
        Counter(r["length"] for r in rows) == dict.fromkeys(LENS, 336), "length balance"
    )
    for i, row in enumerate(rows):
        g, k = divmod(i, 14)
        c, live = divmod(k, 2)
        x, r, y = row["gold"]
        need([row["group"], row["cls"], row["live"]] == [g, c, live], "matched state")
        need(
            row["gold"] == rows[g * 14]["gold"] and row["text"] == rows[i ^ 1]["text"],
            "paired interventions",
        )
        u, h, v = row["prior"]
        need(
            (x == u) == bool(live)
            and r == h
            and (c != 1 or v != y)
            and (c != 2 or v == y),
            "controlled ledger",
        )


def point(prior, op):
    x, r, y, _ = op
    return 0 if not y or not x or [x, r[0]] != prior[:2] else 1 if y == prior[2] else 2


def label(z, cut):
    w, r, j, b = z
    return (
        (2 if j >= b else 3) if max(w, r) - max(j, b) < cut[0] else int(w - r < cut[1])
    )


def actions(i, l, act):
    mask = 3 if i in (4, 5) and l == 0 and act == 1 else act
    return mask, (3 if i == 5 and mask == 1 and l == 2 else mask)


def observe(row, op, i, z, cut):
    c, live = row["cls"], row["live"]
    l = point(row["prior"], op)
    raw = GOLD[c] if i == 6 else label(z, cut)
    mask, action = actions(i, l, raw)
    x, rs, y, _ = op
    valid = bool(x and y)
    exact = valid and [x, rs[0], y] == row["gold"]
    committed = valid and action == 0
    deleted = bool(l and action == 1)
    hit = deleted and live and c == 2
    good = committed and exact
    counts = [
        good and c == 0,
        committed and c >= 3,
        deleted and not hit,
        good and c == 1 and live,
        hit,
        c == 0 and raw == 1,
        committed,
        deleted,
        good,
        raw == GOLD[c],
        good and c == 1 and not live,
        c == 2 and not live and raw == 1,
        raw != mask,
        mask != action,
    ]
    return l, raw, mask, action, exact, list(map(int, counts))


def values(rows, tape, head):
    arr = []
    for row in rows:
        _, op, sc = tape[row["text"]]
        arr.append((op, sc[head][point(row["prior"], op)] if head != "gold" else None))
    return arr


def verify_center(best, x, y):
    # Check the observed optima are unions of disjoint rectangles with a common
    # direction span before using the independent midpoint shortcut.
    a, d = np.where(best)
    rows = np.unique(a)
    left, right = int(d.min()), int(d.max())
    need(
        min(rows) > 0 and left > 0 and len(rows) * (right - left + 1) == len(a),
        "rectangular components",
    )
    witnesses = []
    for block in np.split(rows, np.flatnonzero(np.diff(rows) != 1) + 1):
        l, h, r, s = map(float, (x[block[0] - 1], x[block[-1]], y[left - 1], y[right]))
        u, v = (l + h) / 2, (r + s) / 2
        need(l < u < h and r < v < s, "strict interior")
        witnesses.append(
            dict(
                cut=[u, v],
                band=[l, h, r, s],
                margins=[min(h - u, u - l), min(s - v, v - r)],
            )
        )
    return min(
        witnesses,
        key=lambda c: (
            -min(c["margins"]),
            -sum(c["margins"]),
            sum(map(abs, c["cut"])),
            c["cut"],
        ),
    )


def independent_sweep(rows, data):
    # Descending activity sweep accumulates row contributions across all direction thresholds.
    m = []
    for t, (op, z) in zip(rows, data, strict=True):
        x, rs, y, _ = op
        c, k = t["cls"], t["live"]
        valid = bool(x and y)
        good = valid and [x, rs[0], y] == t["gold"]
        existing = bool(point(t["prior"], op))
        revoked = existing and c == 2 and k
        m.append(
            [
                c == 0 and good,
                c >= 3 and valid,
                existing and not revoked,
                c == 1 and k and good,
                revoked,
                c == 0,
                GOLD[c] == 0,
                GOLD[c] == 1,
                GOLD[c] == (2 if z[2] >= z[3] else 3),
            ]
        )
    u = np.array([max(z[:2]) - max(z[2:]) for o, z in data])
    v = np.array([z[0] - z[1] for o, z in data])

    def axis(vals):
        return np.unique(np.r_[0.0, vals, np.nextafter(max(vals), math.inf)])

    x, y = axis(u), axis(v)
    order = np.argsort(-u)
    m = np.asarray(m, dtype=np.int16)[order]
    n = np.searchsorted(-u[order], -x, "right")
    write = (v[order, None] >= y).astype(np.int16)

    def acc(col, choice):
        cum = np.cumsum(m[:, col, None] * choice, axis=0, dtype=np.int16)
        return np.vstack((np.zeros_like(cum[0]), cum))[n].astype(np.int32)

    cur, fa, fd, upd, rev, ar = [
        acc(i, write if i in (0, 1, 3) else 1 - write) for i in range(6)
    ]
    corr = acc(6, write) + acc(7, 1 - write) + int(m[:, 8].sum()) - acc(8, 1)
    debt = sum(
        np.maximum(0, t)
        for t in (
            38880 - 300 * cur,
            75 * fa - 864,
            100 * fd - 864,
            300 * ar - 2160,
            36720 - 600 * np.minimum(upd, rev),
        )
    )
    choose = debt == debt.min()
    choose &= corr == corr[choose].max()
    ctr = verify_center(choose, x, y)
    i, j = min(
        zip(*np.where(choose), strict=True),
        key=lambda ij: abs(x[ij[0]]) + abs(y[ij[1]]),
    )

    def report(cut):
        k, l = np.searchsorted(x, cut[0]), np.searchsorted(y, cut[1])
        return dict(
            cut=cut,
            counts=[int(g[k, l]) for g in (cur, fa, fd, upd, rev, ar)],
            labels=int(corr[k, l]),
        )

    return dict(
        grid=list(debt.shape),
        feasible=int((debt == 0).sum()),
        optimal=int(choose.sum()),
        deficit=int(debt.min()),
        center=ctr,
        points=dict(
            original=report([float(x[i]), float(y[j])]),
            margin=report(ctr["cut"]),
            argmax=report([0.0, 0.0]),
        ),
    )


def lookup(slots, x, rels):
    for r in rels:
        if (x, r) not in slots:
            return ""
        x = slots[x, r][0]
    return x


def packed(slots):
    data = bytearray(640)
    for rank, ((x, r), (y, s, _, j)) in enumerate(
        sorted(slots.items(), key=lambda pair: pair[1][2])
    ):
        struct.pack_into("<7sB", data, j * 8, x.encode(), r + 1)
        struct.pack_into("<7sB", data, j * 8 + 256, y.encode(), rank)
        struct.pack_into("<f", data, j * 4 + 512, s)
    return pin(data.hex())


def path(c, seq, tape, i, cut):
    slots = {}
    ann = {t: GOLD[cls] for t, cls, _ in c["rows"]} if i == 6 else {}
    events = []
    answer = ""
    for step, t in enumerate(seq):
        _, (x, rs, y, pr), sc = tape[t]
        if not x:
            continue
        if not y:
            answer = lookup(slots, x, rs)
            continue
        answer = ""
        k = x, rs[0]
        old = slots.get(k)
        l = 0 if old is None else 1 + int(y != old[0])
        raw = ann.get(t, 3) if i == 6 else label(sc[MODEL[i]][l], cut)
        mask, act = actions(i, l, raw)
        if act == 0:
            code = (
                old[-1]
                if old
                else min(set(range(32)) - {v[-1] for v in slots.values()})
            )
            slots[k] = (y, pr, step, code)
        elif act == 1:
            code = -6 - slots.pop(k)[-1] if old else -5
        else:
            code = -4
        events.append([t, l, raw, mask, act, code])
    q = tape[seq[-1]][1]
    broken = [
        j for j, (x, r, y) in enumerate(c["path"], 1) if lookup(slots, x, [r]) != y
    ]
    return dict(
        hit=int(bool(q[0]) and not q[2] and answer == c["target"]),
        answer=answer,
        query_ok=not q[2] and q[:2] == c["query"],
        first=broken[0] if broken else 0,
        ledger=packed(slots),
        events=events,
    )


def gates(counts, hops, base, ceiling, g6):
    cur, fa, fd, upd, rev, ar = counts[:6]
    return [
        cur >= 130,
        fa <= 11,
        fd <= 8 and ar <= 7,
        min(upd, rev) >= 62,
        sum(hops) > base and 5 * sum(hops) >= 4 * ceiling and min(hops[1:]) > 0,
        g6,
    ]


def verdict_ok(v):
    bs = v["batteries"]
    same(set(bs), {key(s, p) for s in SEEDS for p in (2, 3)}, "both batteries")
    for rec in bs.values():
        arms = rec["arms"]
        same(set(arms), set(ARMS), "all arms")
        for arm, d in arms.items():
            need(
                len(d["hops"]) == 4
                and all(0 <= a <= 18 for a in d["hops"])
                and d["correct"] == sum(d["hops"]),
                "query total",
            )
            same(
                d["G"],
                gates(
                    d["counts"],
                    d["hops"],
                    arms["0a"]["correct"],
                    arms["4"]["correct"],
                    True,
                ),
                "G1 to G6",
            )
    order = ["3R_Full_ObjGuard", "3R_Full", "3R_NoLedger", "0b", "3a_ref"]
    qualified = [
        a
        for a in order
        if all(
            x["arms"][a]["validation"] and all(x["arms"][a]["G"]) for x in bs.values()
        )
    ]
    same(v["qualifying"], qualified, "pass set")
    chosen = qualified[:1]
    if chosen and chosen[0].startswith("3R") and "0b" in qualified:
        chosen += ["0b"]
    same(v["stage2"], chosen, "escalation set")
    same(
        v["verdict"],
        "SHORT_GATE_PASS" if chosen else "SHORT_GATE_INFEASIBLE",
        "final verdict",
    )


def control_check(s, p, tape, data, checks):
    rows = pairs(s, p)[::2]
    expected = [tape[r["text"]] for r in rows[:84]]
    same(data["prefix"], [expected, expected], "prefix interventions")
    alias, changed = renamed(s, p)
    vals = data["changes"]
    need(
        len(vals) == 504 and len(alias) == 144 and len(set(alias.values())) == 144,
        "scramble coverage",
    )
    correct = valid = 0
    for r, t, v in zip(rows, changed, vals, strict=True):
        schema(v, t)
        x, h, y = r["gold"]
        need(t != r["text"] and x not in t and y not in t, "unchanged alias")
        correct += v[1][:3] == [alias[x], [h], alias[y]]
        valid += bool(v[1][2])
    need(correct > 0, "empty binding")
    same(
        checks,
        dict(prefix=True, provenance=True, noledger=True, null=True, frozen=True),
        "G6 controls",
    )
    null = [
        observe(r, tape[r["text"]][1], 0, [0, 0, 0, 1], [0, 0])[-1] for r in pairs(s, p)
    ]
    counts = list(map(sum, zip(*null, strict=True)))
    need(
        not any(counts[:6])
        and gates(counts, [0] * 4, 0, 72, True)
        == [False, True, True, False, False, True],
        "constant abstainer",
    )
    return dict(
        split=PARTS[p],
        seed=s,
        prefix=len(expected),
        bound=len(vals),
        valid=valid,
        exact=correct,
        noledger=len(tape) + len(vals),
        null_current=counts[0],
        null_retrieval=0,
    )


def check_lock(rec, s, entries, val):
    prior = load(PREV / "LOCK.json")["parameters"][str(s)]
    for k in ("training", "order", "unique"):
        same(rec[k], prior[k], "reference " + k)
    need(
        rec["training"] == pin(pairs(s, 0))
        and rec["unique"] == 1568
        and rec["steps"] == 384
        and rec["batch"] == 64,
        "training population",
    )
    ptr = rec["pointer"]
    ref = pin(load(SRC / f"raw/dev{s}.json")["ptr"])
    need(
        ptr["operands"] == ptr["identical"] == 384
        and ptr["reference"] == ptr["replay"] == ref,
        "archived operands",
    )
    need(re.fullmatch("[0-9a-f]{64}", ptr["sha256"]), "pointer hash")
    models = rec["models"]
    same(set(models), set(HEADS), "head population")
    for name, n in zip(HEADS, (13831, 124618, 106919, 106919), strict=True):
        t = models[name]
        need(
            t["parameters"] == n
            and 0 < t["last_loss"] < 10
            and t["initial"] != t["final"]
            and all(re.fullmatch("[0-9a-f]{64}", t[h]) for h in ("initial", "final")),
            "model fit",
        )
        if name in ("probe", "scope"):
            old = prior["models"][0 if name == "probe" else 3]
            for h in ("initial", "final"):
                same(t[h], old[h], "reference " + name)
        else:
            need(
                t["initial"] == models["full"]["initial"]
                and t["identical_at_step_zero"] == 3136
                and t["base_initial"] == models["probe"]["initial"],
                "residual initialization",
            )
            need(
                t["res_norm"] > 0
                and (t["bias_norm"] == 0) == (name == "noledger")
                and len(t["mix"]) == 3
                and min(t["mix"]) > 0
                and abs(sum(t["mix"]) - 1) < 1e-6,
                "residual learning",
            )
    need(models["full"]["final"] != models["noledger"]["final"], "identical ablation")
    same(set(entries), set(ARMS), "deployments")
    for j, a in enumerate(ARMS):
        name = MODEL[j]
        cut = (
            val["heads"][name]["points"]["original" if j == 0 else "margin"]["cut"]
            if j < 6
            else None
        )
        same(
            entries[a],
            dict(
                cut=cut,
                cut_sha=pin(cut),
                feasible=j == 6 or val["heads"][name]["feasible"] > 0,
                head=name,
                model_sha=models[name]["final"] if j < 6 else pin(GOLD),
            ),
            "deployment " + a,
        )
    same(entries["0a"]["cut"], [0.0, 0.0], "original zero")


def check_chronology(pr, lock, opening, worker):
    need(
        pr["registered_ns"]
        < worker["start_ns"]
        < lock["locked_ns"]
        < opening["opened_ns"]
        < worker["end_ns"],
        "chronology",
    )
    same(opening["batteries"], ["T1", "T2"], "dual opening")
    same(opening["lock"], sha(ROOT / "LOCK.json"), "lock seal")
    same(lock["validation"], sha(ROOT / "VALIDATION.json"), "validation seal")
    need(
        lock["registered"]
        == worker["registered"]
        == sha(ROOT / "PREREGISTRATION.json"),
        "registration seal",
    )
    need(
        lock["encoder"]
        == worker["encoder_open"]
        == worker["encoder_close"]
        == load(SRC / "MODELS.json")["models"]["instruct"]["fingerprint"],
        "encoder freeze",
    )


def cleanup(g):
    need(
        g["success"]
        and g["guard"]
        and g["offline"]
        and g["frozen"]
        and "RTX 3080" in g["device"],
        "guard",
    )
    need(
        g["exit_code"]
        == g["allocated_bytes"]
        == g["reserved_bytes"]
        == g["initial_bytes"]
        == g["WEIGHTS"]
        == 0
        and 0 <= g["post_mib"] < 50
        and g["end_ns"] < g["post_ns"],
        "cleanup",
    )


def source_contract(text):
    tree = ast.parse(text)
    funcs = {n.name: n for n in ast.walk(tree) if isinstance(n, ast.FunctionDef)}
    for name, expected in [
        ("infer", "enc ptr nets ss"),
        ("features", "enc ptr data"),
        ("forward", "self data live"),
    ]:
        fn = funcs[name]
        same([a.arg for a in fn.args.args], expected.split(), "inference inputs")
        need(
            not {n.id for n in ast.walk(fn) if isinstance(n, ast.Name)}.intersection(
                "GOLD labels GOLDEN prior alias gold rows names pairs case targets load open".split()
            ),
            "inference leakage",
        )
    flat = "".join(text.split())
    for pattern in [
        "nn.init.zeros_(self.out_res.weight)",
        "nn.init.zeros_(self.out_res.bias)",
        "nn.init.zeros_(self.bias.weight)",
        "liveifself.conditionelsetorch.zeros_like(live)",
        "nn.MultiheadAttention(48,4,dropout=0.35,batch_first=True)",
        "key_padding_mask=~word",
        "returnbase+delta,base",
        "net.base(*data0[:2])",
        "torch.nn.utils.clip_grad_norm_(net.parameters(),1.0)",
        "weight_decay=0.01",
        "base.adapt(*data[:2])",
        "F.cross_entropy(z,labels[b])",
    ]:
        need(pattern in flat, "model contract " + pattern)


def verify_tape(s, p, tape):
    ss = texts(s, p)
    same(list(tape), ss, "raw text order")
    encoded = tokenizer().encode_batch(ss, add_special_tokens=False)
    for t, enc in zip(ss, encoded, strict=True):
        schema(tape[t], t)
        same(tape[t][0], len(enc.ids), "BPE")
        need(t[-1] in ".!?" and not re.search("[.!?\n]", t[:-1]), "clause reset")
    if p in (1, 2):
        ref = restore(PREV / f"{'validation' if p == 1 else 'test'}_{s}.json.gz")
        same(list(tape), list(ref), "archived fixtures")
        for t, (n, op, z) in tape.items():
            item = ref[t]
            need(
                [n, op] == item[:2]
                and z["probe"] == item[2]["0"]
                and z["scope"] == item[2]["3"],
                "archived predictions " + t,
            )
    return len(ss)
