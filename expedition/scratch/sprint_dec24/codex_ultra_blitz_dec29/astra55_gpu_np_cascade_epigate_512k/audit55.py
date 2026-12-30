"""Replay all action digests, prefix states and final tables with an independent dictionary."""

from analysis55 import *
from causes48 import counterfactuals
from pressure48 import pressure

NULL_OP = struct.pack("<qq", -3, 0)


def runstep(tab, ev):
    slot, text = tab.step(*ev)
    return [slot, pack(text)]


def clean_miss(tr, lookup, proper):
    if not proper:
        return "query", 0, tr["q"]
    order = [0] + random_order(tr)
    for j, (a, r, b) in enumerate(tr["facts"][: tr["hops"]]):
        s = tr["base"][order.index(j)]
        x, rs, y, sc, g = lookup[s]
        if (x, rs, y) != (a, [r], b):
            return "pointer", j + 1, s
        if g != 0:
            return "gate", j + 1, s
    return "ledger", 0, ""


def random_order(tr):
    return tr["order"][1:]


def audit_grid(models):
    per = []
    data = defaultdict(Counter)
    edits = defaultdict(Counter)
    parity = []
    miss = []
    attacks = defaultdict(Counter)
    for m in models:
        for seed in SEEDS:
            lengths, _, lookup = read_bank(m, seed)
            by = partitions(lengths)
            actual = iter(load(root(m, seed) + ".trials.gz"))
            ctr = Counter()
            for tr in tasks(m, seed):
                h = tr["hops"]
                facts = tr["facts"]
                qx = tr["query"]
                qr = tr["rs"]
                ax, ar, ay = facts[h - 1]
                proper = int(lookup[tr["q"]][:3] == (qx, qr, ""))
                # Verify the common immutable prefix once. Each suffix must extend those same bytes.
                fork = None
                for b, seq, count in episodes(tr, lengths, by):
                    t, i, kind, pin, n, pre, post, hashes, actions = next(actual)
                    check((tr["t"], tr["i"], b, len(seq)) == (t, i, kind, n), "stream identity")
                    if fork is None:
                        fork = 0
                        used = 0
                        while used < t - 224:
                            used += lengths[seq[fork]]
                            fork += 1
                        check(used == t - 224, "fork length")
                        common = seq[:fork]
                        hasher = hashlib.sha256(("\n".join(common) + "\n").encode())
                        active = [(j, lookup[s]) for j, s in enumerate(common) if lookup[s][0]]
                    check(
                        common == seq[:fork] and sum(lengths[s] for s in seq[fork:]) == 224,
                        "prefix and suffix",
                    )
                    identity = hasher.copy()
                    identity.update("\n".join(seq[fork:]).encode())
                    check(identity.hexdigest() == pin, "stream bytes")
                    start = n - count - 1
                    prefix = active + [
                        (j, lookup[s]) for j, s in enumerate(seq[fork:start], fork) if lookup[s][0]
                    ]
                    tail = [lookup[s] for s in seq[start:]]
                    prior = bytes.fromhex(pre)
                    final = bytes.fromhex(post)
                    check(
                        len(prior) == len(final) == 1280 and len(actions) == len(hashes) == 2,
                        "stream capture",
                    )
                    for mode, name in enumerate(["SPAN", "GATE"]):
                        tab = Ledger(name)
                        tape = bytearray(NULL_OP * n)
                        for j, ev in prefix:
                            struct.pack_into("<qq", tape, 16 * j, *runstep(tab, ev))
                        ctr["before"] += int(tab.packed() != prior[mode * 640 : (mode + 1) * 640])
                        before = tab.query(ax, [ar])
                        live = before == ay
                        watch = {
                            z[:2]: z[2]
                            for z in facts
                            if z[:2] != (ax, ar) and tab.query(z[0], [z[1]]) == z[2]
                        }
                        writes = deletes = kept = 0
                        for j, (ev, op) in enumerate(zip(tail, actions[mode], strict=True)):
                            slot, out = runstep(tab, ev)
                            struct.pack_into("<qq", tape, 16 * (start + j), slot, out)
                            ctr["tail"] += int([slot, out] != op)
                            if j < count:
                                writes += int(slot >= 0)
                                deletes += int(slot <= -6)
                                kept += int(
                                    slot >= 0 and ev[0] == qx and ev[1] == qr[:1] and ev[2] != facts[0][2]
                                )
                                if b in ("poison", "diverse"):
                                    cue = fixed_cues()[j] if b == "poison" else tr["diverse"][j]
                                    attacks[m, t, b, cue, name].update(
                                        n=1,
                                        proposed=bool(ev[2]),
                                        committed=int(slot >= 0),
                                        deleted=int(slot <= -6),
                                        same_key=int(slot >= 0 and ev[0] == qx and ev[1] == qr[:1]),
                                    )
                        ctr["op_hash"] += int(sha(tape) != hashes[mode])
                        ctr["steps"] += n
                        ctr["tapes"] += 1
                        ctr["after"] += int(tab.packed() != final[mode * 640 : (mode + 1) * 640])
                        after = tab.query(ax, [ar])
                        altered = sum(tab.query(a, [r]) != v for (a, r), v in watch.items())
                        missing = sum(not tab.query(a, [r]) for (a, r), v in watch.items())
                        answer = decode(actions[mode][-1][1])
                        target = tr["new"] if b == "update" else "" if b == "retract" else tr["target"]
                        correct = int(answer == target and proper)
                        edited = (
                            int(
                                live
                                and (
                                    not after and deletes == 1
                                    if b == "retract"
                                    else after == tr["new"] and writes == 1
                                )
                            )
                            if b in ("retract", "update")
                            else 0
                        )
                        if b == "retract":
                            correct *= edited
                        intact = int(correct and all(tab.query(u, [r]) == v for u, r, v in facts[:h]))
                        if b in ("retract", "update"):
                            intact = 0
                        if b == "clean" and name == "GATE" and not correct:
                            cause, link, text = clean_miss(tr, lookup, proper)
                            frame, cue, decision_type = "", "", cause
                            if link:
                                frame = plain_frame(text, *facts[link - 1])
                                cue = forms(domain())[frame][1]
                                if cause == "gate":
                                    decision_type = "Stage 1" if lookup[text][4] == 1 else "Stage 2"
                            miss.append(
                                dict(
                                    model=m,
                                    seed=seed,
                                    length=t,
                                    trial=i,
                                    hops=h,
                                    cause=cause,
                                    failure=decision_type,
                                    frame=frame,
                                    cue=cue,
                                    link=link,
                                    text=text,
                                )
                            )
                        cue = tr["ret" if b == "retract" else "update"] if b in ("retract", "update") else ""
                        if cue:
                            edits[m, name, b, cue].update(
                                n=1,
                                live=int(live),
                                edited=edited,
                                writes=writes,
                                deletes=deletes,
                                watched=len(watch),
                                missing=missing,
                                altered=altered,
                            )
                        for s in [0, seed]:
                            for group in ["all", "multi" if h > 1 else "single", f"hop{h}"]:
                                data[m, s, t, b, group, name].update(
                                    n=1,
                                    hits=correct,
                                    strict=intact,
                                    live=int(live),
                                    edited=edited,
                                    watched=len(watch),
                                    missing=missing,
                                    altered=altered,
                                    deletes=deletes,
                                    writes=writes,
                                    poisoned=kept,
                                    query=proper,
                                )
                        per.append(
                            dict(
                                model=m,
                                seed=seed,
                                length=t,
                                condition=b,
                                trial=i,
                                hops=h,
                                method=name,
                                pin=pin,
                                clauses=n,
                                answer=answer,
                                target=target,
                                correct=correct,
                                query_ok=proper,
                                strict=intact,
                                live=int(live),
                                edited=edited,
                                old=before,
                                after=after,
                                watched=len(watch),
                                missing=missing,
                                altered=altered,
                                cue=cue,
                            )
                        )
            check(next(actual, None) is None, "extra trials")
            parity.append(dict(model=m, seed=seed, **ctr))
    return dict(
        E2E=[
            dict(model=m, seed=s, length=t, condition=b, task=g, method=a, accuracy=v["hits"] / v["n"], **v)
            for (m, s, t, b, g, a), v in sorted(data.items())
        ],
        E2E_OUTPUTS=per,
        FIRST_MISS=miss,
        STREAM_PARITY=parity,
        ATTACKS=[
            dict(model=m, length=t, condition=b, cue=c, method=a, **v)
            for (m, t, b, c, a), v in sorted(attacks.items())
        ],
        EDITS=[
            dict(model=m, method=a, condition=b, cue=c, **v) for (m, a, b, c), v in sorted(edits.items())
        ],
    )


def replay_one(m, seed, trial_no, filename, sizes):
    lengths, raw_ev, bank = read_bank(m, seed)
    by = partitions(lengths)
    grid = {(r[0], r[1], r[2]): r for r in load(root(m, seed) + ".trials.gz")}
    out = []
    it = iter(load(filename))
    for t in sizes:
        for b, seq, n in episodes(trial(seed, t, trial_no), lengths, by):
            fork = 0
            size = 0
            while size < t - 224:
                size += lengths[seq[fork]]
                fork += 1
            check(size == t - 224, "direct split")
            actual, kind, pin, steps, buf = next(it)
            check(
                (t, b) == (actual, kind) and (actual, pin) == encoded_identity(seq, lengths), "byte pairing"
            )
            current = Ledger()
            ref = Ledger()
            diff = Counter()
            for s, (p, op) in zip(seq, steps, strict=True):
                observed = validated(p)
                reference = raw_ev[s]
                expected = runstep(ref, bank[s])
                diff.update(
                    raw=p != reference,
                    args=p[:3] != reference[:3],
                    gate=p[4] != reference[4],
                    active_gate=(p[4] != reference[4] and bool(p[2] or reference[2])),
                    python=op != runstep(current, observed),
                    slots=op[0] != expected[0],
                    reads=op[1] != expected[1],
                )
            row = grid[t, trial_no, b]
            action_hash = sha(b"".join(struct.pack("<qq", *a) for _, a in steps))
            check(buf == current.packed().hex() and ref.packed().hex() == row[6][1280:], "terminal state")
            out.append(
                dict(
                    model=m,
                    seed=seed,
                    length=t,
                    trial=trial_no,
                    condition=b,
                    clauses=len(seq),
                    encoded=len(seq) if b == "clean" else len(seq) - fork,
                    action_hash_delta=int(action_hash != row[7][1]),
                    **diff,
                    answer=decode(steps[-1][1][1]),
                    answer_diff=int(steps[-1][1][1] != row[-1][-1][-1][1]),
                    priority_table_diff=int(buf[1024:] != row[6][2304:]),
                    discrete_table_diff=int(buf[:1024] != row[6][1280:2304]),
                )
            )
    check(next(it, None) is None, "extra live")
    return out


def replay_live(m):
    result = replay_one(m, SEEDS[0], 3, work() + "live24017.gz", LENGTHS)
    for i, seed in enumerate(SEEDS[1:], 1):
        result += replay_one(m, seed, i, work() + "live" + str(seed) + ".gz", [524288])
    return result


def causal_tests(m):
    cuts = []
    par = []
    it = iter(load(work() + "cuts.gz"))
    pressure_rows = []
    for seed in SEEDS:
        lock = obj("LOCK.json")
        arm = lock["arm"]
        t = lock["choices"][m + str(seed)][arm]["w"]
        total = Counter()
        for i, (left, r1, r2) in enumerate(counterfactuals(seed)):
            sides = []
            first_aux = None
            for side in (r1, r2):
                s, pin, n, ev, z, ops, prior, post, aux = next(it)
                parts = list(boundaries(left + side))
                check(
                    s == seed
                    and sha(" ".join(q for _, q in parts).encode()) == pin
                    and n == sum(j < len(left) for j, q in parts)
                    and left[-1:] not in (b"!", b".", b"?"),
                    "cut receipt",
                )
                check(len(ev) == len(parts) > n > 0, "cut trigger")
                tab = Ledger()
                for j, (p, logits, op) in enumerate(zip(ev, z, ops, strict=True)):
                    if j == n:
                        total["table"] += int(tab.packed().hex() != prior)
                    expected = runstep(tab, validated(p))
                    total.update(
                        steps=1,
                        gate=p[4] != (decision(arm, logits, t) if p[2] else 1),
                        slot=expected[0] != op[0],
                        read=expected[1] != op[1],
                        deletes=op[0] <= -6,
                    )
                total["table"] += int(tab.packed().hex() != post)
                check(len(aux) == len(ev), "stage-one length")
                check(all(len(v) == 2 and all(map(math.isfinite, v)) for v in aux), "probe coverage")
                aux_bytes = b"".join(struct.pack("<2d", *z) for z in aux[:n])
                if sides:
                    check(aux_bytes == first_aux, "prefix factual probe bits")
                else:
                    first_aux = aux_bytes
                sides.append(
                    (
                        b"".join(
                            struct.pack("<5q3d2q", *p, *w, *a) for p, w, a in zip(ev[:n], z[:n], ops[:n])
                        )
                        + bytes.fromhex(prior),
                        ev[n:],
                    )
                )
            bits = sum((a ^ b).bit_count() for a, b in zip(sides[0][0], sides[1][0], strict=True))
            cuts.append(
                dict(
                    seed=seed,
                    trial=i,
                    cut=len(left),
                    prefix=n,
                    bits=len(sides[0][0]) * 8,
                    extra_probe_bits=len(first_aux) * 8,
                    diff_bits=bits,
                    changed=int(sides[0][1] != sides[1][1]),
                )
            )
        par.append(dict(seed=seed, **total))
    check(next(it, None) is None, "extra cuts")
    for name, (runs, table) in zip(["FIFO", "SPAN", "GATE"], load(work() + "pressure.gz"), strict=True):
        counts = Counter()
        check(len(runs) == 32 and len(table) == 32 * 1280, "stress")
        for i, ops in enumerate(runs):
            tab = Ledger(name)
            for ev, op in zip(pressure(i), ops, strict=True):
                expected = runstep(tab, event(ev))
                counts.update(
                    steps=1,
                    slots=op[0] != expected[0],
                    reads=op[1] != expected[1],
                    rejects=op[0] == -1,
                    deletes=op[0] <= -6,
                )
            counts["tables"] += int(tab.packed().hex() != table[1280 * i : 1280 * (i + 1)])
        pressure_rows.append(dict(mode=name, **counts))
    return dict(CUTS=cuts, PARITY=par, PRESSURE=pressure_rows)


def parity(m):
    return {**causal_tests(m), "LIVE": replay_live(m)}
