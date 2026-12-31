"""Render and check the observations with the independent CPU evaluator."""

import csv, io, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit67 import *
from calls67 import AuditCalls
from gaps67 import gaps, signal, retrieval_gaps, breakdown

STAT = [
    "current",
    "false_writes",
    "false_deletes",
    "live_updates",
    "live_revokes",
    "raw_current_retract",
    "writes",
    "deletes",
    "exact_writes",
    "labels",
    "fresh_updates",
    "raw_absent_revokes",
    "key_blocks",
    "object_blocks",
]


def mapped(nums):
    return dict(zip(STAT, nums, strict=True))


def csvdata(rows):
    out = io.StringIO()
    w = csv.DictWriter(out, fieldnames=list(rows[0]), lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
    return out.getvalue().encode()


def binding(op):
    return " ".join([op[0], "/".join(REL[j] for j in op[1]), op[2]]).strip()


def triple(f):
    return f"{f[0]} {REL[f[1]]} {f[2]}"


def failures(c, live, nums):
    a, f, d, u, r, ar = nums[:6]
    return [
        name
        for name, bad in [
            ("missed_current", c == 0 and not a),
            ("false_write", f),
            ("false_delete", d),
            ("current_to_retract", ar),
            ("missed_update", c == 1 and live and not u),
            ("missed_revocation", c == 2 and live and not r),
            ("wrong_label", not nums[9]),
        ]
        if bad
    ]


def grouped(rows, keys, fields):
    groups = defaultdict(Counter)
    for row in rows:
        g = groups[tuple(row[k] for k in keys)]
        g["n"] += 1
        for k in fields:
            g[k] += row[k]
    return [dict(zip(keys, k, strict=True)) | dict(v) for k, v in groups.items()]


def verify_validation(lock, val, ledger):
    fitted = {}
    ops = []
    for s in SEEDS:
        k = str(s)
        v = val[k]
        tape = restore(tape_name(s, 1))
        tr = restore(tape_name(s, 0))
        verify_tape(s, 0, tr)
        ledger.offline(0, s, tr)
        fitted[s] = refit(s, lock["parameters"][k], tr)
        verify_tape(s, 1, tape, fitted[s])
        ledger.offline(1, s, tape)
        same(v["tape_sha"], sha(ROOT / tape_name(s, 1)), "validation tape")
        same(v["contexts"], contexts(s, 1, tape)[0], "validation prefix")
        same(
            v["contexts"],
            load(PREV / "VALIDATION.json")[k]["contexts"],
            "historical prefix",
        )
        check_lock(lock["parameters"][k], s, lock["entries"][k], v)
        rows = pairs(s, 1)
        crossing(rows)
        for name in HEADS:
            target = v["heads"][name]
            res = independent_sweep(rows, values(rows, tape, name), name)
            same(target, res, "independent sweep " + k + " " + name)
        for i, arm in enumerate(ARMS[:-1]):
            name = MODEL[i]
            target = v["heads"][name]
            for tag in ("original", "conservative", "argmax"):
                x = target["points"][tag]
                ops.append(
                    dict(
                        split="validation",
                        seed=s,
                        arm=arm,
                        head=name,
                        rule="min_L1" if tag == "original" else tag,
                        deployed=int(tag == "original"),
                        activity=x["cut"][0],
                        direction=x["cut"][1],
                        cut_sha=pin(x["cut"]),
                        cells=math.prod(target["grid"]),
                        feasible=target["feasible"],
                        optimal=target["optimal"],
                        deficit=target["deficit"],
                        labels=x["labels"],
                        **dict(zip(STAT[:6], x["counts"], strict=True)),
                    )
                )
    return ops, fitted


def record_probes(s, p, tape, i, cut, raw, effects, examples):
    a = ARMS[i]
    rows = pairs(s, p)
    data = values(rows, tape, MODEL[i])
    counts = [0] * len(STAT)
    for idx, (r, (op, z)) in enumerate(zip(rows, data, strict=True)):
        st, y, m, b, correct, nums = observe(r, op, i, z, cut)
        c = r["cls"]
        counts = [v + n for v, n in zip(counts, nums, strict=True)]
        q = dict(
            split=PARTS[p],
            seed=s,
            arm=a,
            index=idx,
            length=r["length"],
            group=r["group"],
            cls=CLASSES[c],
            live=r["live"],
            state=("absent", "same", "conflict")[st],
            template=forms(p)[c][r["group"] % 6],
            tokens=tape[r["text"]][0],
            text=r["text"],
            prior=triple(r["prior"]),
            intended=triple(r["gold"]),
            proposed=binding(op),
            candidate=int(bool(op[2])),
            margin=D.bits(tape[r["text"]][2]["ptr"][4]),
            **{
                "q_" + axis: v
                for axis, v in zip(
                    AXES,
                    tape[r["text"]][2]["zero"][0] if op[2] else [""] * 4,
                    strict=True,
                )
            },
            exact=int(correct),
            gold=OPS[GOLD[c]],
            raw=OPS[y],
            key_gated=OPS[m],
            execution=OPS[b],
        )
        logits = dict(zip(OPS, z or [""] * 4, strict=True))
        logits.update(
            activity=max(z[:2]) - max(z[2:]) if z else "",
            direction=z[0] - z[1] if z else "",
            activity_cut=cut[0] if cut else "",
            direction_cut=cut[1] if cut else "",
        )
        raw.append(q | logits)
        after = "" if nums[7] else binding(op) if nums[6] else triple(r["prior"])
        effects.append(
            q
            | mapped(nums)
            | dict(
                after_proposed_key=after if st or nums[6] else "",
                prior_retained=int(not (st and (nums[7] or nums[6] and st == 2))),
            )
        )
        for kind in failures(c, r["live"], nums):
            sig = (p, s, i, kind, int(correct))
            rank = (q["tokens"], len(q["text"]), q["text"], r["live"], idx)
            if sig not in examples or rank < examples[sig][0]:
                examples[sig] = (rank, dict(failure=kind, **q, **logits))
    return counts


def replay_queries(s, p, tape, i, cut, seqs, queries, links):
    observations = restore(f"paths_{key(s, p)}_{ARMS[i]}.json.gz")
    hops = [0] * 4
    for ci, (c, seq, obs) in enumerate(
        zip(cases(s, p), seqs, observations, strict=True)
    ):
        check = path(c, seq, tape, i, cut)
        same(obs, check, "full event replay " + str((s, p, i, ci)))
        hops[c["h"] - 1] += obs["hit"]
        q = dict(
            split=PARTS[p],
            seed=s,
            arm=ARMS[i],
            case=ci,
            length=c["length"],
            condition=c["condition"],
            hop=c["h"],
        )
        events = {
            t: [st, raw, mask, act, code]
            for t, st, raw, mask, act, code in obs["events"]
        }
        root = "hit" if obs["hit"] else "query"
        for j, edge in enumerate(c["path"], 1):
            t = next(t for t, k, e in c["rows"] if e == edge and k in (0, 1))
            op = tape[t][1]
            exact = bool(op[2] and [op[0], op[1][0], op[2]] == edge)
            st, y, m, b, code = events.get(t, [None, None, None, None, None])
            reason = "retained"
            if obs["first"] == j:
                if not exact:
                    reason = "operand"
                elif code is None or code < 0:
                    reason = "blocked_" + (OPS[y] if y is not None else "operand")
                else:
                    later = [
                        v
                        for u, v in events.items()
                        if v[-1] is not None
                        and tape[u][1][:2] == op[:2]
                        and (v[-1] >= 0 or v[-1] <= -6)
                    ]
                    reason = "later_delete" if later[-1][-1] <= -6 else "later_write"
                root = reason
            elif obs["first"]:
                reason = "not_first_break"
            links.append(
                dict(
                    **q,
                    link=j,
                    text=t,
                    expected=triple(edge),
                    proposed=binding(op),
                    exact=int(exact),
                    raw=OPS[y] if y is not None else "",
                    executed=OPS[b] if b is not None else "",
                    status=reason,
                )
            )
        relevant = {t for t, _, _ in c["rows"]} | {c["q"]}
        queries.append(
            dict(
                **q,
                query=c["q"],
                predicted=binding(tape[c["q"]][1]),
                target=c["target"],
                answer=obs["answer"],
                hit=obs["hit"],
                query_ok=int(obs["query_ok"]),
                first_broken=obs["first"],
                cause=root,
                path_intact=int(not obs["first"]),
                key_blocks=sum(y != m for _, _, y, m, b, _ in obs["events"]),
                object_blocks=sum(m != b for _, _, y, m, b, _ in obs["events"]),
                clauses=len(seq),
                candidates=len(obs["events"]),
                nli=len(obs["events"]) if i in PRIORITY else 0,
                prompts=4 * len(obs["events"]) if i in PRIORITY else 0,
                filler=len(seq) - 1 - len(c["rows"]),
                filler_calls=sum(
                    "answer" in tape[t][2] for t in seq if t not in relevant
                ),
                stream_sha=pin(seq),
                replay_sha=pin(obs),
            )
        )
    return hops


def study():
    lock = read("LOCK.json")
    val = read("VALIDATION.json")
    v = read("STAGE1_VERDICT.json")
    checks = read("CAUSALITY.json")
    verdict_ok(v)
    ledger = AuditCalls()
    points, fitted = verify_validation(lock, val, ledger)
    raw, effects, queries, links, summary, controls = [], [], [], [], [], []
    examples = {}
    for p in TEST:
        for s in SEEDS:
            k = key(s, p)
            data = v["batteries"][k]
            tape = restore(tape_name(s, p))
            same(data["tape_sha"], sha(ROOT / tape_name(s, p)), "test tape")
            crossing(pairs(s, p))
            verify_tape(s, p, tape, fitted[s])
            ledger.offline(p, s, tape)
            interventions = restore(f"controls_{k}.json.gz")
            ledger.controls(p, s, interventions, fitted[s])
            controls.append(control_check(s, p, tape, interventions, checks[k]))
            prefix, seqs = contexts(s, p, tape)
            null_hits = 0
            for c, seq in zip(cases(s, p), seqs, strict=True):
                abstainer = Ledger()
                answer = ""
                for t in seq:
                    _, op, _ = tape[t]
                    if op[0]:
                        _, answer = D.apply(abstainer, op, 3)
                need(not abstainer.entries and c["target"], "empty abstainer state")
                null_hits += int(answer == c["target"])
            same(null_hits, controls[-1]["null_retrieval"], "abstainer replies")
            same(data["contexts"], prefix, "matched contexts")
            same(data["streams"], pin(seqs), "retrieval context")
            same(
                Counter((c["length"], c["condition"], c["h"]) for c in cases(s, p)),
                dict.fromkeys(
                    itertools.product(
                        LENS, ["clean", "stress", "edit_stress"], range(1, 5)
                    ),
                    2,
                ),
                "crossed retrieval",
            )
            for i, a in enumerate(ARMS):
                deploy = lock["entries"][str(s)][a]
                arm = data["arms"][a]
                cut = deploy["cut"]
                same(arm["cut"], cut, "locked cut")
                same(arm["validation"], deploy["feasible"], "feasibility")
                counts = record_probes(s, p, tape, i, cut, raw, effects, examples)
                same(counts, arm["counts"], "ledger counts")
                hops = replay_queries(s, p, tape, i, cut, seqs, queries, links)
                same(hops, arm["hops"], "retrieval counts")
                summary.append(
                    dict(
                        split=PARTS[p],
                        seed=s,
                        arm=a,
                        validation=int(arm["validation"]),
                        **mapped(counts),
                        correct=sum(hops),
                        **{f"h{j + 1}": x for j, x in enumerate(hops)},
                        **{f"G{j + 1}": int(x) for j, x in enumerate(arm["G"])},
                    )
                )
    need(
        len(raw) == len(effects) == 54432
        and len(queries) == 3888
        and len(links) == 9720,
        "population",
    )
    ledger.timed(read("TIMINGS.json"))
    for r in effects:
        for name in OPS:
            r["raw_" + name] = int(r["raw"] == name)
    agg = grouped(
        effects,
        ["split", "arm", "cls", "template"],
        ["exact"] + ["raw_" + name for name in OPS] + STAT,
    )
    conf = grouped(
        effects,
        ["split", "arm", "cls", "gold"],
        ["exact"] + ["raw_" + name for name in OPS] + STAT,
    )
    strat = grouped(
        queries,
        ["split", "arm", "length", "condition", "hop"],
        ["hit", "query_ok", "path_intact"],
    )
    return {
        k + ".csv": csvdata(rows)
        for k, rows in dict(
            CALL_AUDIT=ledger.rows,
            GATE_GAPS=gaps(summary),
            SEMANTIC_AXES=signal(raw),
            QUERY_COUNTEREXAMPLES=retrieval_gaps(queries, links),
            SPARSITY=breakdown(queries),
            OPERATING_POINTS=points,
            ACTION_LABELS=raw,
            LEDGER_EFFECTS=effects,
            QUERIES=queries,
            REQUIRED_LINKS=links,
            BY_SEED=summary,
            RETRIEVAL_BY_HOP=strat,
            TEMPLATES=agg,
            CONFUSION=conf,
            CONTROLS=controls,
            COUNTEREXAMPLES=[v[1] for k, v in sorted(examples.items())],
        ).items()
    }


def emit(files):
    for f, data in files.items():
        (ROOT / f).write_bytes(data)


if __name__ == "__main__":
    emit(study())
