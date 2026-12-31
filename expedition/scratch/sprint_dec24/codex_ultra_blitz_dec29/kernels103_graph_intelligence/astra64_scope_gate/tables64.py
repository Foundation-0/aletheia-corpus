"""Produce reviewed tables from the decision tapes, with no training runtime."""

import sys, os, io, csv, bisect, math
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from design64 import *
from replay64 import probes, test_seed, decision
from calibrate64 import effect
from collections import defaultdict, Counter

FIELDS = [
    "current_committed",
    "false_additions",
    "actual_false_deletions",
    "true_updates",
    "true_retractions",
    "raw_A_to_R",
    "writes_committed",
    "deletions_executed",
    "exact_operand_writes",
    "correct_labels",
    "correction_fresh_committed",
    "absent_revocation_labeled_retract",
]


def zipped(p):
    return json.loads(gzip.decompress(Path(p).read_bytes()))


def get_tape(s, p):
    return zipped(f"{PARTS[p]}_{s}.json.gz")


def csvdata(rows):
    f = io.StringIO(newline="")
    writer = csv.DictWriter(f, list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return f.getvalue().encode()


def aggregate(values):
    return [sum(v) for v in zip(*values, strict=True)]


def energy():
    data = zipped("NVML.json.gz")
    trace = data["trace"]
    tables = load("TIMINGS.json")
    pool = data["meters"]
    times = [q[0] for q in trace]
    need(
        all(a < b for a, b in zip(times, times[1:])) and all(v[1] > 0 for v in trace),
        "board samples",
    )

    def integrate(points):
        return (
            sum((v[0] - u[0]) * (v[1] + u[1]) for u, v in zip(points, points[1:]))
            / 2e12
        )

    result = {}
    for t in tables:
        key = (t["arm"], t["seed"], t["length"], t["hops"])
        need(key not in result and t["i"] + 1 == key[3] and t["peak_MiB"] > 0, "times")
        z = pool[t["tag"]]
        ((a, b),) = z["intervals"]
        points = (
            [a]
            + trace[bisect.bisect_right(times, a[0]) : bisect.bisect_left(times, b[0])]
            + [b]
        )
        j = integrate(points)
        sec = (b[0] - a[0]) * 1e-9
        need(
            sec > 0
            and j == z["joules"]
            and z["samples"] == len(points) > 2
            and z["tokens"] == t["length"],
            "integration",
        )
        result[key] = dict(
            timed_i=t["i"],
            timed_condition=t["condition"],
            timed_correct=t["correct"],
            timed_clauses=t["clauses"],
            samples=len(points),
            seconds=sec,
            ms_per_clause=1000 * sec / t["clauses"],
            tok_s=t["length"] / sec,
            peak_MiB=t["peak_MiB"],
            nvml_avg_power_w=j / sec,
            joules=j,
            energy_j_per_correct=j if t["correct"] else "NA",
            energy_wh_run=j / 3600,
        )
    need(len(result) == len(pool) == 216, "timed coverage")
    board = []
    for name in ARMS:
        v = [t for k, t in result.items() if k[0] == name]
        j = sum(t["joules"] for t in v)
        sec = sum(t["seconds"] for t in v)
        ok = sum(t["timed_correct"] for t in v)
        n = sum(t["timed_clauses"] for t in v)
        board.append(
            dict(
                arm=name,
                measured=len(v),
                correct=ok,
                tokens=sum(LENS) * 12,
                clauses=n,
                seconds=sec,
                ms_per_clause=sec * 1000 / n,
                tok_s=sum(LENS) * 12 / sec,
                peak_MiB=max(t["peak_MiB"] for t in v),
                nvml_avg_power_w=j / sec,
                joules=j,
                energy_j_per_correct=j / ok if ok else "NA",
                energy_wh_run=j / 3600,
            )
        )
    j = integrate(trace)
    sec = (times[-1] - times[0]) * 1e-9
    return (
        result,
        board,
        dict(
            samples=len(trace),
            seconds=sec,
            nvml_avg_power_w=j / sec,
            joules=j,
            energy_wh_run=j / 3600,
            nvml_peak_MiB=max(x[2] for x in trace) / 2**20,
            whole_system_available=False,
        ),
    )


def observed(rows, ops, z, a, cut):
    return [GOLD[r["cls"]] for r in rows] if a == 5 else [choose(v, cut) for v in z[a]]


def minimal(kind, seed, split, name, r, o, a, e, ls, length):
    return dict(
        split=PARTS[split],
        seed=seed,
        arm=name,
        failure=kind,
        tokens=length,
        clause=r["text"],
        initial_edge=r["prior"],
        intended=r["gold"],
        proposal=o[:3],
        gold_action=OPS[GOLD[r["cls"]]],
        label=OPS[a],
        candidate_state=["absent", "matches", "conflicts"][ls],
        has_live_key=r["live"],
        semantic_class=CLASSES[r["cls"]],
        write=e[6],
        deletion=e[7],
    )


def tables(with_timing=True):
    board = {}
    out = defaultdict(list)
    if with_timing:
        board, out["HARDWARE"], total = energy()
    val = load("VALIDATION.json")
    tests = load("TEST_FRONTIERS.json")
    checks = load("CAUSALITY.json")
    all_scores = {}
    for seed in SEEDS:
        key = str(seed)
        cuts = [t["witness"] for t in val[key]["models"]] + [None]
        for p in (1, 2):
            tape = get_tape(seed, p)
            rows, ops, ls, z, context = probes(seed, p, tape)
            src = (val if p == 1 else tests)[key]
            need(src["contexts"] == context, "prefix hash")
            for a, name in enumerate(ARMS):
                acts = observed(rows, ops, z, a, cuts[a])
                effects = [
                    effect(r, o, j) for r, o, j in zip(rows, ops, acts, strict=True)
                ]
                groups = defaultdict(list)
                small = {}
                for i, (r, o, j, e) in enumerate(
                    zip(rows, ops, acts, effects, strict=True)
                ):
                    c, k = r["cls"], r["live"]
                    groups[r["length"], c, k].append(i)
                    failures = {
                        "missed_current": c == 0 and not e[0],
                        "false_addition": e[1],
                        "false_deletion": e[2],
                        "missed_update": c == 1 and k and not e[3],
                        "missed_revoke": c == 2 and k and not e[4],
                        "raw_A_to_R": e[5],
                        "wrong_label_" + CLASSES[c]: not e[9],
                    }
                    for kind, bad in failures.items():
                        if not bad:
                            continue
                        for typ in [kind] + (
                            [kind + "_exact_operand"]
                            if o[:3] == [r["gold"][0], [r["gold"][1]], r["gold"][2]]
                            else []
                        ):
                            candidate = minimal(
                                typ,
                                seed,
                                p,
                                name,
                                r,
                                o,
                                j,
                                e,
                                ls[i],
                                tape[r["text"]][0],
                            )

                            def order(q):
                                return (
                                    q["tokens"],
                                    len(q["clause"]),
                                    q["clause"],
                                    q["has_live_key"],
                                )

                            if typ not in small or order(candidate) < order(small[typ]):
                                small[typ] = candidate
                out["COUNTEREXAMPLES"].extend(small.values())
                for (length, c, k), ix in sorted(groups.items()):
                    base = dict(
                        split=PARTS[p],
                        seed=seed,
                        arm=name,
                        tokens=length,
                        semantic_class=CLASSES[c],
                        has_live_key=k,
                    )
                    for gold in range(4):
                        freq = Counter(acts[i] for i in ix if GOLD[c] == gold)
                        out["ACTION_LABELS"].append(
                            dict(
                                **base,
                                gold=OPS[gold],
                                support=sum(freq.values()),
                                **{o: freq[j] for j, o in enumerate(OPS)},
                                raw_A_to_R=freq[1] if c == 0 and gold == 0 else 0,
                            )
                        )
                    ex = aggregate(effects[i] for i in ix)
                    out["LEDGER_EFFECTS"].append(
                        dict(
                            **base,
                            n=len(ix),
                            proposed=sum(bool(ops[i][2]) for i in ix),
                            exact_operands=sum(
                                ops[i][:3]
                                == [
                                    rows[i]["gold"][0],
                                    [rows[i]["gold"][1]],
                                    rows[i]["gold"][2],
                                ]
                                for i in ix
                            ),
                            proposed_key_live=sum(ls[i] != 0 for i in ix),
                            matches_live_val=ls_count(ls, ix, 1),
                            conflicts_live_val=ls_count(ls, ix, 2),
                            **dict(zip(FIELDS, ex, strict=True)),
                            wrong_operand_writes=ex[6] - ex[8],
                            erroneous_writes=ex[6]
                            - sum(effects[i][8] for i in ix if c in (0, 1)),
                        )
                    )
                if a != 5:
                    q = src["models"][a]
                    for n, (x, f, d, m, w, r) in enumerate(q["frontier"]):
                        out["PARETO"].append(
                            dict(
                                split=PARTS[p],
                                seed=seed,
                                arm=name,
                                point=n,
                                current_committed=x,
                                current_total=144,
                                false_writes=f,
                                nonfact_total=576,
                                false_deletes=d,
                                live_nonrevoke_total=432,
                                min_update_revoke=m // 2,
                                each_total=72,
                                recall=x / 144,
                                false_addition_rate=f / 576,
                                actual_false_deletion_rate=d / 432,
                                true_update_retraction_recall=m / 144,
                                activity_cut=w,
                                direction_cut=r,
                            )
                        )
                    out["OPERATING_POINTS"].append(
                        dict(
                            split=PARTS[p],
                            seed=seed,
                            arm=name,
                            activity_cut=cuts[a][0],
                            direction_cut=cuts[a][1],
                            cells=math.prod(q["cuts"]),
                            feasible_cells=q["feasible_cells"],
                            pareto_points=len(q["frontier"]),
                            **dict(zip(FIELDS, aggregate(effects), strict=True)),
                            **{
                                "argmax_" + f: v
                                for f, v in zip(FIELDS[:6], q["vanilla"], strict=True)
                            },
                        )
                    )
        result = test_seed(seed, tape, val[key])
        all_scores[key] = result
        cases = list(streams(seed, 2))
        for a, name in enumerate(ARMS):
            for length in LENS:
                for h in range(1, 5):
                    ix = [
                        i
                        for i, c in enumerate(cases)
                        if c["length"] == length and c["h"] == h
                    ]
                    good = [result[a]["ret"][i] for i in ix]
                    b = board.get((name, seed, length, h), {})
                    if with_timing:
                        need(
                            b["timed_correct"] == good[0]["hit"]
                            and b["timed_condition"] == cases[ix[0]]["condition"],
                            "meter join",
                        )
                    hits = sum(v["hit"] for v in good)
                    out["RETRIEVAL_BY_HOP"].append(
                        dict(
                            seed=seed,
                            arm=name,
                            tokens=length,
                            hops=h,
                            total=len(ix),
                            correct=hits,
                            accuracy=hits / len(ix),
                            paths=sum(v["path"] for v in good),
                            exact_queries=sum(v["query_exact"] for v in good),
                            **{
                                k + "_of_2": sum(
                                    result[a]["ret"][i]["hit"]
                                    for i in ix
                                    if cases[i]["condition"] == k
                                )
                                for k in ("clean", "stress", "edit_stress")
                            },
                            **b,
                        )
                    )
            for c, r in zip(cases, result[a]["ret"], strict=True):
                hits = Counter()
                bytext = {row[0]: row[1:] for row in c["rows"]}
                for t, o, l, act, code in r["events"]:
                    cls, goal = bytext.get(t, (6, None))
                    hits["writes"] += code >= 0
                    hits["wrong_nonfact_writes"] += code >= 0 and cls >= 3
                    hits["raw_A_to_R"] += cls == 0 and act == 1
                    hits["false_deletions"] += code <= -6 and cls != 2
                    hits["revoked"] += code <= -6 and cls == 2
                    hits["updated"] += code >= 0 and cls == 1 and l == 2
                out["QUERIES"].append(
                    dict(
                        seed=seed,
                        arm=name,
                        tokens=c["length"],
                        trial=c["i"],
                        hops=c["h"],
                        condition=c["condition"],
                        question=c["q"],
                        expected=c["target"],
                        first_broken=r["first_broken"],
                        query_exact=r["query_exact"],
                        answer=r["answer"],
                        correct=r["hit"],
                        path_intact=r["path"],
                        ledger=r["ledger"],
                        **{
                            k: hits[k]
                            for k in (
                                "writes",
                                "wrong_nonfact_writes",
                                "raw_A_to_R",
                                "false_deletions",
                                "revoked",
                                "updated",
                            )
                        },
                    )
                )
    need(
        decision(all_scores, load("LOCK.json")["primary"], checks)
        == load("STAGE1_VERDICT.json"),
        "decision",
    )
    data = {name + ".csv": csvdata(v) for name, v in out.items()}
    if with_timing:
        data["BOARD_TOTAL.json"] = (
            json.dumps(total, sort_keys=True, indent=2) + "\n"
        ).encode()
    return data


def ls_count(ls, ix, val):
    return sum(ls[i] == val for i in ix)


if __name__ == "__main__":
    os.chdir(ROOT)
    for p, x in tables().items():
        Path(p).write_bytes(x)
