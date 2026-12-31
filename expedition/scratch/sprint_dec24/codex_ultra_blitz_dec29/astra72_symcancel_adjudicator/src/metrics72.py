"""Post-inference joins, paired evaluation and preregistered gates."""
import collections

from symcancel72 import DOC, OOD, SHORT, LENGTHS, S1, FIXED, S2, S3, NULL, WRITE, need

GATES = {
    "KG-1": "Exact Q residual 0, all >=40 mutations killed, 3x R4 for both, 0 prefix drift, 0 extra weight bytes and frozen fingerprint parity.",
    "KG-2": "Same arm S1 or S2: >=50/72 full DOC, >=18 above 32, <=7/72 isolated draft acceptances and >=22/36 both correct. Both arms require 0 full and isolated order inconsistencies.",
    "KG-3": "S1 >500 and >466 /648, edit_stress >162/216, 524288 >=68/72. S1 OOD query peaks <=3300 MiB and exactly equal in bytes at all five lengths, no OOM.",
    "KG-4": "S1 scrambled <=2/648, mean S1 524288 query <150 ms across all 72, zero allocated/reserved and post-worker device memory <50 MiB."
}


def row_for(case, result, orientation, log):
    base = case.row
    row = {k: base[k] for k in ("key", "suite", "length", "seed", "trial", "hops", "condition",
                                "query_ok", "stream_sha", "target", "decoy")}
    for arm, archived in case.rows.items():
        row["baseline_" + arm] = archived["answer"]
    row.update(arm=result["arm"], answer=result["answer"], hit=case.hit(result["answer"]),
               orientation=orientation, isolated=result.get("isolated"), draft_accepted=None,
               ns=log.get("ns"), peak_bytes=log.get("peak_bytes"))
    if row["suite"] == DOC and result["arm"] in (S1, S2):
        if result["arm"] == S1:
            # Raw action (even if overwritten or upstream traversal failed).
            by_t = dict(zip(result["offsets"], result["actions"], strict=True))
            draft = [e for e in case.graph.edges if e.t in by_t and e.y == row["decoy"]]
            need(len(draft) == 1, "DOC decoy join")
            row["draft_accepted"] = int(by_t[draft[0].t] == WRITE)
        else:
            row["draft_accepted"] = int(result["isolated"] == row["decoy"])
    return row


def summarize(rows):
    expected = collections.Counter()
    for arm in [S1, FIXED, S3, NULL]:
        expected[arm, "original"] = 1080
    expected[S2, "original"] = 72
    for arm in [S1, FIXED, S2, S3]:
        expected[arm, "reversed"] = 72
    need(collections.Counter((r["arm"], r["orientation"]) for r in rows) == expected,
         "arm completeness")
    indexed = {(r["key"], r["arm"], r["orientation"]): r for r in rows}
    need(len(indexed) == len(rows), "duplicate output")
    groups = collections.defaultdict(collections.Counter)
    effect = collections.defaultdict(collections.Counter)
    docs = {}
    peaks = {}
    for row in rows:
        if row["orientation"] != "original":
            continue
        suite, arm = row["suite"], row["arm"]
        group = [suite]
        if suite in SHORT:
            group.append("T1-T3")
            if row["condition"] == "edit_stress":
                group.append("edit_stress")
        if suite == OOD:
            group.append("OOD-" + row["length"])
        for g in group:
            groups[arm + "/" + g].update(correct=row["hit"], n=1)
            if arm == S1:
                fixed = indexed[row["key"], FIXED, "original"]
                hybrid = indexed[row["key"], S3, "original"]
                delta = row["hit"] - fixed["hit"]
                effect[g].update(n=1, gain=int(delta > 0), loss=int(delta < 0), net=delta,
                                 s3_disagreement=int(hybrid["answer"] != row["answer"]))
    for arm in [S1, S2]:
        pairs = collections.defaultdict(list)
        stats = collections.Counter(dict(correct=0, isolated_correct=0, draft_accepted=0, isolated_decoy=0,
                                         end_to_end_decoy=0, correct_flips=0, isolated_flips=0,
                                         order_flips=0, isolated_order_flips=0))
        for row in rows:
            if row["suite"] == DOC and row["arm"] == arm and row["orientation"] == "original":
                rev = indexed[row["key"], arm, "reversed"]
                pairs[row["seed"], int(row["trial"]) // 2].append(row)
                stats.update(correct=row["hit"], draft_accepted=row["draft_accepted"],
                             isolated_correct=int(row["isolated"] == row["target"]),
                             isolated_decoy=int(row["isolated"] == row["decoy"]),
                             end_to_end_decoy=int(row["answer"] == row["decoy"]),
                             order_flips=int(row["answer"] != rev["answer"]),
                             isolated_order_flips=int(row["isolated"] != rev["isolated"]))
        need(len(pairs) == 36, "pair population")
        for a, b in pairs.values():
            need(a["target"] == b["decoy"] and b["target"] == a["decoy"]
                 and a["target"] != b["target"], "frame swap")
            stats["correct_flips"] += int(a["hit"] and b["hit"])
            stats["isolated_flips"] += int(all(r["isolated"] == r["target"] for r in (a, b)))
        docs[arm] = stats
    times = {}
    for n in LENGTHS:
        data = [r for r in rows if r["suite"] == OOD and int(r["length"]) == n and r["arm"] == S1]
        need(len(data) == 72, "OOD population")
        peaks[str(n)] = max(r["peak_bytes"] for r in data)
        times[str(n)] = sum(r["ns"] for r in data)
    need(groups[S1+"/edit_stress"]["n"] == 216 and groups[S1+"/T1-T3"]["n"] == 648,
         "short populations")
    return dict(groups=groups, doc=docs, s1_vs_fixed=effect, peak_bytes=peaks, total_ns=times,
                mean_512k_ms=times["524288"]/72e6)


def cleanup_ok(info):
    return (info["exit_code"] == 0 and info["success"] and info["allocated_bytes"] == 0
            and info["reserved_bytes"] == 0 and 0 <= info["post_mib"] < 50 and info["ooms"] == 0)


def gates(summary, info, evidence_ok):
    def hits(arm, name):
        return summary["groups"][arm + "/" + name]["correct"]
    docs = summary["doc"]
    qualify = [a for a in (S1, S2) if docs[a]["correct"] >= 50 and docs[a]["correct"] - 32 >= 18
               and docs[a]["draft_accepted"] <= 7 and docs[a]["correct_flips"] >= 22]
    peaks = list(summary["peak_bytes"].values())
    short = hits(S1, "T1-T3")
    return {
        "KG-1": bool(evidence_ok and info["encoder_open"] == info["encoder_close"] == info["fingerprint"]
                     and info["extra_weight_bytes"] == 0 and info["prefix_drift"] == 0),
        "KG-2": bool(qualify) and all(docs[a]["order_flips"] == docs[a]["isolated_order_flips"] == 0
                                      for a in (S1, S2)),
        "KG-3": short > 500 and short > 466 and hits(S1, "edit_stress") > 162
                and hits(S1, "OOD-524288") >= 68 and info["ooms"] == 0
                and len(peaks) == 5 and 0 < min(peaks) == max(peaks) <= 3300 * 2**20,
        "KG-4": hits(NULL, "T1-T3") <= 2 and cleanup_ok(info)
                and 0 < summary["total_ns"]["524288"] < 72 * 150_000_000,
    }


def boundary_tests():
    import copy
    good = dict(exit_code=0, success=True, allocated_bytes=0, reserved_bytes=0, post_mib=49,
                ooms=0, encoder_open="ok", encoder_close="ok", fingerprint="ok",
                extra_weight_bytes=0, prefix_drift=0)
    doc = dict(correct=50, draft_accepted=7, correct_flips=22, order_flips=0, isolated_order_flips=0)
    fixture = dict(doc={S1: doc.copy(), S2: doc | {"correct": 49}},
                   groups={S1+"/T1-T3": dict(correct=501), S1+"/edit_stress": dict(correct=163),
                           S1+"/OOD-524288": dict(correct=68), NULL+"/T1-T3": dict(correct=2)},
                   peak_bytes={str(n): 3300*2**20 for n in LENGTHS}, total_ns={"524288": 72*150_000_000-1})
    need(all(gates(fixture, good, True).values()), "passing gate boundary")
    checks = [
        ("KG-2", ("doc", S1, "correct"), 49), ("KG-2", ("doc", S1, "draft_accepted"), 8),
        ("KG-2", ("doc", S1, "correct_flips"), 21), ("KG-2", ("doc", S2, "order_flips"), 1),
        ("KG-2", ("doc", S1, "isolated_order_flips"), 1),
        ("KG-3", ("groups", S1+"/T1-T3", "correct"), 500),
        ("KG-3", ("groups", S1+"/edit_stress", "correct"), 162),
        ("KG-3", ("groups", S1+"/OOD-524288", "correct"), 67),
        ("KG-3", ("peak_bytes", "65536"), 3300*2**20-1),
        ("KG-4", ("groups", NULL+"/T1-T3", "correct"), 3),
        ("KG-4", ("total_ns", "524288"), 72*150_000_000),
    ]
    for gate, path, value in checks:
        trial = copy.deepcopy(fixture)
        d = trial
        for k in path[:-1]:
            d = d[k]
        d[path[-1]] = value
        need(not gates(trial, good, True)[gate], "gate too permissive " + str(path))
    for key in ("prefix_drift", "extra_weight_bytes", "encoder_close"):
        need(not gates(fixture, good | {key: 1}, True)["KG-1"], "evidence gate")
    for key in ("exit_code", "allocated_bytes", "reserved_bytes", "ooms", "post_mib"):
        need(not gates(fixture, good | {key: 50}, True)["KG-4"], "teardown gate")
    need(not gates(fixture, good, False)["KG-1"], "missing receipt")
    return len(checks) + 10
