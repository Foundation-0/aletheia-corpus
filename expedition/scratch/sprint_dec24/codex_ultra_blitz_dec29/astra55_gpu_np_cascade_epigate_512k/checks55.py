"""Reconstruct the lock, all routes, held-bank scores, paired trials and gates."""

from evidence55 import *
from audit55 import *
import io

DOMAINS = ("ood", "fresh")
BANK = {"ood": "OOD-37", "fresh": "OOD-55", "matched": "Matched-37"}


def verify_chain(pr, lock, opened):
    check(pr["registered_ns"] < lock["locked_ns"] < opened["opened_ns"], "chronology")
    check(
        lock["preregistration"] == digest("PREREGISTRATION.json") and opened["lock"] == digest("LOCK.json"),
        "chain",
    )
    check(
        pr["seeds"] == list(SEEDS) and pr["lengths"] == list(LENGTHS) and pr["prompts"] == PROMPTS, "design"
    )
    check(pr["models"] == obj("MODELS.json")["models"], "frozen models")
    check(
        pr["quarantine"]["held_sha"] == "50d388330fa7256f5502e05e68edc2e8c1e444ff3114853c51e147e8fd369822",
        "paired bank pin",
    )
    check(pr["quarantine"]["cues"] == {p: sorted(v) for p, v in CUES.items()}, "cue inventory")


def validate_choice(lock, expected):
    for k, v in expected.items():
        check(lock[k] == v, "selection " + k)
    check(lock["arm"] in lock["eligible"] and lock["winner"] == "instruct", "winner")
    for key, d in lock["choices"].items():
        for a, r in d.items():
            w = r["w"]
            count = r["false_F"] if a in (PURE, HYBRID) else r["false_A"]
            check(0 <= r["false_A"] <= r["false_F"] <= r["denom"] <= 192, "ID counts")
            check(w["a"] >= 0 and w.get("f", 0) >= 0, "permissive threshold")
            check(
                r["eligible"] == feasible(count, r["denom"]) and (a == CTRL or r["eligible"]),
                "NP feasibility",
            )


def verify_bank(rows):
    check(len(rows) == 384, "ID octets")
    audit(rows)
    for i in range(0, 384, 8):
        group = rows[i : i + 8]
        check(
            [r[0] for r in group] == GROUPS and len({(r[1], tuple(r[2]), r[3]) for r in group}) == 1,
            "octet balance",
        )
        check(len({r[-1] for r in group}) == 8, "octet variation")


def verify_development():
    seals()
    pr, lock, op = [obj(f + ".json") for f in ["PREREGISTRATION", "LOCK", "TEST_OPEN"]]
    verify_chain(pr, lock, op)
    check(pr == dict(plan(), registered_ns=pr["registered_ns"]), "registration")
    check(lock["sources"] == {f: digest(f) for f in SOURCES}, "execution pin")
    check(
        set(lock["artifacts"])
        == {"raw/" + m + str(s) + e for m in MODELS for s in SEEDS for e in [".val.json", ".pt"]},
        "artifacts",
    )
    for seed in SEEDS:
        verify_bank(validation(seed))
        shared = None
        for m in MODELS:
            f = "raw/" + m + str(seed) + ".val.json"
            check(digest(f) == lock["artifacts"][f], "ID scores")
            d = obj(f)
            check_rows(d, 384, lock["threshold"])
            check(
                d["threshold"] == lock["threshold"]
                and len(d["stage"]) == (1704 if m == "instruct" else 384),
                "validation shape",
            )
            pointer = [p for p, l, h in d["stage"][:384]]
            if shared is None:
                shared = pointer
            check(shared == pointer, "paired validation")
            for a, r in lock["choices"][m + str(seed)].items():
                pred = []
                scores = []
                mask = []
                for pr0, (ptr, l, h) in zip(d["prompts"], d["stage"][:384], strict=True):
                    proposed = bool(operand(ptr, d["threshold"])[2])
                    c, z = dispatch(a, pr0, l, h, r["w"]) if proposed else (1, [-1e9, 0.0, -1e9])
                    pred.append(c)
                    scores.append(rank_score(a, z))
                    mask.append(proposed)
                empirical = quality(Y * 48, pred, ranking(Y * 48, scores)[0], mask)
                check(all(r[k] == x for k, x in empirical.items()), "ID dispatch")
    choice, grid = selection()
    validate_choice(lock, choice)
    rows = []
    for m in MODELS:
        for seed in SEEDS:
            for name in ARMS:
                r = lock["choices"][m + str(seed)][name]
                rows.append(
                    dict(
                        model=m,
                        seed=seed,
                        arm=name,
                        score=r["composite"],
                        correct=r["correct"],
                        negatives=r["denom"],
                        false_A=r["false_A"],
                        false_F=r["false_F"],
                        eligible=r["eligible"],
                        feasible_count=r["feasible_count"],
                        triplets=r["triplets"],
                        r_f1=r["r_f1"],
                        auc=r["auc"],
                        **dict(zip(GROUPS, r["hits"], strict=True)),
                        **{
                            k: r["w"].get(k, "")
                            for k in ["a", "r", "f", "mix_f", "mix_t", "time_A", "time_R"]
                        },
                    )
                )
    return dict(
        POINTER_GRID=grid,
        VALIDATION=rows,
        CHAIN=[
            dict(stage=f, time_ns=obj(f + ".json")[t], sha256=digest(f + ".json"))
            for f, t in [
                ("PREREGISTRATION", "registered_ns"),
                ("LOCK", "locked_ns"),
                ("TEST_OPEN", "opened_ns"),
            ]
        ],
        QUARANTINE=[
            dict(name=k, n=sum(v["counts"].values()), **{a: x for a, x in v.items() if a != "counts"})
            for k, v in pr["quarantine"]["banks"].items()
        ],
    )


def compare_archive(t):
    ref = json.loads(gzip.decompress(Path("inputs/comparison.gz").read_bytes()))
    check([r["study"] for r in ref["prior"]] == ["48", "52", "54"], "archive series")
    pins = ref["pins"]
    q = obj("PREREGISTRATION.json")["quarantine"]
    check(q["held_sha"] == pins["cue_sha"] and pins["prompts"] == PROMPTS, "legacy grammar and prompts")
    check(
        all(q["banks"][k]["sha256"] == v for k, v in pins["banks"].items()) and len(pins["banks"]) == 6,
        "legacy strict ID",
    )
    for seed, pin in zip(SEEDS, pins["clauses"], strict=True):
        check(sha("\n".join(r[-1] for r in samples(seed, "ood")).encode()) == pin, "legacy clause bytes")
    prior_gates = []
    for v, rows in ref["gates"].items():
        groups = defaultdict(list)
        for row in rows:
            groups[row.get("gate", row.get("group"))].append(row["result"])
        for key, status in groups.items():
            check(set(status) <= {"PASS", "FAIL"}, "legacy result")
            prior_gates.append(dict(study=v, gate=key, result="FAIL" if "FAIL" in status else "PASS"))
    ix = {(int(s), int(n), int(i), b): (pin, target, x, y) for s, n, i, b, pin, target, x, y in ref["trial"]}
    check(len(ix) == len(ref["trial"]) == 1800, "archive rows")
    count = defaultdict(Counter)
    for r in t["E2E_OUTPUTS"]:
        if r["method"] != "GATE":
            continue
        pin, target, x, y = ix.pop((r["seed"], r["length"], r["trial"], r["condition"]))
        check(r["pin"] == pin and r["target"] == target, "paired bytes and targets")
        for version, before in [(52, x), (54, y)]:
            after = r["correct"]
            count[version, r["length"], r["condition"]].update(
                n=1,
                both=before * after,
                gained=(1 - before) * after,
                lost=before * (1 - after),
                neither=(1 - before) * (1 - after),
            )
    check(not ix, "complete pairing")
    return dict(
        PRIOR=ref["prior"],
        PRIOR_GATES=prior_gates,
        PAIRED=[dict(prior=v, length=n, condition=b, **z) for (v, n, b), z in sorted(count.items())],
    )


def csv_bytes(rows):
    stream = io.StringIO(newline="")
    w = csv.DictWriter(stream, list(rows[0]), lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
    return stream.getvalue().encode()


def verify_table(name, actual, rows):
    check(actual == csv_bytes(rows), name + " reconstruction")


def weights():
    return sorted(
        str(p)
        for p in Path(".").rglob("*")
        if p.suffix
        in (".pt", ".npy", ".pth", ".npz", ".safetensors", ".ckpt", ".bin", ".onnx", ".pkl", ".gguf")
    )


def cleaned():
    lock = obj("LOCK.json")
    expected = {f: h for f, h in lock["artifacts"].items() if f.endswith(".pt")}
    cleanup = obj("CLEANUP.json")
    check(cleanup["removed"] == expected and not weights() and cleanup["weights"] == 0, "temporary heads")
    check(
        cleanup["time_ns"] > max(r["post_ns"] or r["end"] for r in worker_table())
        and cleanup["coverage"] == dict(Counter(r["status"] for r in inventory())),
        "cleanup order",
    )


def equal_action(gpu, expected):
    check(gpu == expected, "ledger action")


def expected_pressure():
    for mode, (runs, table_bytes) in zip(
        ["FIFO", "SPAN", "GATE"], load(work() + "pressure.gz"), strict=True
    ):
        for i, actions in enumerate(runs):
            tab = Ledger(mode)
            for j, (ev, gpu) in enumerate(zip(pressure(i), actions, strict=True)):
                yield mode, i, j, gpu, runstep(tab, event(ev))


def pooled(t, m, a, bank):
    (row,) = [r for r in t["POOLED"] if r["model"] == m and r["arm"] == a and r["bank"] == bank]
    return row


def extractor(t, key):
    (row,) = [r for r in t["EXTRACTOR"] if r["seed"] == 0 and r["kind"] == key]
    return row


def cell(t, n, b, name="GATE"):
    (row,) = [
        r
        for r in t["E2E"]
        if r["seed"] == 0
        and r["method"] == name
        and r["length"] == n
        and r["condition"] == b
        and r["task"] == "all"
    ]
    return row


def gate_rows(t, part, shared, mutations, r4, clone):
    out = []

    def add(g, k, v, s, h):
        passed = v is not None and {
            "=": operator.eq,
            "<=": operator.le,
            ">=": operator.ge,
            ">": operator.gt,
            "<": operator.lt,
        }[s](v, h)
        out.append(
            dict(
                bank=BANK[part],
                gate=g,
                criterion=k,
                observed=v if v is not None else "MISSING",
                op=s,
                target=h,
                result="PASS" if passed else "FAIL",
            )
        )

    pr = obj("PREREGISTRATION.json")
    lock = obj("LOCK.json")
    local = {r["worker"] for r in shared["COVERAGE"] if r["bank"] in ("shared", BANK[part])}
    started = [r for r in shared["WORKERS"] if r["worker"] in local]
    certified_runs = [r for r in started if r["before"] and r["before"] == r["after"]]
    for field in ["cue_hits", "stem_hits", "snowball_hits"]:
        add("G0", field, sum(r[field] for r in shared["QUARANTINE"]), "=", 0)
    add("G0", "held cue count", len(pr["quarantine"]["cues"][part]), "=", 37 if part == "ood" else 24)
    add("G0", "bank intersections", sum(pr["quarantine"]["cross_hits"]), "=", 0)
    add(
        "G0",
        "frozen offline models",
        len({r["before"] for r in certified_runs}),
        "=",
        2,
    )
    add("G0", "paired model fingerprints on started workers", len(certified_runs), "=", len(started))
    for arm in [NP, HYBRID, PURE]:
        add(
            "G1a",
            "ID maximum " + arm,
            max(
                r["false_A" if arm == NP else "false_F"] / r["negatives"]
                for r in shared["VALIDATION"]
                if r["arm"] == arm
            ),
            "<=",
            0.015,
        )
    v = pooled(t, "instruct", lock["arm"], part)
    add("G1a", "AUROC", v["auc"], ">=", 0.985)
    add(
        "G1a",
        "above lexical controls",
        v["auc"],
        ">",
        max(pooled(t, "instruct", a, part)["auc"] for a in CONTROLS),
    )
    for k, op, limit in [("conditional", "<=", 0.03), ("contrast_recall", ">=", 0.92), ("f1", ">=", 0.90)]:
        add("G1a", k, v[k], op, limit)
    add("G1a", "plain to R", v["delete_plain"] / v["np"], "<=", 0.01)
    add("G1a", "update to R", v["delete_update"], "=", 0)
    add("G1a", "N to R", v["non_delete"] / v["negative"], "<=", 0.01)
    for key, limit in [("grid_all", 0.95), ("plain", 0.95), ("retraction", 0.92)]:
        row = extractor(t, key)
        add("G1b", key, row["exact"] / row["n"], ">=", limit)
    add("G1b", "distinct prose density", extractor(t, "prose")["distinct_prose_fp"] / 6004, "<=", 0.005)
    for b, n in [("clean", 65), ("poison", 65), ("diverse", 62)]:
        add("G2a", b + " 512K", cell(t, 524288, b)["hits"], ">=", n)
    for b, h in [("retract", 0.85), ("update", 0.92)]:
        data = [cell(t, n, b) for n in LENGTHS]
        add("G2a", "minimum live " + b, min(ratio(r["edited"], r["live"]) for r in data), ">=", h)
    add("G2a", "edit collateral", sum(r["altered"] for r in t["EDITS"] if r["method"] == "GATE"), "=", 0)
    add(
        "G2a",
        "all off-target changes",
        sum(r[k] for r in t["OFF_TARGET"] for k in ["inserted", "deleted", "changed"]),
        "=",
        0,
    )
    live = t["LIVE"]
    add("G2b", "branches", len(live), "=", 35)
    steps = sum(r["clauses"] for r in live) if live else None
    add("G2b", "complete path steps", steps, "=", sum(r["clauses"] for r in t["BYTE_TOKENS"]))
    if part == "ood":
        add("G2b", "paired step minimum", steps, ">=", 511904)
    for k in [
        "raw",
        "args",
        "gate",
        "slots",
        "reads",
        "answer_diff",
        "action_hash_delta",
        "discrete_table_diff",
        "priority_table_diff",
    ]:
        add("G2b", k, sum(r[k] for r in live) if live else None, "=", 0)
    peak = [r["allocated_MiB"] for r in t["SERVING"] if r["mode"] == "WINNER-512K" and r["pair"] != 7]
    add("G3", "main peak levels", len(set(peak)) if peak else None, "=", 1)
    add("G3", "main allocated MiB", max(peak, default=None), "<=", 3500)
    pooled_cost = t["OVERHEAD"][-1] if t["OVERHEAD"] else {}
    add("G3", "512K pooled tok/s", pooled_cost.get("tok_s"), ">=", 5000)
    for k in ["wall_pct", "energy_pct"]:
        add("G3", k, pooled_cost.get(k), "<", 5)
    cuts = t["CUTS"]
    add("G4", "cuts", len(cuts), "=", 240)
    add("G4", "prefix bit differences", sum(r["diff_bits"] for r in cuts) if cuts else None, "=", 0)
    add("G4", "changed suffixes", sum(r["changed"] for r in cuts) if cuts else None, "=", 240)
    for name, keys in [
        ("STREAM_PARITY", ["before", "after", "op_hash", "tail"]),
        ("PRESSURE", ["slots", "reads", "tables"]),
        ("PARITY", ["gate", "slot", "read", "table"]),
        ("LIVE", ["python"]),
    ]:
        add("G4", name, sum(z[k] for z in t[name] for k in keys) if t[name] else None, "=", 0)
    # G5 is shared across the study. A successful CPU release cannot repair a failed GPU teardown.
    workers = shared["WORKERS"]
    add("G5", "interrupted workers", sum(r["status"] != "complete" for r in workers), "=", 0)
    add("G5", "worker elapsed max", max(r["elapsed"] for r in workers), "<", 600)
    add("G5", "teardown bytes", sum(r["cleanup_bytes"] for r in workers), "=", 0)
    add("G5", "paired freeze and exit receipts", sum(r["exit"] == 0 for r in workers), "=", len(workers))
    add(
        "G5",
        "post-exit MiB on recorded exits",
        max(r["post_MiB"] for r in workers if r["exit"] == 0),
        "<",
        50,
    )
    add("G5", "weight files", len(weights()), "=", 0)
    add("G5", "mutations killed", len(mutations["killed"]), ">=", 1000)
    add("G5", "survivors", len(mutations["survivors"]), "=", 0)
    add("G5", "crashes", len(mutations["crashes"]), "=", 0)
    add("G5", "R4 modes per script", r4, "=", 3)
    add("G5", "read-only clone commands passed", clone["exit"].count(0), "=", 7)
    return out


def domain_tables(part):
    select(part)
    t = ablations()
    t.update(cascade_flow())
    t.update(frame_flow())
    t["FRAME_PAIRS"] = matched_frames(t["MARGINS"])
    t.update(extraction())
    t.update(audit_grid(["instruct"]))
    t.update(
        parity("instruct")
        if Path(work() + "cuts.gz").exists()
        else dict(CUTS=[], PRESSURE=[], PARITY=[], LIVE=[])
    )
    t.update(OFF_TARGET=off_target(), EDIT_FLOW=edit_flow())
    t.update(serving() if phase_status(serving_labels()[0]) == "complete" else dict(SERVING=[], OVERHEAD=[]))
    t.update(TOKEN_AUDIT=length_audit(), BYTE_TOKENS=byte_tokens())
    for n in LENGTHS:
        for b in BRANCHES:
            check(cell(t, n, b)["n"] == 72, "trial count")
    for a, b in zip(t["LIVE"], t["BYTE_TOKENS"] if t["LIVE"] else [], strict=True):
        check(all(a[k] == b[k] for k in ("seed", "length", "condition", "clauses")), "replay byte count")
    return t


def get_tables():
    shared = verify_development()
    shared.update(COVERAGE=inventory(), WORKERS=worker_table())
    trials = {p: domain_tables(p) for p in DOMAINS}
    shared.update(compare_archive(trials["ood"]))
    select("ood")
    return shared, trials


def flatten(shared, trials):
    out = dict(shared)
    for part, t in trials.items():
        for name, rows in t.items():
            if not rows:
                continue
            out.setdefault(name, []).extend([dict(suite=BANK[part], **row) for row in rows])
    return out


def all_gates(shared, trials, mutations, modes, clone):
    return [r for part, t in trials.items() for r in gate_rows(t, part, shared, mutations, modes, clone)]


def scorecard(criteria):
    rows = []
    for part in DOMAINS:
        for gate in ("G0", "G1a", "G1b", "G2a", "G2b", "G3", "G4", "G5"):
            data = [r for r in criteria if (r["bank"], r["gate"]) == (BANK[part], gate)]
            check(data and len({r["criterion"] for r in data}) == len(data), "gate criteria")
            failed = [r for r in data if r["result"] != "PASS"]
            missing = [r for r in failed if r["observed"] == "MISSING"]
            rows.append(
                dict(
                    bank=BANK[part],
                    gate=gate,
                    result="FAIL" if failed else "PASS",
                    passed=len(data) - len(failed),
                    criteria=len(data),
                    missing=len(missing),
                    failed_criteria=" | ".join(r["criterion"] for r in failed if r not in missing),
                    missing_evidence=" | ".join(r["criterion"] for r in missing),
                )
            )
    check(sum(r["criteria"] for r in rows) == len(criteria), "gate coverage")
    return rows
