"""Paired comparisons and object guard unit controls. No threshold search on held-out data."""

import sys, csv
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tables66 import *


def read_csv(f):
    with (ROOT / (f + ".csv")).open() as fp:
        return list(csv.DictReader(fp))


def unit_guard():
    from evaluate66 import gate, execute

    result = []
    for i, state, act in itertools.product(range(7), range(3), range(4)):
        tab = D.prior_ledger(
            ["Other" if state == 0 else "Alice", 1, "Carol" if state == 2 else "Bob"]
        )
        op = ["Alice", [1], "Bob", 1.0]
        same(D.state(tab, op), state, "test setup")
        mask = gate(i, state, act)
        exc = execute(i, state, mask)
        same((mask, exc), actions(i, state, act), "structural guard truth table")
        code, _ = D.apply(tab, op, exc)
        expect = (
            "Bob"
            if act == 0
            else ""
            if state == 0 or (act == 1 and not (state == 2 and i == 5))
            else "Bob"
            if state == 1
            else "Carol"
        )
        same(tab.query("Alice", [1]), expect, "guard post state")
        result.append(
            dict(
                arm=ARMS[i],
                state=("absent", "same", "conflict")[state],
                raw=OPS[act],
                key_gated=OPS[mask],
                execution=OPS[exc],
                code=code,
                after=expect,
            )
        )
    return result


def paired(items, before, after, field):
    return Counter(
        (int(u[field]), int(v[field]))
        for u, v in zip(items[before], items[after], strict=True)
    )


def compare():
    labels = read_csv("ACTION_LABELS")
    effects = read_csv("LEDGER_EFFECTS")
    queries = read_csv("QUERIES")
    paired_rows = []
    guard = []
    for split in ["T1", "T2"]:
        left = {a: [] for a in ARMS}
        right = {a: [] for a in ARMS}
        for r in effects:
            if r["split"] == split:
                left[r["arm"]].append(r)
        for q in queries:
            if q["split"] == split:
                right[q["arm"]].append(q)
        for a, b in [
            ("0a", "0b"),
            ("0a", "3R_Full"),
            ("0b", "3R_NoLedger"),
            ("0b", "3R_Full"),
            ("3a_ref", "3R_Full"),
            ("3R_NoLedger", "3R_Full"),
            ("3R_Full", "3R_Full_ObjGuard"),
        ]:
            for data, metrics in [(left, STAT[:6] + ["labels"]), (right, ["hit"])]:
                for m in metrics:
                    tab = paired(data, a, b, m)
                    paired_rows.append(
                        dict(
                            split=split,
                            baseline=a,
                            candidate=b,
                            metric=m,
                            n=sum(tab.values()),
                            neither=tab[0, 0],
                            baseline_only=tab[1, 0],
                            candidate_only=tab[0, 1],
                            both=tab[1, 1],
                            delta=tab[0, 1] - tab[1, 0],
                        )
                    )
        for s in SEEDS:
            hits = [x for x in left["3R_Full"] if x["seed"] == str(s)]
            counts = Counter((r["state"], r["raw"]) for r in hits)
            by_guard = [x for x in left["3R_Full_ObjGuard"] if x["seed"] == str(s)]

            def delta(name):
                return sum(
                    int(r[name]) - int(t[name])
                    for r, t in zip(by_guard, hits, strict=True)
                )

            live_delta = delta("live_revokes")
            guard.append(
                dict(
                    split=split,
                    seed=s,
                    raw_retract_absent=counts["absent", "RETRACT"],
                    raw_retract_same=counts["same", "RETRACT"],
                    raw_retract_conflict=counts["conflict", "RETRACT"],
                    revocation_delta=live_delta,
                    false_deletion_delta=delta("false_deletes"),
                    answer_delta=sum(
                        int(b["hit"]) - int(a["hit"])
                        for a, b in zip(
                            right["3R_Full"], right["3R_Full_ObjGuard"], strict=True
                        )
                        if a["seed"] == str(s)
                    ),
                    observed_conflict_blocks=sum(
                        int(q["object_blocks"])
                        for q in right["3R_Full_ObjGuard"]
                        if q["seed"] == str(s)
                    ),
                )
            )
    summaries = []
    for split in ["T1", "T2"]:
        for a in ARMS:
            data = [r for r in labels if r["arm"] == a and r["split"] == split]
            changed = sum(
                x["raw"] != y["raw"] for x, y in zip(data[::2], data[1::2], strict=True)
            )
            gs = Counter(
                r["cause"] for r in queries if r["arm"] == a and r["split"] == split
            )
            summaries.append(
                dict(
                    split=split,
                    arm=a,
                    changed_labels=changed,
                    **{
                        name: gs[name]
                        for name in (
                            "hit",
                            "operand",
                            "blocked_ABSTAIN",
                            "blocked_REJECT",
                            "blocked_RETRACT",
                            "later_write",
                            "later_delete",
                            "query",
                        )
                    },
                )
            )
    return {
        f + ".csv": csvdata(data)
        for f, data in dict(
            PAIRED=paired_rows,
            GUARD_TRUTH_TABLE=unit_guard(),
            GUARD_IMPACT=guard,
            ATTRIBUTION=summaries,
        ).items()
    }


if __name__ == "__main__":
    emit(compare())
