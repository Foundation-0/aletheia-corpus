"""Paired comparisons and object guard unit controls. No threshold search on held-out data."""

import sys, csv
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tables69 import *


def read_csv(f):
    with (ROOT / (f + ".csv")).open() as fp:
        return list(csv.DictReader(fp))


def unit_guard():
    from evaluate69 import gate, execute

    result = []
    for i, state, act in itertools.product(range(len(ARMS)), range(3), range(4)):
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
            if state == 0 or (act == 1 and not (state == 2 and i in PRIORITY))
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
    for split in PARTS[2:]:
        left = {a: [] for a in ARMS}
        right = {a: [] for a in ARMS}
        for r in effects:
            if r["split"] == split:
                left[r["arm"]].append(r)
        for q in queries:
            if q["split"] == split:
                right[q["arm"]].append(q)
        for a,b in [("0a",arm) for arm in ARMS[1:]]+[(ARMS[5],ARMS[4]),(ARMS[3],ARMS[4])]:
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
        for s,arm in itertools.product(SEEDS,ARMS):
            hits=[x for x in left[arm] if x["seed"]==str(s)]
            counts=Counter((r["state"],r["raw"]) for r in hits)
            queries_here=[q for q in right[arm] if q["seed"]==str(s)]
            guard.append(dict(split=split,seed=s,arm=arm,
                raw_retract_absent=counts["absent","RETRACT"],raw_retract_same=counts["same","RETRACT"],
                raw_retract_conflict=counts["conflict","RETRACT"],
                probe_key_blocks=sum(int(q["key_blocks"]) for q in hits),
                probe_object_blocks=sum(int(q["object_blocks"]) for q in hits),
                retrieval_key_blocks=sum(int(q["key_blocks"]) for q in queries_here),
                retrieval_object_blocks=sum(int(q["object_blocks"]) for q in queries_here)))
    summaries = []
    for split in PARTS[2:]:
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
