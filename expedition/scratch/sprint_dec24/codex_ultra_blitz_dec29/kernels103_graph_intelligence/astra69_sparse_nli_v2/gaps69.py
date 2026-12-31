"""Descriptive failure counts on locked decisions. No alternative test cuts."""

from audit69 import *


def gaps(summary):
    rows = []
    for part, seed in itertools.product(PARTS[2:], SEEDS):
        bank = {
            r["arm"]: r for r in summary if r["split"] == part and r["seed"] == seed
        }
        threshold = max(bank["0a"]["correct"] + 1, (4 * bank["4"]["correct"] + 4) // 5)
        for a in ARMS[1:-1]:
            rec = bank[a]
            deficit = dict(
                current=max(0, 130 - rec["current"]),
                false_writes=max(0, rec["false_writes"] - 11),
                false_deletes=max(0, rec["false_deletes"] - 8),
                raw_current_retract=max(0, rec["raw_current_retract"] - 7),
                live_updates=max(0, 62 - rec["live_updates"]),
                live_revokes=max(0, 62 - rec["live_revokes"]),
                correct=max(0, threshold - rec["correct"]),
            )
            missing = [h for h in [2, 3, 4] if not rec[f"h{h}"]]
            failures = [k for k in range(1, 7) if not rec["G" + str(k)]]
            same(
                bool(failures),
                bool(any(deficit.values()) or missing or not rec["G6"]),
                "integer gaps",
            )
            rows.append(
                dict(
                    split=part,
                    seed=seed,
                    arm=a,
                    validation=rec["validation"],
                    fails=len(failures),
                    failed=" ".join(map(str, failures)),
                    **deficit,
                    required_hits=threshold,
                    missing_hops=" ".join(map(str, missing)),
                )
            )
    return rows


def signal(raw):
    # Count a clause once across the two pre-states, using exact predicted operands.
    rows = []
    for part in PARTS[2:]:
        items = [
            r
            for r in raw
            if r["split"] == part and r["arm"] == "Z0v2" and not r["live"] and r["exact"]
        ]
        for c in CLASSES:
            class_rows = [r for r in items if r["cls"] == c]
            fields = {}
            for k in AXES:
                v = [r["q_" + k] for r in class_rows]
                fields[k + "_median"] = float(np.median(v))
                fields[k + "_yes"] = sum(x > 0 for x in v)
            rows.append(dict(split=part, cls=c, exact=len(class_rows), **fields))
    return rows


def retrieval_gaps(queries, links):
    shortest = {}
    by = defaultdict(list)
    for link in links:
        by[tuple(link[k] for k in ("split", "seed", "arm", "case"))].append(link)
    for q in queries:
        if q["hit"]:
            continue
        k = tuple(q[n] for n in ("split", "seed", "arm", "case"))
        failed = q["first_broken"]
        link = by[k][failed - 1] if failed else None
        sig = k[:3] + (q["cause"],)
        rank = (q["hop"], q["length"], q["clauses"], q["case"])
        if sig not in shortest or rank < shortest[sig][0]:
            shortest[sig] = (
                rank,
                dict(
                    **q,
                    source=link["text"] if link else q["query"],
                    expected=link["expected"] if link else q["target"],
                    raw=link["raw"] if link else "",
                    executed=link["executed"] if link else "",
                ),
            )
    return [v[1] for k, v in sorted(shortest.items())]


def breakdown(queries):
    rows = []
    for part, length in itertools.product(PARTS[2:], LENS):
        selected = [
            r
            for r in queries
            if r["arm"] == "Z0v2" and r["length"] == length and r["split"] == part
        ]
        need(len(selected) == 72, "retrieval strata")
        attrs = {
            k: sum(r[k] for r in selected)
            for k in ("clauses", "nli", "prompts", "filler", "filler_calls")
        }
        need(
            not attrs["filler_calls"] and attrs["prompts"] == 5 * attrs["nli"],
            "filler call count",
        )
        rows.append(
            dict(
                split=part,
                length=length,
                queries=len(selected),
                **attrs,
                fraction=attrs["nli"] / attrs["clauses"],
                min_calls=min(r["nli"] for r in selected),
                max_calls=max(r["nli"] for r in selected),
            )
        )
    return rows
