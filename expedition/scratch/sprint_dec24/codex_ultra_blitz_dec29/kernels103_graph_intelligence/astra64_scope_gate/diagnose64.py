"""Localize failures on exact proposals and on paths after free-running decisions."""

from pathlib import Path
import os, sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tables64 import *
from design64 import FORMS
from replay64 import index_tape, trace


def diagnostic_tables():
    val = load("VALIDATION.json")
    template = []
    links = []
    pairs_check = []
    for s in SEEDS:
        t = get_tape(s, 2)
        rows, ops, ls, z, _ = probes(s, 2, t)
        lens, by = index_tape(t, 2)
        for a, name in enumerate(ARMS):
            cut = val[str(s)]["models"][a]["witness"] if a != 5 else None
            acts = observed(rows, ops, z, a, cut)
            for c in range(7):
                for j, f in enumerate(FORMS[2][c]):
                    ix = [
                        i
                        for i, r in enumerate(rows)
                        if r["cls"] == c and r["group"] % 6 == j
                    ]

                    def exact(i):
                        x, r, y = rows[i]["gold"]
                        return ops[i][:3] == [x, [r], y]

                    changes = sum(acts[i] != acts[i + 1] for i in ix[::2])
                    template.append(
                        dict(
                            seed=s,
                            arm=name,
                            semantic_class=CLASSES[c],
                            template=f,
                            n=len(ix),
                            exact=sum(exact(i) for i in ix),
                            labels_changed_by_presence=changes,
                            **{
                                o: sum(acts[i] == b for i in ix)
                                for b, o in enumerate(OPS)
                            },
                            exact_false_writes=sum(
                                c >= 3 and acts[i] == 0 and exact(i) for i in ix
                            ),
                            exact_false_deletes=sum(
                                c != 2 and acts[i] == 1 and i % 2 == 1 and exact(i)
                                for i in ix
                            ),
                        )
                    )
            for i in range(0, len(rows), 14):
                for live in (0, 1):
                    u = i + live
                    v = u + 6
                    pairs_check.append(
                        dict(
                            seed=s,
                            arm=name,
                            group=i // 14,
                            live=live,
                            affirmative=rows[u]["text"],
                            negative=rows[v]["text"],
                            affirmative_label=OPS[acts[u]],
                            negative_label=OPS[acts[v]],
                            same_proposal=ops[u][:3] == ops[v][:3],
                            both_exact=ops[u][:3]
                            == ops[v][:3]
                            == [
                                rows[u]["gold"][0],
                                [rows[u]["gold"][1]],
                                rows[u]["gold"][2],
                            ],
                            correct_actions=acts[u] == 0 and acts[v] == 2,
                        )
                    )
            for case in streams(s, 2):
                seq = list(sequence(s, case, lens, by))
                ann = {r[0]: GOLD[r[1]] for r in case["rows"]} if a == 5 else None
                tab, answer, q, ev = trace(seq, [t[u] for u in seq], a, cut, ann)
                by_text = {e[0]: e for e in ev}
                need(len(by_text) == len(ev), "ambiguous event reference")
                wrong = False
                for i, (x, r, y) in enumerate(case["path"]):
                    original, cls, _ = next(
                        u for u in case["rows"] if u[2] == [x, r, y]
                    )
                    extracted = t[original][1][:3] == [x, [r], y]
                    source = by_text.get(original)
                    ok = tab.query(x, [r]) == y
                    cause = "intact"
                    tail = ""
                    if not ok:
                        if not extracted:
                            cause = "operand"
                        elif not source or source[4] < 0:
                            cause = "denied_" + OPS[source[3]] if source else "absent"
                        else:
                            lost = next(
                                e
                                for e in reversed(ev)
                                if e[1][:2] == [x, [r]] and (e[4] >= 0 or e[4] <= -6)
                            )
                            tail = lost[0]
                            cause = "later_" + OPS[lost[3]]
                    links.append(
                        dict(
                            seed=s,
                            arm=name,
                            tokens=case["length"],
                            trial=case["i"],
                            hops=case["h"],
                            condition=case["condition"],
                            link=i + 1,
                            intended_clause=original,
                            semantic_class=CLASSES[cls],
                            exact_operand=int(extracted),
                            source_action=OPS[source[3]] if source else "NONE",
                            intact=int(ok),
                            first_miss=int(not wrong and not ok),
                            failure=cause,
                            damaging_clause=tail,
                        )
                    )
                    wrong |= not ok
                need(
                    (answer == case["target"]) == (not wrong), "answer/path divergence"
                )
    return {
        "TEMPLATES.csv": csvdata(template),
        "REQUIRED_LINKS.csv": csvdata(links),
        "PAIRED_NEGATION.csv": csvdata(pairs_check),
    }


if __name__ == "__main__":
    os.chdir(ROOT)
    for p, content in diagnostic_tables().items():
        Path(p).write_bytes(content)
