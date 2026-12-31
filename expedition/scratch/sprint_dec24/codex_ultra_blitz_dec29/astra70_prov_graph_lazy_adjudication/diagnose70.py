"""Post hoc descriptions only. No model selection or scoring changes."""

import sys, os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from results70 import *
from collections import Counter


def detail(a, c, lens):
    test = c["test"]
    arms = a["arms"]
    t = c["target"]

    def chosen(k):
        return arms[k]["answer"]

    def end(k):
        return (arms[k]["trace"] or [dict(options=["NONE"], offsets=[])])[-1]

    if test == DOC:
        return dict(
            key=a["key"],
            order=c["condition"],
            target=t,
            draft=c["decoy"],
            local=chosen(CLAUSE),
            with_previous=chosen(PREV),
            isolated=a["diagnostic"]["answer"],
            calls=len(arms[PREV]["trace"]),
            reached=int(len(arms[PREV]["trace"]) == c["h"]),
            status="correct"
            if chosen(PREV) == t
            else "draft"
            if chosen(PREV) == c["decoy"]
            else "other",
        )
    names = end("P2")["options"][:-1]
    bm = end(FLAT)["options"][:-1]
    relevant = ""
    if test == OOD:
        # Gold clauses are used only here, never supplied as a query or a candidate.
        n = int(a["key"].split("/")[1])
        tr = S.trial(c["seed"], n, c["i"])
        path = {tr["base"][tr["order"].index(j)] for j in range(tr["hops"])}
        covered = set()
        pos = 0
        top = set(end(FLAT)["offsets"])
        for s in c["seq"][:-1]:
            pos += lens[s]
            if pos in top:
                covered.add(s)
        relevant = int(path <= covered)
    return dict(
        key=a["key"],
        suite=test,
        length=int(a["key"].split("/")[1]),
        hops=c["h"],
        condition=c["condition"],
        parsed=int(c["query"] == a["query"]),
        P1=int(chosen("P1") == t),
        P2=int(chosen("P2") == t),
        BM25=int(chosen(FLAT) == t),
        P1_none=int(chosen("P1") == "NONE"),
        P2_none=int(chosen("P2") == "NONE"),
        leaves=len(names),
        leaf_available=int(t in names),
        sole_correct_leaf=int(names == [t]),
        bm25_options=len(bm),
        bm25_target_available=int(t in bm),
        bm25_all_path_clauses=relevant,
        P2_clauses=len(end("P2")["offsets"]),
        P2_option_A=int(bool(names) and chosen("P2") == names[0]),
    )


def build():
    frames, other = [], []
    for a, (c, lens, ops) in zip(restore("OUTPUTS.json.gz"), population(), strict=True):
        (frames if c["test"] == DOC else other).append(detail(a, c, lens))
    table("FRAME_AUDIT.csv", frames)
    table("CANDIDATE_AUDIT.csv", other)


if __name__ == "__main__":
    build()
