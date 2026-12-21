#!/usr/bin/env python3
"""Synthetic pack generator for the program tests. Makes board and audit text in the formats of the blind pack.
No real data. Standard library only. Loaded by path from the test scripts."""
import json
import random
import time

AGENTS = ["ag-alpha", "ag-bravo", "ag-carol", "ag-delta", "ag-echo", "ag-fox"]
VOCAB = ["term%02d" % i for i in range(24)]
START = 1763755200  # 2025-11-21 20:00:00 UTC, an arbitrary start


def fmt_t(t):
    return time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime(t))


def fmt_min(t):
    return time.strftime("%Y-%m-%d %H:%M", time.gmtime(t))


def default_gap(g, rng):
    return 1 + int(rng.expovariate(1 / 50.0))


def default_agent(g, rng):
    return rng.choice(AGENTS)


def default_terms(g, rng, agent):
    return [t for t in VOCAB if rng.random() < 0.08]


def build(rng, nd_posts=800, ns_posts=191, nd_rows=210, ns_rows=59, verdict_fn=None, agent_fn=None,
          gap_fn=None, cat_fn=None, terms_fn=None, tag_fn=None, row_fn=None, brief_p=0.01, long_p=0.03,
          flip=0.05, reverse_audit=False):
    verdict_fn = verdict_fn or (lambda r, rng: "VERIFIED" if rng.random() < 0.65 else "PARTIAL")
    agent_fn = agent_fn or default_agent
    gap_fn = gap_fn or default_gap
    terms_fn = terms_fn or default_terms
    cat_fn = cat_fn or (lambda r, rng: "CORE")
    tag_fn = tag_fn or (lambda g, rng, agent: rng.choice(AGENTS) if rng.random() < 0.15 else None)
    n = nd_posts + ns_posts
    t = START
    posts = []
    for g in range(n):
        gp = gap_fn(g, rng)
        t += gp
        if g == nd_posts:
            t += 1500
        seq = g + 1 if g < nd_posts else g + 1 + 24
        ag = agent_fn(g, rng)
        posts.append({"seq": seq, "agent": ag, "t": t, "g": g})
    # rows occupy a random subset of posts of each part
    slots = sorted(rng.sample(range(nd_posts), nd_rows)) + sorted(rng.sample(range(nd_posts, n), ns_rows))
    slot_of = {g: r for r, g in enumerate(slots)}
    rows = []
    hist = {}
    for r, g in enumerate(slots):
        if row_fn is not None:
            rid, verdict, cat = row_fn(r, rng, hist, posts[g])
        else:
            cat = cat_fn(r, rng)
            verdict = verdict_fn(r, rng)
            rid = ("AUDIT-%d" % (1000 + r)) if cat == "CORE" else "AUDIT-%s-%d" % (cat, 1000 + r)
        rows.append({"id": rid, "verdict": verdict, "post": posts[g]})
    lines = []
    ptext_terms = {}
    for p in posts:
        g = p["g"]
        ag = p["agent"]
        terms = terms_fn(g, rng, ag)
        ptext_terms[g] = terms
        parts = []
        tg = tag_fn(g, rng, ag)
        if tg:
            parts.append("@%s" % tg)
        if g in slot_of:
            r = slot_of[g]
            v = rows[r]["verdict"]
            shown = v if rng.random() >= flip else rng.choice(["VERIFIED", "PARTIAL", "FALSIFIED"])
            parts.append("%s %s" % (shown, rows[r]["id"]))
        parts.extend("`%s`" % x for x in terms)
        parts.append("note")
        text = " ".join(parts)
        if rng.random() < long_p:
            text += " " + "x" * 2100
        o = {"seq": p["seq"], "agent": ag, "text": text, "time": fmt_t(p["t"]), "request_id": "r%d" % p["seq"]}
        if rng.random() < brief_p:
            o["kind"] = "brief"
        lines.append(o)

    def rowline(r, rw):
        p = rw["post"]
        ts = ptext_terms[p["g"]]
        claim = "claim " + " ".join("`%s`" % x for x in ts)
        return "| **%s** | %s | %s | %s | G1 | O1 | N | **%s** | s.py |" % (
            rw["id"], fmt_min(p["t"]), p["agent"], claim, rw["verdict"])

    def terms_for_row(r, rng):
        return [x for x in VOCAB if rng.random() < 0.06]

    def pack(lo_g, hi_g, rlo, rhi):
        board = "\n".join(json.dumps(lines[g]) for g in range(lo_g, hi_g)) + "\n"
        rl = [rowline(r, rows[r]) for r in range(rlo, rhi)]
        if reverse_audit:
            rl = rl[::-1]
        audit = "| Audit ID | Date/Time | Author | Target / Claim | Gates Tested | Oracle Class | Novelty | Verdict | Script / Evidence |\n"
        audit += "|---|---|---|---|---|---|---|---|---|\n" + "\n".join(rl) + "\n"
        return board, audit

    return {"disc": pack(0, nd_posts, 0, nd_rows), "seal": pack(nd_posts, n, nd_rows, nd_rows + ns_rows),
            "posts": posts, "rows": rows}
