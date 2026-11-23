#!/usr/bin/env python3
"""Tests for heldout_program.py and matching_program.py on synthetic data only.

Usage:  python3 -I -B test_programs.py <mode>      mode is plain, O or Werror (names the scratch folder and the flags
used for the child processes). Standard library only. No bare assert on a checking path: every check goes
through check(), which records and prints PASS or FAIL. Output is identical in the three modes.
Writes only under tmp/ next to this file, overwriting fixed file names (nothing is deleted).
"""
import hashlib
import importlib.util
import itertools
import json
import math
import os
import random
import subprocess
import sys

W = os.path.dirname(os.path.abspath(__file__))
MODE = sys.argv[1] if len(sys.argv) > 1 else "plain"
FLAGS = {"plain": ["-I", "-B"], "O": ["-I", "-O", "-B"], "Werror": ["-I", "-B", "-W", "error"]}[MODE]
SCR = os.path.join(W, "tmp", "t_" + MODE)
os.makedirs(SCR, exist_ok=True)


def load(name):
    sp = importlib.util.spec_from_file_location(name, os.path.join(W, name + ".py"))
    m = importlib.util.module_from_spec(sp)
    sys.modules[name] = m
    sp.loader.exec_module(m)
    return m


synth = load("synth")
H = load("heldout_program")
M = load("matching_program")

RES = []
DIGEST = hashlib.sha256()


def check(name, cond, detail=""):
    ok = bool(cond)
    RES.append(ok)
    print(("PASS " if ok else "FAIL ") + name + ("" if ok else "  <<< " + str(detail)))


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol


def write(path, text):
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(text)


def jload(path):
    with open(path, "r", encoding="utf-8") as fh:
        return json.load(fh)


def rbytes(path):
    with open(path, "rb") as fh:
        return fh.read()


def rtext(path):
    with open(path, "r", encoding="utf-8") as fh:
        return fh.read()


def sha(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def cli(script, args):
    cmd = [sys.executable] + FLAGS + [os.path.join(W, script)] + args
    r = subprocess.run(cmd, capture_output=True, text=True)
    return r.returncode, r.stdout, r.stderr


def outsize(p):
    return os.path.getsize(p) if os.path.exists(p) else 0


def spec_of(**kw):
    base = {"id": "P01", "family": "F1", "unit": "audit row", "outcome": "VERIFIED", "variable": None,
            "group_variable": None, "group_a": None, "group_b": None, "cut": None, "hour_bin_a": None,
            "hour_bin_b": None, "stratifier": None, "k": None, "term_a": None, "term_b": None, "direction": "plus"}
    base.update(kw)
    return base


def world_dirs(w, tag):
    dd, sd = os.path.join(SCR, tag + "_d"), os.path.join(SCR, tag + "_s")
    os.makedirs(dd, exist_ok=True)
    os.makedirs(sd, exist_ok=True)
    write(dd + "/board.jsonl", w["disc"][0])
    write(dd + "/audit.md", w["disc"][1])
    write(sd + "/board.jsonl", w["seal"][0])
    write(sd + "/audit.md", w["seal"][1])
    return dd, sd


def mkctx(w):
    d = H.Part(w["disc"][0], w["disc"][1], "d")
    s = H.Part(w["seal"][0], w["seal"][1], "s")
    return H.Ctx(d, s)


OPTS = {"draws": 399, "decoys": 100, "cand": 200}


def run_one(ctx, pat, opts=None, run="H1"):
    spec = H.validate_pattern(pat)
    return H.run_pattern(spec, ctx, run, dict(opts or OPTS))


# ----------------------------------------------------------------------------- 1. derived variables
def t_derived():
    rd = H.row_derived
    cases = [("AUDIT-109", ("FIRST", "AUDIT-109", "CORE")), ("AUDIT-109R", ("LATER", "AUDIT-109", "CORE")),
             ("AUDIT-109-R2", ("LATER", "AUDIT-109", "CORE")), ("AUDIT-109Ra", ("LATER", "AUDIT-109", "CORE")),
             ("AUDIT-REV-12", ("FIRST", "AUDIT-REV-12", "REV")), ("AUDIT-REV-12-R", ("LATER", "AUDIT-REV-12", "REV")),
             ("AUDIT-REV", ("FIRST", "AUDIT-REV", "REV")), ("AUDIT-REV-R3b", ("LATER", "AUDIT-REV", "REV")),
             ("AUDIT-1a", ("FIRST", "AUDIT-1a", "CORE")), ("AUDIT-xy-7R2", ("LATER", "AUDIT-xy-7", "XY"))]
    for rid, exp in cases:
        check("row_derived " + rid, rd(rid) == exp, rd(rid))
    vc = H.verdict_class_of
    for s, e in [("FALSIFIED (was PARTIAL)", "FALSIFIED"), ("FRAGILE", "PARTIAL"), ("PARTIAL", "PARTIAL"),
                 ("VERIFIED", "VERIFIED"), ("verified", "OTHER"), ("n/a", "OTHER"), ("VERIFIED then FALSIFIED", "FALSIFIED"),
                 ("PARTIAL VERIFIED", "PARTIAL")]:
        check("verdict_class %r" % s, vc(s) == e)
    check("hour_bin 5,6,11,12,17,18,23,0", [H.hour_bin(h) for h in (5, 6, 11, 12, 17, 18, 23, 0)] ==
          ["0", "6", "6", "12", "12", "18", "18", "0"])
    audit = ("| Audit ID | Date/Time | Author | Target / Claim | Gates | Oracle | Nov | Verdict | Script |\n"
             "|---|---|---|---|---|---|---|---|---|\n"
             "| **AUDIT-5**, AUDIT-6 | 2026-11-21 10:05 | `bob` | a \\| b `x` | g | o | n | **PARTIAL** | s |\n"
             "| **AUDIT-REV-1** | 2026-11-21 09:59 | alice | c | g | o | n | VERIFIED | s |\n"
             "| **AUDIT-REV-1-R** | 2026-11-21 09:59 | alice | d | g | o | n | FRAGILE | s |\n"
             "| **AUDIT-9** | | alice | no time | g | o | n | VERIFIED | s |\n"
             "| nothing here | 2026-11-21 10:00 | alice | c | g | o | n | VERIFIED | s |\n"
             "| short | row |\n")
    rows, sk = H.load_audit_text(audit)
    check("audit parse count and skip reasons", len(rows) == 3 and sk == {"fewer_than_4_cells": 0, "no_id": 0, "no_minute_time": 1, "no_verdict_cell": 0}, (len(rows), sk))
    more = ("| AUDIT-7 | 2026-11-21 10:00 | x |\n"
            "| AUDIT-8 | 2026-11-21 10:00 | x | claim | VERIFIED gate | N1 | PARTIAL | s |\n"
            "| AUDIT-9 | 2026-11-21 10:00:30 | x | claim | g | o | n | VERIFIED | s |\n"
            "| AUDIT-10 | 2026-11-21 10:00 | x | claim | g | o | n | none here | s |\n"
            "| **AUDIT-11** | **`2026-11-21 10:01`** | x | claim | g | N2 | FRAGILE | FALSIFIED | s |\n"
            "|AUDIT-12| 2026-11-21 10:00 | x | claim | g | o | n | VERIFIED | s |\n"
            "| AUDIT-13 | 2026-11-21 10:02 | x | claim | VERIFIED | o | n | s |\n"
            "| AUDIT-14 | 2026-11-21 10:00 | x | claim | g | o | n | **PARTIAL** | s |\n"
            "| AUDIT-15 | 2026-11-21 10:00 | x | claim | g | N0 | s |\n")
    r2, sk2 = H.load_audit_text(more)
    got = {r["row_id"]: r["verdict"] for r in r2}
    check("PB6 verdict cell is the first verdict-word cell after the novelty cell", got.get("AUDIT-8") == "PARTIAL", got)
    check("PB6 must-fail: a row of fewer than 4 cells is counted and left out", "AUDIT-7" not in got and sk2["fewer_than_4_cells"] == 1, sk2)
    check("F3 a time written with seconds is kept and lands at its minute", got.get("AUDIT-9") == "VERIFIED" and [r["t"] for r in r2 if r["row_id"] == "AUDIT-9"] == [H.parse_time("2026-11-21 10:00")[0]], got)
    r9, sk9 = H.load_audit_text("| AUDIT-30 | 2026-11-21 10:00:59 | x | c | g | o | n | VERIFIED | s |\n| AUDIT-31 | 2026-11-21 10:00:5 | x | c | g | o | n | VERIFIED | s |\n| AUDIT-32 | 2026-11-21 | x | c | g | o | n | VERIFIED | s |\n| AUDIT-33 | 21/11/2026 10:00 | x | c | g | o | n | VERIFIED | s |\n")
    check("F3 a time with seconds 59 is read at minute 10:00", len(r9) == 1 and r9[0]["row_id"] == "AUDIT-30" and r9[0]["t"] == H.parse_time("2026-11-21 10:00")[0], r9)
    check("F3 must-fail: malformed times (one-digit seconds, date only, other layout) are left out and counted", sk9["no_minute_time"] == 3, sk9)
    check("PB6 must-fail: no verdict cell, counted", "AUDIT-10" not in got and sk2["no_verdict_cell"] == 2, sk2)
    check("PB6 time cell stripped of asterisks and backticks at its ends; after novelty N2 the first verdict-word cell is FRAGILE (PARTIAL), not the later FALSIFIED", got.get("AUDIT-11") == "PARTIAL", got)
    check("PB6 a line that does not start with a pipe and a space is not a row", "AUDIT-12" not in got and sum(sk2.values()) == 3, sk2)
    check("PB6 without a novelty cell the first verdict-word cell from position 5 is used", got.get("AUDIT-13") == "VERIFIED" and got.get("AUDIT-14") == "PARTIAL", got)
    mk = lambda i, rest: "| AUDIT-%d | 2026-11-21 10:00 | x | claim | %s |\n" % (i, rest)
    r5, sk5 = H.load_audit_text(mk(20, "g | ** `VERIFIED` | s") + mk(21, "g | x**VERIFIED | s") + mk(22, "g | verified | s") +
                                mk(23, "g | VERI*FIED | s") + mk(24, "PARTIAL | n1 | VERIFIED | s") + mk(25, "PARTIAL | * `N1` | VERIFIED | s") +
                                mk(26, "g | *  *` ` FALSIFIED text | s"))
    g5 = {r["row_id"]: r["verdict"] for r in r5}
    check("r5c leading asterisks, backticks and spaces are skipped before the verdict test", g5.get("AUDIT-20") == "VERIFIED" and g5.get("AUDIT-26") == "FALSIFIED", g5)
    check("r5c must-fail: a word that is not at the start once leading markup is skipped is not a verdict", "AUDIT-21" not in g5, g5)
    check("r5c must-fail: lower-case spelling is not a verdict", "AUDIT-22" not in g5, g5)
    check("r5c must-fail: nothing inside the word is removed", "AUDIT-23" not in g5, g5)
    check("r5c must-fail: lower-case n1 is not a novelty cell, so the first verdict cell from position 5 is used", g5.get("AUDIT-24") == "PARTIAL", g5)
    check("r5c a novelty cell with leading markup counts: the verdict is the cell after it", g5.get("AUDIT-25") == "VERIFIED", g5)
    check("r5c skip counts: three rows without a verdict cell", sk5["no_verdict_cell"] == 3, sk5)
    check("PB6 novelty cell with no later verdict cell: row is left out", "AUDIT-15" not in got, got)
    check("audit sorted by time then file order", [r["row_id"] for r in rows] == ["AUDIT-REV-1", "AUDIT-REV-1-R", "AUDIT-5"],
          [r["row_id"] for r in rows])
    check("audit first id of several", rows[2]["row_id"] == "AUDIT-5" and rows[2]["author"] == "bob")
    check("audit escaped bar kept in claim", "a | b" in rows[2]["claim_raw"], rows[2]["claim_raw"])
    check("audit round and key", rows[1]["round"] == "LATER" and rows[1]["tkey"] == "AUDIT-REV-1" and rows[0]["round"] == "FIRST")
    check("audit verdict classes", [r["verdict"] for r in rows] == ["VERIFIED", "PARTIAL", "PARTIAL"])
    check("terms regex single backticks only", H.terms_of("a `foo` b ``bar`` ```baz``` `qux-1`") == {"foo", "qux-1"},
          H.terms_of("a `foo` b ``bar`` ```baz``` `qux-1`"))


def mini_board(items, t0=1763755200):
    lines = []
    for i, (ag, dt, text) in enumerate(items):
        lines.append(json.dumps({"seq": i + 1, "agent": ag, "text": text, "time": synth.fmt_t(t0 + dt), "request_id": "x"}))
    return "\n".join(lines) + "\n"


EMPTY_AUDIT = "| Audit ID | Date/Time | Author | Target / Claim | G | O | N | Verdict | S |\n|---|---|---|---|---|---|---|---|---|\n"


def t_units():
    items = [("alice", 0, "hello"), ("bob", 10, "@alice ping `foo`"), ("carol", 20, "x"), ("alice", 75, "reply"),
             ("bob", 80, "@alice-x not a tag"), ("carol", 90, "  @carol self"), ("alice", 100, "@bob later"),
             ("bob", 400, "ok"), ("carol", 500, "@alice again")]
    part = H.Part(mini_board(items), EMPTY_AUDIT, "m")
    ctx = H.Ctx(part, part)
    sp = H.validate_pattern(spec_of(family="F2", unit="tagged post", outcome=None, cut=2, direction="minus"))
    u1 = H.part_units(sp, part, ctx, 1)
    check("tagged units: boundary, undefined gap, leading space", [x["seq"] for x in u1] == [2, 6, 7], [x["seq"] for x in u1])
    # post2 (bob) tags alice: next alice post is post 4 at +75 -> gap 65; posts between = 1
    # post6 tags carol: next carol post after index 5 is none -> dropped? carol posts at 3,6,9 -> post 9 at +500, gap 410
    # post7 tags bob: next bob post 8 at +400 -> gap 300 ; between 0
    d1 = {x["seq"]: x["payload"] for x in u1}
    check("F2 net 1 gap seconds", d1 == {2: 65, 6: 410, 7: 300}, d1)
    u2 = H.part_units(sp, part, ctx, 2)
    d2 = {x["seq"]: x["payload"] for x in u2}
    check("F2 net 2 posts between", d2 == {2: 1, 6: 2, 7: 0}, d2)
    check("F2 tagged post 9 has no later post of alice", 9 not in d1)
    # F7 spread
    items = []
    t = 0
    ag = ["a", "b", "c", "d"]
    for i in range(40):
        items.append((ag[i % 4], i * 5, "filler `vocabx` text"))
    base = len(items)
    items += [("a", 1000, "`zeta1` first"), ("b", 1010, "`zeta1`"), ("c", 1020, "`zeta1`"),
              ("b", 2000, "`zeta2` first"), ("c", 2100, "`zeta2`"), ("d", 5700, "`zeta2`"),
              ("a", 7000, "`zeta3` first"), ("b", 7010, "`zeta3`"), ("c", 11000, "`zeta3`"), ("d", 11020, "`zeta3`")]
    items += [(ag[i % 4], 12000 + i, "`zeta1` `zeta2` `zeta3` pad") for i in range(12)]
    p2 = H.Part(mini_board(items), EMPTY_AUDIT, "m")
    c2 = H.Ctx(p2, p2)
    check("vocabulary needs 10 posts", all(x in c2.vocab for x in ("vocabx", "zeta1", "zeta2", "zeta3")), c2.vocab)
    sp7 = H.validate_pattern(spec_of(family="F7", unit="term", outcome=None, cut=45, direction="plus"))
    for net, window, exp in ((1, 3600, {"vocabx": 1, "zeta1": 1, "zeta2": 0, "zeta3": 0}),
                             (2, 5400, {"vocabx": 1, "zeta1": 1, "zeta2": 1, "zeta3": 1})):
        us = H.part_units(sp7, p2, c2, net)
        got = {x["term"]: x["payload"] for x in us}
        check("F7 spread net %d window %d" % (net, window), got == exp, got)
    # note zeta1 posts after 12000 include agents d, a, b, c within the first hour of the term? first use is 1000 only.


def t_stats():
    D = H.D_arrays
    S = H.Spec()
    S.family, S.strat, S.k = 1, None, 1
    check("F1 difference of shares", close(D(S, [0, 1, 1, 0], [1, 1, 1, 0]), 0.25))
    S.family = 2
    check("F2 median even count", close(D(S, [1, 2, 3, 10], [5, 6]), 5.5 - 2.5))
    S.family = 1
    S.strat = "x"
    pa, sa = [1, 0, 0, 1, 1], ["u", "u", "v", "v", "w"]
    pb, sb = [1, 1, 0, 0], ["u", "v", "v", "z"]
    # strata u: A [1,0] B [1] ; v: A [0,1] B [1,0]; w only A; z only B
    num = (2 * 1 / 3) * (1.0 - 0.5) + (2 * 2 / 4) * (0.5 - 0.5)
    den = (2 * 1 / 3) + (2 * 2 / 4)
    check("Mantel-Haenszel drops strata with an empty side", close(D(S, pa, pb, sa, sb), num / den), D(S, pa, pb, sa, sb))
    S.strat = None
    S.family, S.k = 3, 1
    A = [("x", 1)] * 6 + [("y", 1)] * 3 + [("z", 1)]
    B = [("x", 1)] * 2 + [("y", 1)] * 8
    check("F3 top1", close(D(S, A, B), 0.8 - 0.6))
    S.k = 3
    check("F3 top3", close(D(S, A, B), 1.0 - 1.0))
    A2 = [("p", 1), ("q", 1)]
    check("F3 tie broken by label ascending", close(H.conc(A2, 1), 0.5))
    check("F3 weights", close(H.conc([("a", 5), ("b", 3), ("c", 2)], 1), 0.5))
    check("F6 constant gaps give -1", close(H.burst([4, 4, 4, 4]), -1.0))
    g = [1, 1, 1, 9]
    m = 3.0
    sd = math.sqrt(((2) ** 2 * 3 + 6 ** 2) / 4)
    check("F6 population sd", close(H.burst(g), (sd - m) / (sd + m)))
    check("F6 empty and zero", H.burst([]) == 0.0 and H.burst([0, 0]) == 0.0)
    # block length and lag-1 exact
    ser = [0, 1] * 15
    lag = H.lag1_exact(ser)
    check("lag-1 of an alternating series is near -1", lag < -0.9, float(lag))
    check("lag-1 undefined below 20 values", H.lag1_exact([0, 1] * 5) is None)
    check("lag-1 undefined with no variance", H.lag1_exact([1] * 30) is None)
    L, rho = H.block_length([1] * 20 + [0] * 20, 20, 400)
    check("block length with no variance on a side is 0.95 capped at n/8", rho == H.Fraction(95, 100) and L == min(39, 50), (L, rho))
    L2, rho2 = H.block_length([0, 1] * 20, None, 80)
    check("block length floor of 1 when rho is negative", L2 == 1 and rho2 == 0, (L2, rho2))
    chain = [0] * 10 + [1] * 10 + [0] * 10 + [1] * 10
    L3, rho3 = H.block_length(chain, None, 800)
    # residual products: compute by hand with fractions
    from fractions import Fraction as F
    mean = F(1, 2)
    res = [F(v) - mean for v in chain]
    r = sum(res[i] * res[i + 1] for i in range(39)) / sum(x * x for x in res)
    q = (1 + r) / (1 - r)
    expL = -((-q.numerator) // q.denominator)
    check("block length exact value", L3 == min(expL, 100) and rho3 == r, (L3, rho3, expL))
    # no pairs straddle the cut
    L4, rho4 = H.block_length([0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0], 8, 160)
    check("rho does not use pairs across the cut", rho4 == 0, rho4)


def t_seeds():
    k = H.seed_key("H1", "P03", "N2", "T", 17)
    check("seed key text", k == "pulse-check|v1|H1|P03|N2|T|17", k)
    exp = int.from_bytes(hashlib.sha256(k.encode("ascii")).digest()[:8], "big")
    check("seed from first 8 bytes big endian", random.Random(exp).random() == H.rng_for("H1", "P03", "N2", "T", 17).random())
    ok = False
    try:
        H.seed_key("H|1", "P03", "N2", "T", 1)
    except H.InputError:
        ok = True
    check("bar in a field is rejected", ok)
    # enumerate tuples of seed_keys_check.py for the held-out runs and compare with what the program asks for
    # published layout: this folder sits beside the frozen plan files, so seed_keys_check.py is in the parent folder (outside/pulse-check/)
    sk_cands = [os.path.join(W, "..", "seed_keys_check.py"), os.path.join(W, "seed_keys_check.py")]
    sk_path = next((c for c in sk_cands if os.path.isfile(c)), None)
    if sk_path is None:
        raise SystemExit("seed_keys_check.py not found. Looked in: %s. Put this folder directly under outside/pulse-check/, next to the frozen plan files." % ", ".join(os.path.normpath(c) for c in sk_cands))
    src = rtext(sk_path)
    cut = src.index("bad = [t for t in tests")
    ns = {}
    exec(compile(src[:cut], "seed_keys_check_head", "exec"), ns)
    plan = set(t for t in ns["tests"] if t[0] in ("H1", "H2"))
    asked = set()
    orig = H.rng_for

    def spy(run, unit, net, null, draw):
        asked.add((run, unit, net, null))
        return orig(run, unit, net, null, draw)
    H.rng_for = spy
    try:
        rng = random.Random(5)
        w = synth.build(rng, nd_rows=150, ns_rows=100, nd_posts=800, ns_posts=300, gap_fn=lambda g, r: 1 + int(r.expovariate(1 / 150.0)))
        ctx = mkctx(w)
        o = dict(OPTS)
        o["draws"] = 3
        o["decoys"] = 100
        for rn in ("H1", "H2"):
            run_one(ctx, spec_of(id="P02", cut=100, outcome="PARTIAL"), o, rn)
    finally:
        H.rng_for = orig
    check("every key tuple the program uses is enumerated by seed_keys_check.py", asked and asked <= plan, sorted(asked - plan)[:3])
    want = set()
    for rn in ("H1", "H2"):
        for n in ("N1", "N2"):
            for nl in ("S", "T"):
                want.add((rn, "P02", n, nl))
        for d in range(1, 101):
            for nl in ("G", "H"):
                want.add((rn, "P02-D%03d" % d, "NA", nl))
    check("program uses exactly the P02 tuples of the plan", asked == want, (len(asked), len(want)))


# ----------------------------------------------------------------------------- 2. independent reference for F1 cut
def reference_f1_cut(w, cut_time, outcome, run, pid, draws, ndec, ncand):
    """Independent re-implementation of net 1 for F1 rows with a clock-time cut, both nulls and both decoy kinds."""
    def rows_of(text):
        out = []
        for i, ln in enumerate(text.splitlines()[2:]):
            c = [x.strip().strip("*") for x in ln.strip().strip("|").split("|")]
            t = H.parse_time(c[1])[0]
            hb = H.hour_bin(H.parse_time(c[1])[2])
            out.append((t, i, c[2], hb, 1 if c[7].strip("*") == outcome else 0))
        out.sort(key=lambda x: (x[0], x[1]))
        return out
    dr, sr = rows_of(w["disc"][1]), rows_of(w["seal"][1])
    ct = H.parse_time(cut_time)[0]
    A = [r for r in dr if r[0] < ct]
    units = A + sr
    lab = [0] * len(A) + [1] * len(sr)
    y = [r[4] for r in units]
    n = len(y)

    def D(v):
        a = [v[i] for i in range(n) if lab[i] == 0]
        b = [v[i] for i in range(n) if lab[i] == 1]
        return sum(b) / len(b) - sum(a) / len(a)
    obs = D(y)
    cells = {}
    for i, r in enumerate(units):
        cells.setdefault(r[2] + "|" + r[3], []).append(i)
    cs = ct_ = 0
    for d in range(1, draws + 1):
        key = "pulse-check|v1|%s|%s|N1|S|%d" % (run, pid, d)
        rnd = random.Random(int.from_bytes(hashlib.sha256(key.encode()).digest()[:8], "big"))
        z = list(y)
        for k in sorted(cells):
            sub = [z[i] for i in cells[k]]
            rnd.shuffle(sub)
            for i, v in zip(cells[k], sub):
                z[i] = v
        if D(z) >= obs - 1e-12:
            cs += 1
        key = "pulse-check|v1|%s|%s|N1|T|%d" % (run, pid, d)
        rnd = random.Random(int.from_bytes(hashlib.sha256(key.encode()).digest()[:8], "big"))
        nb = n // 4
        bl = [y[i * 4:(i + 1) * 4] for i in range(nb)]
        rnd.shuffle(bl)
        z = [v for b in bl for v in b] + y[nb * 4:]
        if D(z) >= obs - 1e-12:
            ct_ += 1
    # decoys on all rows (discovery then sealed)
    allrows = dr + sr
    nd = len(dr)
    base = [r[4] for r in allrows]
    nn = len(base)
    return obs, cs + 1, ct_ + 1, nd, base, nn


def reference_decoys(base, nd, run, pid, kind, L, ndec, ncand):
    nn = len(base)
    effs = []
    for d in range(1, ndec + 1):
        did = "%s-D%03d" % (pid, d)
        key = "pulse-check|v1|%s|%s|NA|%s|201" % (run, did, kind)
        rnd = random.Random(int.from_bytes(hashlib.sha256(key.encode()).digest()[:8], "big"))
        if kind == "G":
            s = rnd.randint(1, nn - 1)
            z = base[s:] + base[:s]
        else:
            nb = nn // L
            bl = [base[i * L:(i + 1) * L] for i in range(nb)]
            rnd.shuffle(bl)
            z = [v for b in bl for v in b] + base[nb * L:]
        best = None
        for k in range(1, ncand + 1):
            key = "pulse-check|v1|%s|%s|NA|%s|%d" % (run, did, kind, k)
            r2 = random.Random(int.from_bytes(hashlib.sha256(key.encode()).digest()[:8], "big"))
            c = r2.randint(15, nd - 15)
            dv = sum(z[c:nd]) / (nd - c) - sum(z[:c]) / c
            if best is None or abs(dv) > abs(best[0]):
                best = (dv, c)
        dv, c = best
        sg = 1 if dv >= 0 else -1
        effs.append(sg * (sum(z[nd:]) / (nn - nd) - sum(z[:c]) / c))
    return sorted(effs)


def t_reference():
    rng = random.Random(77)
    w = synth.build(rng, nd_rows=120, ns_rows=60, nd_posts=400, ns_posts=150,
                    gap_fn=lambda g, r: 1 + int(r.expovariate(1 / 300.0)),
                    verdict_fn=lambda r, rg: "VERIFIED" if rg.random() < (0.4 if r < 70 else 0.75) else "PARTIAL")
    ctx = mkctx(w)
    dposts = ctx.disc.posts
    cut_time = synth.fmt_t(dposts[250]["t"])[:16]
    pat = spec_of(cut=cut_time, outcome="VERIFIED")
    o = dict(OPTS)
    o["draws"] = 199
    r = run_one(ctx, pat, o)
    obs, cs, ctt, nd, base, nn = reference_f1_cut(w, cut_time, "VERIFIED", "H1", "P01", 199, 100, 200)
    n1 = r["nets"]["N1"]
    check("reference: net 1 D", close(n1["D"], obs), (n1["D"], obs))
    check("reference: shuffled-null count", n1["p_shuffled_count"] == cs, (n1["p_shuffled_count"], cs))
    check("reference: time-structure count", n1["p_time_structure_count"] == ctt, (n1["p_time_structure_count"], ctt))
    L = r["block_decoy_length"]
    effs = reference_decoys(base, nd, "H1", "P01", "G", 1, 100, 200)
    got = r["decoy_primary"]["effects_sorted"]
    check("reference: 100 shift-decoy effects match", len(got) == 100 and all(close(a, b) for a, b in zip(effs, got)))
    effb = reference_decoys(base, nd, "H1", "P01", "H", L, 100, 200)
    gotb = r["decoy_block"]["effects_sorted"]
    check("reference: 100 block-decoy effects match", len(gotb) == 100 and all(close(a, b) for a, b in zip(effb, gotb)))
    thr = got[94] if r["pass_level"].startswith("95") else got[98]
    check("pass level index", r["decoy_primary"]["threshold"] == thr)
    check("capacity facts recorded: pooled units and full blocks", n1["units_pooled"] == len(base) - (len(base) - nd) + sum(1 for _ in range(0)) + (len(base) - nd) - (nd - n1["units_a"]) and n1["full_blocks"] == n1["units_pooled"] // 4,
          (n1["units_pooled"], n1["units_a"], nd))
    DIGEST.update(json.dumps(r, sort_keys=True).encode())


# ----------------------------------------------------------------------------- 3. CLI, refusals
def t_cli():
    rng = random.Random(11)
    w = synth.build(rng, nd_rows=120, ns_rows=60, nd_posts=400, ns_posts=150,
                    gap_fn=lambda g, r: 1 + int(r.expovariate(1 / 300.0)))
    dd, sd = world_dirs(w, "cli")
    ctx = mkctx(w)
    cut_seq = ctx.disc.posts[200]["seq"]
    good = [spec_of(id="P01", cut=cut_seq, outcome="VERIFIED"),
            spec_of(id="P02", group_variable="audit_category", group_a="CORE", group_b="REV", outcome="PARTIAL")]
    pp = os.path.join(SCR, "pat.json")

    def runcli(plist, sha_override=None, extra=None, out="out.json", raw=None):
        text = raw if raw is not None else json.dumps(plist)
        write(pp, text)
        hh = sha_override or sha(pp)
        op = os.path.join(SCR, out)
        if os.path.exists(op):
            write(op, "")
        args = ["--discovery", dd, "--sealed", sd, "--patterns", pp, "--patterns-sha256", hh, "--run", "H1", "--out", op,
                "--draws", "49", "--decoys", "100", "--candidates", "200"]
        rc, so, se = cli("heldout_program.py", args + (extra or []))
        return rc, so, se, op
    rc, so, se, op = runcli(good)
    check("good patterns run, exit 0", rc == 0, se)
    if rc == 0:
        res = jload(op)
        check("output carries hashes and 2 patterns", len(res["patterns"]) == 2 and res["plan_conformant"] is False and
              len(res["patterns_sha256"]) == 64)
        check("output has seed key text and both nulls and labels",
              all(k in res["patterns"][0] for k in ("seed_key_template", "seed_key_examples", "labels", "status", "nets")))
        n1 = res["patterns"][0]["nets"]["N1"]
        check("net result has D, both p-values, lag and pass level", all(k in n1 for k in ("D", "p_shuffled", "p_time_structure")) and
              "lag1_discovery" in res["patterns"][0] and "pass_level" in res["patterns"][0])
        check("both decoy readings reported", "decoy_primary" in res["patterns"][0] and "decoy_block" in res["patterns"][0])
        DIGEST.update(json.dumps(res["patterns"], sort_keys=True).encode())
        rc2, so2, se2, op2 = runcli(good, out="out2.json")
        check("rerun gives identical bytes", sha(op) == sha(op2))
    # hash mismatch
    rc, so, se, op = runcli(good, sha_override="0" * 64, out="refused1.json")
    check("hash mismatch refused with exit 3 and no output", rc == 3 and not outsize(op), (rc, se))
    refuse_cases = {
        "pattern outside menu: family F9": [spec_of(family="F9")],
        "outside menu: outcome unknown": [spec_of(outcome="ACCEPTED", cut=cut_seq)],
        "outside menu: F3 k of 2": [spec_of(family="F3", unit="audit row", outcome=None, group_variable="Author", k=2, cut=cut_seq)],
        "outside menu: F3 with group values": [spec_of(family="F3", unit="audit row", outcome=None, group_variable="Author",
                                                         group_a="a", group_b="b", k=1)],
        "outside menu: unit unknown": [spec_of(unit="paragraph", cut=cut_seq)],
        "outside menu: cut outside discovery": [spec_of(cut=999999)],
        "outside menu: cut time outside discovery": [spec_of(cut="2030-01-01 00:00")],
        "outside menu: stratifier equals grouping variable": [spec_of(group_variable="audit_category", group_a="CORE", group_b="REV",
                                                                      stratifier="audit_category")],
        "outside menu: stratifier on F3": [spec_of(family="F3", unit="audit row", outcome=None, group_variable="Author", k=1,
                                                   cut=cut_seq, stratifier="round")],
        "outside menu: F5 with a cut": [spec_of(family="F5", unit="post", outcome=None, term_a="term01", term_b="term02", cut=cut_seq)],
        "outside menu: F7 group values": [spec_of(family="F7", unit="term", outcome=None, group_variable="agent", group_a="a", group_b="b")],
        "outside menu: hour bin 7": [spec_of(hour_bin_a=7, hour_bin_b=12)],
        "outside menu: cut and bins together": [spec_of(cut=cut_seq, hour_bin_a=0, hour_bin_b=6)],
        "outside menu: round grouping on posts": [spec_of(unit="post", outcome="brief", group_variable="round", group_a="FIRST", group_b="LATER")],
        "outside menu: bad direction": [spec_of(cut=cut_seq, direction="up")],
        "outside menu: bad id": [spec_of(id="P09", cut=cut_seq)],
        "outside menu: F1 rows with kind outcome": [spec_of(outcome="brief", cut=cut_seq)],
        "outside menu: F5 term not in vocabulary": [spec_of(family="F5", unit="post", outcome=None, term_a="nosuchterm", term_b="term02")],
        "not a list": {"a": 1},
    }
    list_level = {"not a list"}
    for name, plist in refuse_cases.items():
        rc, so, se, op = runcli(plist, out="refused_x.json")
        if name in list_level:
            check("list refused (exit 4, no output): " + name, rc == 4 and outsize(op) == 0, (rc, se.strip()[:80]))
        else:
            rr = jload(op)["patterns"] if rc == 0 else []
            check("pattern refused alone, reported with a reason (exit 0): " + name,
                  rc == 0 and len(rr) == len(plist) and rr[0]["status"] == "REFUSED" and bool(rr[0].get("reason")), (rc, se.strip()[:80]))
    # PB5: one refused pattern does not stop the others, and still counts towards the 5
    mixed = [spec_of(id="P01", cut=cut_seq, outcome="VERIFIED"), spec_of(id="P02", family="F9"), spec_of(id="P03", cut=cut_seq, outcome="PARTIAL")]
    rc, so, se, op = runcli(mixed, out="mixed.json")
    mm = jload(op)["patterns"] if rc == 0 else []
    check("PB5 mixed list: refused pattern reported, the other two ran", rc == 0 and [x["status"] == "REFUSED" for x in mm] == [False, True, False], (rc, se))
    five_one_bad = [spec_of(id="P0%d" % i, cut=cut_seq + i) for i in (1, 2, 3)] + [spec_of(id="P04", family="F9")]
    six = five_one_bad + [spec_of(id="P05", family="F2", unit="tagged post", outcome=None, cut=cut_seq), spec_of(id="P06", cut=cut_seq)]
    rc, so, se, op = runcli(six, out="refused_x.json")
    rr = jload(op)["patterns"] if rc == 0 else []
    check("P-c six entries: exit 0, the sixth is refused by the cap, the pattern-level refusals used slots",
          rc == 0 and len(rr) == 6 and rr[5]["status"] == "REFUSED" and rr[5]["refusal_kind"] == "cap" and rr[3]["refusal_kind"] == "pattern" and rr[4]["status"] != "REFUSED", [x["status"] for x in rr])
    fam_bad = [spec_of(id="P0%d" % i, family="F1", unit="paragraph") for i in (1, 2, 3, 4)]
    rc, so, se, op = runcli(fam_bad, out="refused_x.json")
    rr = jload(op)["patterns"] if rc == 0 else []
    check("P-c fourth pattern of one family: refused by the cap, the first three by their own rule",
          rc == 0 and [x["refusal_kind"] for x in rr] == ["pattern", "pattern", "pattern", "cap"], [x.get("refusal_kind") for x in rr])
    dup = [spec_of(id="P01", cut=cut_seq), spec_of(id="P01", cut=cut_seq + 5), spec_of(id="P02", cut=cut_seq + 9)]
    rc, so, se, op = runcli(dup, out="refused_x.json")
    rr = jload(op)["patterns"] if rc == 0 else []
    check("P-c repeated id after the first is refused by the cap and uses no slot; the rest run",
          rc == 0 and [x.get("refusal_kind") for x in rr] == [None, "cap", None] and rr[0]["status"] != "REFUSED", [x["status"] for x in rr])
    seven = [spec_of(id="P0%d" % (i % 5 + 1), cut=cut_seq + i, family=("F1" if i < 3 else "F2"), unit=("audit row" if i < 3 else "tagged post"),
                     outcome=("VERIFIED" if i < 3 else None)) for i in range(7)]
    seven = [dict(x, id=("P0%d" % (i + 1)) if i < 5 else ("P0%d" % (i - 4))) for i, x in enumerate(seven)]
    rc, so, se, op = runcli(seven, out="refused_x.json")
    rr = jload(op)["patterns"] if rc == 0 else []
    tested = [x for x in rr if x["status"] != "REFUSED"]
    check("P-c never more than 5 patterns tested (7 entries, 2 repeated ids)", rc == 0 and len(tested) <= 5 and len(rr) == 7, [x["status"] for x in rr])
    fams = {}
    for x in tested:
        fams[x["family"]] = fams.get(x["family"], 0) + 1
    check("P-c never more than 3 tested per family", all(v <= 3 for v in fams.values()), fams)
    # PB5 spellings
    canon = [spec_of(id="P01", cut=cut_seq, outcome="VERIFIED", direction="plus")]
    spelled = [dict(spec_of(id=" p01 ", cut=cut_seq, outcome=" verified ", direction=" PLUS ", family=" f1 ", unit="AUDIT_Row"))]
    rc, so, se, op = runcli(canon, out="canon.json")
    rc2, so2, se2, op2 = runcli(spelled, out="spelled.json")
    strip_hash = lambda f: {k: v for k, v in jload(f).items() if k not in ("patterns_sha256",)}
    check("PB5 spellings trimmed and case-insensitive give the same result as the canonical spelling",
          rc == 0 and rc2 == 0 and strip_hash(op) == strip_hash(op2), (rc, rc2, se2))
    cat1 = [spec_of(id="P01", group_variable="Audit_Category", group_a=" core ", group_b="rev", outcome="PARTIAL")]
    cat2 = [spec_of(id="P01", group_variable="audit_category", group_a="CORE", group_b="REV", outcome="PARTIAL")]
    rc, so, se, op = runcli(cat1, out="canon.json")
    rc2, so2, se2, op2 = runcli(cat2, out="spelled.json")
    check("PB5 round and category group values match case-insensitively", rc == 0 and rc2 == 0 and strip_hash(op) == strip_hash(op2), (rc, rc2))
    bad = [spec_of(id="P01", cut=cut_seq, outcome="VERIFYD")]
    rc, so, se, op = runcli(bad, out="canon.json")
    check("PB5 must-fail: a misspelling that is not a case variant is still refused", rc == 0 and jload(op)["patterns"][0]["status"] == "REFUSED")
    check("PB1 --strata-reading and --undefined-decoy no longer exist (exit 2)",
          runcli(canon, extra=["--strata-reading", "literal"], out="canon.json")[0] == 2 and
          runcli(canon, extra=["--undefined-decoy", "pass"], out="canon.json")[0] == 2)
    rc, so, se, op = runcli(None, raw="not json at all", out="refused_y.json")
    check("patterns file that is not JSON: exit 2", rc == 2, (rc, se))
    args = ["--discovery", dd + "_nope", "--sealed", sd, "--patterns", pp, "--patterns-sha256", sha(pp), "--run", "H1", "--out", op]
    rc, so, se = cli("heldout_program.py", args)
    check("missing pack folder: exit 2", rc == 2, (rc, se))
    rc, so, se = cli("heldout_program.py", ["--bogus"])
    check("bad command line: exit 2", rc == 2)
    # normal form: swapped groups flip the direction
    swapped = [spec_of(id="P01", group_variable="audit_category", group_a="REV", group_b="CORE", outcome="PARTIAL", direction="plus")]
    straight = [spec_of(id="P01", group_variable="audit_category", group_a="CORE", group_b="REV", outcome="PARTIAL", direction="minus")]
    o = dict(OPTS)
    o["draws"] = 49
    r1 = run_one(ctx, swapped[0], o)
    r2 = run_one(ctx, straight[0], o)
    strip = lambda r: {k: v for k, v in r.items() if k != "swapped_to_text_order"}
    check("groups out of text order are swapped and direction flipped", r1["swapped_to_text_order"] and
          json.dumps(strip(r1), sort_keys=True) == json.dumps(strip(r2), sort_keys=True))
    s1 = run_one(ctx, spec_of(hour_bin_a=6, hour_bin_b=12, outcome="PARTIAL"), o)
    check("hour bins compare as text: 12 sorts before 6", s1["hour_bin_a"] == "12" and s1["hour_bin_b"] == "6" and s1["swapped_to_text_order"])


# ----------------------------------------------------------------------------- 4. planted, null and serial packs
GAP2D = lambda g, r: 1 + int(r.expovariate(1 / 160.0))


def survivors(pat, worlds, opts=None, run="H1"):
    out = []
    for w in worlds:
        r = run_one(mkctx(w), pat, opts, run)
        out.append(r)
    return out


def t_plants():
    o = dict(OPTS)
    o["draws"] = 399

    # F1 grouped by audit category: REV rows mostly VERIFIED, CORE rows mostly PARTIAL. Strata Author x hour bin mix both.
    def mk_cat(seed, plant):
        rng = random.Random(seed)
        cats = {}

        def cat_fn(r, rg):
            c = "REV" if rg.random() < 0.5 else "CORE"
            cats[r] = c
            return c

        def verdict_fn(r, rg):
            p = 0.9 if cats[r] == "REV" else 0.3
            if not plant:
                p = 0.6
            return "VERIFIED" if rg.random() < p else "PARTIAL"
        return synth.build(rng, nd_rows=210, ns_rows=100, nd_posts=800, ns_posts=300, gap_fn=GAP2D, cat_fn=cat_fn, verdict_fn=verdict_fn)
    pat = spec_of(group_variable="audit_category", group_a="CORE", group_b="REV", outcome="VERIFIED", direction="plus")
    worlds = [mk_cat(100 + i, True) for i in range(6)]
    rs = survivors(pat, worlds, o)
    found = sum(1 for r in rs if r["survivor"])
    check("planted F1 group-by-category pattern found in at least 5 of 6 packs", found >= 5, (found, [r["status"] for r in rs]))
    check("planted: all four p-values small on those packs", sum(1 for r in rs if r["all_four_p_at_most_1_over_80"]) >= 5)
    wrong = dict(pat)
    wrong["direction"] = "minus"
    rs2 = survivors(wrong, worlds, o)
    check("must-fail: same plant with reversed direction is never a survivor", not any(r["survivor"] for r in rs2))
    DIGEST.update(json.dumps([r["nets"] for r in rs], sort_keys=True).encode())
    nulls = [mk_cat(300 + i, False) for i in range(12)]
    rs3 = survivors(pat, nulls, o)
    check("no-structure packs: F1 group pattern flagged in 0 of 12", not any(r["survivor"] for r in rs3), [r["status"] for r in rs3])
    # serially correlated verdicts, no category effect

    def mk_chain(seed):
        rng = random.Random(seed)
        state = {"y": 1}

        def vf(r, rg):
            stay = 0.95 if state["y"] == 1 else 0.8833
            if rg.random() >= stay:
                state["y"] = 1 - state["y"]
            return "VERIFIED" if state["y"] else "PARTIAL"
        return synth.build(rng, nd_rows=210, ns_rows=100, nd_posts=800, ns_posts=300, gap_fn=GAP2D, verdict_fn=vf,
                           cat_fn=lambda r, rg: "REV" if rg.random() < 0.5 else "CORE")
    ch = [mk_chain(500 + i) for i in range(12)]
    rs4 = survivors(pat, ch, o)
    check("serially correlated packs (lag 0.83), no effect: F1 group pattern flagged in 0 of 12", not any(r["survivor"] for r in rs4),
          [r["status"] for r in rs4])
    lags = [r["lag1_discovery"] for r in rs4 if r.get("lag1_discovery") is not None]
    check("chain packs show a high measured lag-1", lags and sum(lags) / len(lags) > 0.6, lags[:4])
    check("pass level reported for every pattern", all("pass_level" in r for r in rs4 if r["status"] in ("NOT_SHOWN", "SURVIVOR")))

    # F6: one agent bursty, another regular. Group form on posts, agents. Literal strata make this degenerate; alt reading finds it.
    # build bursty agent through post-time structure: ag-alpha posts come in clumps of 4
    def mk_clump(seed, plant):
        rng = random.Random(seed)
        agents = []
        gaps = []
        i = 0
        total = 1100
        while len(agents) < total:
            if plant and rng.random() < 0.5:
                for _ in range(rng.randint(3, 5)):
                    agents.append("ag-alpha")
                    gaps.append(2)
                agents.append("ag-bravo")
                gaps.append(1 + int(rng.expovariate(1 / 400.0)))
            else:
                agents.append(rng.choice(["ag-alpha", "ag-bravo"]))
                gaps.append(1 + int(rng.expovariate(1 / 150.0)))
        return synth.build(rng, nd_rows=800, ns_rows=300, nd_posts=800, ns_posts=300, agent_fn=lambda g, rg: agents[g],
                           gap_fn=lambda g, rg: gaps[g])
    p6 = spec_of(family="F6", unit="post", outcome=None, group_variable="agent", group_a="ag-alpha", group_b="ag-bravo", direction="minus")
    # alpha is bursty (large burstiness), bravo is regular: B minus A is negative
    w6 = [mk_clump(700 + i, True) for i in range(4)]
    alt = dict(o)
    ra = survivors(p6, w6, alt)
    check("PB1 must-change: F6 two-agent pattern no longer has p = 1 under the shuffled null (agent dropped from the strata)",
          all(r["nets"]["N1"].get("p_shuffled", 1.0) < 1.0 for r in ra if r["status"] != "CAPACITY_FAIL"), [r["nets"]["N1"].get("p_shuffled") for r in ra])
    check("F6 two-agent plant: net 1 D is large and negative on every pack",
          all(r["nets"]["N1"]["D"] < -0.2 for r in ra if r["nets"]["N1"].get("D") is not None), [r["nets"]["N1"].get("D") for r in ra])
    check("F6 two-agent plant found (alternative strata reading) in at least 3 of 4 packs",
          sum(1 for r in ra if r["all_four_p_at_most_1_over_80"]) >= 3, [(r["status"], r["nets"]["N1"].get("p_shuffled"), r["nets"]["N1"].get("p_time_structure"), r["nets"]["N2"], r["decoy_primary"].get("threshold"), r["effect_in_direction"], r["pass_level"]) for r in ra])
    nul6 = [mk_clump(900 + i, False) for i in range(6)]
    rn6 = survivors(p6, nul6, alt)
    check("F6 no-structure packs: 0 of 6 flagged", not any(r["survivor"] for r in rn6))

    # F5 co-occurrence: term pair appears together more than independence; no decoy defined for F5.
    def mk_f5(seed, plant):
        rng = random.Random(seed)

        def terms_fn(g, rg, ag):
            ts = [t for t in synth.VOCAB if rg.random() < 0.15 and t not in ("term01", "term02")]
            if plant and rg.random() < 0.12:
                ts += ["term01", "term02"]
            else:
                if rg.random() < 0.06:
                    ts.append("term01")
                if rg.random() < 0.06:
                    ts.append("term02")
            return ts
        return synth.build(rng, nd_rows=400, ns_rows=300, nd_posts=800, ns_posts=300, gap_fn=GAP2D, terms_fn=terms_fn)
    p5 = spec_of(family="F5", unit="post", outcome=None, term_a="term01", term_b="term02", direction="plus")
    w5 = [mk_f5(1100 + i, True) for i in range(4)]
    r5 = survivors(p5, w5, o)
    check("PB2a F5 plant: all four p small, decoy defined (term-pair candidates) and the pattern survives in at least 3 of 4 packs",
          all(r["all_four_p_at_most_1_over_80"] for r in r5) and all(r["decoy_primary"]["defined"] for r in r5) and sum(1 for r in r5 if r["survivor"]) >= 3,
          [(r["status"], r["labels"], r["effect_in_direction"], r["decoy_primary"].get("threshold"), r["floor"]) for r in r5])
    check("PB2a F5 decoy effects: 100 values, both readings defined", all(len(r["decoy_primary"]["effects_sorted"]) == 100 and r["decoy_block"]["defined"] for r in r5))
    reversed5 = dict(p5)
    reversed5["direction"] = "minus"
    r5m = survivors(reversed5, w5, o)
    check("must-fail: the F5 plant with the opposite direction is never a survivor", not any(r["survivor"] for r in r5m))
    n5 = [mk_f5(1300 + i, False) for i in range(10)]
    r5n = survivors(p5, n5, o)
    check("F5 no-structure packs: 0 of 10 flagged", not any(r["survivor"] for r in r5n),
          [(r["nets"]["N1"].get("p_shuffled"), r["nets"]["N1"].get("p_time_structure"), r["nets"]["N2"].get("p_shuffled"), r["nets"]["N2"].get("p_time_structure")) for r in r5n])

    # F4: PARTIAL to VERIFIED transitions by hour bin of the second row. Net 2 uses verdict posts.
    def mk_f4(seed, plant):
        rng = random.Random(seed)

        def row_fn(r, rg, hist, post):
            open_ = hist.setdefault("open", [])
            hb = (post["t"] // 3600 % 24) // 6 * 6
            if open_ and rg.random() < 0.6:
                tk = open_.pop(rg.randrange(len(open_)))
                cnt = hist["cnt"] = hist.get("cnt", 0) + 1
                pv = (0.9 if hb == 0 else 0.1) if plant else 0.5
                v = "VERIFIED" if rg.random() < pv else "PARTIAL"
                if v == "PARTIAL":
                    open_.append(tk + "R")
                return ("AUDIT-%s-R%d" % (tk.split("R")[0], cnt), v, "CORE")
            tk = str(1000 + r)
            v = "PARTIAL" if rg.random() < 0.8 else "VERIFIED"
            if v == "PARTIAL":
                open_.append(tk)
            return ("AUDIT-%s" % tk, v, "CORE")
        return synth.build(rng, nd_rows=500, ns_rows=300, nd_posts=800, ns_posts=500, gap_fn=lambda g, rg: 1 + int(rg.expovariate(1 / 100.0)),
                           row_fn=row_fn, flip=0.0)
    w4 = [mk_f4(1500 + i, True) for i in range(3)]
    o4 = dict(alt)
    r4 = survivors(spec_of(family="F4", unit="pair", outcome=None, hour_bin_a=0, hour_bin_b=6, direction="minus"), w4, o4)
    ok = [r for r in r4 if r["status"] != "CAPACITY_FAIL"]
    check("F4 planted bin contrast: net 1 D has the planted sign where capacity allows", ok and all(r["nets"]["N1"]["D"] < 0 for r in ok),
          [(r["status"], r["nets"]["N1"].get("D")) for r in r4])

def t_plants2():
    """Hour-bin and concentration plants, with the literal strata and with the alternative reading."""
    o = dict(OPTS)
    alt = dict(OPTS)

    def clocked(seed, plant, what):
        rng = random.Random(seed)
        st = {"t": synth.START}

        def gap_fn(g, rg):
            hb = (st["t"] // 3600 % 24) // 6 * 6
            mean = 60.0 if hb == 6 else (300.0 if hb == 12 else 160.0)
            if not (plant and what == "gap"):
                mean = 160.0
            d = 1 + int(rg.expovariate(1 / mean))
            st["t"] += d
            return d

        def agent_fn(g, rg):
            hb = (st["t"] // 3600 % 24) // 6 * 6
            if plant and what == "conc" and hb == 6 and rg.random() < 0.6:
                return "ag-alpha"
            return rg.choice(synth.AGENTS)
        rows = {}

        def row_fn(r, rg, hist, post):
            hb = (post["t"] // 3600 % 24) // 6 * 6
            p = 0.9 if (plant and what == "rate" and hb == 6) else (0.2 if (plant and what == "rate") else 0.55)
            return ("AUDIT-%d" % (1000 + r), "VERIFIED" if rg.random() < p else "PARTIAL", "CORE")
        return synth.build(rng, nd_rows=700, ns_rows=250, nd_posts=800, ns_posts=(1100 if what == "gap" else 500), gap_fn=gap_fn, agent_fn=agent_fn,
                           row_fn=row_fn, long_p=0.0, tag_fn=lambda g, rg, ag: rg.choice(synth.AGENTS) if rg.random() < 0.45 else None)
    # F3 concentration of posts by agent, hour bins 12 (A) and 6 (B)
    p3 = spec_of(family="F3", unit="post", outcome=None, group_variable="agent", k=1, hour_bin_a=12, hour_bin_b=6, direction="plus")
    w3 = [clocked(2100 + i, True, "conc") for i in range(4)]
    ra = survivors(p3, w3, alt)
    check("F3 planted agent concentration across hour bins: all four p small in at least 3 of 4 packs",
          sum(1 for r in ra if r["all_four_p_at_most_1_over_80"]) >= 3,
          [(r["status"], r["nets"]["N1"].get("D"), r["nets"]["N1"].get("p_shuffled"), r["nets"]["N1"].get("p_time_structure"),
            r["nets"]["N2"].get("p_shuffled"), r["nets"]["N2"].get("p_time_structure")) for r in ra])
    check("F3 planted pattern is a survivor in at least 2 of 4 packs ", sum(1 for r in ra if r["survivor"]) >= 2,
          [(r["status"], r["effect_in_direction"], r["decoy_primary"].get("threshold")) for r in ra])
    nul = [clocked(2300 + i, False, "conc") for i in range(6)]
    rn = survivors(p3, nul, alt)
    check("F3 no-structure packs: 0 of 6 flagged ", not any(r["survivor"] for r in rn), [r["status"] for r in rn])
    # F1 rate by hour bin on audit rows
    p1 = spec_of(outcome="VERIFIED", hour_bin_a=12, hour_bin_b=6, direction="plus")
    w1 = [clocked(2500 + i, True, "rate") for i in range(4)]
    ra1 = survivors(p1, w1, alt)
    check("PB1 must-change: F1 hour-bin pattern no longer has p = 1 under the shuffled null", all(r["nets"]["N1"]["p_shuffled"] < 1.0 for r in ra1))
    check("F1 planted rate by hour bin is a survivor in at least 3 of 4 packs ", sum(1 for r in ra1 if r["survivor"]) >= 3,
          [(r["status"], r["nets"]["N1"].get("D"), r["nets"]["N2"].get("p_shuffled")) for r in ra1])
    nul1 = [clocked(2700 + i, False, "rate") for i in range(6)]
    rn1 = survivors(p1, nul1, alt)
    check("F1 hour-bin no-structure packs: 0 of 6 flagged", not any(r["survivor"] for r in rn1), [r["status"] for r in rn1])
    # F2: net 1 sign only (net 2 counts posts, which the plant does not move)
    p2 = spec_of(family="F2", unit="tagged post", outcome=None, hour_bin_a=12, hour_bin_b=6, direction="minus")
    w2 = [clocked(2900 + i, True, "gap") for i in range(4)]
    r2 = survivors(p2, w2, alt)
    valid = [r for r in r2 if r["nets"]["N1"].get("units_a", 0) >= 15 and r["nets"]["N1"].get("units_b", 0) >= 15 and "D" in r["nets"]["N1"]]
    check("F2 planted gap contrast: all 4 packs have both hour bins in the sealed part", len(valid) == 4, [r["nets"]["N1"] for r in r2])
    check("F2 planted gap contrast: net 1 D negative and shuffled-null p at most 1/80 in all 4 packs; block-null p at most 0.05 in all 4 (the block null has little power here)",
          all(r["nets"]["N1"]["D"] < 0 and r["nets"]["N1"]["p_shuffled"] <= 1 / 80 and r["nets"]["N1"]["p_time_structure"] <= 0.05 for r in valid),
          [(r["status"], r["nets"]["N1"].get("D"), r["nets"]["N1"].get("p_shuffled"), r["nets"]["N1"].get("p_time_structure")) for r in r2])

def t_rulings():
    o = dict(OPTS)
    # PB9: rows are before a cut at post s only if their minute is strictly earlier than the minute of post s
    cut = (H.parse_time("2026-11-22 09:10:28")[0], 1000)
    row_same = {"t": H.parse_time("2026-11-22 09:10")[0], "seq": None, "minute": True}
    row_early = {"t": H.parse_time("2026-11-22 09:09")[0], "seq": None, "minute": True}
    post_before = {"t": H.parse_time("2026-11-22 09:10:27")[0], "seq": 999}
    post_same_low = {"t": cut[0], "seq": 999}
    post_same_high = {"t": cut[0], "seq": 1001}
    check("PB9 a row in the minute of the cut post is after the cut", not H.before_cut(row_same, cut))
    check("PB9 a row in an earlier minute is before the cut", H.before_cut(row_early, cut))
    check("PB9 posts: earlier second is before, equal time with lower seq is before", H.before_cut(post_before, cut) and H.before_cut(post_same_low, cut))
    check("PB9 must-fail: equal time with higher seq is after", not H.before_cut(post_same_high, cut))
    tcut = (H.parse_time("2026-11-22 09:10")[0], None)
    check("PB9 clock-time cut: rows by minute", not H.before_cut(row_same, tcut) and H.before_cut(row_early, tcut))
    # PB25 floors, direct
    def U(payload, agent="a", hb="0", kind="row", t=0, grp=None):
        return {"t": t, "ord": t, "seq": None, "agent": agent, "hb": hb, "kind": kind, "attrs": {"audit_category": grp, "Author": agent}, "payload": payload}
    def fspec(**kw):
        return H.validate_pattern(spec_of(**kw))
    sp = fspec(group_variable="audit_category", group_a="CORE", group_b="REV", outcome="VERIFIED")
    def units(na, pa, nb, pb):
        return [U(1 if i < pa else 0, grp="CORE", t=i) for i in range(na)] + [U(1 if i < pb else 0, grp="REV", t=1000 + i) for i in range(nb)]
    f = H.floor_check(sp, units(15, 3, 15, 8), None)
    check("PB25 F1 floor met: 15 units each and 20 points", f["met"], f)
    f = H.floor_check(sp, units(14, 3, 15, 12), None)
    check("PB25 must-fail F1: 14 units in a group", not f["met"] and not f["units_ok"], f)
    f = H.floor_check(sp, units(20, 10, 20, 12), None)
    check("PB25 must-fail F1: effect of 10 points", not f["met"] and not f["effect_ok"], f)
    f = H.floor_check(sp, units(20, 10, 20, 13), None)
    check("PB25 F1 exactly 15 points meets the floor", f["met"], f)
    sp2 = fspec(family="F2", unit="tagged post", outcome=None, group_variable="agent", group_a="a", group_b="b")
    def gunits(ga, gb):
        return [dict(U(g, agent="a", kind="post"), attrs={"agent": "a"}) for g in ga] + [dict(U(g, agent="b", kind="post"), attrs={"agent": "b"}) for g in gb]
    f = H.floor_check(sp2, gunits([100] * 15, [125] * 15), None)
    check("PB25 F2 floor: change of exactly 25 percent of the median in A meets it", f["met"], f)
    f = H.floor_check(sp2, gunits([100] * 15, [124] * 15), None)
    check("PB25 must-fail F2: 24 percent", not f["met"] and not f["effect_ok"], f)
    sp4 = fspec(family="F4", unit="pair", outcome=None, hour_bin_a=0, hour_bin_b=6)
    f = H.floor_check(sp4, [U(1 if i < 2 else 0, hb="0", kind="pair", t=i) for i in range(9)] + [U(1, hb="6", kind="pair", t=100 + i) for i in range(10)], None)
    check("PB25 must-fail F4: 9 pairs in a window", not f["met"] and not f["units_ok"], f)
    f = H.floor_check(sp4, [U(1 if i < 2 else 0, hb="0", kind="pair", t=i) for i in range(10)] + [U(1 if i < 8 else 0, hb="6", kind="pair", t=100 + i) for i in range(10)], None)
    check("PB25 F4 floor met: 10 pairs and 60 points", f["met"], f)
    sp3 = fspec(family="F3", unit="post", outcome=None, group_variable="agent", k=1, hour_bin_a=0, hour_bin_b=6)
    def cu(n, top, hb, t0):
        return [dict(U(("x" if i < top else "y%d" % i, 1), hb=hb, kind="post", t=t0 + i)) for i in range(n)]
    f = H.floor_check(sp3, cu(40, 10, "0", 0) + cu(40, 30, "6", 100), None)
    check("PB25 F3 floor met: 40 posts per window and 50 points", f["met"], f)
    f = H.floor_check(sp3, cu(39, 10, "0", 0) + cu(40, 30, "6", 100), None)
    check("PB25 must-fail F3: 39 posts in a window", not f["met"] and not f["units_ok"], f)
    sp5 = fspec(family="F5", unit="post", outcome=None, term_a="aaa", term_b="bbb")
    def f5u(rows):
        return [{"t": i, "cell": c, "a": a, "payload": b} for i, (c, a, b) in enumerate(rows)]
    rows = [("c", 1, 1)] * 6 + [("c", 1, 0)] * 14 + [("c", 0, 1)] * 14 + [("c", 0, 0)] * 66
    f = H.floor_check(sp5, f5u(rows), None)
    check("PB25 F5: expected 4 is below the floor of 5", not f["met"] and close(f["expected"], 4.0), f)
    rows = [("c", 1, 1)] * 24 + [("c", 1, 0)] * 16 + [("c", 0, 1)] * 16 + [("c", 0, 0)] * 44
    f = H.floor_check(sp5, f5u(rows), None)
    check("PB25 F5 floor met: expected 16, observed 24 is only 1.5 times: not met", not f["met"] and close(f["expected"], 16.0), f)
    rows = [("c", 1, 1)] * 32 + [("c", 1, 0)] * 8 + [("c", 0, 1)] * 8 + [("c", 0, 0)] * 52
    f = H.floor_check(sp5, f5u(rows), None)
    check("PB25 F5 floor met: expected 16 and observed 32 (ratio 2)", f["met"], f)
    # integration: a pattern below the floor is tested, labelled and cannot survive even with small p-values
    rng = random.Random(41)
    cats = {}
    def cat_fn(r, rg):
        c = "REV" if rg.random() < 0.5 else "CORE"
        cats[r] = c
        return c
    def vf(r, rg):
        p = 0.9 if cats[r] == "REV" else 0.3
        return "VERIFIED" if rg.random() < p else "PARTIAL"
    w = synth.build(rng, nd_rows=210, ns_rows=100, nd_posts=800, ns_posts=300, gap_fn=GAP2D, cat_fn=cat_fn, verdict_fn=vf)
    ctx = mkctx(w)
    base = spec_of(group_variable="audit_category", group_a="CORE", group_b="REV", outcome="VERIFIED", direction="plus")
    r = run_one(ctx, base, o)
    check("PB25 integration: planted pattern meets the floors and survives", r["floor"]["met"] and r["survivor"], (r["status"], r["floor"]))
    rng0 = random.Random(43)
    w0 = synth.build(rng0, nd_rows=210, ns_rows=100, nd_posts=800, ns_posts=300, gap_fn=GAP2D, cat_fn=lambda r, rg: "REV" if rg.random() < 0.5 else "CORE",
                     verdict_fn=lambda r, rg: "VERIFIED" if rg.random() < 0.6 else "PARTIAL")
    r = run_one(mkctx(w0), base, o)
    check("PB25 integration must-fail: no discovery effect, the floor is not met, label given, cannot survive",
          r["floor"]["met"] is False and "floor not met" in r["labels"] and r["survivor"] is False and "p_shuffled" in r["nets"]["N1"], (r["status"], r["floor"]))
    # PB2b: F7 over the whole part. Each term is used by one agent only, so the observed share is 0; shuffling agent labels spreads terms.
    def own_world(seed):
        rg = random.Random(seed)
        ag = {}
        def agent_fn(g, r):
            a = r.choice(synth.AGENTS)
            ag[g] = a
            return a
        def terms_fn(g, r, a):
            k = synth.AGENTS.index(a)
            return ["own%d_%d" % (k, j) for j in range(4) if r.random() < 0.3]
        return synth.build(rg, nd_rows=60, ns_rows=40, nd_posts=800, ns_posts=400, gap_fn=GAP2D, agent_fn=agent_fn, terms_fn=terms_fn)
    wf = [own_world(5100 + i) for i in range(3)]
    p7 = spec_of(family="F7", unit="term", outcome=None, direction="minus")
    rs = [run_one(mkctx(x), p7, o) for x in wf]
    check("PB2b F7 whole part, planted single-agent terms, direction minus: survives in all 3 packs", all(r["survivor"] for r in rs),
          [(r["status"], r["nets"]["N1"].get("D"), r["nets"]["N1"].get("p_shuffled"), r["nets"]["N1"].get("p_time_structure"), r["labels"]) for r in rs])
    check("PB2b observed share is 0 and the pass rule for minus is at most the 5th smallest decoy share",
          all(r["nets"]["N1"]["D"] == 0.0 and r["decoy_primary"]["pass"] and r["decoy_primary"]["threshold"] >= 0.0 for r in rs))
    pp7 = dict(p7)
    pp7["direction"] = "plus"
    rs2 = [run_one(mkctx(x), pp7, o) for x in wf]
    check("PB2b must-fail: the same packs with direction plus never survive", not any(r["survivor"] for r in rs2))
    check("PB2b whole-form output has both nets and decoy effects", all(len(r["decoy_primary"]["effects_sorted"]) == 100 and "N2" in r["nets"] for r in rs))
    nulw = [synth.build(random.Random(5300 + i), nd_rows=60, ns_rows=40, nd_posts=800, ns_posts=400, gap_fn=GAP2D) for i in range(5)]
    rn = [run_one(mkctx(x), p7, o) for x in nulw] + [run_one(mkctx(x), pp7, o) for x in nulw]
    check("PB2b no-structure packs: 0 of 10 whole-form patterns flagged", not any(r["survivor"] for r in rn), [r["status"] for r in rn])
    # f7_share on a handcrafted case
    info = [(0, [1, 2]), (0, [1])]
    check("PB2b f7_share counts terms with at least 2 distinct other agents", H.f7_share(info, ["a", "b", "c"]) == 0.5 and H.f7_share(info, ["a", "a", "a"]) == 0.0)
    # P-d: the F5 decoy moves only the indicator of the pair's second term over the pooled posts
    n5, nd5 = 60, 40
    xs = [i for i in range(n5) if i % 5 in (0, 1)]
    ys = [i for i in range(n5) if i % 3 == 0]
    u5 = [{"cell": ("a", "0"), "terms": set((["aaa"] if i % 5 in (0, 1) else []) + (["bbb"] if i % 3 == 0 else []))} for i in range(n5)]
    class S5:
        id = "P01"
    def ref_effect(kind, L, move_both):
        rnd = H.rng_for("H1", "P01-D001", "NA", kind, 201)
        if kind == "G":
            sft = rnd.randint(1, n5 - 1)
            inv = [(p_ - sft) % n5 for p_ in range(n5)]
        else:
            pm = H.block_perm(rnd, list(range(n5)), L)
            inv = [0] * n5
            for i, p_ in enumerate(pm):
                inv[p_] = i
        px = [inv[p_] for p_ in xs] if move_both else xs
        py = [inv[p_] for p_ in ys]
        def dp(lo, hi):
            qx = [q for q in px if lo <= q < hi]
            qy = set(q for q in py if lo <= q < hi)
            return sum(1 for q in qx if q in qy) - len(qx) * len(qy) / (hi - lo)
        d = dp(0, nd5)
        return (1 if d >= 0 else -1) * dp(nd5, n5)
    du5, su5 = u5[:nd5], u5[nd5:]
    for kind, L in (("G", 1), ("H", 4)):
        eff, why = H.run_decoys_f5(S5, du5, su5, ["aaa", "bbb"], "H1", kind, L, 1, 1)
        check("P-d F5 decoy %s: effect equals an independent computation in which only term b moves" % kind, why is None and close(eff[0], ref_effect(kind, L, False)), (eff, why))
        check("P-d must-fail %s: the effect is not the one obtained by moving term a as well" % kind, abs(ref_effect(kind, L, True) - ref_effect(kind, L, False)) > 1e-9 and not close(eff[0], ref_effect(kind, L, True)), (eff, ref_effect(kind, L, True)))
    # P-c in the matching program: cap refusals are not in N
    pc = os.path.join(SCR, "rc.json")
    seven = [dict(spec_of(id="P0%d" % (i + 1), cut=100 + 40 * i, outcome="VERIFIED")) for i in range(3)] + \
            [dict(spec_of(id="P0%d" % (i + 1), family="F2", unit="tagged post", outcome=None, cut=100 + 40 * i)) for i in (3, 4)] + \
            [dict(spec_of(id="P01", family="F2", unit="tagged post", outcome=None, cut=900)), dict(spec_of(id="P06", family="F2", unit="tagged post", outcome=None, cut=950))]
    write(pc, json.dumps(seven))
    outc = os.path.join(SCR, "rcout.json")
    rc, so, se = cli("matching_program.py", ["lists", "--a", pc, "--b", pc, "--out", outc])
    rr = jload(outc) if rc == 0 else {}
    check("P-c matching: 7 entries (a repeated id, a sixth entry) give N = 5, the cap refusals are not in N", rc == 0 and rr.get("n_a") == 5 and rr.get("n_b") == 5 and rr["J"]["fraction"] == "1/1", (rc, rr.get("n_a")))
    fam4 = [dict(spec_of(id="P0%d" % (i + 1), cut=100 + 40 * i)) for i in range(4)]
    write(pc, json.dumps(fam4))
    rc, so, se = cli("matching_program.py", ["lists", "--a", pc, "--b", pc, "--out", outc])
    check("P-c matching must-fail: the fourth entry of one family is not in N (3, not 4)", rc == 0 and jload(outc)["n_a"] == 3, (rc, se))
    # PB5 in the matching program
    N = lambda **kw: M.normalise(dict(spec_of(id="X", cut=100, outcome="VERIFIED"), **kw), None)
    check("PB5 matching: direction and family spellings are case-insensitive", M.same(N(direction=" PLUS "), N(family="f1"))[0])
    check("PB5 matching must-fail: a different word still differs", not M.same(N(direction="plus"), N(direction="MINUS"))[0])
    g1 = N(cut=None, group_variable="Round", group_a=" first ", group_b="later")
    check("PB5 matching: round values match case-insensitively", M.same(g1, N(cut=None, group_variable="round", group_a="FIRST", group_b="LATER"))[0])
    pa, pb = os.path.join(SCR, "ra.json"), os.path.join(SCR, "rb.json")
    write(pa, json.dumps([dict(spec_of(id="P01", cut=100, outcome="VERIFIED")), dict(spec_of(id="P02", family="F9"))]))
    write(pb, json.dumps([dict(spec_of(id="P01", cut=110, outcome="verified"))]))
    out = os.path.join(SCR, "rout.json")
    rc, so, se = cli("matching_program.py", ["lists", "--a", pa, "--b", pb, "--out", out])
    res = jload(out) if rc == 0 else {}
    check("PB5 matching: a refused entry is reported, never matches, and counts in the list (J = 1/2)",
          rc == 0 and res.get("M") == 1 and res["n_a"] == 2 and res["J"]["fraction"] == "1/2" and res["refused"][0]["id"] == "P02", (rc, se))



def t_universe():
    U = load("universe_tool")
    rng = random.Random(9)
    cats = {}
    def cat_fn(r, rg):
        c = "REV" if rg.random() < 0.5 else "CORE"
        cats[r] = c
        return c
    vf = lambda r, rg: "VERIFIED" if rg.random() < (0.9 if cats[r] == "REV" else 0.3) else "PARTIAL"
    w = synth.build(rng, nd_rows=150, ns_rows=10, nd_posts=300, ns_posts=20, gap_fn=lambda g, r: 1 + int(r.expovariate(1 / 400.0)), cat_fn=cat_fn, verdict_fn=vf)
    dd = os.path.join(SCR, "uni_d")
    os.makedirs(dd, exist_ok=True)
    write(dd + "/board.jsonl", w["disc"][0])
    write(dd + "/audit.md", w["disc"][1])
    out = os.path.join(SCR, "uni_out.json")
    rc, so, se = cli("universe_tool.py", ["--discovery", dd, "--out", out])
    check("universe tool runs on a discovery pack alone (exit 0)", rc == 0, se)
    uj = jload(out)
    check("universe output: pack hashes and families F1 to F7, each with mode, attempts, accepted, entries",
          set(uj["families"]) == {"F%d" % i for i in range(1, 8)} and all(set(b) == {"mode", "attempts", "accepted", "entries"} for b in uj["families"].values())
          and set(uj["discovery_pack_sha256"]) == {"board.jsonl", "audit.md"}, list(uj))
    check("universe output pack hashes are those of the files", uj["discovery_pack_sha256"]["board.jsonl"] == sha(dd + "/board.jsonl") and uj["discovery_pack_sha256"]["audit.md"] == sha(dd + "/audit.md"))
    f1 = uj["families"]["F1"]
    check("universe F1 is enumerated, accepted equals the entry count, and entries exist", f1["mode"] == "enumerated" and f1["accepted"] == len(f1["entries"]) > 0, (f1["mode"], f1["accepted"]))
    fields = {"family", "unit", "outcome", "form", "group_variable", "group_a", "group_b", "cut", "hour_bin_a", "hour_bin_b", "stratifier", "k", "term_a", "term_b", "direction", "discovery_D", "units_a", "units_b"}
    check("every entry has exactly the fields of the addendum", all(set(e) == fields for b in uj["families"].values() for e in b["entries"]))
    # eligibility and direction, checked by hand on the audit rows
    rows = H.load_audit_text(w["disc"][1])[0]
    def share(sub, out_):
        return sum(1 for r in sub if r["verdict"] == out_) / len(sub)
    bad = 0
    checked = 0
    for e in f1["entries"]:
        if e["unit"] == "audit row" and e["form"] == "groups" and e["stratifier"] is None and e["group_variable"] == "audit_category":
            A = [r for r in rows if r["cat"] == e["group_a"]]
            B = [r for r in rows if r["cat"] == e["group_b"]]
            D = share(B, e["outcome"]) - share(A, e["outcome"])
            checked += 1
            if not (len(A) >= 15 and len(B) >= 15 and abs(D) >= 0.15 - 1e-9 and close(D, e["discovery_D"]) and e["direction"] == ("plus" if D > 0 else "minus")):
                bad += 1
    check("by-hand check of F1 audit-category entries: floors, D (second minus first) and direction", checked > 0 and bad == 0, (checked, bad))
    ecut = [e for e in f1["entries"] if e["unit"] == "audit row" and e["form"] == "cut" and e["stratifier"] is None and e["outcome"] == "VERIFIED"]
    ctx = mkctx(w)
    badc = 0
    for e in ecut[:40]:
        ct = ctx.disc.by_seq[e["cut"]]["t"]
        cs = e["cut"]
        A = [r for r in rows if r["t"] < (ct // 60) * 60]
        B = [r for r in rows if r["t"] >= (ct // 60) * 60]
        D = share(B, "VERIFIED") - share(A, "VERIFIED")
        if not (len(A) >= 15 and len(B) >= 15 and abs(D) >= 0.15 - 1e-9 and close(D, e["discovery_D"])):
            badc += 1
    check("by-hand check of F1 cut entries (rows before the minute of the cut post)", len(ecut) > 0 and badc == 0, (len(ecut), badc))
    allent = [(f, e) for f, b in uj["families"].items() for e in b["entries"]]
    check("must-fail: no entry has a D of zero or a direction that disagrees with its D", all(e["discovery_D"] != 0 and e["direction"] == ("plus" if e["discovery_D"] > 0 else "minus") for f, e in allent))
    check("must-fail: no F1 or F2 group entry has a group below 15 units", all((e["units_a"] or 0) >= 15 and (e["units_b"] or 0) >= 15 for f, e in allent if f in ("F1", "F2")))
    check("hour bins are numbers and every written pair is in plain text order (12 before 6)",
          all(isinstance(e["hour_bin_a"], int) and str(e["hour_bin_a"]) < str(e["hour_bin_b"]) for f, e in allent if e["hour_bin_a"] is not None) and
          all(str(e["group_a"]) < str(e["group_b"]) for f, e in allent if e["group_a"] is not None))
    # enumeration order: unit row before post, outcomes in the listed order, form cut before groups
    order = [(("row", "post").index("row" if e["unit"] == "audit row" else "post"), e["outcome"], 0 if e["form"] == "cut" else 1) for e in f1["entries"]]
    okord = all(order[i][0] <= order[i + 1][0] for i in range(len(order) - 1))
    check("F1 enumeration order: audit rows before posts", okord)
    # fast F5 path agrees with the program's own floor code
    u = U.Universe(dd)
    voc = u.ctx.vocab
    agree = 0
    tried = 0
    for x, y in list(itertools.combinations(voc, 2))[:60]:
        tried += 1
        ok, D, _, _ = u.eval_f5(x, y)
        spf = H.validate_pattern(spec_of(family="F5", unit="post", outcome=None, term_a=x, term_b=y))
        du = H.part_units(spf, u.disc, u.ctx, 1)
        fl = H.floor_check(spf, du, None)
        if bool(fl["met"]) == bool(ok) and close(D, fl["observed"] - fl["expected"]):
            agree += 1
    check("F5 fast path equals the held-out program's floor code on the first 60 pairs", tried == agree and tried > 0, (tried, agree))
    # sampling: forced by --max-enumerate 0; fixed seed
    outs = os.path.join(SCR, "uni_samp.json")
    outs2 = os.path.join(SCR, "uni_samp2.json")
    args = ["--discovery", dd, "--out", outs, "--max-enumerate", "0", "--max-accepted", "30", "--max-attempts", "3000", "--families", "F1,F3,F5,F6"]
    rc, so, se = cli("universe_tool.py", args)
    rc2, so2, se2 = cli("universe_tool.py", args[:3] + [outs2] + args[4:])
    sj = jload(outs)
    check("sampled mode: forced by a low enumeration limit, stops at the accepted limit, reproducible bytes",
          rc == 0 and rc2 == 0 and all((b["mode"] == "sampled" and b["accepted"] <= 30) or (b["mode"] == "enumerated" and b["accepted"] == 0) for b in sj["families"].values()) and sj["families"]["F1"]["mode"] == "sampled" and rbytes(outs) == rbytes(outs2), (rc, se))
    # replay attempts of F1 independently: the call order of the addendum
    def replay_f1(attempt):
        key = "pulse-check|v1|MATCH|UNIV-F1|NA|M|%d" % attempt
        r = random.Random(int.from_bytes(hashlib.sha256(key.encode("ascii")).digest()[:8], "big"))
        unit = r.choice(["row", "post"])
        outc = r.choice(["VERIFIED", "PARTIAL", "FALSIFIED"] if unit == "row" else ["brief", "post_length>2000"])
        form = r.choice(["cut", "groups"])
        res = {"unit": unit, "outcome": outc, "form": form}
        if form == "cut":
            res["cut"] = r.randint(2, 300)
            gv = None
        else:
            gl = ["Author", "audit_category", "round", "hour_bin", "day"] if unit == "row" else ["agent", "hour_bin", "day"]
            gv = r.choice(gl)
            vals = u.values(unit, gv)
            if len(vals) < 2:
                return None
            pair = sorted(r.sample(vals, 2), key=str)
            res["gv"], res["ga"], res["gb"] = gv, pair[0], pair[1]
        gl2 = ["Author", "audit_category", "round", "hour_bin", "day"] if unit == "row" else ["agent", "hour_bin", "day"]
        res["strat"] = r.choice([None] + [v for v in gl2 if v != gv])
        return res
    same_n = 0
    n_tested = 0
    for a in range(1, 40):
        want = replay_f1(a)
        sd, _ = U.seed_for(1, a)
        got = U.draw_attempt(u, 1, random.Random(sd))
        if want is None:
            same_n += 1 if got is None else 0
            n_tested += 1
            continue
        n_tested += 1
        g2 = {"unit": "row" if got["unit"] == "audit row" else "post", "outcome": got["outcome"], "form": got["form"]}
        if want["form"] == "cut":
            g2["cut"] = got["cut"]
        else:
            g2["gv"], g2["ga"], g2["gb"] = got["group_variable"], got["group_a"], got["group_b"]
        g2["strat"] = got["stratifier"]
        same_n += 1 if g2 == want else 0
    check("sampler call order: attempts 1 to 39 of F1 equal an independent replay of the addendum's draw order", same_n == n_tested, (same_n, n_tested))
    key, txt = U.seed_for(1, 7)[0], U.seed_for(1, 7)[1]
    check("sampler seed key text", txt == "pulse-check|v1|MATCH|UNIV-F1|NA|M|7", txt)
    print("FIXED-SEED SAMPLE F1 (synthetic discovery pack, first 5 accepted entries):")
    for e in sj["families"]["F1"]["entries"][:5]:
        print(json.dumps({k: e[k] for k in ("unit", "outcome", "form", "group_variable", "group_a", "group_b", "cut", "stratifier", "direction")}, sort_keys=True))
    DIGEST.update(rbytes(outs))
    DIGEST.update(rbytes(out))
    # matching baseline reads the tool's output
    pa, pb = os.path.join(SCR, "ua.json"), os.path.join(SCR, "ub.json")
    write(pa, json.dumps([spec_of(id="P01", cut=100, outcome="VERIFIED")]))
    write(pb, json.dumps([spec_of(id="P01", cut=110, outcome="VERIFIED")]))
    ob = os.path.join(SCR, "ubase.json")
    rc, so, se = cli("matching_program.py", ["baseline", "--a", pa, "--b", pb, "--universe", out, "--unit", "CAR", "--out", ob, "--draws", "200"])
    bj = jload(ob) if rc == 0 else {}
    check("matching baseline reads the universe tool's file and prints the post hoc label", rc == 0 and bj.get("labels") == ["post hoc (seed rule added)"] and 0 <= bj.get("share_at_least", -1) <= 1, (rc, se))
    old = os.path.join(SCR, "uold.json")
    write(old, json.dumps([spec_of(cut=c) for c in range(1, 50)]))
    rc, so, se = cli("matching_program.py", ["baseline", "--a", pa, "--b", pb, "--universe", old, "--unit", "CAR", "--out", ob])
    check("must-fail: the old undefined list layout is no longer read (exit 2)", rc == 2, (rc, se))
    rc, so, se = cli("universe_tool.py", ["--discovery", dd, "--out", out, "--sealed", dd])
    check("must-fail: the universe tool takes no sealed pack (exit 2)", rc == 2)
    rc, so, se = cli("universe_tool.py", ["--discovery", dd + "_nope", "--out", out])
    check("must-fail: a missing discovery folder is an input error (exit 2)", rc == 2, (rc, se))
    # time forms
    bt = ('{"seq": 1, "agent": "a", "text": "x", "time": "2026-11-22 09:10", "request_id": "r"}\n'
          '{"seq": 2, "agent": "a", "text": "x", "time": "2026-11-22 09:11:30", "request_id": "r"}\n')
    ps = H.load_board_text(bt)
    check("time forms: board post times are read with or without seconds", ps[0]["t"] == H.parse_time("2026-11-22 09:10:00")[0] and ps[1]["t"] - ps[0]["t"] == 90, [p["t"] for p in ps])
    part = H.Part(bt, EMPTY_AUDIT, "m")
    sp1 = H.validate_pattern(spec_of(cut="2026-11-22 09:10"))
    sp2 = H.validate_pattern(spec_of(cut="2026-11-22 09:10:00"))
    sp3 = H.validate_pattern(spec_of(cut=2))
    check("time forms: a clock-time cut is read in both forms and gives the same cut", H.resolve_cut(sp1, part) == H.resolve_cut(sp2, part) and H.resolve_cut(sp3, part)[1] == 2)
    rows_t, sk_t = H.load_audit_text("| AUDIT-1 | 2026-11-22 09:10 | x | c | g | o | n | VERIFIED | s |\n| AUDIT-2 | 2026-11-22 09:10:30 | x | c | g | o | n | VERIFIED | s |\n")
    check("time forms: audit-table times are read in both forms, the seconds form at its minute", len(rows_t) == 2 and rows_t[0]["t"] == rows_t[1]["t"] and sk_t["no_minute_time"] == 0, sk_t)



def t_capacity():
    rng = random.Random(3)
    w = synth.build(rng, nd_rows=50, ns_rows=10, nd_posts=300, ns_posts=60, gap_fn=GAP2D)
    ctx = mkctx(w)
    r = run_one(ctx, spec_of(group_variable="audit_category", group_a="CORE", group_b="REV"), dict(OPTS))
    check("capacity rule: too few units gives CAPACITY_FAIL and no p-values", r["status"] == "CAPACITY_FAIL" and
          "p_shuffled" not in r["nets"]["N1"], r["status"])
    r = run_one(ctx, spec_of(unit="post", outcome="brief", cut=100), dict(OPTS))
    check("PB3 F1 brief outcome: status NOT_TESTABLE (no second instrument)", r["status"] == "NOT_TESTABLE" and "second instrument" in r["reason"], r["status"])
    check("PB3 must-fail: the old status name is gone", r["status"] != "NET2_NOT_DEFINED")
    r = run_one(ctx, spec_of(family="F6", unit="audit row", outcome=None, cut=100), dict(OPTS))
    check("PB20 F6 on audit rows: NOT_TESTABLE (no second instrument), net 1 does not stand in", r["status"] == "NOT_TESTABLE" and r["survivor"] is False, r["status"])
    r = run_one(ctx, spec_of(family="F6", unit="post", outcome=None, cut=100), dict(OPTS))
    check("PB20 control: F6 on posts is still testable (net 2 from audit rows)", r["status"] != "NOT_TESTABLE", r["status"])
    r = run_one(ctx, spec_of(family="F7", unit="term", outcome=None), dict(OPTS))
    check("PB2b F7 whole part with too few posts: CAPACITY_FAIL, not a survivor", r["status"] == "CAPACITY_FAIL" and r["survivor"] is False, r["status"])


# ----------------------------------------------------------------------------- 5. matching
def t_matching():
    def P(**kw):
        d = spec_of(id="X", cut=100, outcome="VERIFIED")
        d.update(kw)
        return d
    N = lambda **kw: M.normalise(P(**kw), None)
    same = lambda a, b: M.same(a, b)[0]
    check("identical patterns are the same", same(N(), N()))
    check("cuts 29 apart are the same", same(N(cut=100), N(cut=129)))
    check("cuts 30 apart are the same", same(N(cut=100), N(cut=130)))
    check("cuts 31 apart differ", not same(N(cut=100), N(cut=131)))
    check("cuts 30 apart, other order", same(N(cut=130), N(cut=100)))
    check("differ in family", not same(N(), N(family="F2", unit="tagged post", outcome=None)))
    check("differ in unit", not same(N(), N(unit="post", outcome="brief")))
    check("differ in outcome", not same(N(), N(outcome="PARTIAL")))
    check("differ in sign", not same(N(), N(direction="minus")))
    check("differ in stratifier", not same(N(), N(stratifier="round")))
    check("stratifier both absent equal", same(N(stratifier=None), N(stratifier=None)))
    g1 = N(cut=None, group_variable="round", group_a="FIRST", group_b="LATER")
    check("group pattern equals itself", same(g1, N(cut=None, group_variable="round", group_a="FIRST", group_b="LATER")))
    check("swapped groups with flipped direction are the same",
          same(g1, N(cut=None, group_variable="round", group_a="LATER", group_b="FIRST", direction="minus")))
    check("swapped groups with the same direction differ",
          not same(g1, N(cut=None, group_variable="round", group_a="LATER", group_b="FIRST", direction="plus")))
    check("group value differs", not same(g1, N(cut=None, group_variable="round", group_a="FIRST", group_b="OTHER")))
    check("group variable differs", not same(g1, N(cut=None, group_variable="audit_category", group_a="FIRST", group_b="LATER")))
    b1 = N(cut=None, hour_bin_a=0, hour_bin_b=6)
    check("hour bins swapped with flipped direction are the same", same(b1, N(cut=None, hour_bin_a=6, hour_bin_b=0, direction="minus")))
    check("hour bins differ", not same(b1, N(cut=None, hour_bin_a=0, hour_bin_b=12)))
    check("cut form and bin form differ", not same(N(cut=100), b1))
    check("bin form and group form differ", not same(b1, N(cut=None, group_variable="hour_bin", group_a="0", group_b="6")))
    f3 = lambda **kw: N(family="F3", unit="audit row", outcome=None, group_variable="Author", k=1, **kw)
    check("F3 same k and group variable", same(f3(), f3()))
    check("F3 differs in k", not same(f3(), N(family="F3", unit="audit row", outcome=None, group_variable="Author", k=3)))
    check("F3 differs in group variable", not same(f3(), N(family="F3", unit="audit row", outcome=None, group_variable="audit_category", k=1)))
    f5 = lambda a, b: N(family="F5", unit="post", outcome=None, cut=None, term_a=a, term_b=b)
    check("F5 unordered term pair", same(f5("x1", "y2"), f5("y2", "x1")))
    check("F5 different pair", not same(f5("x1", "y2"), f5("x1", "z3")))
    check("variable text is ignored for F2 to F7 (no menu choice)", same(N(family="F2", unit="tagged post", outcome=None, variable="gap_s"),
                                                                         N(family="F2", unit="tagged post", outcome=None, variable="gap")))
    check("outcome spellings are normalised", same(N(outcome="verdict_class == VERIFIED"), N(outcome="VERIFIED")))
    ok = False
    try:
        N(family="F8")
    except M.Refuse:
        ok = True
    check("non-menu entry refused by the matching program", ok)
    # one-to-one matching, J
    def lst(*cuts):
        return [dict(N(cut=c), id="P0%d" % (i + 1)) for i, c in enumerate(cuts)]
    L1 = lst(100, 200, 400)
    L2 = lst(110, 120, 205)
    pairs = M.max_matching(L1, L2)
    check("maximum matching size 2 with one-to-one", len(pairs) == 2 and len(set(b for a, b in pairs)) == 2, pairs)
    check("ties broken by id: P01 takes P01 (cut 110), not P02", ("P01", "P01") in pairs, pairs)
    j = M.j_stat(3, 3, 2)
    check("J = M / (N1 + N2 - M)", j == M.Fraction(2, 4))
    check("J of two empty lists is undefined", M.j_stat(0, 0, 0) is None)
    check("J with exactly one empty list is 0", M.j_stat(0, 3, 0) == 0 and M.j_stat(2, 0, 0) == 0)
    check("J of identical lists is 1", M.j_stat(3, 3, 3) == 1)
    # augmenting path: a greedy first choice would block the maximum
    A = [dict(N(cut=100), id="P01"), dict(N(cut=300), id="P02")]
    B = [dict(N(cut=120), id="P01"), dict(N(cut=105), id="P02")]
    # P01(100) matches both; P02(300) matches none. Maximum is 1.
    check("maximum matching with an unmatched entry", len(M.max_matching(A, B)) == 1)
    A = [dict(N(cut=100), id="P01"), dict(N(cut=125), id="P02")]
    B = [dict(N(cut=120), id="P01"), dict(N(cut=155), id="P02")]
    # P01(100) matches B.P01(120); P02(125) matches both. Greedy for P02 -> B.P01 would block; max matching is 2.
    pr = M.max_matching(A, B)
    check("augmenting path found: maximum matching of 2", len(pr) == 2, pr)
    # time cut needs a board
    ok = False
    try:
        M.normalise(P(cut="2026-11-22 09:00"), None)
    except M.NeedsBoard:
        ok = True
    check("clock-time cut without a board is refused with a clear code", ok)
    board = [(1, M.parse_time("2026-11-22 08:00:00")), (2, M.parse_time("2026-11-22 08:10:00")), (3, M.parse_time("2026-11-22 09:00:00"))]
    check("clock-time cut converted to nearest post", M.normalise(P(cut="2026-11-22 08:04"), board)["value"] == 1 and
          M.normalise(P(cut="2026-11-22 08:06"), board)["value"] == 2)
    # CLI
    pa, pb, pl = os.path.join(SCR, "ma.json"), os.path.join(SCR, "mb.json"), os.path.join(SCR, "ml.json")
    write(pa, json.dumps([dict(P(), id="P01", cut=100), dict(P(), id="P02", outcome="PARTIAL", cut=50)]))
    write(pb, json.dumps([dict(P(), id="P01", cut=120), dict(P(), id="P02", outcome="FALSIFIED", cut=50)]))
    out = os.path.join(SCR, "mout.json")
    rc, so, se = cli("matching_program.py", ["lists", "--a", pa, "--b", pb, "--out", out])
    check("matching CLI lists mode", rc == 0 and jload(out)["M"] == 1 and jload(out)["J"]["fraction"] == "1/3", (rc, se))
    DIGEST.update(rbytes(out))
    write(pl, json.dumps([{"id": "A1", "flag": "RECOVERABLE", "menu": P(cut=110)}, {"id": "A2", "flag": "RECOVERABLE", "menu": P(outcome="PARTIAL", cut=50)},
                          {"id": "A3", "flag": "NOT_RECOVERABLE_BY_DESIGN", "menu": P(cut=400)},
                          {"id": "A4", "flag": "RECOVERABLE", "menu": P(outcome="FALSIFIED", cut=900)}]))
    rc, so, se = cli("matching_program.py", ["ledger", "--ledger", pl, "--a", pa, "--b", pb, "--out", out])
    res = jload(out) if rc == 0 else {}
    rr = {r["row"]: r["result"] for r in res.get("rows", [])}
    check("ledger mode statuses", rr == {"A1": "recovered independently", "A2": "single", "A3": "not recoverable by design", "A4": "not recovered"}, (rc, se, rr))
    DIGEST.update(rbytes(out))
    uni = os.path.join(SCR, "uni.json")
    write(uni, json.dumps({"discovery_pack_sha256": {}, "families": {"F1": {"mode": "enumerated", "attempts": 0, "accepted": 0, "entries":
          [dict(P(), cut=c) for c in range(1, 800, 3)] + [dict(P(), outcome="PARTIAL", cut=c) for c in range(1, 800, 3)]}}}))
    rc, so, se = cli("matching_program.py", ["baseline", "--a", pa, "--b", pb, "--universe", uni, "--unit", "CAR", "--out", out, "--draws", "300"])
    bres = jload(out) if rc == 0 else {}
    check("baseline runs and reports a share", rc == 0 and 0 <= bres.get("share_at_least", -1) <= 1, (rc, se))
    DIGEST.update(rbytes(out))
    rc, so, se = cli("matching_program.py", ["lists", "--a", pa, "--b", pb])
    check("matching CLI bad usage exits 2", rc == 2)
    write(pa, json.dumps([dict(P(), id="P01", family="F8")]))
    rc, so, se = cli("matching_program.py", ["lists", "--a", pa, "--b", pb, "--out", out])
    check("PB5 matching CLI: a non-menu entry is reported as refused (exit 0), not fatal", rc == 0 and len(jload(out)["refused"]) == 1, (rc, se))


def main():
    fns = (t_derived, t_units, t_stats, t_seeds, t_reference, t_cli, t_capacity, t_plants, t_plants2, t_rulings, t_universe, t_matching)
    sel = sys.argv[2:]
    for fn in fns:
        if not sel or fn.__name__ in sel:
            fn()
    n, p = len(RES), sum(RES)
    print("TOTAL %d PASS %d FAIL %d" % (n, p, n - p))
    print("DIGEST " + DIGEST.hexdigest())
    return 0 if p == n else 1


if __name__ == "__main__":
    sys.exit(main())
