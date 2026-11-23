"""Recompute author B: board, ledger and task-log recomputation (plan 4.2, 4.4, 4.7).
Standard library only. Run as: python3 -I -B part1_B.py <corpus_copy_dir>
Prints one JSON document with sorted keys. No bare assert."""
import hashlib
import json
import math
import os
import re
import sys
from datetime import datetime
from fractions import Fraction

ROOT = sys.argv[1] if len(sys.argv) > 1 else "corpus"
CUT_MIN = "2026-11-22 13:22"
CUT_FULL = "2026-11-22 13:22:59"
BOUND = "2026-11-22 07:56"
ID_RE = re.compile(r"AUDIT-[A-Za-z0-9]+(-[A-Za-z0-9]+)*")
OUT = {}


def sha(b):
    return hashlib.sha256(b).hexdigest()


def secs(t):
    return int(datetime.strptime(t, "%Y-%m-%d %H:%M:%S").timestamp())


def frac_pp(f, places=2):
    """Fraction (a rate difference) to percentage points, round half up."""
    v = f * 100
    scale = 10 ** places
    n = math.floor(v * scale + Fraction(1, 2))
    return "%s%d.%0*d" % ("-" if n < 0 else "", abs(n) // scale, places, abs(n) % scale)


def pct(f, places=2):
    v = f * 100
    scale = 10 ** places
    n = math.floor(v * scale + Fraction(1, 2))
    return "%d.%0*d" % (n // scale, places, n % scale)


# ---------------------------------------------------------------- board
raw_board = open(os.path.join(ROOT, "swarm", "board.jsonl"), "rb").read()
raw_lines = raw_board.split(b"\n")
if raw_lines and raw_lines[-1] == b"":
    raw_lines = raw_lines[:-1]
posts = [json.loads(l.decode("utf-8")) for l in raw_lines]
by_seq = {p["seq"]: p for p in posts}
OUT["board_total_posts"] = len(posts)
OUT["board_contiguous"] = [p["seq"] for p in posts] == list(range(1, len(posts) + 1))

# A01
pref = b"".join(l + b"\n" for l in raw_lines[:1018])
OUT["A01_digest_first1018_lf"] = sha(pref)
OUT["A01_first_time"] = posts[0]["time"]
OUT["A01_time_at_1018"] = posts[1017]["time"]
OUT["A01_count"] = 1018

# A05
cnt = {}
for p in posts[:1018]:
    cnt[p["agent"]] = cnt.get(p["agent"], 0) + 1
OUT["A05_counts_1018"] = sorted(cnt.items(), key=lambda kv: (-kv[1], kv[0]))
OUT["A05_sum"] = sum(cnt.values())

# handoffs
HO_RE = re.compile(r"\s*@(verifier-2|verifier)(?![A-Za-z0-9_-])")
TRAIL_RE = re.compile(r"(?<=[-0-9])-?R[0-9]*[a-z]?$")


def target_key(rid):
    s = TRAIL_RE.sub("", rid)
    return s.rstrip("-")


handoffs = []
for p in posts[:1018]:
    m = HO_RE.match(p["text"])
    if not m:
        continue
    im = ID_RE.search(p["text"])
    if not im:
        continue
    handoffs.append({"seq": p["seq"], "to": m.group(1), "key": target_key(im.group(0)),
                     "id": im.group(0), "t": secs(p["time"]), "by": p["agent"]})


def resolve(h, rule):
    for q in posts[:1018]:
        if q["seq"] <= h["seq"]:
            continue
        if rule == "A" and q["agent"] != h["to"]:
            continue
        if rule == "B" and q["agent"] not in ("verifier", "verifier-2"):
            continue
        if h["key"] in q["text"]:
            return q
    return None


def pctile_nr(v, p_num, p_den):
    s = sorted(v)
    r = -(-len(s) * p_num // p_den)
    return s[r - 1]


def pctile_interp(v, p_num, p_den):
    s = sorted(v)
    pos = Fraction((len(s) - 1) * p_num, p_den)
    lo = math.floor(pos)
    hi = min(lo + 1, len(s) - 1)
    return s[lo] + (pos - lo) * (s[hi] - s[lo])


def median(v, low=False):
    s = sorted(v)
    n = len(s)
    if n % 2:
        return Fraction(s[n // 2])
    if low:
        return Fraction(s[n // 2 - 1])
    return Fraction(s[n // 2 - 1] + s[n // 2], 2)


def stats(lat):
    if not lat:
        return None
    return {"n": len(lat), "sum": sum(lat), "mean": str(Fraction(sum(lat), len(lat))),
            "mean_dec": float(Fraction(sum(lat), len(lat))),
            "median": str(median(lat)), "median_lo": str(median(lat, True)),
            "p90_nearest_rank": str(pctile_nr(lat, 9, 10)), "p90_interp": str(pctile_interp(lat, 9, 10)),
            "max": max(lat)}


OUT["handoffs_total"] = len(handoffs)
for rule in ("A", "B"):
    res = []
    for h in handoffs:
        q = resolve(h, rule)
        res.append(q)
    items = []
    for i, h in enumerate(handoffs):
        q = res[i]
        # queue depth
        depth = 1
        for j in range(i):
            g = handoffs[j]
            if g["to"] != h["to"]:
                continue
            gq = res[j]
            if gq is None or secs(gq["time"]) > h["t"]:
                depth += 1
        items.append({"h": h, "q": q, "depth": depth,
                      "lat": (secs(q["time"]) - h["t"]) if q else None})
    matched = [x for x in items if x["lat"] is not None]
    R = {"matched_total": len(matched), "unmatched_total": len(items) - len(matched)}
    for era, cond in (("pre_v2", lambda x: x["h"]["seq"] <= 907), ("post_v2", lambda x: x["h"]["seq"] >= 908)):
        sub = [x for x in matched if cond(x)]
        allh = [x for x in items if cond(x)]
        lat = [x["lat"] for x in sub]
        E = {"matched": len(sub), "all_handoffs": len(allh),
             "max_depth_matched": max([x["depth"] for x in sub]) if sub else None,
             "max_depth_all": max([x["depth"] for x in allh]) if allh else None,
             "to_verifier": sum(1 for x in sub if x["h"]["to"] == "verifier"),
             "to_verifier2": sum(1 for x in sub if x["h"]["to"] == "verifier-2"),
             "stats_all": stats(lat),
             "pauses_gt_10800": sum(1 for v in lat if v > 10800),
             "pauses_gt_7200": sum(1 for v in lat if v > 7200)}
        for W in (7200, 10800):
            act = [x for x in sub if x["lat"] <= W]
            E["active_le_%d" % W] = {"n": len(act), "stats": stats([x["lat"] for x in act]),
                                      "max_depth": max([x["depth"] for x in act]) if act else None}
        R[era] = E
    # A33-A37 deltas from active_le_7200 and 10800
    for W in (7200, 10800):
        a = R["pre_v2"]["active_le_%d" % W]["stats"]
        b = R["post_v2"]["active_le_%d" % W]["stats"]
        if a and b:
            ma, mb = Fraction(a["mean"]), Fraction(b["mean"])
            R["delta_mean_le_%d" % W] = {"exact": str(mb / ma - 1), "pct": frac_pp(mb / ma - 1)}
            for k in ("median", "p90_nearest_rank", "p90_interp"):
                x, y = Fraction(a[k]), Fraction(b[k])
                R["delta_%s_le_%d" % (k, W)] = frac_pp(y / x - 1)
    OUT["handoff_rule_" + rule] = R
    # A09
    a09 = []
    for x in items:
        if x["h"]["key"] == "AUDIT-114":
            a09.append({"seq": x["h"]["seq"], "to": x["h"]["to"], "time": by_seq[x["h"]["seq"]]["time"],
                        "res_seq": x["q"]["seq"] if x["q"] else None,
                        "res_time": x["q"]["time"] if x["q"] else None,
                        "lat": x["lat"]})
    OUT["A09_handoffs_AUDIT-114_rule_" + rule] = a09

OUT["A09_post925_time"] = by_seq[925]["time"]
OUT["A09_post925_agent"] = by_seq[925]["agent"]
OUT["A09_secs_925_to_1018"] = secs(by_seq[1018]["time"]) - secs(by_seq[925]["time"])
OUT["A09_secs_925_to_first_later_verifier_post_with_AUDIT-114"] = None
for q in posts[:1018]:
    if q["seq"] > 925 and q["agent"] == "verifier" and "AUDIT-114" in q["text"]:
        OUT["A09_secs_925_to_first_later_verifier_post_with_AUDIT-114"] = [q["seq"], secs(q["time"]) - secs(by_seq[925]["time"])]
        break
# the 07:56 post boundary on the board
OUT["board_posts_time_ge_0756_first_seq"] = next(p["seq"] for p in posts if p["time"] >= BOUND + ":00")

# ---------------------------------------------------------------- ledger
L = open(os.path.join(ROOT, "expedition", "verification", "AUDIT_LOG.md"), encoding="utf-8").read().split("\n")


def _split_mode(line, use_bt, use_math):
    s = line.strip()
    out, cur, bt, mt, i = [], [], False, False, 0
    while i < len(s):
        ch = s[i]
        if ch == "\\" and i + 1 < len(s):
            cur.append(s[i:i + 2])
            i += 2
            continue
        if ch == "`" and use_bt:
            bt = not bt
        elif ch == "$" and use_math and not bt:
            mt = not mt
        if ch == "|" and not bt and not mt:
            out.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
        i += 1
    out.append("".join(cur).strip())
    return out[1:-1]


def split_cells(line):
    """addendum A1: pipes inside backtick or $..$ spans are not separators; try backtick+math,
    then backtick only, then escape-only, and keep the first result with 9 or 5 cells."""
    for ub, um in ((True, True), (True, False), (False, False)):
        c = _split_mode(line, ub, um)
        if len(c) in (9, 5):
            return c
    return _split_mode(line, False, False)


rows = []
pred_rows = []
in_pred = False
for i, line in enumerate(L):
    if line.startswith("## Pre-Registered"):
        in_pred = True
    if not line.startswith("|"):
        continue
    cells = split_cells(line)
    if not cells:
        continue
    if cells[0] in ("Audit ID", "Pred ID") or set(cells[0]) <= set("-: "):
        continue
    if (not in_pred) and len(cells) > 9:
        # addendum A1: stray unescaped pipes sit in the Target cell; merge the middle cells into it
        cells = cells[:3] + [" | ".join(cells[3:len(cells) - 5])] + cells[-5:]
    if in_pred:
        pred_rows.append(cells)
        continue
    cid = re.sub(r"[*`\s]", "", cells[0])
    m = ID_RE.search(cid)
    rid = m.group(0) if m else None
    rows.append({"line": i + 1, "cells": cells, "ncell": len(cells), "id": rid, "raw_id_cell": cells[0]})
OUT["ledger_table_rows"] = len(rows)
cc = {}
for r in rows:
    cc[r["ncell"]] = cc.get(r["ncell"], 0) + 1
OUT["ledger_cell_count_distribution"] = sorted(cc.items())
OUT["ledger_no_id_rows"] = [r["line"] for r in rows if r["id"] is None]

TIME_RE = re.compile(r"(\d{4}-\d{2}-\d{2})(?: (\d{2}:\d{2}))?")
for k, r in enumerate(rows):
    r["idx"] = k
    tm = TIME_RE.search(re.sub(r"[`]", "", r["cells"][1]))
    r["date"] = tm.group(1) if tm else None
    r["clock"] = (tm.group(1) + " " + tm.group(2)) if tm and tm.group(2) else None
    tgt = r["cells"][3] if len(r["cells"]) > 3 else ""
    pm = re.search(r"#(\d{3,4})\b", tgt)
    r["p1_post"] = int(pm.group(1)) if pm else None
    # P2: first board post containing the id string
    r["p2_post"] = None
    if r["id"]:
        for p in posts:
            if r["id"] in p["text"]:
                r["p2_post"] = p["seq"]
                break
    r["verdict_cell"] = r["cells"][7] if r["ncell"] == 9 else r["cells"][-1]


def placed_time(r, rule):
    if r["clock"]:
        return r["clock"]
    post = r["p1_post"] if rule == "P1" else r["p2_post"]
    if post and post in by_seq:
        return by_seq[post]["time"][:16]
    return None


def core_num(rid):
    m = re.match(r"AUDIT-(\d+)", rid or "")
    return int(m.group(1)) if m else None


def in_sel_T(r):
    if r["clock"]:
        return r["clock"] <= CUT_MIN
    return r["p1_post"] is not None and r["p1_post"] <= 1018


sel_T = [r for r in rows if in_sel_T(r)]
sel_F = []
for r in rows:
    if not in_sel_T(r):
        break
    sel_F.append(r)
sel_C = [r for r in sel_T if not (core_num(r["id"]) is not None and core_num(r["id"]) > 117)]
def in_sel_P2(r):
    if r["clock"]:
        return r["clock"] <= CUT_MIN
    return r["p2_post"] is not None and r["p2_post"] <= 1018


sel_P2 = [r for r in rows if in_sel_P2(r)]
# addendum A2 (post hoc, defined after seeing that Sel-T held rows announced after post 1018
# and that the report text says 'through AUDIT-117', stamped 13:23): Sel-R = Sel-P2 plus the row of AUDIT-117
sel_R = [r for r in rows if in_sel_P2(r) or r["id"] == "AUDIT-117"]
SETS = {"Sel-T": sel_T, "Sel-F": sel_F, "Sel-C": sel_C, "Sel-P2": sel_P2, "Sel-R(posthoc)": sel_R}
OUT["ledger_sets_sizes"] = {k: len(v) for k, v in SETS.items()}
OUT["ledger_date_only_rows"] = [(r["line"], r["id"], r["p1_post"], r["p2_post"]) for r in rows if not r["clock"]]
OUT["ledger_rows_after_cutoff"] = [(r["line"], r["id"], r["clock"]) for r in rows if r["clock"] and r["clock"] > CUT_MIN]
OUT["ledger_core_ids_gt117_in_sel_T"] = [r["id"] for r in sel_T if core_num(r["id"]) is not None and core_num(r["id"]) > 117]


def vA(cell):
    up = cell.upper()
    has = lambda w: w in up
    ver = has("VERIFIED") and not (has("PARTIAL") or has("FRAGILE") or has("FALSIFIED"))
    pf = (has("PARTIAL") or has("FRAGILE")) and not has("FALSIFIED")
    fal = has("FALSIFIED")
    return ver, pf, fal


def vB(cell):
    s = re.sub(r"^[*`\s]+", "", re.sub(r"[*`]", "", cell).lstrip())
    m = re.match(r"[A-Z_/]*", s)
    run = m.group(0) if m else ""
    ver = run.startswith("VERIFIED")
    pf = ("PARTIAL" in run or "FRAGILE" in run) and not run.startswith("FALSIFIED")
    fal = run.startswith("FALSIFIED")
    return ver, pf, fal


def category_word(rid):
    parts = (rid or "").split("-")
    if len(parts) < 2:
        return "?"
    if parts[1][:1].isdigit():
        return "CORE"
    return parts[1].upper()


def category4(rid):
    w = category_word(rid)
    if w == "CORE":
        return "CORE_TRACK"
    if w == "PR":
        return "PR_CLEARANCE"
    if w.startswith("REV"):
        return "REVIEW_CLEARANCE"
    return "SPECIAL"


ROUND_RE = re.compile(r"(^|[-0-9])R([0-9]*)([a-z]?)$")


def round_label(rid, variant):
    s = rid[len("AUDIT-"):]
    m = ROUND_RE.search(s)
    if not m:
        return "R1"
    pre, dg, sf = m.group(1), m.group(2), m.group(3)
    n = int(dg) if dg else 1
    if variant == "B" and pre == "-":
        rd = n if dg else 2
    else:
        rd = n + 1
    return "R%d%s" % (rd, sf)


def count_verdicts(rs, vf):
    v = pf = fal = oth = 0
    for r in rs:
        a, b, c = vf(r["verdict_cell"])
        if a:
            v += 1
        elif b:
            pf += 1
        elif c:
            fal += 1
        else:
            oth += 1
    return {"n": len(rs), "VERIFIED": v, "PF": pf, "FALSIFIED": fal, "other": oth}


A = {}
for sname, rs in SETS.items():
    S = {}
    S["authors_v2_author_cell"] = sum(1 for r in rs if "verifier-2" in r["cells"][2])
    S["authors_v2_or_5col"] = sum(1 for r in rs if "verifier-2" in r["cells"][2] or r["ncell"] == 5)
    S["five_col_rows"] = sum(1 for r in rs if r["ncell"] == 5)
    for vn, vf in (("R-A", vA), ("R-B", vB)):
        V = {"overall": count_verdicts(rs, vf)}
        cats = {}
        for c in ("CORE_TRACK", "PR_CLEARANCE", "REVIEW_CLEARANCE", "SPECIAL"):
            cats[c] = count_verdicts([r for r in rs if category4(r["id"]) == c], vf)
        V["category4"] = cats
        pc = {}
        for r in rs:
            w = category_word(r["id"])
            pc.setdefault(w, []).append(r)
        V["plan_category_words"] = {w: count_verdicts(x, vf) for w, x in sorted(pc.items())}
        for rv in ("A", "B"):
            rd = {}
            for r in rs:
                rd.setdefault(round_label(r["id"], rv), []).append(r)
            V["rounds_Rnd-" + rv] = {k: count_verdicts(x, vf) for k, x in sorted(rd.items())}
        S[vn] = V
    A[sname] = S
OUT["ledger_A02_A06_A07"] = A


# A10 and A11-A14
def split_by_bound(rs, strict, undated):
    before, after, drop = [], [], []
    for r in rs:
        t = r["clock"]
        if not t:
            if undated == "drop":
                drop.append(r)
                continue
            t = placed_time(r, undated)
            if not t:
                drop.append(r)
                continue
        if strict:
            (before if t < BOUND else after).append(r)
        else:
            (before if t <= BOUND else after).append(r)
    return before, after, drop


def rate(rs, vf):
    if not rs:
        return None
    v = sum(1 for r in rs if vf(r["verdict_cell"])[0])
    return Fraction(v, len(rs)), v, len(rs)


A10 = {}
for sname, rs in SETS.items():
    for strict in (True, False):
        for und in ("drop", "P1", "P2"):
            bf, af, dr = split_by_bound(rs, strict, und)
            key = "%s|%s|undated=%s" % (sname, "strict" if strict else "notlater", und)
            D = {"before": len(bf), "after": len(af), "dropped": len(dr)}
            for vn, vf in (("R-A", vA), ("R-B", vB)):
                def one(sub):
                    q = rate(sub, vf)
                    return None if q is None else {"v": q[1], "n": q[2], "rate": str(q[0]), "pct": pct(q[0])}
                def delta(sa, sb):
                    qa, qb = rate(sa, vf), rate(sb, vf)
                    return None if qa is None or qb is None else {"exact": str(qb[0] - qa[0]), "pp": frac_pp(qb[0] - qa[0])}
                DD = {}
                DD["overall_before"] = one(bf)
                DD["overall_after"] = one(af)
                DD["overall_delta"] = delta(bf, af)
                for rv in ("A", "B"):
                    f1 = lambda sub: [r for r in sub if round_label(r["id"], rv) == "R1"]
                    DD["R1_%s_before" % rv] = one(f1(bf))
                    DD["R1_%s_after" % rv] = one(f1(af))
                    DD["R1_%s_delta" % rv] = delta(f1(bf), f1(af))
                core = lambda sub: [r for r in sub if category4(r["id"]) == "CORE_TRACK"]
                nonc = lambda sub: [r for r in sub if category4(r["id"]) != "CORE_TRACK"]
                DD["core_before"] = one(core(bf))
                DD["core_after"] = one(core(af))
                DD["core_delta"] = delta(core(bf), core(af))
                DD["noncore_before"] = one(nonc(bf))
                DD["noncore_after"] = one(nonc(af))
                DD["noncore_delta"] = delta(nonc(bf), nonc(af))
                DD["noncore_share_before"] = "%d/%d" % (len(nonc(bf)), len(bf))
                DD["noncore_share_after"] = "%d/%d" % (len(nonc(af)), len(af))
                D[vn] = DD
            A10[key] = D
OUT["ledger_A10_A11_A14"] = A10

# A15 keyword rule K
KW = ["mid-audit", "file churn", "snapshot churn", "in-place", "live file mutation", "file mutation"]
a15 = {}
for sname, rs in SETS.items():
    for strict in (True, False):
        bf, af, dr = split_by_bound(rs, strict, "P1")
        def hits(sub):
            s = set()
            for r in sub:
                txt = " ".join(r["cells"]).lower()
                if any(k in txt for k in KW):
                    s.add(core_num(r["id"]) if core_num(r["id"]) is not None else r["id"])
            return sorted(s, key=str)
        a15["%s|%s" % (sname, "strict" if strict else "notlater")] = {"before": hits(bf), "after": hits(af)}
OUT["ledger_A15_keyword_incidents"] = a15

# A17
OUT["A17_pred_nonplaceholder_rows"] = sum(1 for c in pred_rows if not c[0].startswith("*(none"))
core_present = {}
for sname, rs in SETS.items():
    present = {}
    for r in rs:
        n = core_num(r["id"])
        if n is not None and 1 <= n <= 117:
            present.setdefault(n, []).append(r)
    never_ver = sorted(n for n, x in present.items() if not any(vA(y["verdict_cell"])[0] for y in x))
    never_ver_b = sorted(n for n, x in present.items() if not any(vB(y["verdict_cell"])[0] for y in x))
    core_present[sname] = {"missing_core_numbers": [n for n in range(1, 118) if n not in present],
                           "present_never_verified_R-A": never_ver, "present_never_verified_R-B": never_ver_b}
OUT["A17_core"] = core_present
OUT["A17_five_col_rows_in_sets"] = {k: sum(1 for r in v if r["ncell"] == 5) for k, v in SETS.items()}

# A08
def multi_ids(r):
    """ids in the first cell, expanded: first id plus bare NNNR.. after a slash."""
    cid = re.sub(r"[*`]", "", r["raw_id_cell"])
    out = []
    m = ID_RE.search(cid.replace(" ", ""))
    if m:
        out.append(m.group(0))
    for part in cid.split("/")[1:]:
        part = part.strip().replace(" ", "")
        mm = re.match(r"^(\d+[A-Za-z0-9]*)$", part)
        if mm:
            out.append("AUDIT-" + mm.group(1))
    return out


a08 = {}
for sname in list(SETS):
    rs = SETS[sname]
    for idsv in ("first", "all"):
        for order in ("file", "time"):
            for vn, vf in (("R-A", vA), ("R-B", vB)):
                per = {}
                seq_rows = rs if order == "file" else sorted(rs, key=lambda r: ((placed_time(r, "P1") or "9999"), r["idx"]))
                for r in seq_rows:
                    ids = multi_ids(r) if idsv == "all" else ([r["id"]] if r["id"] else [])
                    for i in ids:
                        n = core_num(i)
                        if n is not None and 1 <= n <= 117:
                            per.setdefault(n, []).append((i, r))
                dist_seq, dist_rnd, never = {}, {}, []
                tot_seq = tot_rnd = nver = 0
                for n in range(1, 118):
                    lst = per.get(n, [])
                    pos = None
                    for k, (i, r) in enumerate(lst):
                        if vf(r["verdict_cell"])[0]:
                            pos = (k + 1, int(round_label(i, "A")[1]))
                            break
                    if pos is None:
                        never.append(n)
                        continue
                    nver += 1
                    dist_seq[pos[0]] = dist_seq.get(pos[0], 0) + 1
                    dist_rnd[pos[1]] = dist_rnd.get(pos[1], 0) + 1
                    tot_seq += pos[0]
                    tot_rnd += pos[1]
                a08["%s|ids=%s|order=%s|%s" % (sname, idsv, order, vn)] = {
                    "verified_ids": nver, "never": never, "pass_seq_dist": sorted(dist_seq.items()),
                    "pass_round_dist": sorted(dist_rnd.items()),
                    "mean_seq": str(Fraction(tot_seq, nver)) if nver else None,
                    "mean_round": str(Fraction(tot_rnd, nver)) if nver else None}
OUT["ledger_A08"] = a08

# A39 totals: PF/F rows (R-A and R-B) per population, per selected set
a39 = {}
for sname, rs0 in SETS.items():
    for vn, vf in (("R-A", vA), ("R-B", vB)):
        def pff(r):
            a, b, c = vf(r["verdict_cell"])
            return b or c
        allrows = [r for r in rs0 if pff(r)]
        core_rows = [r for r in allrows if category4(r["id"]) == "CORE_TRACK" and 1 <= (core_num(r["id"]) or 0) <= 117]
        modern = [r for r in core_rows if 97 <= core_num(r["id"]) <= 117]
        latest = [r for r in core_rows if core_num(r["id"]) in (112, 113, 115, 116)]
        a39[sname + "|" + vn] = {"all": len(allrows), "core_001_117": len(core_rows), "modern_097_117": len(modern), "latest_112_113_115_116": len(latest)}
OUT["A39_totals"] = a39
# A19 internal rows (addendum A4, after the first run): split by whether the Author cell holds verifier-2
a19 = {}
for sname, rs0 in SETS.items():
    for vn, vf in (("R-A", vA), ("R-B", vB)):
        d19 = {}
        for who, cond in (("verifier_1", lambda r: "verifier-2" not in r["cells"][2]), ("verifier_2", lambda r: "verifier-2" in r["cells"][2])):
            sub19 = [r for r in rs0 if cond(r)]
            ver = sum(1 for r in sub19 if vf(r["verdict_cell"])[0])
            catch = sum(1 for r in sub19 if vf(r["verdict_cell"])[1] or vf(r["verdict_cell"])[2])
            d19[who] = {"runs": len(sub19), "verified": ver, "catches_pf_or_falsified": catch}
        a19[sname + "|" + vn] = d19
OUT["A19_internal_by_author_cell"] = a19


# ---------------------------------------------------------------- A02 digest candidates
hdr = [l for l in L[7:9]]  # header row and separator, 0-based lines 8 and 9
OUT["A02_header_lines"] = [hdr[0][:40], hdr[1][:40]]
sel_info = {}
for sname, rs in SETS.items():
    lines = [L[r["line"] - 1] for r in rs]
    tsorted = sorted(rs, key=lambda r: ((placed_time(r, "P1") or "9999"), r["idx"]))
    lines_t = [L[r["line"] - 1] for r in tsorted]
    last_line = max(r["line"] for r in rs)
    cand = {
        "C1_header_rows_file": "\n".join(hdr + lines) + "\n",
        "C2_rows_file": "\n".join(lines) + "\n",
        "C3_header_rows_timesorted": "\n".join(hdr + lines_t) + "\n",
        "C4_rows_timesorted": "\n".join(lines_t) + "\n",
        "C5_file_prefix_to_last_row": "\n".join(L[:last_line]) + "\n",
        "C6_rows_file_no_trailing_lf": "\n".join(l.rstrip() for l in lines),
    }
    sel_info[sname] = {k: sha(v.encode("utf-8")) for k, v in cand.items()}
OUT["A02_candidate_digests"] = sel_info

# ---------------------------------------------------------------- task logs (A03, A18-A21, A50)
tdir = os.path.join(ROOT, "tasks")
logs = []
for fn in os.listdir(tdir):
    m = re.match(r"^task-(\d+)\.log$", fn)
    if m and int(m.group(1)) <= 5077:
        logs.append((int(m.group(1)), fn))
logs.sort()
OUT["tasklogs_count"] = len(logs)
lines_cache = {}
digests = {}
for n, fn in logs:
    b = open(os.path.join(tdir, fn), "rb").read()
    digests[fn] = sha(b)
    lines_cache[fn] = b
for form in ("with_log", "without_log"):
    for srt in ("string", "numeric"):
        ordered = sorted(logs, key=(lambda x: x[1]) if srt == "string" else (lambda x: x[0]))
        text = "".join("%s:%s\n" % (fn if form == "with_log" else fn[:-4], digests[fn]) for n, fn in ordered)
        OUT["A03_digest_%s_%s" % (form, srt)] = sha(text.encode("utf-8"))
        # string sort over stem names too
        if srt == "string" and form == "without_log":
            ordered2 = sorted(logs, key=lambda x: x[1][:-4])
            t2 = "".join("%s:%s\n" % (fn[:-4], digests[fn]) for n, fn in ordered2)
            OUT["A03_digest_without_log_string_on_stem"] = sha(t2.encode("utf-8"))
# scrub receipt overlap
rec = json.load(open(os.path.join(ROOT, "SECRET_SCRUB_RECEIPT.json"), encoding="utf-8"))
scrub_files = set()


def walk_rec(o):
    if isinstance(o, dict):
        f = o.get("file")
        if isinstance(f, str):
            scrub_files.add(f)
        for v in o.values():
            walk_rec(v)
    elif isinstance(o, list):
        for v in o:
            walk_rec(v)


walk_rec(rec)
OUT["A03_scrub_receipt_files_touching_tasks"] = sorted(f for f in scrub_files if f.startswith("tasks/"))
OUT["A03_scrub_receipt_top_keys"] = sorted(rec.keys()) if isinstance(rec, dict) else None


def family(text):
    ls = [l for l in text.split("\n") if l.strip()][:2]
    j = "\n".join(ls)
    first = ls[0] if ls else ""
    if "deepseek-v4.1-flash" in j:
        return "deepseek_v41_flash"
    if "glm-5.3" in j:
        return "glm_53"
    if "gpt-6-luna" in j:
        return "gpt_6_luna"
    if first.startswith("muse:") or first.startswith("MUSE_"):
        return "muse_code"
    if first.startswith("VIBE_") or "Reading API keys from the system keyring" in j:
        return "mistral_vibe"
    if first.startswith("QWEN_") or "Qwen Code" in j:
        return "qwen_code"
    if first.startswith("GROK_"):
        return "grok_cli"
    if first.startswith("CLAUDE_") or first.startswith("Permission") or first.startswith("# Verdict") \
            or first.startswith("**Verdict") or first.startswith("## AUDIT"):
        return "claude_code"
    return None


def verdict_token(t):
    return re.search(r"(?i)verdict", t) is not None


def rater1(t):
    if re.search(r"wall-clock budget|timed out", t):
        return "timeout"
    if re.search(r"unexpected argument|Couldn't create session|Run aborted|Permission deny rule", t) and not verdict_token(t):
        return "cli_fail"
    return "completed"


def rater2(t):
    if verdict_token(t) or len(t.encode("utf-8")) > 3000:
        return "completed"
    lastline = [l for l in t.split("\n") if l.strip()][-1:] or [""]
    if "wall-clock" in t or (len(t.encode("utf-8")) < 1000 and "." not in lastline[0]):
        return "timeout"
    return "cli_fail"


def catch1(t):
    for l in t.split("\n"):
        if re.search(r"(?i)verdict", l):
            u = l.upper()
            return any(w in u for w in ("FAIL", "PARTIAL", "FRAGILE", "FALSIFIED"))
    return False


def catch2(t):
    tail = t.encode("utf-8")[-1500:].decode("utf-8", "replace").upper()
    return any(w in tail for w in ("FAIL", "PARTIAL/FRAGILE", "BLOCKING", "DEFECT"))


ext = []
unclass = []
for n, fn in logs:
    t = lines_cache[fn].decode("utf-8", "replace")
    if n == 4922:
        continue
    fam = family(t)
    if fam is None:
        unclass.append(n)
        continue
    ext.append((n, fam, t))
OUT["external_runs_count"] = len(ext)
OUT["external_unclassified_logs_count"] = len(unclass)
famc = {}
for n, fam, t in ext:
    famc[fam] = famc.get(fam, 0) + 1
OUT["external_family_counts"] = sorted(famc.items())
EA = ("deepseek_v41_flash", "muse_code", "glm_53")
for rn, rf, cf in (("R1", rater1, catch1), ("R2", rater2, catch2)):
    T = {}
    per = {}
    for n, fam, t in ext:
        o = rf(t)
        c = cf(t) if o == "completed" else None
        d = per.setdefault(fam, {"runs": 0, "completed": 0, "catches": 0, "passes": 0, "timeouts": 0, "cli_fails": 0})
        d["runs"] += 1
        if o == "completed":
            d["completed"] += 1
            d["catches" if c else "passes"] += 1
        elif o == "timeout":
            d["timeouts"] += 1
        else:
            d["cli_fails"] += 1
    T["per_family"] = per

    def agg(names):
        tot = {"runs": 0, "completed": 0, "catches": 0, "passes": 0, "timeouts": 0, "cli_fails": 0}
        for f in names:
            for k in tot:
                tot[k] += per.get(f, {}).get(k, 0)
        return tot

    T["external_total"] = agg(per.keys())
    T["east_asia"] = agg(EA)
    T["others"] = agg([f for f in per if f not in EA])
    T["harness_failures"] = T["external_total"]["timeouts"] + T["external_total"]["cli_fails"]
    OUT["tasklog_rater_" + rn] = T
# polling label (A29 partial)
poll = 0
for n, fn in logs:
    t = lines_cache[fn].decode("utf-8", "replace")
    fl = ([l for l in t.split("\n") if l.strip()] or [""])[0]
    if re.match(r"^Foundation-0/aletheia# ?1\b", fl):
        poll += 1
OUT["A29_coordinator_logs_first_line_aletheia1_poll"] = poll
OUT["A29_logs_total"] = len(logs)

print(json.dumps(OUT, sort_keys=True, indent=1, default=str))
