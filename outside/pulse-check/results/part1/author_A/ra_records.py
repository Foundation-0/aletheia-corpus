"""Author A recomputation: board, ledger, task logs. Standard library only.
Usage: python3 -I -B ra_records.py <corpus_root>
Prints one JSON document (sorted keys). No bare assert anywhere."""
import glob
import hashlib
import json
import math
import os
import re
import sys
from fractions import Fraction

ROOT = sys.argv[1] if len(sys.argv) > 1 else "."
CUT_SEQ = 1018
CUT_TIME = "2026-11-22 13:22:59"
CUT_MIN = "2026-11-22 13:22"
ID_RE = re.compile(r"AUDIT-[A-Za-z0-9]+(-[A-Za-z0-9]+)*")


def sha(b):
    return hashlib.sha256(b).hexdigest()


def frac_s(x):
    return "%d/%d" % (x.numerator, x.denominator)


def pct(x, places=2):
    """round half up of exact fraction*100 to places"""
    scaled = x * 100 * (10 ** places)
    n = scaled.numerator
    d = scaled.denominator
    q = (2 * n + d) // (2 * d)
    s = "%d" % abs(q)
    s = s.rjust(places + 1, "0")
    return ("-" if q < 0 else "") + s[:-places] + "." + s[-places:]


# ---------------- board ----------------
def load_board():
    raw = open(os.path.join(ROOT, "swarm/board.jsonl"), "rb").read()
    lines = raw.split(b"\n")
    if lines and lines[-1] == b"":
        lines = lines[:-1]
    posts = [json.loads(l.decode("utf-8")) for l in lines]
    return lines, posts


def parse_t(s):
    # 'YYYY-MM-DD HH:MM:SS' -> seconds since a fixed day count
    d, t = s.split(" ")
    y, m, dd = [int(x) for x in d.split("-")]
    h, mi, se = [int(x) for x in t.split(":")]
    days = (y * 372 + m * 31 + dd)
    return days * 86400 + h * 3600 + mi * 60 + se


def key_of(idm):
    k = re.sub(r"(?<=[-0-9])R[0-9]*[a-z]?$", "", idm)
    return k.rstrip("-")


def first_id(text):
    m = ID_RE.search(text)
    return m.group(0) if m else None


def keys_in(text):
    return set(key_of(m.group(0)) for m in ID_RE.finditer(text))


def percentile_nr(vals, p):
    s = sorted(vals)
    n = len(s)
    r = -((-p * n) // 100)  # ceil(p*n/100)
    return s[max(r, 1) - 1]


def median_two(vals):
    s = sorted(vals)
    n = len(s)
    if n % 2:
        return Fraction(s[n // 2])
    return Fraction(s[n // 2 - 1] + s[n // 2], 2)


def median_low(vals):
    s = sorted(vals)
    return Fraction(s[(len(s) - 1) // 2])


def p90_type7(vals):
    s = sorted(vals)
    n = len(s)
    pos = Fraction(9 * (n - 1), 10)
    lo = pos.numerator // pos.denominator
    fr = pos - lo
    if lo + 1 >= n:
        return Fraction(s[-1])
    return s[lo] + fr * (s[lo + 1] - s[lo])


def handoffs(posts, rule):
    prefix = [p for p in posts if p["seq"] <= CUT_SEQ]
    hs = []
    for p in prefix:
        t = p["text"].lstrip()
        addr = None
        if t.startswith("@verifier-2"):
            addr = "verifier-2"
        elif t.startswith("@verifier"):
            addr = "verifier"
        if addr is None:
            continue
        fid = first_id(p["text"])
        if fid is None:
            continue
        hs.append({"seq": p["seq"], "t": parse_t(p["time"]), "addr": addr, "key": key_of(fid)})
    out = []
    for h in hs:
        res = None
        for p in prefix:
            if p["seq"] <= h["seq"]:
                continue
            if rule == "A":
                if p["agent"] != h["addr"]:
                    continue
            else:
                if p["agent"] not in ("verifier", "verifier-2"):
                    continue
            if h["key"] in keys_in(p["text"]):
                res = p
                break
        out.append((h, parse_t(res["time"]) if res else None, res["seq"] if res else None))
    # queue depth
    rows = []
    for h, rt, rseq in out:
        depth = 1
        for h2, rt2, _ in out:
            if h2["addr"] == h["addr"] and h2["seq"] < h["seq"] and (rt2 is None or rt2 > h["t"]):
                depth += 1
        rows.append({"seq": h["seq"], "addr": h["addr"], "key": h["key"],
                     "lat": (rt - h["t"]) if rt is not None else None, "depth": depth,
                     "res_seq": rseq})
    return rows


def lat_stats(rows):
    lats = [r["lat"] for r in rows]
    n = len(lats)
    if n == 0:
        return {"n": 0}
    tot = sum(lats)
    return {"n": n, "mean": frac_s(Fraction(tot, n)), "mean_f": float(Fraction(tot, n)),
            "median": frac_s(median_two(lats)), "median_low": frac_s(median_low(lats)),
            "p90_nr": percentile_nr(lats, 90), "p90_t7": frac_s(p90_type7(lats)),
            "max": max(lats), "maxq": max(r["depth"] for r in rows)}


def board_part(res):
    lines, posts = load_board()
    pre = lines[:CUT_SEQ]
    res["A01"] = {"sha256": sha(b"".join(l + b"\n" for l in pre)),
                  "first_seq": posts[0]["seq"], "last_seq": posts[CUT_SEQ - 1]["seq"],
                  "n": CUT_SEQ, "t0": posts[0]["time"], "t1": posts[CUT_SEQ - 1]["time"],
                  "contiguous": [p["seq"] for p in posts[:CUT_SEQ]] == list(range(1, CUT_SEQ + 1)),
                  "board_total_lines": len(lines)}
    counts = {}
    for p in posts[:CUT_SEQ]:
        counts[p["agent"]] = counts.get(p["agent"], 0) + 1
    res["A05"] = {"counts": counts, "sum": sum(counts.values()),
                  "sorted_desc": sorted(counts.values(), reverse=True)}
    # A09
    p925 = posts[924]
    t925 = parse_t(p925["time"])
    e1 = parse_t(CUT_TIME) - t925
    a09 = {"post925_agent": p925["agent"], "post925_time": p925["time"],
           "post925_has_AUDIT-114": "AUDIT-114" in p925["text"], "E1_cutoff_s": e1}
    e3 = None
    for p in posts[925:CUT_SEQ]:
        if p["agent"] == "verifier" and "AUDIT-114" in p["text"]:
            e3 = (p["seq"], parse_t(p["time"]) - t925)
            break
    a09["E3_next_verifier_post"] = e3
    res["A09"] = a09
    res["_posts"] = None
    # handoffs
    for rule in ("A", "B"):
        rows = handoffs(posts, rule)
        matched = [r for r in rows if r["lat"] is not None]
        pre_v2 = [r for r in matched if r["seq"] <= 907]
        post_v2 = [r for r in matched if r["seq"] >= 908]
        act = [r for r in pre_v2 if r["lat"] <= 7200]
        pausesA = [r for r in pre_v2 if r["lat"] > 10800]
        pauses7 = [r for r in pre_v2 if r["lat"] > 7200]
        res["A31_A32_M" + rule] = {
            "handoffs_total": len(rows), "all_pre_v2": sum(1 for r in rows if r["seq"] <= 907), "all_post_v2": sum(1 for r in rows if r["seq"] >= 908), "matched": len(matched), "unmatched": len(rows) - len(matched),
            "pre_v2_all": lat_stats(pre_v2), "pre_v2_active": lat_stats(act), "post_v2": lat_stats(post_v2),
            "pauses_gt_3h": len(pauses_or(pausesA)), "pauses_gt_7200": len(pauses_or(pauses7)),
            "post_v2_by_addr": {a: len([r for r in post_v2 if r["addr"] == a]) for a in ("verifier", "verifier-2")},
            "matched_pre_by_cut_907": len(pre_v2), "matched_post_by_cut_908": len(post_v2)}
    return posts


def pauses_or(x):
    return x


# ---------------- ledger ----------------
def split_cells(l):
    m = re.sub(r"(`[^`]*`|\$[^$]*\$)", lambda x: x.group(0).replace("|", "\x00"), l.strip())
    m = m.replace("\\|", "\x00")
    return [c.replace("\x00", "|").strip() for c in m.split("|")[1:-1]]


def load_ledger(posts):
    text = open(os.path.join(ROOT, "expedition/verification/AUDIT_LOG.md"), encoding="utf-8").read()
    L = text.split("\n")
    start = None
    for i, l in enumerate(L):
        if l.strip() == "## Audits":
            start = i
            break
    rows = []
    hdr = []
    pos = 0
    for i in range(start + 1, len(L)):
        l = L[i]
        if l.startswith("###"):
            break
        if l.startswith("## "):
            break
        if not l.startswith("|"):
            continue
        cells = split_cells(l)
        if len(hdr) < 2:
            hdr.append(l)
            continue
        pos += 1
        n = len(cells)
        if n == 9:
            kind = "full"
        elif n == 5:
            kind = "short"
        else:
            kind = "other%d" % n
        idcell = re.sub(r"[*`\s]", "", cells[0])
        mid = ID_RE.search(idcell)
        rid = mid.group(0) if mid else None
        allids = [m.group(0) for m in ID_RE.finditer(idcell)]
        # combined cell, second id without prefix e.g. 'AUDIT-015R/016R'
        extra = re.findall(r"/\s*(\d+[A-Za-z0-9]*)", re.sub(r"[*`]", "", cells[0]))
        verdict = cells[7] if kind == "full" else (cells[4] if kind == "short" else "")
        date = cells[1].replace("`", "").strip()
        rows.append({"pos": pos, "line": l, "cells": cells, "kind": kind, "id": rid, "allids": allids,
                     "extra": extra, "verdict": verdict, "date": date, "author": cells[2]})
    # preregistered table
    pre_entries = 0
    in_pre = False
    for l in L:
        if l.startswith("## Pre-Registered"):
            in_pre = True
            continue
        if in_pre and l.startswith("|"):
            if "none registered yet" in l or l.startswith("| Pred ID") or l.startswith("|---"):
                continue
            pre_entries += 1
    # announcing posts
    for r in rows:
        r["announce"] = None
        if r["id"]:
            for p in posts:
                if p["agent"] == "verifier-2" and r["id"] in p["text"]:
                    r["announce"] = p["seq"]
                    break
        r["minute"] = r["date"] if re.match(r"\d{4}-\d\d-\d\d \d\d:\d\d$", r["date"]) else None
    return rows, hdr, pre_entries, L, start


def vr_A(v):
    return ("VERIFIED" in v) and not any(w in v for w in ("PARTIAL", "FRAGILE", "FALSIFIED"))


def cls_B(v):
    s = re.sub(r"[*`]", "", v).lstrip()
    m = re.match(r"[A-Z/_]*", s)
    run = m.group(0)
    if run.startswith("VERIFIED"):
        return "V"
    if "PARTIAL" in run or "FRAGILE" in run:
        return "P"
    if run.startswith("FALSIFIED"):
        return "F"
    return "O"


def is_core(r):
    return bool(r["id"]) and re.match(r"AUDIT-\d", r["id"]) is not None


def category(r):
    if is_core(r):
        return "CORE_TRACK"
    w = r["id"][len("AUDIT-"):].split("-")[0].upper()
    if w == "PR":
        return "PR_CLEARANCE"
    if w in ("REV", "REVIEW", "REVIEWS"):
        return "REVIEW_CLEARANCE"
    return "SPECIAL"


def round_label(r, keep):
    body = r["id"][len("AUDIT-"):]
    m = re.search(r"(^|[-0-9])R([0-9]*)([a-z]?)$", body)
    if not m:
        return "R1"
    d = m.group(2) or "2"
    if keep and m.group(3):
        return "R" + d + m.group(3)
    return "R" + d


def rs_set(rows):
    out = []
    for r in rows:
        if r["kind"] == "full" and r["minute"] and r["minute"] <= CUT_MIN:
            out.append(r)
        elif r["kind"] == "short" and r["announce"] is not None and r["announce"] <= CUT_SEQ:
            out.append(r)
    return out


def p2_set(rows):
    return [r for r in rows if r["minute"] and r["minute"] <= CUT_MIN]


def before_flag(r, posts, strict, undated):
    """True before, False after, None excluded."""
    if r["minute"]:
        t = r["minute"]
        if t[:10] != "2026-11-22":
            return t[:10] < "2026-11-22"
        hm = t[11:16]
        return hm < "07:56" if strict else hm <= "07:56"
    if undated == "drop":
        return None
    if r["announce"] is None:
        return None
    pt = posts[r["announce"] - 1]["time"]
    if pt[:10] != "2026-11-22":
        return pt[:10] < "2026-11-22"
    hm = pt[11:16]
    return hm < "07:56" if strict else hm <= "07:56"


def rate(rows, vf):
    n = len(rows)
    v = sum(1 for r in rows if vf(r))
    return {"v": v, "n": n, "frac": frac_s(Fraction(v, n)) if n else "n/a", "pct": pct(Fraction(v, n)) if n else "n/a"}


def ledger_part(out, posts):
    rows, hdr, pre_entries, L, start = load_ledger(posts)
    out["ledger_shape"] = {"data_rows": len(rows), "full": sum(1 for r in rows if r["kind"] == "full"),
                           "short": sum(1 for r in rows if r["kind"] == "short"),
                           "other": sum(1 for r in rows if r["kind"].startswith("other")),
                           "no_id": sum(1 for r in rows if r["id"] is None)}
    P2 = p2_set(rows)
    out["sets"] = {}
    for name in ("RSa", "RSb"):
        res = {}
        RS = rs_set(rows) if name == "RSa" else rs_set_b(rows)
        analyze(res, posts, rows, RS, P2, hdr, pre_entries)
        out["sets"][name] = res
    return rows


def rs_set_b(rows):
    """RSb: full rows with minute <= 13:23 (AUDIT-117 is stamped 13:23) plus short rows announced by post <= 1018."""
    out = []
    for r in rows:
        if r["kind"] == "full" and r["minute"] and r["minute"] <= "2026-11-22 13:23":
            out.append(r)
        elif r["kind"] == "short" and r["announce"] is not None and r["announce"] <= CUT_SEQ:
            out.append(r)
    return out


def analyze(res, posts, rows, RS, P2, hdr, pre_entries):
    res["RS"] = {"n": len(RS), "full": sum(1 for r in RS if r["kind"] == "full"),
                 "short": sum(1 for r in RS if r["kind"] == "short"),
                 "short_announce": [(r["id"], r["announce"]) for r in rows if r["kind"] == "short"],
                 "P2_n": len(P2)}
    # verifier split
    def isv2(r):
        a = re.sub(r"[*`@\s]", "", r["author"])
        return a.startswith("verifier-2")
    res["A02"] = {"rows": len(RS), "by_v1": sum(1 for r in RS if not isv2(r)), "by_v2": sum(1 for r in RS if isv2(r))}
    # A02 digest candidates
    hdrl = [h for h in hdr]
    data = [r["line"] for r in RS]
    srt = [r["line"] for r in sorted(RS, key=lambda r: (r["minute"] or "9999", r["pos"]))]
    full_first = [r["line"] for r in RS if r["kind"] == "full"] + [r["line"] for r in RS if r["kind"] == "short"]

    def dg(ls, trail=True):
        s = "\n".join(ls) + ("\n" if trail else "")
        return sha(s.encode("utf-8"))
    res["A02"]["digests"] = {
        "C1_file_order": dg(data), "C2_header_plus": dg(hdrl + data),
        "C3_sorted": dg(srt), "C4_header_sorted": dg(hdrl + srt),
        "C5_short_last": dg(full_first), "C6_no_trailing_lf": dg(data, False)}
    # A06, A07
    out = {}
    for name, fn in (("R-A", lambda r: "V" if vr_A(r["verdict"]) else ("F" if "FALSIFIED" in r["verdict"] else ("P" if ("PARTIAL" in r["verdict"] or "FRAGILE" in r["verdict"]) else "O"))),
                     ("R-B", lambda r: cls_B(r["verdict"]))):
        cnt = {"V": 0, "P": 0, "F": 0, "O": 0}
        for r in RS:
            cnt[fn(r)] += 1
        out[name] = cnt
    res["A06"] = out
    cats = {}
    for r in RS:
        c = category(r)
        d = cats.setdefault(c, {"n": 0, "V_A": 0, "V_B": 0})
        d["n"] += 1
        d["V_A"] += 1 if vr_A(r["verdict"]) else 0
        d["V_B"] += 1 if cls_B(r["verdict"]) == "V" else 0
    res["A07_category"] = cats
    for keep in (False, True):
        rd = {}
        for r in RS:
            c = round_label(r, keep)
            d = rd.setdefault(c, {"n": 0, "V_A": 0, "V_B": 0})
            d["n"] += 1
            d["V_A"] += 1 if vr_A(r["verdict"]) else 0
            d["V_B"] += 1 if cls_B(r["verdict"]) == "V" else 0
        res["A07_round_" + ("keep" if keep else "drop")] = rd
    # A08
    for variant, rulename in (("V1", "R-A"), ("V2", "R-A"), ("V1", "R-B"), ("V2", "R-B")):
        vfn = vr_A if rulename == "R-A" else (lambda v: cls_B(v) == "V")
        nums = ["%03d" % i for i in range(1, 118)]
        passes = {}
        order = sorted(RS, key=lambda r: (r["minute"] or "9999", r["pos"]))
        nonver = []
        for n in nums:
            keyname = "AUDIT-" + n
            seq = []
            for r in order:
                ks = []
                if r["id"]:
                    ks.append(key_of(r["id"]))
                if variant == "V2":
                    for e in r["extra"]:
                        ks.append(key_of("AUDIT-" + e))
                    for a in r["allids"][1:]:
                        ks.append(key_of(a))
                if keyname in ks:
                    seq.append(r)
            p = None
            for i, r in enumerate(seq, 1):
                if vfn(r["verdict"]):
                    p = i
                    break
            if p is None:
                nonver.append((n, len(seq)))
            else:
                passes[n] = p
        dist = {}
        for v in passes.values():
            dist[v] = dist.get(v, 0) + 1
        nv = len(passes)
        tot = sum(passes.values())
        res["A08_" + variant + "_" + rulename] = {"verified": nv, "dist": dist, "within2": dist.get(1, 0) + dist.get(2, 0),
                                  "within2_pct": pct(Fraction(dist.get(1, 0) + dist.get(2, 0), nv)) if nv else "n/a",
                                  "mean": frac_s(Fraction(tot, nv)) if nv else "n/a",
                                  "nonverified": nonver}
    # ordinal map used for the R1-by-ordinal variant of A12
    ordmap = {}
    seen2 = {}
    for r in sorted(RS, key=lambda r: (r["minute"] or "9999", r["pos"])):
        k = key_of(r["id"])
        seen2[k] = seen2.get(k, 0) + 1
        ordmap[r["pos"]] = seen2[k]
    # A10/A11-A14 grid
    grid = {}
    for rule in ("R-A", "R-B"):
        vf = (lambda r: vr_A(r["verdict"])) if rule == "R-A" else (lambda r: cls_B(r["verdict"]) == "V")
        for strict in (True, False):
            for und in ("drop", "post"):
                b, a = [], []
                for r in RS:
                    f = before_flag(r, posts, strict, und)
                    if f is None:
                        continue
                    (b if f else a).append(r)
                key = "%s|%s|%s" % (rule, "strict" if strict else "notlater", und)
                core = lambda r: is_core(r)
                r1 = lambda r: round_label(r, False) == "R1"
                grid[key] = {
                    "n_before": len(b), "n_after": len(a),
                    "all": [rate(b, vf), rate(a, vf)],
                    "R1": [rate([r for r in b if r1(r)], vf), rate([r for r in a if r1(r)], vf)],
                    "R1_ordinal": [rate([r for r in b if ordmap[r["pos"]] == 1], vf), rate([r for r in a if ordmap[r["pos"]] == 1], vf)],
                    "core": [rate([r for r in b if core(r)], vf), rate([r for r in a if core(r)], vf)],
                    "noncore": [rate([r for r in b if not core(r)], vf), rate([r for r in a if not core(r)], vf)]}
    res["A10_A14_grid"] = grid
    # P2 variant of the split (plan 5.2 fixed rule, for reference)
    p2b = [r for r in P2 if before_flag(r, posts, True, "drop")]
    res["P2_split_strict"] = {"before": len(p2b), "after": len(P2) - len(p2b)}
    # A15
    rx = re.compile(r"(?i)mid-audit[^|]{0,80}(churn|mutat|chang|edit)|live (in-place|file|mid-audit)[^|]{0,40}(churn|mutat|chang)|file churn|in-place (file )?churn")
    hits = {"before": [], "after": []}
    for r in RS:
        if rx.search(" | ".join(r["cells"])):
            f = before_flag(r, posts, True, "post")
            hits["before" if f else "after"].append(r["id"])
    res["A15"] = hits
    # A17
    nums_present = set()
    for r in RS:
        if r["id"] and is_core(r):
            nums_present.add(key_of(r["id"]))
    missing = ["%03d" % i for i in range(1, 118) if "AUDIT-%03d" % i not in nums_present]
    res["A17"] = {"preregistered_entries": pre_entries, "short_rows_in_RS": sum(1 for r in RS if r["kind"] == "short"),
                  "core_numbers_without_RS_row": missing}
    # A09 E2
    t925 = parse_t(posts[924]["time"])
    e2 = None
    for r in rows:
        if r["id"] and key_of(r["id"]) == "AUDIT-114" and r["minute"]:
            e2 = (r["id"], r["minute"], parse_t(r["minute"] + ":00") - t925)
            break
    res["A09_E2_first_ledger_row_AUDIT-114"] = e2
    # A39 totals
    def num(r):
        m = re.match(r"AUDIT-(\d+)", key_of(r["id"]))
        return int(m.group(1)) if m else None
    res["A39_totals"] = {}
    for rulename in ("R-A", "R-B"):
        if rulename == "R-A":
            nv_rows = [r for r in RS if not vr_A(r["verdict"])]
        else:
            nv_rows = [r for r in RS if cls_B(r["verdict"]) != "V"]
        res["A39_totals"][rulename] = {
            "core_all": sum(1 for r in nv_rows if is_core(r) and num(r) is not None and 1 <= num(r) <= 117),
            "modern_097_117": sum(1 for r in nv_rows if is_core(r) and num(r) is not None and 97 <= num(r) <= 117),
            "latest_112_113_115_116": sum(1 for r in nv_rows if is_core(r) and num(r) in (112, 113, 115, 116)),
            "all": len(nv_rows)}
    # A07 round by ordinal of the row among rows with the same target key (added after the id-suffix variant
    # was seen not to match the report's table; reported as a separate variant)
    seen = {}
    ordc = {}
    for r in sorted(RS, key=lambda r: (r["minute"] or "9999", r["pos"])):
        k = key_of(r["id"])
        seen[k] = seen.get(k, 0) + 1
        d = ordc.setdefault("R%d" % seen[k], {"n": 0, "V_A": 0, "V_B": 0})
        d["n"] += 1
        d["V_A"] += 1 if vr_A(r["verdict"]) else 0
        d["V_B"] += 1 if cls_B(r["verdict"]) == "V" else 0
    res["A07_round_ordinal_by_key"] = ordc
    # A15 board variant (added after the ledger-text variant found nothing)
    rxb = re.compile(r"(?i)mid-audit|live[^.\n]{0,30}(churn|in-place)|in-place[^.\n]{0,30}(churn|chang|mutat)|file churn|snapshot churn")
    hb = {"before": {}, "after": {}}
    for p_ in posts[:CUT_SEQ]:
        if rxb.search(p_["text"]):
            fid = first_id(p_["text"])
            k = key_of(fid) if fid else "NOID"
            hm = p_["time"]
            before = (hm[:10] < "2026-11-22") or (hm[11:16] < "07:56")
            hb["before" if before else "after"].setdefault(k, []).append(p_["seq"])
    res["A15_board_variant"] = {"before_keys": sorted(hb["before"].keys()), "after_keys": sorted(hb["after"].keys()),
                                "before_posts": sum(len(v) for v in hb["before"].values()),
                                "after_posts": sum(len(v) for v in hb["after"].values())}

# ---------------- task logs ----------------
FAM_PREFIX = [("DS", "deepseek_v41_flash"), ("GLM", "glm_53"), ("MUSE", "muse_code"), ("VIBE", "mistral_vibe"),
              ("QWEN", "qwen_code"), ("GROK", "grok_cli"), ("CLAUDE", "claude_code")]
FAM_MODEL = [("deepseek", "deepseek_v41_flash"), ("glm", "glm_53"), ("gpt-6-luna", "gpt_6_luna")]
EA = ("deepseek_v41_flash", "muse_code", "glm_53")


def family_of(text):
    lines = [l for l in text.replace("\r", "").split("\n") if l.strip()]
    if not lines:
        return None
    first = lines[0]
    m = re.match(r"([A-Z0-9_]+?)_?(?:[A-Z0-9_]*)=", first)
    if m:
        var = first.split("=")[0]
        for pre, fam in FAM_PREFIX:
            if var.startswith(pre):
                return fam
    for ln in lines[:5]:
        m2 = re.match(r">\s*build\s*\S\s*(\S+)", ln)
        if m2:
            model = m2.group(1).lower()
            for pre, fam in FAM_MODEL:
                if model.startswith(pre):
                    return fam
    if first.startswith("Permission deny rule"):
        return "claude_code"
    return None


def task_part(res):
    files = glob.glob(os.path.join(ROOT, "tasks", "task-*.log"))
    items = []
    for p in files:
        name = os.path.basename(p)
        n = int(re.match(r"task-(\d+)\.log$", name).group(1))
        items.append((n, name, p))
    items = [i for i in items if i[0] <= 5077]
    items.sort()
    digs = []
    texts = {}
    for n, name, p in items:
        b = open(p, "rb").read()
        digs.append((n, name, sha(b)))
        texts[n] = b.decode("utf-8", "replace")
    num = "".join("%s:%s\n" % (name, d) for n, name, d in digs)
    strs = "".join("%s:%s\n" % (name, d) for n, name, d in sorted(digs, key=lambda x: x[1]))
    res["A03"] = {"n": len(items), "digest_numeric_sort": sha(num.encode()), "digest_string_sort": sha(strs.encode())}
    to_tail = re.compile(r"(?i)Stopped: deadline|wall-clock budget[^\n]{0,40}exceeded|Run aborted")
    cf_tail = re.compile(r"error: unexpected argument|Couldn't create session|Input must be provided|put a prompt before|workspace is untrusted|YOLO mode \(shift")
    verdict_rx = re.compile(r"(?i)verdict")
    bad_rx = re.compile(r"(?i)FAIL(?!-?closed)|PARTIAL|FRAGILE|FALSIF|BYPASS|CRASH|REQUEST_CHANGES|CHANGES_REQUESTED")
    ok_rx = re.compile(r"(?i)\bPASS\b|VERIFIED")
    ext_variants = {}
    for variant in ("rules1", "rules1_plus_2846"):
        fams = {}
        outcome = {}
        for n, name, p in items:
            t = texts[n]
            f = family_of(t)
            if variant == "rules1_plus_2846" and n == 2846:
                f = "claude_code"
            fams[n] = f
            if f is None or n == 4922:
                continue
            size = len(t.encode("utf-8"))
            tail = t[-1500:]
            if to_tail.search(tail):
                o = "timeout"
            elif size < 700 and not to_tail.search(tail) and not re.search(r"(?i)verdict|PASS|defect", t):
                o = "cli_fail"
            elif cf_tail.search(tail) and size < 7000:
                o = "cli_fail"
            else:
                tl = [l for l in t[-4000:].split("\n") if verdict_rx.search(l)]
                if not tl:
                    o = "unclassified_completed"
                else:
                    last = tl[-1]
                    if bad_rx.search(last) and not ok_rx.search(last):
                        o = "catch"
                    elif ok_rx.search(last) and not bad_rx.search(last):
                        o = "pass"
                    elif bad_rx.search(last):
                        o = "catch"
                    else:
                        o = "unclassified_completed"
            outcome[n] = o
        ext = sorted(outcome.keys())
        per = {}
        for n in ext:
            d = per.setdefault(fams[n], {"runs": 0, "completed": 0, "catch": 0, "pass": 0, "unclassified_completed": 0,
                                         "timeout": 0, "cli_fail": 0, "tasks": []})
            d["runs"] += 1
            o = outcome[n]
            if o in ("catch", "pass", "unclassified_completed"):
                d["completed"] += 1
            d[o] += 1
            d["tasks"].append(n)
        ea = [n for n in ext if fams[n] in EA]
        oth = [n for n in ext if fams[n] not in EA]

        def agg(ns, outcome=outcome):
            return {"runs": len(ns),
                    "completed": sum(1 for n in ns if outcome[n] in ("catch", "pass", "unclassified_completed")),
                    "catch": sum(1 for n in ns if outcome[n] == "catch"),
                    "pass": sum(1 for n in ns if outcome[n] == "pass"),
                    "unclassified": sum(1 for n in ns if outcome[n] == "unclassified_completed"),
                    "timeout": sum(1 for n in ns if outcome[n] == "timeout"),
                    "cli_fail": sum(1 for n in ns if outcome[n] == "cli_fail"),
                    "timeout_tasks": [n for n in ns if outcome[n] == "timeout"],
                    "cli_fail_tasks": [n for n in ns if outcome[n] == "cli_fail"]}
        ext_variants[variant] = {"per_family": per, "external_total": agg(ext), "east_asia": agg(ea), "other": agg(oth),
                                 "unmatched_logs_count": sum(1 for n, _, _ in items if fams[n] is None)}
    res["A19_A20_A21_A50"] = ext_variants
    poll = []
    for n, name, p in items:
        lines = [l.strip() for l in texts[n].replace("\r", "").split("\n") if l.strip()]
        if lines and re.match(r"(=== )?Foundation-0/aletheia# ?1", lines[0]):
            poll.append(n)
    res["A29_tasks"] = {"total_logs": len(items), "polling_first_line": len(poll)}
    res["A18_external_for_sum"] = {"rules1": len(ext_variants["rules1"]["per_family"]) and ext_variants["rules1"]["external_total"]["runs"],
                                   "rules1_plus_2846": ext_variants["rules1_plus_2846"]["external_total"]["runs"]}


def main():
    res = {}
    posts = board_part(res)
    ledger_part(res, posts)
    task_part(res)
    res.pop("_posts", None)
    sys.stdout.write(json.dumps(res, sort_keys=True, indent=1, default=str) + "\n")


main()
