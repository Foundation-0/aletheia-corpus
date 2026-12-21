#!/usr/bin/env python3
"""Held-out test program for the blind pulse (plan PREREG.md 5.1, 6.3-6.5a, BLIND_PULSE_PROTOCOL.md 4, 5, 8).

Standard library only. Run with python3 -I -B. See INTERFACE.md for formats and exit codes.
Every reading the plan does not fix is marked with the comment tag  OPEN-Q<n>  and listed in OPEN_QUESTIONS.md.
"""
import calendar
import datetime
import bisect
import hashlib
import json
import math
import random
import re
import sys
from fractions import Fraction

VERSION = "heldout_program/v6"
SEED_PREFIX = "pulse-check|v1|"
DRAWS = 9999
N_DECOYS = 100
N_CAND = 200
ALPHA_NUM, ALPHA_DEN = 1, 80
BIN_NAMES = ("0", "6", "12", "18")
EPS = 1e-12

EXIT_OK, EXIT_INPUT, EXIT_HASH, EXIT_REFUSED = 0, 2, 3, 4


class Refuse(Exception):
    pass


class InputError(Exception):
    pass


# ----------------------------------------------------------------------------- seeds
def seed_key(run, unit, net, null, draw):
    for f in (run, unit, net, null):
        if "|" in f:
            raise InputError("bar in seed key field: %r" % f)
    return "%s%s|%s|%s|%s|%d" % (SEED_PREFIX, run, unit, net, null, draw)


def rng_for(run, unit, net, null, draw):
    key = seed_key(run, unit, net, null, draw)
    seed = int.from_bytes(hashlib.sha256(key.encode("ascii")).digest()[:8], "big")
    return random.Random(seed)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        h.update(fh.read())
    return h.hexdigest()


# ----------------------------------------------------------------------------- loading
TIME_RE = re.compile(r"(\d{4})-(\d{2})-(\d{2})[ T](\d{2}):(\d{2})(?::(\d{2}))?")
ROWID_RE = re.compile(r"AUDIT-[A-Za-z0-9]+(-[A-Za-z0-9]+)*")
TERM_RE = re.compile(r"(?<!`)`([^`\n]+)`(?!`)")
VOCAB_OK = re.compile(r"^[A-Za-z0-9_.#/:-]{3,40}$")
VERDICT_WORDS = re.compile(r"FALSIFIED|PARTIAL|FRAGILE|VERIFIED")


def parse_time(s):
    m = TIME_RE.search(s)
    if not m:
        return None
    y, mo, d, h, mi, se = m.groups()
    se = int(se) if se else 0
    t = calendar.timegm((int(y), int(mo), int(d), int(h), int(mi), se, 0, 0, 0))
    return t, "%s-%s-%s" % (y, mo, d), int(h)


def hour_bin(h):
    return str((h // 6) * 6)


def clean_cell(s):
    return s.replace("*", "").replace("`", "").strip()


def terms_of(text):
    return set(TERM_RE.findall(text))


def load_board_text(text):
    posts = []
    for idx, line in enumerate(text.splitlines()):
        if not line.strip():
            continue
        try:
            o = json.loads(line)
        except ValueError as e:
            raise InputError("board line %d is not JSON: %s" % (idx + 1, e))
        for k in ("seq", "agent", "text", "time"):
            if k not in o:
                raise InputError("board line %d lacks %s" % (idx + 1, k))
        if not isinstance(o["seq"], int) or isinstance(o["seq"], bool):
            raise InputError("board line %d: seq is not an integer" % (idx + 1))
        pt = parse_time(str(o["time"]))
        if pt is None:
            raise InputError("board line %d: bad time %r" % (idx + 1, o["time"]))
        t, day, h = pt
        txt = o["text"] if isinstance(o["text"], str) else str(o["text"])
        posts.append({
            "seq": o["seq"], "agent": str(o["agent"]), "text": txt, "t": t, "day": day,
            "hb": hour_bin(h), "kind": o.get("kind"), "length": len(txt),
            "lines": len(txt.splitlines()), "terms": terms_of(txt), "idx": idx})
    posts.sort(key=lambda p: (p["t"], p["idx"]))
    return posts


def split_cells(line):
    s = line.strip()
    cells = re.split(r"(?<!\\)\|", s)
    if s.startswith("|"):
        cells = cells[1:]
    if s.endswith("|") and not s.endswith("\\|"):
        cells = cells[:-1]
    return [c.replace("\\|", "|") for c in cells]


def row_derived(rid):
    rest = rid[len("AUDIT-"):]
    later = re.search(r"(^|[-0-9])R[0-9]*[a-z]?$", rest) is not None
    m = re.search(r"R[0-9]*[a-z]?$", rid)
    tkey = rid
    if m and m.start() > 0 and (rid[m.start() - 1].isdigit() or rid[m.start() - 1] == "-"):
        tkey = rid[:m.start()]
        if tkey.endswith("-"):
            tkey = tkey[:-1]
    parts = rid.split("-")
    if re.match(r"AUDIT-[0-9]", rid):
        cat = "CORE"
    else:
        cat = parts[1].upper()
    return ("LATER" if later else "FIRST"), tkey, cat


def verdict_class_of(s):
    if "FALSIFIED" in s:
        return "FALSIFIED"
    if "PARTIAL" in s or "FRAGILE" in s:
        return "PARTIAL"
    if "VERIFIED" in s:
        return "VERIFIED"
    return "OTHER"


AUDIT_TIME_RE = re.compile(r"\d{4}-\d{2}-\d{2} \d{2}:\d{2}(?::\d{2})?")
VERDICT_START = ("VERIFIED", "FALSIFIED", "PARTIAL", "FRAGILE")


def load_audit_text(text):
    """P-a (PB6). Audit rows are lines that start with a pipe and a space and whose first cell, after removing asterisks, backticks
    and spaces, begins with AUDIT-. Cells 1 to 4 are id, time, Author, Target / Claim. The time cell, stripped of asterisks,
    backticks and spaces at its ends, must be YYYY-MM-DD HH:MM. The novelty cell is the first cell from position 5 that starts with
    N0, N1 or N2; the verdict cell is the first later cell that starts with a verdict word (without a novelty cell, the first such
    cell from position 5). Rows that cannot be read are counted by reason and left out."""
    rows = []
    skipped = {"fewer_than_4_cells": 0, "no_id": 0, "no_minute_time": 0, "no_verdict_cell": 0}
    for idx, line in enumerate(text.splitlines()):
        if not line.startswith("| "):
            continue
        cells = split_cells(line)
        if not cells or not clean_cell(cells[0]).replace(" ", "").startswith("AUDIT-"):
            continue
        if len(cells) < 4:
            skipped["fewer_than_4_cells"] += 1
            continue
        m = ROWID_RE.search(clean_cell(cells[0]))
        if m is None:
            skipped["no_id"] += 1
            continue
        tcell = cells[1].strip("*` ")
        if not AUDIT_TIME_RE.fullmatch(tcell):
            skipped["no_minute_time"] += 1
            continue
        start = 4
        for i in range(4, len(cells)):
            if cells[i].lstrip("*` ").startswith(("N0", "N1", "N2")):  # r5c: skip leading markup only, case-sensitive
                start = i + 1
                break
        vcell = None
        for i in range(start, len(cells)):
            if cells[i].lstrip("*` ").startswith(VERDICT_START):
                vcell = clean_cell(cells[i])
                break
        if vcell is None:
            skipped["no_verdict_cell"] += 1
            continue
        t, day, h = parse_time(tcell[:16])  # a seconds form is read at its minute: the seconds are dropped
        rid = m.group(0)
        rnd_, tkey, cat = row_derived(rid)
        rows.append({
            "row_id": rid, "t": t, "day": day, "hb": hour_bin(h), "author": clean_cell(cells[2]),
            "claim_raw": cells[3].strip(), "verdict": verdict_class_of(vcell),
            "round": rnd_, "tkey": tkey, "cat": cat, "idx": idx,
            "terms": terms_of(cells[3])})
    rows.sort(key=lambda r: (r["t"], r["idx"]))
    return rows, skipped


class Part:
    def __init__(self, board_text, audit_text, name):
        self.name = name
        self.posts = load_board_text(board_text)
        self.rows, self.skipped_rows = load_audit_text(audit_text)
        self.by_seq = {}
        for p in self.posts:
            self.by_seq[p["seq"]] = p


class Ctx:
    def __init__(self, disc, seal):
        self.disc, self.seal = disc, seal
        self.authors = set(r["author"] for r in disc.rows) | set(r["author"] for r in seal.rows)  # OPEN-Q
        counts = {}
        for p in disc.posts:
            for tm in p["terms"]:
                if VOCAB_OK.match(tm):
                    counts[tm] = counts.get(tm, 0) + 1
        self.vocab = sorted(t for t, c in counts.items() if c >= 10)


# ----------------------------------------------------------------------------- pattern validation
FAMS = {"F1": 1, "F2": 2, "F3": 3, "F4": 4, "F5": 5, "F6": 6, "F7": 7}
GROUP_VARS = {"agent": "agent", "author": "Author", "audit_category": "audit_category", "round": "round",
              "hour_bin": "hour_bin", "calendar_day": "day", "day": "day", "date": "day"}
POST_VARS = ("agent", "hour_bin", "day")
ROW_VARS = ("Author", "audit_category", "round", "hour_bin", "day")
PAT_KEYS = ("id", "family", "unit", "outcome", "variable", "group_variable", "group_a", "group_b", "cut",
            "hour_bin_a", "hour_bin_b", "stratifier", "k", "term_a", "term_b", "direction")


def norm_word(s):
    return re.sub(r"[\s_\-]+", " ", str(s).strip().lower())


def norm_unit(s):
    w = norm_word(s)
    if w in ("audit row", "audit rows", "row", "rows", "audit"):
        return "row"
    if w in ("post", "posts"):
        return "post"
    if w in ("tagged post", "tagged posts", "tagged"):
        return "tagged"
    if w.startswith("pair"):
        return "pair"
    if w in ("term", "terms", "vocabulary term", "vocabulary"):
        return "term"
    raise Refuse("unit %r is not in the menu" % (s,))


def norm_outcome(s):
    w = re.sub(r"\s+", "", str(s).strip().lower())
    for pre in ("verdict_class==", "verdict_class=", "kind==", "kind="):
        if w.startswith(pre):
            w = w[len(pre):]
    if w in ("verified", "partial", "falsified"):
        return w.upper()
    if w == "brief":
        return "brief"
    if w in ("post_length>2000", "length>2000", "post_length>2,000", "length>2,000", "long"):
        return "length"
    raise Refuse("outcome %r is not in the menu" % (s,))


def norm_var(s):
    w = norm_word(s).replace(" ", "_")
    if w not in GROUP_VARS:
        raise Refuse("grouping variable %r is not in the menu" % (s,))
    return GROUP_VARS[w]


def norm_bin(b):
    s = str(b).strip()
    if s not in BIN_NAMES:
        raise Refuse("hour bin %r is not one of 0, 6, 12, 18" % (b,))
    return s


def is_null(v):
    return v is None


class Spec:
    pass


def validate_pattern(p):
    if not isinstance(p, dict):
        raise Refuse("pattern is not an object")
    g = {k: p.get(k) for k in PAT_KEYS}
    s = Spec()
    s.raw = g
    pid = g["id"].strip().upper() if isinstance(g["id"], str) else g["id"]  # PB5: spellings trimmed, case-insensitive
    if not isinstance(pid, str) or not re.fullmatch(r"P0[1-5]", pid):
        raise Refuse("id %r is not P01 to P05" % (pid,))
    s.id = pid
    fam = g["family"]
    if not isinstance(fam, str) or fam.strip().upper() not in FAMS:
        raise Refuse("%s: family %r is not F1 to F7" % (pid, fam))
    s.family = FAMS[fam.strip().upper()]
    f = s.family
    dirword = g["direction"].strip().lower() if isinstance(g["direction"], str) else g["direction"]
    if dirword not in ("plus", "minus"):
        raise Refuse("%s: direction must be plus or minus" % pid)
    s.dir = 1 if dirword == "plus" else -1
    s.unit = norm_unit(g["unit"]) if g["unit"] is not None else None
    if s.unit is None:
        raise Refuse("%s: unit missing" % pid)
    allowed_units = {1: ("row", "post"), 2: ("tagged",), 3: ("post", "row"), 4: ("pair",), 5: ("post",),
                     6: ("post", "row"), 7: ("term",)}
    if s.unit not in allowed_units[f]:
        raise Refuse("%s: unit %s not allowed for F%d" % (pid, s.unit, f))
    vars_u = POST_VARS if s.unit in ("post", "tagged") else ROW_VARS
    # forms
    has_cut = not is_null(g["cut"])
    has_bins = not (is_null(g["hour_bin_a"]) and is_null(g["hour_bin_b"]))
    has_groups = not (is_null(g["group_a"]) and is_null(g["group_b"]))
    s.outcome = None
    s.group_var = None
    s.ga = s.gb = None
    s.hba = s.hbb = None
    s.cut = None
    s.k = None
    s.ta = s.tb = None
    s.strat = None
    s.swapped = False
    # outcome / variable
    if f == 1:
        if is_null(g["outcome"]):
            raise Refuse("%s: F1 needs an outcome" % pid)
        s.outcome = norm_outcome(g["outcome"])
        if s.unit == "row" and s.outcome not in ("VERIFIED", "PARTIAL", "FALSIFIED"):
            raise Refuse("%s: outcome %s is not allowed for audit rows" % (pid, s.outcome))
        if s.unit == "post" and s.outcome not in ("brief", "length"):
            raise Refuse("%s: outcome %s is not allowed for posts" % (pid, s.outcome))
    elif not is_null(g["outcome"]) and f in (2, 3, 4, 5, 6, 7):
        pass  # OPEN-Q: outcome text for F2 to F7 is not validated, the family fixes it
    # k, terms
    if f == 3:
        if g["k"] not in (1, 3) or isinstance(g["k"], bool):
            raise Refuse("%s: F3 needs k of 1 or 3" % pid)
        s.k = g["k"]
        if is_null(g["group_variable"]):
            raise Refuse("%s: F3 needs group_variable (agent, Author or audit_category)" % pid)
        gv = norm_var(g["group_variable"])
        ok = ("agent",) if s.unit == "post" else ("Author", "audit_category")
        if gv not in ok:
            raise Refuse("%s: F3 group variable %s not allowed for unit %s" % (pid, gv, s.unit))
        s.conc_var = gv
        if has_groups:
            raise Refuse("%s: F3 takes a cut or two hour bins, not group values" % pid)
    else:
        s.conc_var = None
        if not is_null(g["k"]):
            raise Refuse("%s: k is for F3 only" % pid)
    if f == 5:
        if is_null(g["term_a"]) or is_null(g["term_b"]) or g["term_a"] == g["term_b"]:
            raise Refuse("%s: F5 needs two different terms" % pid)
        s.ta, s.tb = str(g["term_a"]), str(g["term_b"])
        if has_cut or has_bins or has_groups or not is_null(g["group_variable"]):
            raise Refuse("%s: F5 takes no cut, bins or groups" % pid)
        s.form = "none"
    else:
        if not (is_null(g["term_a"]) and is_null(g["term_b"])):
            raise Refuse("%s: terms are for F5 only" % pid)
    # forms
    if f != 5:
        nforms = int(has_cut) + int(has_bins) + int(has_groups)
        if f in (3,):
            gvar_given = False
        else:
            gvar_given = not is_null(g["group_variable"])
        if nforms > 1:
            raise Refuse("%s: more than one of cut, hour bins, group values given" % pid)
        if has_cut:
            s.form = "cut"
            s.cut = g["cut"]
        elif has_bins:
            if is_null(g["hour_bin_a"]) or is_null(g["hour_bin_b"]):
                raise Refuse("%s: both hour bins are needed" % pid)
            s.form = "bin"
            a, b = norm_bin(g["hour_bin_a"]), norm_bin(g["hour_bin_b"])
            if a == b:
                raise Refuse("%s: hour bins are equal" % pid)
            if a > b:  # plain text order, flip the direction
                a, b = b, a
                s.dir = -s.dir
                s.swapped = True
            s.hba, s.hbb = a, b
        elif has_groups:
            if f not in (1, 2, 6):
                raise Refuse("%s: group values are not in the menu for F%d" % (pid, f))
            if is_null(g["group_a"]) or is_null(g["group_b"]) or is_null(g["group_variable"]):
                raise Refuse("%s: group_variable, group_a and group_b are all needed" % pid)
            s.form = "group"
            s.group_var = norm_var(g["group_variable"])
            if s.group_var not in vars_u:
                raise Refuse("%s: group variable %s not available for unit %s" % (pid, s.group_var, s.unit))
            if f == 6 and s.group_var not in ("agent", "Author"):
                raise Refuse("%s: F6 group values are two agents or two Authors" % pid)
            a, b = str(g["group_a"]).strip(), str(g["group_b"]).strip()
            if s.group_var == "hour_bin":
                a, b = norm_bin(a), norm_bin(b)
            elif s.group_var in ("round", "audit_category"):  # PB5: defined upper-case words, matched case-insensitively
                a, b = a.upper(), b.upper()
            if a == b:
                raise Refuse("%s: group values are equal" % pid)
            if a > b:
                a, b = b, a
                s.dir = -s.dir
                s.swapped = True
            s.ga, s.gb = a, b
        else:
            if f == 7:
                s.form = "whole"
            else:
                raise Refuse("%s: no cut, hour bins or group values given" % pid)
        if f in (1, 2, 6) and s.form != "group" and not is_null(g["group_variable"]):
            if not (s.form == "bin" and norm_var(g["group_variable"]) == "hour_bin"):
                raise Refuse("%s: group_variable given without group values" % pid)
        if f in (4, 7) and not is_null(g["group_variable"]):
            raise Refuse("%s: group_variable not used for F%d" % (pid, f))
        if f in (4,) and s.form not in ("cut", "bin"):
            raise Refuse("%s: F4 takes a cut or two hour bins" % pid)
        if f == 3 and s.form not in ("cut", "bin"):
            raise Refuse("%s: F3 takes a cut or two hour bins" % pid)
        if f == 7 and s.form == "group":
            raise Refuse("%s: F7 takes a cut, two hour bins or the whole part" % pid)
    # stratifier
    if not is_null(g["stratifier"]):
        if f not in (1, 2):
            raise Refuse("%s: a stratifier is for F1 and F2 only" % pid)
        sv = norm_var(g["stratifier"])
        if sv not in vars_u:
            raise Refuse("%s: stratifier %s not available for unit %s" % (pid, sv, s.unit))
        defining = s.group_var if s.form == "group" else ("hour_bin" if s.form == "bin" else None)
        if defining is not None and sv == defining:
            raise Refuse("%s: stratifier equals the grouping variable" % pid)
        s.strat = sv
    return s


def cap_slots(plist):
    """P-c (PB5). Walk the entries in file order. A repeated id (after the first), an entry past the 5th slot, and the fourth and
    later entry of one family are refused by a cap and use no slot. Every other entry, valid or refused by a pattern-level rule,
    uses a slot. Returns a list of None (takes a slot) or a cap reason, one per entry."""
    out = []
    seen = set()
    slots = 0
    fam_n = {}
    for p in plist:
        pid = p.get("id") if isinstance(p, dict) else None
        pid = pid.strip().upper() if isinstance(pid, str) else None
        fs = p.get("family") if isinstance(p, dict) else None
        fam = FAMS.get(fs.strip().upper()) if isinstance(fs, str) else None
        if pid is not None and pid in seen:
            out.append("cap: repeated id %s" % pid)
            continue
        if slots >= 5:
            out.append("cap: more than 5 patterns")
            continue
        if fam is not None and fam_n.get(fam, 0) >= 3:
            out.append("cap: more than 3 patterns of family F%d" % fam)
            continue
        if pid is not None:
            seen.add(pid)
        slots += 1
        if fam is not None:
            fam_n[fam] = fam_n.get(fam, 0) + 1
        out.append(None)
    return out


def validate_list(plist):
    """Only a file that is not a list is refused as a whole. Entries refused by a cap or by a pattern-level rule come back as
    (None, reason, raw, kind) with kind cap or pattern; at most 5 patterns and at most 3 per family can ever be tested."""
    if not isinstance(plist, list):
        raise Refuse("patterns.json must be a list")
    caps = cap_slots(plist)
    entries = []
    for p, cap in zip(plist, caps):
        if cap is not None:
            entries.append((None, cap, p, "cap"))
            continue
        try:
            entries.append((validate_pattern(p), None, p, None))
        except Refuse as e:
            entries.append((None, str(e), p, "pattern"))
    return entries


# ----------------------------------------------------------------------------- units
def attrs_post(p):
    return {"agent": p["agent"], "Author": p["agent"], "hour_bin": p["hb"], "day": p["day"]}


def attrs_row(r):
    return {"Author": r["author"], "agent": r["author"], "audit_category": r["cat"], "round": r["round"], "hour_bin": r["hb"],
            "day": r["day"]}


def post_unit(p, payload):
    return {"t": p["t"], "ord": p["seq"], "seq": p["seq"], "agent": p["agent"], "hb": p["hb"], "kind": "post",
            "attrs": attrs_post(p), "payload": payload}


def row_unit(r, payload):
    return {"t": r["t"], "ord": r["idx"], "seq": None, "agent": r["author"], "hb": r["hb"], "kind": "row", "minute": True,
            "attrs": attrs_row(r), "payload": payload}


def verdict_posts(part, authors):
    out = []
    for p in part.posts:
        if p["agent"] not in authors:
            continue
        head = p["text"][:200]
        if not VERDICT_WORDS.search(head):
            continue
        cls = verdict_class_of(head)
        m = ROWID_RE.search(p["text"])
        a = attrs_post(p)
        a["Author"] = p["agent"]
        if m:
            rnd_, tkey, cat = row_derived(m.group(0))
            a["audit_category"], a["round"], tk = cat, rnd_, tkey
        else:
            a["audit_category"], a["round"], tk = None, None, None
        out.append((p, cls, tk, a))
    return out


def tagged_units(part, net):
    posts = part.posts
    n = len(posts)
    names = sorted(set(p["agent"] for p in posts), key=lambda s: (-len(s), s))
    by_agent = {}
    for i, p in enumerate(posts):
        by_agent.setdefault(p["agent"], []).append(i)
    out = []
    for i, p in enumerate(posts):
        s = p["text"].lstrip(" ")
        if not s.startswith("@"):
            continue
        rest = s[1:]
        tag = None
        for nm in names:
            if rest.startswith(nm):
                nxt = rest[len(nm):len(nm) + 1]
                if nxt == "" or not (nxt.isascii() and (nxt.isalnum() or nxt in "_-")):  # OPEN-Q boundary
                    tag = nm
                    break
        if tag is None:
            continue
        lst = by_agent[tag]
        j = bisect.bisect_right(lst, i)
        if j >= len(lst):
            continue
        k = lst[j]
        payload = (posts[k]["t"] - p["t"]) if net == 1 else (k - i - 1)
        out.append(post_unit(p, payload))
    return out


def pair_units(part, ctx, net):
    seqs = {}
    if net == 1:
        for r in part.rows:
            seqs.setdefault(r["tkey"], []).append(("row", r, r["verdict"]))
    else:
        for (p, cls, tk, a) in verdict_posts(part, ctx.authors):
            if tk is not None:
                seqs.setdefault(tk, []).append(("post", p, cls))
    out = []
    for tk in sorted(seqs):
        lst = seqs[tk]
        for i in range(len(lst) - 1):
            k1, o1, c1 = lst[i]
            k2, o2, c2 = lst[i + 1]
            if c1 != "PARTIAL":
                continue
            pay = 1 if c2 == "VERIFIED" else 0
            u = row_unit(o2, pay) if k2 == "row" else post_unit(o2, pay)
            u["kind"] = "pair"
            out.append(u)
    out.sort(key=lambda u: (u["t"], u["ord"]))
    return out


def term_units(part, ctx, window):
    out = []
    posts = part.posts
    first = {}
    for i, p in enumerate(posts):
        for tm in p["terms"]:
            if tm not in first:
                first[tm] = i
    vocab = set(ctx.vocab)
    for tm in sorted(first):
        if tm not in vocab:
            continue
        i0 = first[tm]
        p0 = posts[i0]
        others = set()
        for j in range(i0 + 1, len(posts)):
            q = posts[j]
            if q["t"] - p0["t"] > window:
                break
            if q["agent"] != p0["agent"] and tm in q["terms"]:
                others.add(q["agent"])
        u = post_unit(p0, 1 if len(others) >= 2 else 0)
        u["term"] = tm
        u["kind"] = "term"
        out.append(u)
    out.sort(key=lambda u: (u["t"], u["ord"]))
    return out


def gap_series_units(units):
    """Per-unit gap to the previous unit of the part (first unit has none). Used as the F6 series for decoys and lag-1."""
    out = []
    for i in range(1, len(units)):
        u = dict(units[i])
        u["payload"] = units[i]["t"] - units[i - 1]["t"]
        out.append(u)
    return out


def part_units(spec, part, ctx, net, for_decoy=False):
    """Units of the pattern's unit type in one part. Returns None when the net is not defined for the pattern."""
    f = spec.family
    if f == 1:
        if spec.unit == "post":
            if spec.outcome == "brief":
                if net == 2:
                    return None  # OPEN-Q: net 2 for the brief outcome is not defined by the plan
                return [post_unit(p, 1 if p["kind"] == "brief" else 0) for p in part.posts]
            if net == 1:
                return [post_unit(p, 1 if p["length"] > 2000 else 0) for p in part.posts]
            return [post_unit(p, 1 if p["lines"] > 40 else 0) for p in part.posts]
        if net == 1:
            return [row_unit(r, 1 if r["verdict"] == spec.outcome else 0) for r in part.rows]
        out = []
        for (p, cls, tk, a) in verdict_posts(part, ctx.authors):
            u = post_unit(p, 1 if cls == spec.outcome else 0)
            u["attrs"] = a
            out.append(u)
        return out
    if f == 2:
        return tagged_units(part, net)
    if f == 3:
        if spec.unit == "post":
            return [dict(post_unit(p, (p["agent"], 1 if net == 1 else p["length"]))) for p in part.posts]
        out = []
        for r in part.rows:
            gv = r["author"] if spec.conc_var == "Author" else r["cat"]
            out.append(row_unit(r, (gv, 1 if net == 1 else len(r["claim_raw"]))))
        return out
    if f == 4:
        return pair_units(part, ctx, net)
    if f == 5:
        ta, tb = spec.ta, spec.tb
        out = []
        if net == 1:
            for p in part.posts:
                u = post_unit(p, 1 if tb in p["terms"] else 0)
                u["a"] = 1 if ta in p["terms"] else 0
                u["cell"] = (p["agent"], p["hb"])
                u["terms"] = p["terms"]
                out.append(u)
        else:
            for r in part.rows:
                u = row_unit(r, 1 if tb in r["terms"] else 0)
                u["a"] = 1 if ta in r["terms"] else 0
                u["cell"] = (r["author"], r["day"])
                out.append(u)
        return out
    if f == 6:
        if net == 1 and spec.unit == "post":
            return [post_unit(p, None) for p in part.posts]
        if net == 1 and spec.unit == "row":
            return [row_unit(r, None) for r in part.rows]
        if spec.unit == "row":
            return None  # PB20: audit-row F6 has no second instrument
        return [row_unit(r, None) for r in part.rows]
    if f == 7:
        return term_units(part, ctx, 3600 if net == 1 else 5400)
    raise Refuse("family")


# ----------------------------------------------------------------------------- statistics
def median(xs):
    s = sorted(xs)
    n = len(s)
    if n == 0:
        return 0.0
    if n % 2:
        return s[n // 2]
    return (s[n // 2 - 1] + s[n // 2]) / 2


def mean_or0(xs):
    return sum(xs) / len(xs) if xs else 0.0


def burst(gaps):
    n = len(gaps)
    if n == 0:
        return 0.0
    m = sum(gaps) / n
    sd = math.sqrt(sum((g - m) ** 2 for g in gaps) / n)
    return (sd - m) / (sd + m) if (sd + m) > 0 else 0.0


def conc(pairs, k):
    tot = {}
    w = 0
    for g, x in pairs:
        tot[g] = tot.get(g, 0) + x
        w += x
    if w == 0:
        return 0.0
    top = sorted(tot.items(), key=lambda kv: (-kv[1], kv[0]))[:k]
    return sum(v for _, v in top) / w


def mh(spec_f, pa, pb, sa, sb):
    fn = mean_or0 if spec_f == 1 else median
    ga, gb = {}, {}
    for x, s in zip(pa, sa):
        ga.setdefault(s, []).append(x)
    for x, s in zip(pb, sb):
        gb.setdefault(s, []).append(x)
    num = den = 0.0
    for s in sorted(set(ga) & set(gb), key=str):
        na, nb = len(ga[s]), len(gb[s])
        w = na * nb / (na + nb)
        num += w * (fn(gb[s]) - fn(ga[s]))
        den += w
    return num / den if den > 0 else 0.0


def D_arrays(spec, pa, pb, sa=None, sb=None):
    f = spec.family
    if f in (1, 2):
        if spec.strat is not None:
            return mh(f, pa, pb, sa, sb)
        if not pa or not pb:
            return 0.0
        if f == 1:
            return sum(pb) / len(pb) - sum(pa) / len(pa)
        return median(pb) - median(pa)
    if f in (4, 7):
        if not pa or not pb:
            return 0.0
        return sum(pb) / len(pb) - sum(pa) / len(pa)
    if f == 3:
        return conc(pb, spec.k) - conc(pa, spec.k)
    if f == 6:
        return burst(pb) - burst(pa)
    raise Refuse("D_arrays family %d" % f)


class Sample:
    pass


def stratum_label(spec, u, strat):
    parts = []
    drop_agent = drop_hb = False
    # PB1: the group-defining variable is dropped from the strata (agent or Author groups, F3 groups by agent or Author,
    # hour_bin groups or hour-bin windows). Cut patterns keep agent by hour_bin.
    if spec.form == "group" and spec.group_var in ("agent", "Author"):
        drop_agent = True
    if spec.family == 3 and spec.conc_var in ("agent", "Author"):
        drop_agent = True
    if (spec.form == "group" and spec.group_var == "hour_bin") or spec.form == "bin":
        drop_hb = True
    if not drop_agent:
        parts.append(str(u["agent"]))
    if not drop_hb:
        parts.append(str(u["hb"]))
    if strat is not None:
        parts.append(str(u["attrs"].get(strat)))
    return "|".join(parts)


def before_cut(u, cut):
    ct, cs = cut
    if u.get("minute"):  # PB9: a row is before the cut when its minute is strictly earlier than the minute of the cut
        return u["t"] < (ct // 60) * 60
    if cs is not None:
        return u["t"] < ct or (u["t"] == ct and u["seq"] is not None and u["seq"] < cs)
    return u["t"] < ct


def resolve_cut(spec, disc):
    c = spec.cut
    posts = disc.posts
    if not posts:
        raise Refuse("%s: discovery part has no posts" % spec.id)
    if isinstance(c, bool) or c is None:
        raise Refuse("%s: bad cut" % spec.id)
    if isinstance(c, int) or (isinstance(c, str) and re.fullmatch(r"\d+", c.strip())):
        sq = int(c)
        if sq not in disc.by_seq:
            raise Refuse("%s: cut seq %d is not a post of the discovery part" % (spec.id, sq))
        return (disc.by_seq[sq]["t"], sq)
    if isinstance(c, str):
        pt = parse_time(c)
        if pt is None:
            raise Refuse("%s: cut %r is neither a seq nor a time" % (spec.id, c))
        if not (posts[0]["t"] <= pt[0] <= posts[-1]["t"]):
            raise Refuse("%s: cut time is outside the discovery part" % spec.id)
        return (pt[0], None)
    raise Refuse("%s: bad cut" % spec.id)


def member(u, var, val):
    v = u["attrs"].get(var)
    return v is not None and str(v) == val


def select_units(spec, disc_u, seal_u, cut):
    """Returns (units, labels) for the pooled sample of one net. F6 handled by the caller."""
    if spec.form == "cut":
        A = [u for u in disc_u if before_cut(u, cut)]
        B = list(seal_u)
        return A + B, ["A"] * len(A) + ["B"] * len(B)
    if spec.form in ("group", "bin"):
        if spec.form == "group":
            ia = [u for u in seal_u if member(u, spec.group_var, spec.ga)]
            ib = [u for u in seal_u if member(u, spec.group_var, spec.gb)]
        else:
            ia = [u for u in seal_u if u["hb"] == spec.hba]
            ib = [u for u in seal_u if u["hb"] == spec.hbb]
        both = [(u, "A") for u in ia] + [(u, "B") for u in ib]
        both.sort(key=lambda x: (x[0]["t"], x[0]["ord"]))
        return [x[0] for x in both], [x[1] for x in both]
    return list(seal_u), None


def build_sample(spec, disc_u, seal_u, cut):
    if spec.family == 6:
        # gaps inside each window
        if spec.form == "cut":
            wa = [u for u in disc_u if before_cut(u, cut)]
            wb = list(seal_u)
        elif spec.form == "group":
            wa = [u for u in seal_u if member(u, spec.group_var, spec.ga)]
            wb = [u for u in seal_u if member(u, spec.group_var, spec.gb)]
        else:
            wa = [u for u in seal_u if u["hb"] == spec.hba]
            wb = [u for u in seal_u if u["hb"] == spec.hbb]
        both = []
        for lab, w in (("A", wa), ("B", wb)):
            for i in range(1, len(w)):
                u = dict(w[i])
                u["payload"] = w[i]["t"] - w[i - 1]["t"]
                both.append((u, lab))
        if spec.form != "cut":
            both.sort(key=lambda x: (x[0]["t"], x[0]["ord"]))
        units = [x[0] for x in both]
        labels = [x[1] for x in both]
    else:
        units, labels = select_units(spec, disc_u, seal_u, cut)
    s = Sample()
    s.units = units
    s.labels = labels
    s.payload = [u["payload"] for u in units]
    s.n = len(units)
    if labels is not None:
        s.idxA = [i for i, l in enumerate(labels) if l == "A"]
        s.idxB = [i for i, l in enumerate(labels) if l == "B"]
    s.stratvals = [u["attrs"].get(spec.strat) for u in units] if spec.strat else None
    groups = {}
    for i, u in enumerate(units):
        groups.setdefault(stratum_label(spec, u, spec.strat), []).append(i)
    s.strata = [groups[k] for k in sorted(groups)]
    if spec.family == 5:
        s.a = [u["a"] for u in units]
        cells = {}
        for i, u in enumerate(units):
            cells.setdefault(u["cell"], []).append(i)
        s.cells = [cells[k] for k in sorted(cells)]
    s.L = 12 if (units and units[0]["kind"] == "post") else 4
    return s


def sample_D(spec, s, pl):
    if spec.family == 5:
        both = 0
        exp = 0.0
        for idx in s.cells:
            na = nb = 0
            for i in idx:
                na += s.a[i]
                nb += pl[i]
                both += s.a[i] * pl[i]
            exp += na * nb / len(idx)
        return both - exp
    pa = [pl[i] for i in s.idxA]
    pb = [pl[i] for i in s.idxB]
    if spec.strat:
        return D_arrays(spec, pa, pb, [s.stratvals[i] for i in s.idxA], [s.stratvals[i] for i in s.idxB])
    return D_arrays(spec, pa, pb)


def null_shuffle(rnd, s):
    pl = list(s.payload)
    for idx in s.strata:
        sub = [pl[i] for i in idx]
        rnd.shuffle(sub)
        for i, v in zip(idx, sub):
            pl[i] = v
    return pl


def block_perm(rnd, seq, L):
    nb = len(seq) // L
    blocks = [seq[i * L:(i + 1) * L] for i in range(nb)]
    rnd.shuffle(blocks)
    out = []
    for b in blocks:
        out.extend(b)
    return out + seq[nb * L:]


def p_value(spec, s, run, net_name, null, draws):
    obs = sample_D(spec, s, s.payload) * spec.dir
    unit = spec.id
    count = 0
    for d in range(1, draws + 1):
        rnd = rng_for(run, unit, net_name, null, d)
        if null == "S":
            pl = null_shuffle(rnd, s)
        else:
            pl = block_perm(rnd, s.payload, s.L)
        if sample_D(spec, s, pl) * spec.dir >= obs - EPS:
            count += 1
    return (1 + count), draws + 1


# ----------------------------------------------------------------------------- series, lag-1, block length
def indicator_series(spec, units_disc):
    """Per-unit series of the discovery part on which lag-1 and rho are computed (plan 6.5)."""
    f = spec.family
    if f == 3:
        tot = {}
        for u in units_disc:
            g, x = u["payload"]
            tot[g] = tot.get(g, 0) + 1
        top = set(g for g, _ in sorted(tot.items(), key=lambda kv: (-kv[1], kv[0]))[:spec.k])
        return [1 if u["payload"][0] in top else 0 for u in units_disc]
    if f == 5:
        return [u["a"] * u["payload"] for u in units_disc]
    return [u["payload"] for u in units_disc]


def lag1_exact(x):
    n = len(x)
    if n < 20:
        return None
    m = Fraction(sum(x), n)
    den = sum((Fraction(v) - m) ** 2 for v in x)
    if den == 0:
        return None
    num = sum((Fraction(x[i]) - m) * (Fraction(x[i + 1]) - m) for i in range(n - 1))
    return num / den


def block_length(series, c, n_pooled):
    """series: discovery outcomes; c: index of the cut inside the series or None. Plan 6.5a, exact arithmetic."""
    sides = [series[:c], series[c:]] if c is not None else [series]
    rho = None
    num = 0
    den = 0
    undefined = False
    for sd in sides:
        if len(sd) == 0:
            undefined = True
            continue
        m = Fraction(sum(sd), len(sd))
        res = [Fraction(v) - m for v in sd]
        ss = sum(r * r for r in res)
        if ss == 0:
            undefined = True
        num += sum(res[i] * res[i + 1] for i in range(len(res) - 1))
        den += ss
    if undefined or den == 0:
        rho = Fraction(95, 100)
    else:
        rho = num / den
        rho = max(Fraction(0), min(Fraction(95, 100), rho))
    q = (1 + rho) / (1 - rho)
    L = -((-q.numerator) // q.denominator)
    cap = max(1, n_pooled // 8)
    L = max(1, min(L, cap))
    return L, rho


# ----------------------------------------------------------------------------- decoys
def decoy_arrays(spec, disc_all, seal_all):
    nd = len(disc_all)
    units = disc_all + seal_all
    st = [u["attrs"].get(spec.strat) for u in units] if spec.strat else None
    return units, st, nd


def run_decoys(spec, disc_all, seal_all, run, kind, L, n_decoys, n_cand):
    """Returns (effects list, notes) or (None, reason). kind: 'G' shift, 'H' block."""
    if spec.form in ("whole", "none"):
        return None, "no candidate specification is defined for a form with no cut, groups or hour bins"
    units, st, nd = decoy_arrays(spec, disc_all, seal_all)
    n = len(units)
    ns = n - nd
    base = [u["payload"] for u in units]
    cand_kind = spec.form
    if cand_kind == "cut":
        if nd - 15 < 15:
            return None, "fewer than 30 discovery units: no cut leaves 15 on each side"
    elif cand_kind == "group":
        var = spec.group_var
        di, si = {}, {}
        for i, u in enumerate(units):
            v = u["attrs"].get(var)
            if v is None:
                continue
            (di if i < nd else si).setdefault(str(v), []).append(i)
        values = sorted(v for v, ix in di.items() if len(ix) >= 15)
        if len(values) < 2:
            return None, "fewer than two group values have 15 units"
    else:
        di, si = {}, {}
        for i, u in enumerate(units):
            (di if i < nd else si).setdefault(u["hb"], []).append(i)
        values = sorted(di)
        if len(values) < 2:
            return None, "fewer than two hour bins are present"
    effects = []
    for d in range(1, n_decoys + 1):
        did = "%s-D%03d" % (spec.id, d)
        rnd = rng_for(run, did, "NA", kind, 201)
        if kind == "G":
            sft = rnd.randint(1, n - 1)
            Z = base[sft:] + base[:sft]
        else:
            Z = block_perm(rnd, base, L)
        best = None
        for k in range(1, n_cand + 1):
            r2 = rng_for(run, did, "NA", kind, k)
            if cand_kind == "cut":
                c = r2.randint(15, nd - 15)
                pa, pb = Z[:c], Z[c:nd]
                sa = st[:c] if st else None
                sb = st[c:nd] if st else None
                key = ("cut", c)
            else:
                a, b = r2.sample(values, 2)
                ia, ib = di[a], di[b]
                pa, pb = [Z[i] for i in ia], [Z[i] for i in ib]
                sa = [st[i] for i in ia] if st else None
                sb = [st[i] for i in ib] if st else None
                key = ("g", a, b)
            dv = D_arrays(spec, pa, pb, sa, sb)
            if best is None or abs(dv) > abs(best[0]):
                best = (dv, key)
        dv, key = best
        sgn = 1 if dv >= 0 else -1
        if key[0] == "cut":
            c = key[1]
            pa, pb = Z[:c], Z[nd:]
            sa = st[:c] if st else None
            sb = st[nd:] if st else None
        else:
            ia, ib = si.get(key[1], []), si.get(key[2], [])
            pa, pb = [Z[i] for i in ia], [Z[i] for i in ib]
            sa = [st[i] for i in ia] if st else None
            sb = [st[i] for i in ib] if st else None
        effects.append(sgn * D_arrays(spec, pa, pb, sa, sb))
    return effects, None


# ----------------------------------------------------------------------------- one pattern
BLOCK_LAGS = [0.0, 0.3, 0.5, 0.7, 0.833, 0.9, 0.95]
BLOCK_FALSE = [0.008, 0.027, 0.032, 0.088, 0.114, 0.124, 0.180]
BLOCK_DETECT = [0.626, 0.512, 0.411, 0.319, 0.260, 0.238, 0.260]


def nearest_cell(lag):
    best = min(range(len(BLOCK_LAGS)), key=lambda i: (abs(BLOCK_LAGS[i] - lag), i))
    return {"cell_lag": BLOCK_LAGS[best], "block_false_rate": BLOCK_FALSE[best], "block_detection_rate": BLOCK_DETECT[best]}


def refused_result(pid, why, kind="pattern"):
    return {"id": pid, "status": "REFUSED", "refusal_kind": kind, "reason": why, "survivor": False, "labels": ["refused: " + why]}


def f5_obs_exp(units):
    cells = {}
    both = 0
    for u in units:
        c = cells.setdefault(u["cell"], [0, 0, 0])
        c[0] += u["a"]
        c[1] += u["payload"]
        c[2] += 1
        both += u["a"] * u["payload"]
    exp = sum(c[0] * c[1] / c[2] for c in cells.values())
    return both, exp


def run_decoys_f5(spec, disc_all, seal_all, vocab, run, kind, L, n_decoys, n_cand):
    """PB2a: candidates are term pairs of the discovery vocabulary whose expected co-occurrence in discovery is at least 5.
    The shift or block permutation moves the positions of term b of the pair; term a stays (PB2a leaves open what moves)."""
    units = disc_all + seal_all
    n, nd = len(units), len(disc_all)
    if nd < 2 or n - nd < 1:
        return None, "too few posts"
    cellid = {}
    cell = [cellid.setdefault(u["cell"], len(cellid)) for u in units]
    ncd, ncs = {}, {}
    for i in range(n):
        d = ncd if i < nd else ncs
        d[cell[i]] = d.get(cell[i], 0) + 1
    with_ = {v: [] for v in vocab}
    for i, u in enumerate(units):
        for tm in u["terms"]:
            if tm in with_:
                with_[tm].append(i)
    cnt_d = {}
    for v, ps in with_.items():
        c = {}
        for i in ps:
            if i < nd:
                c[cell[i]] = c.get(cell[i], 0) + 1
        cnt_d[v] = c
    eligible = []
    for a in range(len(vocab)):
        ca = cnt_d[vocab[a]]
        if not ca:
            continue
        for b in range(a + 1, len(vocab)):
            cb = cnt_d[vocab[b]]
            if not cb:
                continue
            e = sum(ca[c] * cb[c] / ncd[c] for c in ca if c in cb)
            if e >= 5 - 1e-12:
                eligible.append((vocab[a], vocab[b]))
    if not eligible:
        return None, "no term pair has an expected co-occurrence of at least 5 in the discovery part"

    def dpart(px, py, lo, hi, nc):
        qx = [q for q in px if lo <= q < hi]
        sy = set(q for q in py if lo <= q < hi)
        both = sum(1 for q in qx if q in sy)
        cx, cy = {}, {}
        for q in qx:
            cx[cell[q]] = cx.get(cell[q], 0) + 1
        for q in sy:
            cy[cell[q]] = cy.get(cell[q], 0) + 1
        return both - sum(cx[c] * cy[c] / nc[c] for c in cx if c in cy)
    effects = []
    for d in range(1, n_decoys + 1):
        did = "%s-D%03d" % (spec.id, d)
        rnd = rng_for(run, did, "NA", kind, 201)
        inv = [0] * n
        if kind == "G":
            sft = rnd.randint(1, n - 1)
            for p in range(n):
                inv[p] = (p - sft) % n
        else:
            pm = block_perm(rnd, list(range(n)), L)
            for i, p in enumerate(pm):
                inv[p] = i
        best = None
        for k in range(1, n_cand + 1):
            r2 = rng_for(run, did, "NA", kind, k)
            x, y = eligible[r2.randrange(len(eligible))]
            px = with_[x]  # term a stays where it is; term b moves (as in the nets, where a is fixed and b is permuted)
            py = [inv[p] for p in with_[y]]
            dv = dpart(px, py, 0, nd, ncd)
            if best is None or abs(dv) > abs(best[0]):
                best = (dv, px, py)
        dv, px, py = best
        effects.append((1 if dv >= 0 else -1) * dpart(px, py, nd, n, ncs))
    return effects, None


def f7_prepare(part, vocab, window):
    posts = part.posts
    first = {}
    for i, p in enumerate(posts):
        for tm in p["terms"]:
            if tm not in first:
                first[tm] = i
    info = []
    vs = set(vocab)
    for tm in sorted(first):
        if tm not in vs:
            continue
        i0 = first[tm]
        t0 = posts[i0]["t"]
        later = []
        for j in range(i0 + 1, len(posts)):
            if posts[j]["t"] - t0 > window:
                break
            if tm in posts[j]["terms"]:
                later.append(j)
        info.append((i0, later))
    return info


def f7_share(info, agents):
    if not info:
        return 0.0
    k = 0
    for i0, later in info:
        a0 = agents[i0]
        if len(set(agents[j] for j in later if agents[j] != a0)) >= 2:
            k += 1
    return k / len(info)


def run_f7_whole(spec, ctx, run, opts, res):
    """PB2b: F7 over one whole part. D is the share of terms (first used in the sealed part) used by at least 2 other agents
    inside the window. The nulls permute the agent labels of the sealed posts."""
    draws, n_decoys = opts["draws"], opts["decoys"]
    posts = ctx.seal.posts
    n = len(posts)
    nets = {}
    ok_cap = True
    for net, win in ((1, 3600), (2, 5400)):
        nm = "N%d" % net
        info = f7_prepare(ctx.seal, ctx.vocab, win)
        nb = n // 12
        nets[nm] = {"defined": True, "units_pooled": n, "block_length": 12, "full_blocks": nb, "capacity_ok": nb >= 8 and len(info) > 0,
                    "terms": len(info), "units_a": None, "units_b": None}
        nets[nm]["_info"] = info
        if not nets[nm]["capacity_ok"]:
            ok_cap = False
    res["nets"] = {k: {kk: vv for kk, vv in v.items() if not kk.startswith("_")} for k, v in nets.items()}
    if not ok_cap:
        res["status"] = "CAPACITY_FAIL"
        res["labels"].append("fewer than 8 blocks or no terms in at least one net")
        res["survivor"] = False
        return res
    agents0 = [p["agent"] for p in posts]
    cells = {}
    for i, p in enumerate(posts):
        cells.setdefault(p["hb"], []).append(i)
    survive_p = True
    for nm in ("N1", "N2"):
        info = nets[nm]["_info"]
        obs = f7_share(info, agents0)
        out = res["nets"][nm]
        out["D"] = obs
        out["sign_matches_direction"] = True  # D is a share, not a difference: no sign to match
        for null in ("S", "T"):
            cnt = 0
            for d in range(1, draws + 1):
                rnd = rng_for(run, spec.id, nm, null, d)
                if null == "S":
                    ag = list(agents0)
                    for k in sorted(cells):
                        idx = cells[k]
                        sub = [ag[i] for i in idx]
                        rnd.shuffle(sub)
                        for i, v in zip(idx, sub):
                            ag[i] = v
                else:
                    ag = block_perm(rnd, agents0, 12)
                sh = f7_share(info, ag)
                if (spec.dir == 1 and sh >= obs - EPS) or (spec.dir == -1 and sh <= obs + EPS):
                    cnt += 1
            key = "p_" + ("shuffled" if null == "S" else "time_structure")
            out[key] = (1 + cnt) / (draws + 1)
            out[key + "_count"] = 1 + cnt
            if (1 + cnt) * ALPHA_DEN > (draws + 1) * ALPHA_NUM:
                survive_p = False
    res["all_four_p_at_most_1_over_80"] = survive_p
    res["sign_matches_in_both_nets"] = True
    du = term_units(ctx.disc, ctx, 3600)
    su = term_units(ctx.seal, ctx, 3600)
    series = [u["payload"] for u in du]
    lag = lag1_exact(series)
    res["lag1_discovery"] = float(lag) if lag is not None else None
    if lag is None:
        level, why = 99, "lag-1 undefined (fewer than 20 values or no variance)"
    elif lag > Fraction(9, 10):
        level, why = 99, "lag-1 above 0.9"
    else:
        level, why = 95, "lag-1 at most 0.9"
    res["pass_level"] = "%dth smallest of %d" % (level, n_decoys)
    res["pass_level_reason"] = why
    res["lag1_above_0_95"] = bool(lag is not None and lag > Fraction(95, 100))
    L, rho = block_length(series, None, len(du) + len(su))
    res["block_decoy_length"] = L
    res["block_decoy_rho"] = float(rho)
    obs1 = res["nets"]["N1"]["D"]
    res["effect_in_direction"] = obs1
    disc_posts = ctx.disc.posts
    pooled = [p["agent"] for p in disc_posts] + agents0
    npool, nd = len(pooled), len(disc_posts)
    info1 = nets["N1"]["_info"]
    shifted, blocked = [], []
    for d in range(1, n_decoys + 1):
        did = "%s-D%03d" % (spec.id, d)
        rnd = rng_for(run, did, "NA", "G", 201)
        sft = rnd.randint(1, npool - 1)
        z = pooled[sft:] + pooled[:sft]
        shifted.append(f7_share(info1, z[nd:]))
        rnd = rng_for(run, did, "NA", "H", 201)
        z = block_perm(rnd, pooled, L)
        blocked.append(f7_share(info1, z[nd:]))

    def passes(vals, lev):
        srt = sorted(vals)
        r = (lev * len(srt) + 99) // 100
        if spec.dir == 1:
            return obs1 >= srt[r - 1], srt, srt[r - 1]
        i = max(0, len(srt) - r - 1)
        return obs1 <= srt[i], srt, srt[i]
    dp, srt, thr = passes(shifted, level)
    res["decoy_primary"] = {"defined": True, "threshold": thr, "pass": dp, "effects_sorted": srt}
    bp, srtb, thrb = passes(blocked, 95)
    res["decoy_block"] = {"defined": True, "threshold": thrb, "pass": bp, "effects_sorted": srtb}
    if lag is not None:
        res["block_reading_simulated_rates"] = nearest_cell(float(lag))
    fl_ok = len(du) >= 20
    res["floor"] = {"met": fl_ok, "units": len(du), "need_units": 20, "effect_floor": "not applicable to the whole-part form"}
    survivor = survive_p and dp and fl_ok
    if not fl_ok:
        res["labels"].append("floor not met")
    if survivor:
        res["status"] = "SURVIVOR"
        if not bp:
            res["labels"].append("decoy-sensitive")
        if res["lag1_above_0_95"]:
            res["labels"].append("not separated from serial correlation")
        res["labels"].append("detection not validated")
    else:
        res["status"] = "NOT_SHOWN"
        if (not dp) and bp and survive_p and fl_ok:
            res["labels"].append("passes the block reading only")
    res["survivor"] = survivor
    return res


FLOOR_UNITS = {1: 15, 2: 15, 4: 10, 6: 40, 7: 20}
FLOOR_EFFECT = {1: 0.15, 3: 0.15, 4: 0.20, 6: 0.2, 7: 0.10}


def floor_check(spec, du, cut):
    """PB25: the floors of protocol section 5, on the recomputed discovery units and D."""
    f = spec.family
    tol = 1e-9
    if f == 5:
        both, exp = f5_obs_exp(du)
        met = exp >= 5 - tol and exp > 0 and both / exp >= 2 - tol
        return {"met": bool(met), "observed": both, "expected": exp}
    info = discovery_info(spec, du, cut)
    if not info.get("computed"):
        return {"met": False, "reason": info.get("reason")}
    need = (40 if spec.unit == "post" else 15) if f == 3 else FLOOR_UNITS[f]
    ok_units = info["units_a"] >= need and info["units_b"] >= need
    if f == 2:
        eff_ok = abs(info["D"]) >= 0.25 * abs(info["median_a"]) - tol
    else:
        eff_ok = abs(info["D"]) >= FLOOR_EFFECT[f] - tol
    return {"met": bool(ok_units and eff_ok), "units_a": info["units_a"], "units_b": info["units_b"], "need_units": need,
            "effect": abs(info["D"]), "units_ok": bool(ok_units), "effect_ok": bool(eff_ok), "D": info["D"]}


def run_pattern(spec, ctx, run, opts):
    draws, n_decoys, n_cand = opts["draws"], opts["decoys"], opts["cand"]
    res = {"id": spec.id, "family": "F%d" % spec.family, "unit": spec.unit, "form": spec.form,
           "direction": "plus" if spec.dir == 1 else "minus", "swapped_to_text_order": spec.swapped,
           "labels": [], "status": None}
    for key, v in (("outcome", spec.outcome), ("group_variable", spec.group_var or spec.conc_var),
                   ("group_a", spec.ga), ("group_b", spec.gb), ("hour_bin_a", spec.hba), ("hour_bin_b", spec.hbb),
                   ("stratifier", spec.strat), ("k", spec.k), ("term_a", spec.ta), ("term_b", spec.tb),
                   ("cut", spec.cut)):
        res[key] = v
    res["seed_key_template"] = SEED_PREFIX + "%s|%s|<net>|<null>|<draw>" % (run, spec.id)
    res["seed_key_examples"] = {
        "N1|S|1": seed_key(run, spec.id, "N1", "S", 1), "N1|T|1": seed_key(run, spec.id, "N1", "T", 1),
        "N2|S|1": seed_key(run, spec.id, "N2", "S", 1), "N2|T|1": seed_key(run, spec.id, "N2", "T", 1),
        "decoy shift draw 201": seed_key(run, spec.id + "-D001", "NA", "G", 201),
        "decoy block draw 201": seed_key(run, spec.id + "-D001", "NA", "H", 201)}
    cut = resolve_cut(spec, ctx.disc) if spec.form == "cut" else None
    if spec.family == 5:
        for tm in (spec.ta, spec.tb):
            if tm not in ctx.vocab:
                raise Refuse("%s: term %r is not in the vocabulary of the discovery part" % (spec.id, tm))
    if spec.form == "whole":
        return run_f7_whole(spec, ctx, run, opts, res)
    nets = {}
    undefined_net2 = False
    for net in (1, 2):
        nm = "N%d" % net
        du = part_units(spec, ctx.disc, ctx, net)
        su = part_units(spec, ctx.seal, ctx, net)
        if du is None or su is None:
            nets[nm] = {"defined": False}
            undefined_net2 = True
            continue
        s = build_sample(spec, du, su, cut)
        nb = s.n // s.L
        info = {"defined": True, "units_pooled": s.n, "block_length": s.L, "full_blocks": nb,
                "capacity_ok": nb >= 8,
                "units_a": len(s.idxA) if s.labels is not None else None,
                "units_b": len(s.idxB) if s.labels is not None else None,
                "strata": len(s.strata)}
        nets[nm] = info
        info["_s"], info["_du"], info["_su"] = s, du, su
    res["nets"] = {k: {kk: vv for kk, vv in v.items() if not kk.startswith("_")} for k, v in nets.items()}
    # capacity first, before any outcome is looked at
    cap_ok = all(v.get("defined") and v["capacity_ok"] for v in nets.values())
    if undefined_net2:
        res["status"] = "NOT_TESTABLE"
        res["reason"] = "no second instrument"
        res["labels"].append("NOT_TESTABLE: no second instrument")
        res["survivor"] = False
        return res
    if not cap_ok:
        res["status"] = "CAPACITY_FAIL"
        res["labels"].append("fewer than 8 blocks in at least one net")
        return res
    n1 = nets["N1"]
    du, su, s1 = n1["_du"], n1["_su"], n1["_s"]
    res["discovery_check"] = discovery_info(spec, du, cut) if spec.family != 5 else {"computed": False, "reason": "F5 has no groups"}
    fl = floor_check(spec, du, cut)
    res["floor"] = fl
    # statistics and p-values
    survive_p = True
    sign_ok = True
    for nm in ("N1", "N2"):
        s = nets[nm]["_s"]
        D = sample_D(spec, s, s.payload)
        out = res["nets"][nm]
        out["D"] = D
        out["sign_matches_direction"] = (D * spec.dir) > 0
        if not out["sign_matches_direction"]:
            sign_ok = False
        for null in ("S", "T"):
            num, den = p_value(spec, s, run, nm, null, draws)
            out["p_" + ("shuffled" if null == "S" else "time_structure")] = num / den
            out["p_" + ("shuffled" if null == "S" else "time_structure") + "_count"] = num
            if num * ALPHA_DEN > den * ALPHA_NUM:
                survive_p = False
    res["all_four_p_at_most_1_over_80"] = survive_p
    res["sign_matches_in_both_nets"] = sign_ok
    # series, lag, level, decoys
    series = indicator_series(spec, du_series_units(spec, du))
    lag = lag1_exact(series)
    res["lag1_discovery"] = float(lag) if lag is not None else None
    if lag is None:
        level, why = 99, "lag-1 undefined (fewer than 20 values or no variance)"
    elif lag > Fraction(9, 10):
        level, why = 99, "lag-1 above 0.9"
    else:
        level, why = 95, "lag-1 at most 0.9"
    res["pass_level"] = "%dth smallest of %d" % (level, n_decoys)
    res["pass_level_reason"] = why
    res["lag1_above_0_95"] = bool(lag is not None and lag > Fraction(95, 100))
    disc_all, seal_all = decoy_units(spec, nets["N1"]["_du"], nets["N1"]["_su"])
    n_pool = len(disc_all) + len(seal_all)
    if spec.form == "cut":
        c = sum(1 for u in du_series_units(spec, du) if before_cut(u, cut))
    else:
        c = None
    L, rho = block_length(series, c, n_pool)
    res["block_decoy_length"] = L
    res["block_decoy_rho"] = float(rho)
    eff = (res["nets"]["N1"]["D"]) * spec.dir
    res["effect_in_direction"] = eff
    if spec.family == 5:
        primary, why1 = run_decoys_f5(spec, disc_all, seal_all, ctx.vocab, run, "G", L, n_decoys, n_cand)
        block, why2 = run_decoys_f5(spec, disc_all, seal_all, ctx.vocab, run, "H", L, n_decoys, n_cand)
    else:
        primary, why1 = run_decoys(spec, disc_all, seal_all, run, "G", L, n_decoys, n_cand)
        block, why2 = run_decoys(spec, disc_all, seal_all, run, "H", L, n_decoys, n_cand)
    decoy_pass = False
    block_pass = None
    if primary is None:
        res["decoy_primary"] = {"defined": False, "reason": why1}
        res["labels"].append("decoy check not defined: pattern cannot pass it")
    else:
        srt = sorted(primary)
        idx = (level * len(srt) + 99) // 100 - 1
        thr = srt[idx]
        decoy_pass = eff >= thr
        res["decoy_primary"] = {"defined": True, "threshold": thr, "level_index_1based": idx + 1,
                                "pass": decoy_pass, "effects_sorted": srt}
    if block is None:
        res["decoy_block"] = {"defined": False, "reason": why2}
    else:
        srt = sorted(block)
        idx = (95 * len(srt) + 99) // 100 - 1
        block_pass = eff >= srt[idx]
        res["decoy_block"] = {"defined": True, "threshold": srt[idx], "pass": block_pass, "effects_sorted": srt}
    if lag is not None:
        res["block_reading_simulated_rates"] = nearest_cell(float(lag))
    if not fl["met"]:
        res["labels"].append("floor not met")
    survivor = survive_p and sign_ok and decoy_pass and fl["met"]
    if survivor:
        res["status"] = "SURVIVOR"
        if block_pass is False:
            res["labels"].append("decoy-sensitive")
        if res["lag1_above_0_95"]:
            res["labels"].append("not separated from serial correlation")
        if spec.family != 1:
            res["labels"].append("detection not validated")
    else:
        res["status"] = "NOT_SHOWN"
        if (not decoy_pass) and block_pass and survive_p and sign_ok and fl["met"]:
            res["labels"].append("passes the block reading only")
    res["survivor"] = survivor
    return res


def du_series_units(spec, du):
    """Net-1 units of the discovery part, in the form used for the discovery series."""
    if spec.family == 6:
        return gap_series_units(du)
    return du


def decoy_units(spec, du, su):
    if spec.family == 6:
        return gap_series_units(du), gap_series_units(su)
    return du, su


def discovery_info(spec, du, cut):
    """Recomputed discovery units and D for the pattern (used for the floors of PB25)."""
    try:
        if spec.form in ("whole", "none"):
            return {"computed": False, "reason": "no discovery statistic for this form"}
        if spec.family == 5:
            return {"computed": False, "reason": "F5 has no groups"}
        if spec.form == "cut":
            A = [u for u in du if before_cut(u, cut)]
            B = [u for u in du if not before_cut(u, cut)]
        elif spec.form == "group":
            A = [u for u in du if member(u, spec.group_var, spec.ga)]
            B = [u for u in du if member(u, spec.group_var, spec.gb)]
        else:
            A = [u for u in du if u["hb"] == spec.hba]
            B = [u for u in du if u["hb"] == spec.hbb]
        if spec.family == 6:
            def gl(w):
                return [w[i]["t"] - w[i - 1]["t"] for i in range(1, len(w))]
            pa, pb = gl(A), gl(B)
            D = D_arrays(spec, pa, pb)
            return {"computed": True, "units_a": len(pa), "units_b": len(pb), "D": D}
        pa, pb = [u["payload"] for u in A], [u["payload"] for u in B]
        sa = [u["attrs"].get(spec.strat) for u in A] if spec.strat else None
        sb = [u["attrs"].get(spec.strat) for u in B] if spec.strat else None
        D = D_arrays(spec, pa, pb, sa, sb)
        out = {"computed": True, "units_a": len(A), "units_b": len(B), "D": D}
        if spec.family == 2:
            out["median_a"] = median(pa)
        return out
    except Exception as e:  # reported as floor not met
        return {"computed": False, "reason": "error %s" % type(e).__name__}


# ----------------------------------------------------------------------------- main
def parse_args(argv):
    opts = {"draws": DRAWS, "decoys": N_DECOYS, "cand": N_CAND}
    need = {}
    i = 0
    names = {"--discovery": "discovery", "--sealed": "sealed", "--patterns": "patterns",
             "--patterns-sha256": "sha", "--run": "run", "--out": "out", "--draws": "draws",
             "--decoys": "decoys", "--candidates": "cand"}
    while i < len(argv):
        a = argv[i]
        if a not in names or i + 1 >= len(argv):
            raise InputError("bad argument %r" % a)
        need[names[a]] = argv[i + 1]
        i += 2
    for k in ("discovery", "sealed", "patterns", "sha", "run", "out"):
        if k not in need:
            raise InputError("missing --%s" % {"sha": "patterns-sha256"}.get(k, k))
    for k in ("draws", "decoys", "cand"):
        if k in need:
            try:
                opts[k] = int(need[k])
            except ValueError:
                raise InputError("--%s needs an integer" % k)
            if opts[k] < 1:
                raise InputError("--%s must be positive" % k)
            if k == "cand" and opts[k] > 200:
                raise InputError("--candidates is at most 200")
    return need, opts


def read_text(path):
    try:
        with open(path, "r", encoding="utf-8") as fh:
            return fh.read()
    except OSError as e:
        raise InputError("cannot read %s: %s" % (path, e.strerror))


def load_pack(d, name):
    base = d.rstrip("/")
    return Part(read_text(base + "/board.jsonl"), read_text(base + "/audit.md"), name), \
        (sha256_file(base + "/board.jsonl"), sha256_file(base + "/audit.md"))


def main(argv):
    try:
        need, opts = parse_args(argv)
        run = need["run"]
        if not re.fullmatch(r"[A-Za-z0-9_.\-]+", run):
            raise InputError("--run may hold letters, digits, dot, underscore, hyphen only")
        try:
            with open(need["patterns"], "rb") as fh:
                raw = fh.read()
        except OSError as e:
            raise InputError("cannot read patterns: %s" % e.strerror)
        got = hashlib.sha256(raw).hexdigest()
        if got != need["sha"].strip().lower():
            sys.stderr.write("REFUSED: patterns.json hash does not match the expected SHA-256\n")
            return EXIT_HASH
        try:
            plist = json.loads(raw.decode("utf-8"))
        except ValueError as e:
            raise InputError("patterns.json is not JSON: %s" % e)
        entries = validate_list(plist)
        disc, dh = load_pack(need["discovery"], "discovery")
        seal, sh = load_pack(need["sealed"], "sealed")
        ctx = Ctx(disc, seal)
        results = []
        for i, (sp, why, raw_p, kind) in enumerate(entries):
            if sp is None:
                pid = raw_p.get("id") if isinstance(raw_p, dict) and isinstance(raw_p.get("id"), str) else "entry%d" % (i + 1)
                results.append(refused_result(pid, why, kind))
                continue
            try:
                results.append(run_pattern(sp, ctx, run, opts))
            except Refuse as e:
                results.append(refused_result(sp.id, str(e)))
        out = {
            "program": VERSION, "program_sha256": sha256_file(__file__), "run": run,
            "patterns_sha256": got, "discovery_board_sha256": dh[0], "discovery_audit_sha256": dh[1],
            "sealed_board_sha256": sh[0], "sealed_audit_sha256": sh[1],
            "draws": opts["draws"], "decoys": opts["decoys"], "candidates": opts["cand"],
            "plan_conformant": (opts["draws"] == DRAWS and opts["decoys"] == N_DECOYS and opts["cand"] == N_CAND),
            "vocabulary_size": len(ctx.vocab),
            "skipped_audit_rows": {"discovery": disc.skipped_rows, "sealed": seal.skipped_rows},
            "patterns": results}
        with open(need["out"], "w", encoding="utf-8") as fh:
            fh.write(json.dumps(out, indent=1, sort_keys=True))
            fh.write("\n")
        for r in results:
            sys.stdout.write("%s %s %s\n" % (r["id"], r["status"], ";".join(r["labels"])))
        return EXIT_OK
    except Refuse as e:
        sys.stderr.write("REFUSED: %s\n" % e)
        return EXIT_REFUSED
    except InputError as e:
        sys.stderr.write("INPUT ERROR: %s\n" % e)
        return EXIT_INPUT


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
