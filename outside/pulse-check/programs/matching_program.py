#!/usr/bin/env python3
"""Matching program for the blind pulse (plan PREREG.md 6.6): the "same pattern" rule, one-to-one maximum matching,
the agreement statistic J, the chance baseline, and the comparison of pattern lists with ledger rows.

Standard library only. Run with python3 -I -B. See INTERFACE.md. Uses only the fields of the pattern files, no outcome.
Readings the plan does not fix carry the tag OPEN-Q and are listed in OPEN_QUESTIONS.md.
"""
import calendar
import hashlib
import json
import random
import re
import sys
from fractions import Fraction

VERSION = "matching_program/v4"
SEED_PREFIX = "pulse-check|v1|"
CUT_TOLERANCE = 30
BASE_DRAWS = 9999
EXIT_OK, EXIT_INPUT, EXIT_REFUSED, EXIT_NEEDS_BOARD = 0, 2, 4, 5

FAMS = {"F1": 1, "F2": 2, "F3": 3, "F4": 4, "F5": 5, "F6": 6, "F7": 7}
GROUP_VARS = {"agent": "agent", "author": "Author", "audit_category": "audit_category", "round": "round",
              "hour_bin": "hour_bin", "calendar_day": "day", "day": "day", "date": "day"}
BIN_NAMES = ("0", "6", "12", "18")
TIME_RE = re.compile(r"(\d{4})-(\d{2})-(\d{2})[ T](\d{2}):(\d{2})(?::(\d{2}))?")


class Refuse(Exception):
    pass


class InputError(Exception):
    pass


class NeedsBoard(Exception):
    pass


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


def parse_time(s):
    m = TIME_RE.search(s)
    if not m:
        return None
    y, mo, d, h, mi, se = m.groups()
    return calendar.timegm((int(y), int(mo), int(d), int(h), int(mi), int(se) if se else 0, 0, 0, 0))


def load_board_times(path):
    out = []
    try:
        with open(path, "r", encoding="utf-8") as fh:
            for line in fh:
                if not line.strip():
                    continue
                o = json.loads(line)
                t = parse_time(str(o["time"]))
                if t is None or not isinstance(o["seq"], int):
                    raise InputError("bad board line")
                out.append((o["seq"], t))
    except (OSError, ValueError, KeyError) as e:
        raise InputError("cannot read board: %s" % e)
    return out


def cut_to_post(c, board):
    if isinstance(c, bool):
        raise Refuse("bad cut")
    if isinstance(c, int) or (isinstance(c, str) and re.fullmatch(r"\s*\d+\s*", c)):
        return int(c)
    if isinstance(c, str):
        t = parse_time(c)
        if t is None:
            raise Refuse("cut %r is neither a post number nor a time" % (c,))
        if not board:
            raise NeedsBoard("a clock-time cut needs --board")
        return min(board, key=lambda sq_t: (abs(sq_t[1] - t), sq_t[0]))[0]
    raise Refuse("bad cut")


def isnull(v):
    return v is None


def normalise(p, board):
    """The normal form of a pattern. Raises Refuse when the entry is not a menu entry."""
    if not isinstance(p, dict):
        raise Refuse("entry is not an object")
    fam = p.get("family")
    if not isinstance(fam, str) or fam.strip().upper() not in FAMS:
        raise Refuse("family %r is not F1 to F7" % (fam,))
    f = FAMS[fam.strip().upper()]
    if isnull(p.get("unit")):
        raise Refuse("unit missing")
    unit = norm_unit(p["unit"])
    d = p.get("direction")
    d = d.strip().lower() if isinstance(d, str) else d  # PB5: spellings trimmed, case-insensitive
    if d not in ("plus", "minus"):
        raise Refuse("direction must be plus or minus")
    sign = 1 if d == "plus" else -1
    ov = norm_outcome(p["outcome"]) if (f == 1 and not isnull(p.get("outcome"))) else None
    if f == 1 and ov is None:
        raise Refuse("F1 needs an outcome")
    gvar = None if isnull(p.get("group_variable")) else norm_var(p["group_variable"])
    k = p.get("k") if f == 3 else None
    terms = None
    if f == 5:
        if isnull(p.get("term_a")) or isnull(p.get("term_b")):
            raise Refuse("F5 needs two terms")
        terms = frozenset((str(p["term_a"]), str(p["term_b"])))
    strat = None if isnull(p.get("stratifier")) else norm_var(p["stratifier"])
    has_cut = not isnull(p.get("cut"))
    has_bin = not (isnull(p.get("hour_bin_a")) and isnull(p.get("hour_bin_b")))
    has_grp = not (isnull(p.get("group_a")) and isnull(p.get("group_b")))
    if int(has_cut) + int(has_bin) + int(has_grp) > 1:
        raise Refuse("more than one of cut, hour bins, group values")
    if has_cut:
        form, val = "cut", cut_to_post(p["cut"], board)
    elif has_bin:
        if isnull(p.get("hour_bin_a")) or isnull(p.get("hour_bin_b")):
            raise Refuse("both hour bins are needed")
        a, b = norm_bin(p["hour_bin_a"]), norm_bin(p["hour_bin_b"])
        if a > b:
            a, b, sign = b, a, -sign
        form, val = "bin", (a, b)
    elif has_grp:
        if isnull(p.get("group_a")) or isnull(p.get("group_b")):
            raise Refuse("both group values are needed")
        a, b = str(p["group_a"]).strip(), str(p["group_b"]).strip()
        if gvar == "hour_bin":
            a, b = norm_bin(a), norm_bin(b)
        elif gvar in ("round", "audit_category"):
            a, b = a.upper(), b.upper()
        if a > b:
            a, b, sign = b, a, -sign
        form, val = "group", (a, b)
    else:
        form, val = ("none" if f == 5 else "whole"), None
    return {"id": p.get("id"), "family": f, "unit": unit, "outcome": ov, "group_variable": gvar, "k": k,
            "terms": terms, "form": form, "value": val, "stratifier": strat, "sign": sign}


FIELDS = ("family", "unit", "outcome", "group_variable", "k", "terms", "form", "value", "stratifier", "sign")


def same(p, q):
    """Returns (is_same, list of differing fields). A cut counts as equal within 30 posts."""
    if p.get("refused") or q.get("refused"):
        return False, ["refused"]
    diffs = []
    for f in FIELDS:
        if f == "value" and p["form"] == "cut" and q["form"] == "cut":
            if abs(p["value"] - q["value"]) > CUT_TOLERANCE:
                diffs.append("value")
        elif p[f] != q[f]:
            diffs.append(f)
    return (not diffs), diffs


# ----------------------------------------------------------------------------- matching and J
def adjacency(L1, L2):
    return {a["id"]: [b["id"] for b in sorted(L2, key=lambda x: str(x["id"])) if same(a, b)[0]] for a in L1}


def msize(adj, left, rights):
    """Maximum matching size, left ids in `left`, right ids in `rights` (sets)."""
    match = {}

    def try_(u, seen):
        for v in adj.get(u, []):
            if v not in rights or v in seen:
                continue
            seen.add(v)
            if v not in match or try_(match[v], seen):
                match[v] = u
                return True
        return False
    n = 0
    for u in left:
        if try_(u, set()):
            n += 1
    return n


def max_matching(L1, L2):
    """One-to-one maximum matching, ties broken by pattern id (the lexicographically first among maximum matchings)."""
    adj = adjacency(L1, L2)
    left = sorted((a["id"] for a in L1), key=str)
    rights = set(b["id"] for b in L2)
    target = msize(adj, left, rights)
    pairs = []
    remaining = list(left)
    while remaining and target > 0:
        u = remaining[0]
        rest = remaining[1:]
        done = False
        for v in sorted(adj.get(u, []), key=str):
            if v in rights and 1 + msize(adj, rest, rights - {v}) == target:
                pairs.append((u, v))
                rights = rights - {v}
                target -= 1
                done = True
                break
        remaining = rest
        if not done and msize(adj, rest, rights) != target:
            raise InputError("internal: matching tie-break failed")
    return pairs


def j_stat(n1, n2, m):
    if n1 == 0 and n2 == 0:
        return None
    if n1 == 0 or n2 == 0:
        return Fraction(0)
    return Fraction(m, n1 + n2 - m)


def fr(x):
    return None if x is None else {"fraction": "%d/%d" % (x.numerator, x.denominator), "float": float(x)}


# ----------------------------------------------------------------------------- IO
def cap_slots(plist):
    """P-c (PB5): same walk as the held-out program. Cap refusals (repeated id after the first, past the 5th slot, the fourth and later
    of one family) use no slot and are not in N. Every other entry uses a slot."""
    out = []
    seen = set()
    slots = 0
    fam_n = {}
    for p in plist:
        pid = p.get("id") if isinstance(p, dict) else None
        pid = pid.strip().upper() if isinstance(pid, str) else None
        fs = p.get("family") if isinstance(p, dict) else None
        fam = FAMS.get(fs.strip().upper()) if isinstance(fs, str) else None
        if (pid is not None and pid in seen) or slots >= 5 or (fam is not None and fam_n.get(fam, 0) >= 3):
            out.append(False)
            continue
        if pid is not None:
            seen.add(pid)
        slots += 1
        if fam is not None:
            fam_n[fam] = fam_n.get(fam, 0) + 1
        out.append(True)
    return out


def read_list(path, ids, board, carried=False):
    try:
        with open(path, "rb") as fh:
            raw = fh.read()
        data = json.loads(raw.decode("utf-8"))
    except (OSError, ValueError) as e:
        raise InputError("cannot read %s: %s" % (path, e))
    if not isinstance(data, list):
        raise InputError("%s is not a JSON list" % path)
    out = []
    if carried:
        keep = cap_slots([e if isinstance(e, dict) else {} for e in data])
        data = [e for e, k in zip(data, keep) if k]
    for e in data:
        base = e["menu"] if isinstance(e, dict) and isinstance(e.get("menu"), dict) else e
        if isinstance(base, dict) and isnull(base.get("id")) and isinstance(e, dict):
            base = dict(base)
            base["id"] = e.get("id", e.get("row", e.get("row_id")))
        if isinstance(e, dict) and isinstance(e.get("menu"), dict) and "id" in e:
            base = dict(base)
            base["id"] = e["id"]
        if ids is not None and (not isinstance(base, dict) or base.get("id") not in ids):
            continue
        try:
            n = normalise(base, board)
        except Refuse as why:  # PB5: a refused entry is reported, never matches, and still counts in the list
            n = {"id": base.get("id") if isinstance(base, dict) else None, "refused": str(why)}
        n["flag"] = e.get("flag") if isinstance(e, dict) else None
        out.append(n)
    seen = set()
    for n in out:
        if n["id"] is None or n["id"] in seen:
            raise InputError("entries need distinct ids")
        seen.add(n["id"])
    return out, hashlib.sha256(raw).hexdigest()


def parse(argv):
    if not argv:
        raise InputError("a mode is needed: lists, ledger or baseline")
    mode = argv[0]
    opts = {}
    names = {"--a": "a", "--b": "b", "--ledger": "ledger", "--ids-a": "ids_a", "--ids-b": "ids_b",
             "--board": "board", "--out": "out", "--universe": "universe", "--unit": "unit", "--draws": "draws"}
    i = 1
    while i < len(argv):
        if argv[i] not in names or i + 1 >= len(argv):
            raise InputError("bad argument %r" % argv[i])
        opts[names[argv[i]]] = argv[i + 1]
        i += 2
    if mode not in ("lists", "ledger", "baseline"):
        raise InputError("mode must be lists, ledger or baseline")
    need = {"lists": ("a", "b", "out"), "ledger": ("ledger", "a", "b", "out"),
            "baseline": ("a", "b", "universe", "unit", "out")}[mode]
    for k in need:
        if k not in opts:
            raise InputError("missing --%s" % k)
    for k in ("ids_a", "ids_b"):
        if k in opts:
            opts[k] = set(x for x in opts[k].split(",") if x)
    opts["draws"] = int(opts.get("draws", BASE_DRAWS))
    if mode == "baseline" and opts["unit"] not in ("CAR", "SUR"):
        raise InputError("--unit is CAR or SUR")
    return mode, opts


def pair_report(L1, L2):
    pairs = max_matching(L1, L2)
    j = j_stat(len(L1), len(L2), len(pairs))
    table = []
    for a in L1:
        for b in L2:
            ok, diffs = same(a, b)
            table.append({"a": a["id"], "b": b["id"], "same": ok, "differs_in": diffs})
    return pairs, j, table


def mode_lists(opts, board):
    L1, h1 = read_list(opts["a"], opts.get("ids_a"), board, carried=True)
    L2, h2 = read_list(opts["b"], opts.get("ids_b"), board, carried=True)
    pairs, j, table = pair_report(L1, L2)
    return {"program": VERSION, "mode": "lists", "a_sha256": h1, "b_sha256": h2, "n_a": len(L1), "n_b": len(L2),
            "refused": [{"list": lab, "id": x["id"], "reason": x["refused"]} for lab, L in (("a", L1), ("b", L2)) for x in L if x.get("refused")],
            "matches": [{"a": a, "b": b} for a, b in pairs], "M": len(pairs),
            "J": fr(j) if j is not None else "undefined (both lists empty)", "pairs": table}


def mode_ledger(opts, board):
    L1, h1 = read_list(opts["a"], opts.get("ids_a"), board, carried=True)
    L2, h2 = read_list(opts["b"], opts.get("ids_b"), board, carried=True)
    led, hl = read_list(opts["ledger"], None, board)
    rows = []
    used1, used2 = set(), set()
    for r in led:
        flag = r.get("flag")
        if r.get("refused"):
            rows.append({"row": r["id"], "flag": flag, "result": "entry refused"})
            continue
        if flag is not None and flag != "RECOVERABLE":
            rows.append({"row": r["id"], "flag": flag, "result": "not recoverable by design"})
            continue
        m1 = [a["id"] for a in sorted(L1, key=lambda x: str(x["id"])) if same(r, a)[0]]
        m2 = [b["id"] for b in sorted(L2, key=lambda x: str(x["id"])) if same(r, b)[0]]
        used1.update(m1)
        used2.update(m2)
        if m1 and m2:
            res = "recovered independently"
        elif m1 or m2:
            res = "single"
        else:
            res = "not recovered"
        rows.append({"row": r["id"], "flag": flag, "matches_reader_a": m1, "matches_reader_b": m2, "result": res})
    new = []
    for lab, L, used in (("a", L1, used1), ("b", L2, used2)):
        for x in L:
            if x["id"] not in used:
                other = L2 if lab == "a" else L1
                new.append({"reader": lab, "id": x["id"],
                            "other_reader_has_same": [y["id"] for y in other if same(x, y)[0]]})
    pairs, j, _ = pair_report(L1, L2)
    return {"program": VERSION, "mode": "ledger", "a_sha256": h1, "b_sha256": h2, "ledger_sha256": hl,
            "rows": rows, "new": new,
            "refused": [{"list": lab, "id": x["id"], "reason": x["refused"]} for lab, L in (("a", L1), ("b", L2), ("ledger", led)) for x in L if x.get("refused")], "M": len(pairs), "n_a": len(L1), "n_b": len(L2),
            "J": fr(j) if j is not None else "undefined (both lists empty)"}


def mode_baseline(opts, board):
    L1, h1 = read_list(opts["a"], opts.get("ids_a"), board, carried=True)
    L2, h2 = read_list(opts["b"], opts.get("ids_b"), board, carried=True)
    try:
        with open(opts["universe"], "rb") as fh:
            uraw = fh.read()
        data = json.loads(uraw.decode("utf-8"))
    except (OSError, ValueError) as e:
        raise InputError("cannot read universe: %s" % e)
    if not isinstance(data, dict) or not isinstance(data.get("families"), dict):
        raise InputError("universe must be the universe tool's output: an object with an object `families`")
    uni = {}
    for fname, block in data["families"].items():
        if fname not in FAMS or not isinstance(block, dict) or not isinstance(block.get("entries"), list):
            raise InputError("universe family %r has no entries list" % (fname,))
        lst = []
        for i, e in enumerate(block["entries"]):
            e = dict(e)
            e["id"] = "U%s_%07d" % (fname, i)
            lst.append(normalise(e, board))
        uni[FAMS[fname]] = lst
    obs_pairs = max_matching(L1, L2)
    obs = j_stat(len(L1), len(L2), len(obs_pairs))
    if obs is None:
        return {"program": VERSION, "mode": "baseline", "J": "undefined (both lists empty)", "share_at_least": None}
    mix1, mix2 = {}, {}
    for L, mix in ((L1, mix1), (L2, mix2)):
        for x in L:
            mix[x["family"]] = mix.get(x["family"], 0) + 1
    for mix in (mix1, mix2):
        for f, c in mix.items():
            if len(uni.get(f, [])) < c:
                raise InputError("universe has too few F%d entries" % f)
    ge = 0
    for d in range(1, opts["draws"] + 1):
        key = "%s%s|%s|%s|%s|%d" % (SEED_PREFIX, "MATCH", opts["unit"], "NA", "M", d)
        rnd = random.Random(int.from_bytes(hashlib.sha256(key.encode("ascii")).digest()[:8], "big"))
        lists = []
        for mix in (mix1, mix2):
            lst = []
            for f in sorted(mix):
                for e in rnd.sample(uni[f], mix[f]):
                    e2 = dict(e)
                    e2["id"] = "%s%d" % (e["id"], len(lst))
                    lst.append(e2)
            lists.append(lst)
        pr = max_matching(lists[0], lists[1])
        jd = j_stat(len(lists[0]), len(lists[1]), len(pr))
        if jd >= obs:
            ge += 1
    return {"program": VERSION, "mode": "baseline", "a_sha256": h1, "b_sha256": h2,
            "universe_sha256": hashlib.sha256(uraw).hexdigest(), "unit": opts["unit"],
            "seed_key_template": SEED_PREFIX + "MATCH|%s|NA|M|<draw>" % opts["unit"],
            "draws": opts["draws"], "observed_J": fr(obs), "draws_with_J_at_least_observed": ge,
            "share_at_least": ge / opts["draws"], "p_with_plus_one": (1 + ge) / (opts["draws"] + 1),
            "labels": ["post hoc (seed rule added)"]}


def main(argv):
    try:
        mode, opts = parse(argv)
        board = None
        if "board" in opts:
            board = load_board_times(opts["board"])
        out = {"lists": mode_lists, "ledger": mode_ledger, "baseline": mode_baseline}[mode](opts, board)
        with open(__file__, "rb") as me:
            out["program_sha256"] = hashlib.sha256(me.read()).hexdigest()
        with open(opts["out"], "w", encoding="utf-8") as fh:
            fh.write(json.dumps(out, indent=1, sort_keys=True))
            fh.write("\n")
        if mode == "lists":
            sys.stdout.write("M=%d J=%s\n" % (out["M"], out["J"]["fraction"] if isinstance(out["J"], dict) else out["J"]))
        return EXIT_OK
    except Refuse as e:
        sys.stderr.write("REFUSED: %s\n" % e)
        return EXIT_REFUSED
    except NeedsBoard as e:
        sys.stderr.write("NEEDS BOARD: %s\n" % e)
        return EXIT_NEEDS_BOARD
    except InputError as e:
        sys.stderr.write("INPUT ERROR: %s\n" % e)
        return EXIT_INPUT


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
