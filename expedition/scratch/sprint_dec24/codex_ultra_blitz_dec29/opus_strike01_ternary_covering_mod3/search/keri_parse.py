"""Parse Keri's mixed ternary/binary covering table (pdftotext -layout output).

Each row is  t  b  entry(R=1) entry(R=2) entry(R=3) entry(R=4)
where an entry is  [lower_key] value [upper_key]  and value is either an
exact number (possibly with a glued classification superscript, hence
ambiguous) or a range lo-hi.  Only ranges are used downstream; exact values
are recorded as CLOSED and never used as comparison thresholds.
"""
import re, sys, json

DASH = "\u2013"


def parse_mixed(path):
    rows = {}
    for line in open(path, encoding="utf-8"):
        toks = line.split()
        if len(toks) < 3 or not toks[0].isdigit() or not toks[1].isdigit():
            continue
        t, b = int(toks[0]), int(toks[1])
        if t > 20 or b > 20:
            continue
        rest = toks[2:]
        entries = []
        cur_lo_key = None
        i = 0
        while i < len(rest):
            tok = rest[i]
            if re.fullmatch(r"[a-z]", tok):
                # key: belongs to previous value as upper key if previous entry
                # has no upper key yet and was just closed; else lower key of next
                if entries and entries[-1].get("_open"):
                    entries[-1]["upper_key"] = tok
                    entries[-1]["_open"] = False
                else:
                    cur_lo_key = tok
                i += 1
                continue
            m = re.fullmatch(r"(\d+)[" + DASH + r"-](\d+)", tok)
            if entries and entries[-1].get("_open"):
                entries[-1]["_open"] = False
            if m:
                e = {"lo": int(m.group(1)), "hi": int(m.group(2)), "kind": "range"}
            elif tok.isdigit():
                e = {"raw": tok, "kind": "closed"}
            else:
                i += 1
                continue
            e["lower_key"] = cur_lo_key
            e["upper_key"] = None
            e["_open"] = True
            cur_lo_key = None
            entries.append(e)
            i += 1
        for R, e in enumerate(entries, 1):
            e.pop("_open", None)
            rows[(t, b, R)] = e
    return rows


if __name__ == "__main__":
    rows = parse_mixed(sys.argv[1])
    for (t, b, R), e in sorted(rows.items()):
        if e["kind"] == "range" and R <= 3:
            print(t, b, R, e["lower_key"], e["lo"], e["hi"], e["upper_key"])
