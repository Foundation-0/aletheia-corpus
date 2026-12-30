#!/usr/bin/env python3
"""Parse saved codetables.de GF(4) pages (untrusted data, text-only parsing).
Usage: python3 -I parse_codetables.py RAWDIR OUT.json"""
import sys, os, re, json, hashlib
rawdir, out = sys.argv[1], sys.argv[2]
res = {}
for fn in sorted(os.listdir(rawdir)):
    m = re.fullmatch(r"q4_n(\d+)_k(\d+)\.html", fn)
    if not m:
        continue
    n, k = int(m.group(1)), int(m.group(2))
    raw = open(os.path.join(rawdir, fn), "rb").read()
    txt = re.sub(r"<[^>]*>", " ", raw.decode("utf-8", "replace"))
    txt = re.sub(r"\s+", " ", txt)
    mm = re.search(r"Bounds on linear codes \[(\d+),(\d+)\] over GF\(4\)\s*lower bound:\s*(\d+)\s*upper bound:\s*(\d+)", txt)
    ub = re.search(r"Ub\(\s*%d\s*,\s*%d\s*\)\s*=\s*(\d+)\s*(.{0,160})" % (n, k), txt)
    rec = {"sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}
    if mm and int(mm.group(1)) == n and int(mm.group(2)) == k:
        rec["lo"] = int(mm.group(3)); rec["hi"] = int(mm.group(4))
    else:
        rec["parse_error"] = True
    if ub:
        rec["ub_reason"] = ("Ub(%d,%d) = %s " % (n, k, ub.group(1)) + ub.group(2)).split(" References")[0].strip()
    res[f"{n},{k}"] = rec
json.dump(res, open(out, "w"), indent=1, sort_keys=True)
print(len(res), "parsed;", sum(1 for v in res.values() if v.get("parse_error")), "errors")
