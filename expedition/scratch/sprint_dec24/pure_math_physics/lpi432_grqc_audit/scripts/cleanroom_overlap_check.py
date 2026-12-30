#!/usr/bin/env python3
"""cleanroom_overlap_check.py -- verbatim-overlap scan of audit deliverables vs the gr-qc harvest.

Reads every text blob of the upstream harvest (read-only, passed as a directory argument) and
every deliverable file, then reports:
  * normalised lines (whitespace-collapsed, >= MIN_LINE chars) shared verbatim, and
  * word 12-gram shingles shared verbatim (catches copied prose/code spanning line breaks).
Only overlaps NOT also present in a small allow-list of generic tokens are reported.
Usage: python3 -I -B cleanroom_overlap_check.py UPSTREAM_BLOB_DIR OUT.json FILE [FILE ...]
"""
import json
import os
import re
import sys

MIN_LINE = 40
SHINGLE = 12


def norm_lines(text):
    out = set()
    for ln in text.splitlines():
        s = " ".join(ln.split())
        if len(s) >= MIN_LINE:
            out.add(s)
    return out


def shingles(text):
    w = re.findall(r"\S+", text)
    return {" ".join(w[i:i + SHINGLE]) for i in range(len(w) - SHINGLE + 1)}


def main(argv):
    if len(argv) < 3:
        sys.stderr.write(__doc__)
        return 2
    up_dir, out_json, files = argv[0], argv[1], argv[2:]
    up_lines, up_sh = set(), set()
    n_up = 0
    for fn in sorted(os.listdir(up_dir)):
        p = os.path.join(up_dir, fn)
        try:
            with open(p, encoding="utf-8") as fh:
                t = fh.read()
        except (UnicodeDecodeError, IsADirectoryError):
            continue
        n_up += 1
        up_lines |= norm_lines(t)
        up_sh |= shingles(t)
    rep = {"upstream_text_blobs": n_up, "min_line_chars": MIN_LINE, "shingle_words": SHINGLE, "files": {}}
    total = 0
    for f in files:
        with open(f, encoding="utf-8") as fh:
            t = fh.read()
        ln = sorted(norm_lines(t) & up_lines)
        sh = sorted(shingles(t) & up_sh)
        total += len(ln) + len(sh)
        rep["files"][f] = {"shared_lines": ln[:20], "n_shared_lines": len(ln),
                           "shared_12grams": sh[:200], "n_shared_12grams": len(sh)}
    rep["total_overlaps"] = total
    rep["CLEAN"] = total == 0
    with open(out_json, "w", encoding="utf-8") as fh:
        json.dump(rep, fh, indent=1)
    print("upstream blobs %d; total verbatim overlaps %d; %s" % (n_up, total, "CLEAN" if total == 0 else "OVERLAP"))
    for f, r in rep["files"].items():
        if r["n_shared_lines"] or r["n_shared_12grams"]:
            print("  %s: %d lines, %d 12-grams" % (f, r["n_shared_lines"], r["n_shared_12grams"]))
    return 0 if total == 0 else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
