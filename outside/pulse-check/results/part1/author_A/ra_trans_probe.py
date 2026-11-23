"""Author A, section 4.5 schema probe. Only counts leave this script.
Usage: python3 -I -B ra_trans_probe.py <corpus_root> <dirname> <filename>
Prints: sizes, line counts, key-name frequencies of top-level objects, and enumerated labels
only for fields in LABEL_FIELDS where the label is a short lowercase token seen >= 200 times.
No text, thinking, or node content is printed. A file matching the bio/oncology pattern is
skipped and only its path is reported."""
import json
import os
import re
import sys
from collections import Counter

BIO = re.compile(rb"(?i)oncolog|tumou?r|carcinoma|chemotherap|biomedical|clinical trial|cancer")
LABEL_FIELDS = ("type", "role", "kind", "event", "step_type", "source", "status")
TOKEN = re.compile(r"^[A-Za-z_]{1,32}$")


def main():
    root, d, fn = sys.argv[1], sys.argv[2], sys.argv[3]
    p = os.path.join(root, "transcripts", d, fn)
    raw = open(p, "rb").read()
    lines = raw.split(b"\n")
    if lines and lines[-1] == b"":
        lines = lines[:-1]
    hit_lines = sum(1 for l in lines if BIO.search(l))
    if hit_lines >= 50 or hit_lines * 50 >= len(lines):
        sys.stdout.write("SKIPPED_BIO_MATERIAL %s/%s\n" % (d, fn))
        return
    keys = Counter()
    labels = {f: Counter() for f in LABEL_FIELDS}
    bad = 0
    sub = Counter()
    for l in lines:
        try:
            o = json.loads(l.decode("utf-8"))
        except Exception:
            bad += 1
            continue
        if not isinstance(o, dict):
            keys["<nondict>"] += 1
            continue
        for k, v in o.items():
            keys[k] += 1
            if k in LABEL_FIELDS and isinstance(v, str):
                labels[k][v] += 1
            if isinstance(v, dict):
                for k2 in v:
                    sub[k + "." + k2] += 1
            if isinstance(v, list):
                sub[k + "[]"] += 1
                for it in v:
                    if isinstance(it, dict):
                        for k2 in it:
                            sub[k + "[]." + k2] += 1
    out = {"file": "%s/%s" % (d, fn), "bytes": len(raw), "lines": len(lines), "bad_json": bad,
           "keys": dict(keys), "subkeys": dict(sub)}
    lab = {}
    for f, c in labels.items():
        if not c:
            continue
        lab[f] = {(k if (TOKEN.match(k) and n >= 200) else "other"): 0 for k, n in c.items()}
        for k, n in c.items():
            kk = k if (TOKEN.match(k) and n >= 200) else "other"
            lab[f][kk] += n
    out["labels"] = lab
    sys.stdout.write(json.dumps(out, sort_keys=True) + "\n")


main()
