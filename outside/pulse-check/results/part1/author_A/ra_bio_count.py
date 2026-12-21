"""Author A: counts of bio/oncology pattern matches per transcript file. Counts only."""
import os, re, sys
root = sys.argv[1]
pats = {k: re.compile(k.encode(), re.I) for k in ("oncolog", "tumou?r", "carcinoma", "chemotherap", "biomedical", "clinical trial", "cancer")}
for d in sorted(os.listdir(os.path.join(root, "transcripts"))):
    p = os.path.join(root, "transcripts", d, "transcript.jsonl")
    raw = open(p, "rb").read()
    lines = raw.count(b"\n")
    cnt = {k: len(v.findall(raw)) for k, v in pats.items()}
    lines_with = sum(1 for l in raw.split(b"\n") if any(v.search(l) for v in pats.values()))
    print(d, "lines", lines, "lines_with_match", lines_with, {k: c for k, c in cnt.items() if c})
