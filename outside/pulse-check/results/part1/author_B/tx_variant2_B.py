"""Author B: does dropping one kept line reproduce the report's coordinator digest? Prints index and step type label only."""
import hashlib, json, os, sys
ROOT = sys.argv[1]
raw = open(os.path.join(ROOT, "transcripts", "coordinator", "transcript.jsonl"), "rb").read().split(b"\n")
raw = raw[:-1] if raw and raw[-1] == b"" else raw
CUT = "2026-11-22T19:22:59Z"
keep = []
for ln in raw:
    o = json.loads(ln.decode("utf-8"))
    if o["created_at"] <= CUT:
        keep.append((ln, o.get("type"), o.get("status"), o.get("step_index")))
target = "c97deec68d2c8e8eaed485906198a9b320d375c29edc850ff758b5bf07fbeafc"
n = len(keep)
found = []
pre = hashlib.sha256()
# incremental: digest with line k removed = hash(prefix before k) continued with suffix
# do it for all k using prefix hash copies; suffix recomputed each time (cost n * size) so limit to last 400 and first 50
cands = list(range(max(0, n - 400), n)) + list(range(0, 50))
for k in sorted(set(cands)):
    h = hashlib.sha256()
    for j, (ln, ty, st, si) in enumerate(keep):
        if j != k:
            h.update(ln + b"\n")
    if h.hexdigest() == target:
        found.append((k, keep[k][1], keep[k][2], keep[k][3]))
print("kept", n, "match dropping one line:", found)
print("last kept step_index", keep[-1][3], "type", keep[-1][1], "status", keep[-1][2])
