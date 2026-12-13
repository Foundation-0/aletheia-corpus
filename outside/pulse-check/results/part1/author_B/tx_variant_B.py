"""Author B: cutoff-rule variants for the coordinator transcript only. Counts and digests only.
Run: python3 -I -B tx_variant_B.py <corpus_copy_dir>"""
import hashlib, json, os, re, sys
from datetime import datetime, timezone
ROOT = sys.argv[1]
p = os.path.join(ROOT, "transcripts", "coordinator", "transcript.jsonl")
raw = open(p, "rb").read().split(b"\n")
raw = raw[:-1] if raw and raw[-1] == b"" else raw
CUT = "2026-11-22T19:22:59Z"
cut_dt = datetime(2026, 11, 22, 19, 22, 59, tzinfo=timezone.utc)
def parse(s):
    try:
        return datetime.fromisoformat(s.replace("Z", "+00:00"))
    except Exception:
        return None
rows = []
for i, ln in enumerate(raw):
    o = json.loads(ln.decode("utf-8"))
    rows.append((i, ln, o.get("created_at"), o.get("type"), o.get("tool_calls")))
shapes = {}
for i, ln, ca, ty, tc in rows:
    sh = re.sub(r"\d", "9", ca) if isinstance(ca, str) else "none"
    shapes[sh] = shapes.get(sh, 0) + 1
print("created_at shapes (digits masked):", json.dumps(shapes, sort_keys=True))
def run(name, cond):
    keep = [ln for i, ln, ca, ty, tc in rows if cond(ca)]
    print(name, len(keep), hashlib.sha256(b"".join(l + b"\n" for l in keep)).hexdigest()[:16])
run("string<=CUT", lambda ca: isinstance(ca, str) and ca <= CUT)
run("string<CUT", lambda ca: isinstance(ca, str) and ca < CUT)
run("parsed<=cut", lambda ca: isinstance(ca, str) and parse(ca) is not None and parse(ca) <= cut_dt)
run("parsed<cut", lambda ca: isinstance(ca, str) and parse(ca) is not None and parse(ca) < cut_dt)
# lines with created_at in the cutoff second
near = [(i, ca) for i, ln, ca, ty, tc in rows if isinstance(ca, str) and ca[:19] == CUT[:19]]
print("lines in the cutoff second:", len(near))
print("report digest prefix for coordinator: c97deec6")
