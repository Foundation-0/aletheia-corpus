#!/usr/bin/env python3
"""Read-only analysis for Strike-5 canon hygiene: EXPERIMENTATION_QUEUE open-WIP count + PI_INBOX duplicates."""
import json, re, collections

Q = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md"
I = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl"

print("=== EXPERIMENTATION_QUEUE.md active table (lines 90-196) ===")
lines = open(Q, encoding="utf-8").read().splitlines()
OPEN = ("ACTIVE", "QUEUED", "RUNNING", "IN_PROGRESS", "READY")
status_counts = collections.Counter()
open_rows = []
closed_rows = []
for ln in range(90, 197):  # 1-indexed inclusive
    line = lines[ln - 1]
    if not line.startswith("|"):
        continue
    cells = [c.strip() for c in line.strip().strip("|").split("|")]
    if len(cells) < 7:
        continue
    rank, qid, status = cells[0], cells[1], cells[-1]
    if rank in ("Rank", ":---:") or set(rank) <= set(":- "):
        continue
    # normalize status: strip markdown bold/backticks
    st = re.sub(r"[*`]", "", status).strip().upper()
    # take the first status token
    m = re.match(r"([A-Z_0-9]+)", st)
    st = m.group(1) if m else st
    status_counts[st] += 1
    row_id = re.sub(r"[*`]", "", qid)[:60]
    if any(st.startswith(o) for o in OPEN):
        open_rows.append((ln, rank, row_id, st))
    else:
        closed_rows.append((ln, rank, row_id, st))

print("status counts in active table:")
for st, n in status_counts.most_common():
    print("  %-28s %d" % (st, n))
n_open = len(open_rows)
print("TOTAL rows parsed: %d | OPEN (ACTIVE/QUEUED/RUNNING/IN_PROGRESS/READY): %d | other/closed: %d"
      % (len(open_rows) + len(closed_rows), n_open, len(closed_rows)))
print("open rows:")
for ln, rank, qid, st in open_rows:
    print("  line %-4d rank %-4s %-10s %s" % (ln, rank, st, qid))
print("non-open rows (first 40):")
for ln, rank, qid, st in closed_rows[:40]:
    print("  line %-4d rank %-4s %-28s %s" % (ln, rank, st, qid))

print()
print("=== PI_INBOX.jsonl ===")
raw = open(I, encoding="utf-8").read().splitlines()
print("total lines: %d" % len(raw))
ids = collections.Counter()
rows = {}
bad_json = []
for idx, line in enumerate(raw, 1):
    if not line.strip():
        continue
    try:
        obj = json.loads(line)
    except Exception as e:
        bad_json.append((idx, str(e)))
        continue
    rid = obj.get("id")
    ids[rid] += 1
    rows.setdefault(rid, []).append((idx, line, obj))
print("valid JSON lines: %d | invalid: %d %s" % (len(raw) - len(bad_json), len(bad_json), bad_json[:5]))
dups = {k: v for k, v in ids.items() if v > 1}
print("unique IDs: %d | duplicate IDs: %d %s" % (len(ids), len(dups), sorted(dups)))
for rid in sorted(dups):
    occ = rows[rid]
    lines_txt = [l for _, l, _ in occ]
    byte_identical = len(set(lines_txt)) == 1
    # content comparison ignoring the id field itself
    objs = [o for _, _, o in occ]
    stripped = []
    for o in objs:
        o2 = dict(o)
        o2.pop("id", None)
        stripped.append(json.dumps(o2, sort_keys=True))
    content_distinct = len(set(stripped)) > 1
    print("--- %s: %d occurrences at lines %s | byte-identical rows: %s | content-distinct (ignoring id): %s"
          % (rid, len(occ), [i for i, _, _ in occ], byte_identical, content_distinct))
    for i, l, o in occ:
        print("    line %d: kind=%s ts=%s status=%s text=%.90s" % (i, o.get("kind"), o.get("ts_utc"), o.get("status"), str(o.get("text"))[:90]))
