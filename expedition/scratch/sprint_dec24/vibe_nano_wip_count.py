import re, sys
path = '[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md'
lines = open(path).read().splitlines()
# first ranked table: header at line 91 (1-indexed), rows follow (updated 2026-12-31 LPI-449/450/451 sync: +3 header-note lines)
start = 93
rows = []
for i in range(start, len(lines) + 1):
    l = lines[i - 1]
    if l.strip() == '' or not l.startswith('|'):
        break
    if l.startswith('| :--') or l.startswith('| Rank'):
        continue
    rows.append((i, l))
print('table rows:', len(rows))
open_pats = ['IN_PROGRESS', 'QUEUED', 'READY', 'RUNNING']
counts = {p: 0 for p in open_pats}
open_rows = []
for i, l in rows:
    for p in open_pats:
        if p in l:
            counts[p] += 1
            open_rows.append((i, p, l[:140]))
            break
print(counts, 'total open:', sum(counts.values()))
for r in open_rows:
    print(r[0], r[1], r[2])
wl = [i for i, l in rows if 'WAITLIST_CAP' in l]
print('WAITLIST_CAP rows:', len(wl), wl)
# status distribution by last-cell-ish: count rows containing each DONE-ish tag
for tag in ['DONE / SHIPPED', 'DONE / VERIFIED', 'DONE / SEALED', 'DONE / REGISTERED', 'DONE / PROMOTE', 'DONE / KEEP', 'DONE / DO_NOT_PROMOTE', 'DONE / VERIFIED_LOCAL', 'KILLED_STAGE1', 'CLOSED_STALE_SUPERSEDED', 'SUPERSEDED', 'CLOSED_KILL', 'DONE` — scoped', 'SHIPPED']:
    n = sum(1 for i, l in rows if tag in l)
    if n:
        print(tag, n)
