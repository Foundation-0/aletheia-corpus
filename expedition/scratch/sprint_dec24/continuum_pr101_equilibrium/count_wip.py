import re
p = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md"
lines = open(p).read().splitlines()
# active ranked queue starts at line 69 (1-indexed) until '## Recently Completed'
start = next(i for i,l in enumerate(lines) if l.startswith('| Rank |'))
end = next(i for i,l in enumerate(lines) if i>start and l.startswith('## '))
print("active table lines:", start+1, "to", end, "(1-indexed exclusive end row", end, ")")
rows = [l for l in lines[start+2:end] if l.startswith('|')]
print("row count:", len(rows))
from collections import Counter
c = Counter()
for l in rows:
    cols = [x.strip() for x in l.strip('|').split('|')]
    st = cols[-1] if cols else ''
    c[st] += 1
for k,v in c.most_common():
    print(f"{v:3d}  {k[:120]}")
