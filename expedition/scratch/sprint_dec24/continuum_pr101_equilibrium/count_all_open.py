p = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md"
lines = open(p).read().splitlines()
OPEN = {"QUEUED","IN_PROGRESS","READY","RUNNING","OPEN"}
total = 0
for i,l in enumerate(lines,1):
    if l.startswith('|'):
        cols = [x.strip() for x in l.strip('|').split('|')]
        if len(cols) >= 7:
            st = cols[-1].replace('*','').replace('`','').strip()
            if st in OPEN:
                total += 1
                print(f"{i:3d} | {st:12s} | {cols[1][:75]}")
print("TOTAL OPEN-LIKE:", total)
