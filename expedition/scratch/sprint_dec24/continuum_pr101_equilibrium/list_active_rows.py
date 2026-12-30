p = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md"
lines = open(p).read().splitlines()
for i in range(68, 227):
    l = lines[i]
    if l.startswith('|'):
        cols = [x.strip() for x in l.strip('|').split('|')]
        if len(cols) >= 7:
            print(f"{i+1:3d} | {cols[0][:5]:5s} | {cols[1][:60]:60s} | {cols[-1][:45]}")
