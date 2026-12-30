"""Pick the physical core with lowest combined sibling utilization before timing."""
from pathlib import Path
import os
import time
import sys


def snapshot():
    rows = Path('/proc/stat').read_text().splitlines()
    return {int(s[0][3:]):tuple(map(int,s[1:9])) for s in map(str.split,rows)
            if s[0].startswith('cpu') and s[0][3:].isdigit()}


a = snapshot()
time.sleep(1)
b = snapshot()
busy = {i:1-(b[i][3]-a[i][3])/max(1,sum(b[i])-sum(a[i])) for i in a}
pairs = {}
for i in os.sched_getaffinity(0):
    path = Path(f'/sys/devices/system/cpu/cpu{i}/topology/thread_siblings_list')
    # Host lists the two logical CPUs as comma-separated numbers.
    pair = tuple(map(int,path.read_text().strip().split(',')))
    pairs[i] = sum(busy[j] for j in pair)
print("Busy fractions", " ".join(f"{i}={busy[i]:.2f}" for i in busy),file=sys.stderr)
print(min(pairs,key=lambda j:(pairs[j],busy[j],j)))
