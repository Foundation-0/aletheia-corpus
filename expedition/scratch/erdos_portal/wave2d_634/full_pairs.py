from runpy import run_path
from pathlib import Path
from gc import collect
import sys
check=run_path("replay/independent.py")["check"]
seen=set()
for row in Path("replay/census.tsv").read_text().splitlines()[1:]:
    n,u,v,g=map(int,row.split())
    if (u,v) in seen:
        continue
    seen.add((u,v))
    extra=g-v-2*((v-1)//(v-u))
    actual=check(u,v,extra)
    if actual!=n:
        raise ValueError(row)
    print(u,v,g,n,extra,flush=True)
    collect()
if len(seen)!=10:
    raise ValueError(len(seen))
