"""Seed search for fourteen rows: exact Gram-target extension (Round 2 search) on Round 2 targets."""
import sys, json
from pathlib import Path
from r2_design import graph
from r2_search import search
k=7; n=int(sys.argv[1])
R=graph(k,n)
d=[(n+int(i<k))//2 for i in range(2*k)]
cols=search(n,d,R,k)
print(k,n,cols,flush=True)
if cols:
    Path(__file__).with_name(f'r3_{k}_{n}.json').write_text(json.dumps(cols)+'\n')
