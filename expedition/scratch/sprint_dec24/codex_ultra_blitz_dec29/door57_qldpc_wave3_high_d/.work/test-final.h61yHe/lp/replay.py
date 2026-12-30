"""Recompute the LP sweep and compare each saved structured hit to its lift.

Run from the project root. The exact minima are independently rederived using
the project certifier. No candidate files will be rewritten.
"""
import csv
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

PLAN = [
    (0, 1, range(9, 15)),
    (1, 100000, (9, 12)),
    (2, 100000, (9, 12)),
    (3, 50000, (9, 12)),
    (4, 1, (12,)),
    (5, 1, (12,)),
    (6, 1, (12,)),
    (7, 10000, (12,)),
    (8, 1, (12,)),
    (9, 1, (12,)),
]
def run(*args, **kw):
    return subprocess.run(args, check=True, text=True, capture_output=True, **kw)

def verify(code, exact):
    x, z = (code["checks"][side] for side in "XZ")
    ints = [code["n"],len(x),len(z)]
    for row in x+z:
        ints.extend([len(row),*row])
    result=json.loads(run(exact,input=" ".join(map(str,ints))).stdout)
    if any(result[t]!=code[t] for t in ("n","k","w")) or result["d"]<code.pop("d_min"):
        raise ValueError("CSS minima differ from screen")
    code["d"]=result["d"]
    slug=f"{code['n']}-{code['k']}-{code['d']}"
    if json.loads(Path("lp",slug+".json").read_text())!=code:
        raise ValueError(f"changed support or formula for {slug}")
    return slug

def main():
    out=csv.writer(sys.stdout,lineterminator="\n")
    out.writerow("mode rounds seed locality target constructed screened emitted saved".split())
    with tempfile.TemporaryDirectory() as tmp:
        probe,exact=Path(tmp)/"lifts",Path(tmp)/"exact"
        for src,binary in [("lp/lifts.c",probe),("exact_css_dist.c",exact)]:
            run("cc","-std=c11","-O3","-march=native",src,"-o",binary)
        for mode,rounds,distances in PLAN:
            for d in distances:
                opts=[mode,rounds,57,2,d]
                proc=run(probe,"results/search_thresholds.csv",*map(str,opts))
                counts=re.findall(r"(?:constructed|screened|emitted)=(\d+)",proc.stderr)
                hits=list(map(json.loads,proc.stdout.splitlines()))
                if len(counts)!=3 or int(counts[2])!=len(hits):
                    raise ValueError(proc.stderr)
                saved=" ".join(verify(c,exact)for c in hits) if mode==0 else ""
                out.writerow([*opts,*counts,saved])
                sys.stdout.flush()

if __name__=="__main__":
    main()
