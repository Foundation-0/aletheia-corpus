"""Independent binary tree replay of each winning instance and its minimizer count."""
import runpy
from fractions import Fraction
from pathlib import Path
import re

root = Path(__file__).resolve().parent
evaluate = runpy.run_path(str(root / "oracle.py"))["evaluate"]
count = ties = 0
for log in sorted((root.parent / 'lower').glob("search[0-7].txt")):
    for line in log.read_text().splitlines():
        m,d,v,n = (int(re.search(k + r'=(\d+)',line)[1]) for k in ('m','D','value','count'))
        pairs = [(int(u),int(w)) for u,w in re.findall(r'\((\d+),(\d+)\)',line)]
        if len(pairs)!=m:
            raise ValueError("length")
        value, ways, small = evaluate(d,pairs)
        if (value,ways)!=(Fraction(v,d),n) or small==0:
            raise ArithmeticError((line,value,ways,small))
        count += 1
        ties += int(8*value == 9)
    print(log.name, count, ties,flush=True)
if count!=2106 or ties!=74:
    raise ValueError("incomplete")
