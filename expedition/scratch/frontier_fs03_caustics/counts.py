import json
from collections import Counter
L=[json.loads(r) for r in open("projected.jsonl")]
print(len(L),Counter(sum(n*k for n,k,r in row["gcd_factors"]) for row in L))
for row in L:
    if row["alpha"]=="d - 1" or sum(n*k for n,k,r in row["gcd_factors"])!=36:print(row["alpha"],row["squared"],[(n,k,r[:30]) for n,k,r in row["gcd_factors"]])
