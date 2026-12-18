from pathlib import Path
s=Path('normal_oracle.py').read_text().split("if __name__")[0]
s=s.replace('return []','yield []\n            return').replace('answer = search(live & compatible[i], rest)\n            if answer is not None:\n                return [labels[i]] + answer','for answer in search(live & compatible[i], rest):\n                yield [labels[i]] + answer')
exec(s)
from collections import Counter
for H in [set(range(8)),{*range(7),8}]:
    c=Counter()
    for n,L in enumerate(cover(set(range(32))-H)):
        B=tuple(sorted(sum(not ((p^q)&v).bit_count()%2 for p,v in L) for q in H))
        if B not in c:print(n,L,B,flush=True)
        c[B]+=1
        if n%5000==0:print(n,c,flush=True)
    print(c,flush=True)
