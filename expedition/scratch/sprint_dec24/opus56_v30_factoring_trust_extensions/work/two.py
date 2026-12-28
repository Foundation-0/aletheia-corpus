src=open('rank.py').read().split("bad=[]")[0]; exec(src)
ok=True
for m in range(256):
    f=[t for t in subs if m>>t&1]
    two=any(all(((u if u&~a==0 else 0)|(v if v&~a==0 else 0))==a for a in f) for u in subs for v in subs)
    ok&= (two != weak(f))
print(ok)
# n=4: is the transversal criterion necessary for rank 4?
import random
