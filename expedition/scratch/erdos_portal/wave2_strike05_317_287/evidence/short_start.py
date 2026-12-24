from math import isqrt
import json
def prime(q):return q>2 and q%2 and all(q%r for r in range(3,isqrt(q)+1,2))
end=20000
rows=[]
while end<10**11:
 for p in range((end//2)|1,end//3,-2):
    if prime(p):
        q=2*p+1 if 2*p<=end and prime(2*p+1) else 2*p-1
        if prime(q):
            rows.append([p,q,3*p-1])
            end=3*p-1
            break
 else:raise ValueError(end)
print(rows)
open('small_chain.json','w').write(json.dumps(rows))
