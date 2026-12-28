from itertools import product,combinations
import json
d=json.load(open("projections/z268_shear.json"))
def possibles(rows,n):
 return [x for x in product(range(-1,2),repeat=n) if x>(0,)*n and all(abs(sum(map(int.__mul__,x,r)))<=1 for r in rows)]
V=d['V']
q=possibles([u[i:i+6] for u in d['U']for i in [0,6]],6)
r=possibles([w[i::2] for w in d['W']for i in [0,1]],8)
c=possibles([v[i:i+8]for v in V for i in range(0,48,8)],8)
print(q,len(r),len(c),c[:20])
