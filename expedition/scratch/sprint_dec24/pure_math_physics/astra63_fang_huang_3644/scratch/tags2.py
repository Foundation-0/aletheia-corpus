import json
from collections import defaultdict
def decode(s):return list(zip(map(int,s[::2]),map(int,s[1::2])))
def A(E):
    a=[0]*8
    for u,v in E:
        a[u]|=1<<v
        a[v]|=1<<u
    return tuple(sorted((x.bit_count(),tuple(sorted(((x>>i)&1,y.bit_count(),(x&y).bit_count()) for i,y in enumerate(a) if y))) for x in a if x))
def B(E):
    g={}
    for u,v in E:
        g.setdefault(u,set()).add(v)
        g.setdefault(v,set()).add(u)
    def r(v):
        a=g[v]
        return (len(a),tuple(sorted((len(g[x]),len(g[x]&a)) for x in a)))
    return sum(len(g[i]&g[j])**2 for i in g for j in g),tuple(sorted((r(x),tuple(sorted(r(y) for y in g[x]))) for x in g))
q=json.load(open('survey.json'))
for fun in A,B:
    for S in ['catalogue','targets']:
        f=defaultdict(list)
        for code in q[S]:
            f[fun(decode(code))].append(code)
        d=[v for v in f.values() if len(v)>1]
        print(fun,S,len(d),d[:6])
