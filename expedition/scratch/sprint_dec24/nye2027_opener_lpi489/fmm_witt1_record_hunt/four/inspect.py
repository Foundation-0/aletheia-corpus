import json,collections
b=set(tuple(map(int,l.split())) for l in open("seed47.txt"))
d=collections.defaultdict(set)
for l in open("vertices.jsonl"):
 v=json.loads(l)
 d[v['component']]|=b-set(map(tuple,v['terms_bitmasks']))
with open('active.txt','w') as f:
 for c,u in d.items():
    i=[list(sorted(b)).index(t) for t in sorted(u)]
    print(c,len(i),*i,file=f)
print(collections.Counter(map(len,d.values())))
d=collections.defaultdict(set)
for l in open("vertices.jsonl"):
 v=json.loads(l)
 d[v['component']]|=set(map(tuple,v['terms_bitmasks']))
for c,u in d.items():
 if len(u)>70: print(c,len(u), [len({t[k] for t in u}) for k in range(3)])
