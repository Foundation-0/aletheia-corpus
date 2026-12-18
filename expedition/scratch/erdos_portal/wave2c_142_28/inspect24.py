import ast,itertools
d=dict(ast.literal_eval(open("t0").read().split("[",1)[1].join(["[",""])))
def dot(a,b):return (a&b).bit_count()%2
for q in set(range(32))-set(d):
    B=[q^p for p,v in d.items() if not dot(q^p,v)]
    print(q,len(B),B,[(u,v) for u,v in itertools.combinations(range(1,32),2) if all(dot(x,u) or dot(x,v) for x in B)][:5])
