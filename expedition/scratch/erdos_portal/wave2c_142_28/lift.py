import ast,itertools
d=dict(ast.literal_eval(open("t0").read().split("[",1)[1].join(["[",""])))
def dot(a,b):return (a&b).bit_count()%2
def spans(ds):
 t={0}
 for x in ds:t|={y^x for y in t}
 return frozenset(t)
spaces={spans(v) for i in range(1,4) for v in itertools.combinations(range(1,32),i)}
holes=sorted(set(range(32))-set(d))
opts={}
for q in holes:
    B={q^p for p,v in d.items() if not dot(q^p,v)}
    opts[q]=[(sum(1<<holes.index(q^x) for x in w-{0} if (q^x) in holes),w) for w in spaces if not w&B]
    opts[q].sort(key=lambda x:-len(x[1]))
    opts[q]=list({a:(a,b) for a,b in reversed(opts[q])}.values())[::-1]
    print(q,len(opts[q]),len(opts[q][0][1]))
best=0
def walk(t,i,val):
 global best
 if val+sum(len(opts[q][0][1]) for q in holes[i:])<=best:return
 if i==len(holes):
    best=val
    print(best+384,[sorted(x[1]) for x in t]); return
 for x in opts[holes[i]]:
    if all(not (((x[0]>>j)&1) and ((w[0]>>i)&1)) for j,w in enumerate(t)):
       walk(t+[x],i+1,val+len(x[1]))
walk([],0,0)
