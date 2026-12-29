# expand Lean's exported blocks with entry (r,c) = coefficient r-c, compare with the study's JSON and factor
import json
D='../../qldpc_break150/deliverable/'
P={}
for l in open('../work/params.txt'):
    c,q,v=l.split(); P[c,q]=int(v)
def same(c,d):       # Lean's proved numbers against the study's JSON
    for q in ('n','k','rank_X','rank_Z'):
        assert P[c,q]==d[q],(c,q,P[c,q],d[q])
    print(c,"Lean theorem values = study values:",[P[c,q] for q in ('n','k','rank_X','rank_Z')])
B={}
for l in open('../work/export.txt'):
    t,i,j,s=l.split(' ',3); B.setdefault(t,{})[int(i),int(j)]=json.loads(s)
def rows(b,m,n,L): 
    out=[]
    for i in range(m):
        for r in range(L):
            out.append(sorted(j*L+(r-s)%L for j in range(n) for s in b[i,j]))
    return out
doc=json.load(open(D+'codes/p127.json')); same('p127',doc)
for t,k in(('RX','H_X'),('RZ','H_Z')):
    ok=[sorted(x) for x in doc[k]]==rows(B[t],4,10,127); print(k,"127 match",ok); assert ok
for w in(6,8):
    p,layers=41,20; shifts=[pow(13,i,p) for i in range(layers)]; F=[]
    for i,a in enumerate(shifts):          # the study's product.py construction
        for j in range(p):
            row=[((i+1)%layers)*p+j]+[i*p+(j+v)%p for v in(-a,a)]
            if w==8: row.append(i*p+j)
            F.append(sorted(row))
    mine=rows(B[f'F{w}'],20,20,41); assert mine==F; print("factor",w,"match")
    # H_X, H_Z sample against the study's expanded files is done row by row on the header rows
    size=820; dual=[[] for _ in F]
    for i,row in enumerate(F):
        for j in row: dual[j].append(i)
    # Lean lpX (F, F^T): row (i,k): inl (j,k) for j in F[i]; inr (i,l) with F^T k l = F l k
    # study row (i,j): x*size+j for x in F[i]; size^2 + i*size + y for y in dual[j] -> identical index maps
    d=json.load(open(D+f'codes/w{w}.json')); N=size*size; same(f'w{w}',d)
    assert all(sorted(d['H_X'][i*size+k])==sorted([j*size+k for j in F[i]]+[N+i*size+l for l in dual[k]]) for i in range(size) for k in range(size))
    assert all(sorted(d['H_Z'][l*size+j])==sorted([j*size+k for k in F[l]]+[N+i*size+l for i in dual[j]]) for l in range(size) for j in range(size))
    print("expanded checks",w,"match", d['n'],d['k'],d['rank_X'],d['rank_Z']); del d
import runpy
runpy.run_path('../work/direct.py')['check'](P)
print("ok")
