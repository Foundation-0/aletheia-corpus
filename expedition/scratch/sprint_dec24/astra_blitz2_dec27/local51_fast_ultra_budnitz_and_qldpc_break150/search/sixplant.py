from check import *
def planted(which,p):
 terms=[make(6,p,which,[int(i==j) for i in range(6)])[0] for j in range(6)]
 b=[[i for i,r in enumerate(terms[0]) if j in r] for j in range(36)]
 best=10000
 for J in itertools.combinations(range(18),5):
  h=Counter(i//2 for j in J for i in b[2*j])
  if any(x!=2 for x in h.values()):continue
  for Q in itertools.product(range(2),repeat=4):
    js=[2*j+t for j,t in zip(J,(0,)+Q)]
    C=defaultdict(list)
    for j in js:
        for i in b[j]:C[i].append(j)
    if any(len(x)!=2 for x in C.values()):continue
    rows=[]
    out={js[0]:[0]*6}
    B=[js[0]]
    while B:
        j=B.pop()
        for i in b[j]:
            l=sum(C[i])-j
            x=[(out[j][k]+r[i][l]-r[i][j])%p for k,r in enumerate(terms)]
            if l in out:rows.append(dict(enumerate([(a-b)%p for a,b in zip(x,out[l])])))
            else:out[l]=x; B.append(l)
    if len(out)<5: continue
    K=list(ker(rows,6,p))
    print(which,js,len(K),K)
    yield js,K,out
if __name__=='__main__':
 for i in range(3):list(planted(i,37))
