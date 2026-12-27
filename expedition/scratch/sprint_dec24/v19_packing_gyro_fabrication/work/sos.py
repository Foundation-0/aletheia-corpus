# exact bounds w_i x_i^2 + squares = form, with w_i = 1/(G^-1)_ii, by eliminating the other coordinates
from fractions import Fraction as F
import itertools, math
def sos(G, i):
    n=len(G); order=[k for k in range(n) if k!=i]+[i]
    A=[[F(G[a][b]) for b in range(n)] for a in range(n)]
    sq=[]
    for k in order[:-1]:
        d=A[k][k]; row=[A[k][j]/d for j in range(n)]
        sq.append((d,row))
        for a in range(n):
            for b in range(n):
                A[a][b]-=d*row[a]*row[b]
    return A[i][i], sq
def shortest(G,m):
    n=len(G); W=[];S=[]
    for i in range(n):
        w,s=sos(G,i); W.append(w);S.append(s)
    r=max(math.isqrt(int(m/w)) for w in W)
    while any(m>=w*(r+1)**2 for w in W): r+=1
    vs=[v for v in itertools.product(range(-r,r+1),repeat=n) if sum(G[a][b]*v[a]*v[b] for a in range(n) for b in range(n))==m]
    return W,S,r,vs
L={'z2':([[1,0],[0,1]],1),'a2':([[2,1],[1,2]],2),'z3':([[1,0,0],[0,1,0],[0,0,1]],1),'fcc':([[2,1,1],[1,2,1],[1,1,2]],2),
'bcc':([[3,-1,-1],[-1,3,-1],[-1,-1,3]],3),'prism':([[2,1,0],[1,2,0],[0,0,2]],2),'loose':([[20,9,9],[9,20,9],[9,9,20]],20),
'z4':([[int(a==b) for b in range(4)] for a in range(4)],1),'d4':([[2,-1,0,0],[-1,2,-1,-1],[0,-1,2,0],[0,-1,0,2]],2)}
if __name__=='__main__':
    def q(x): return str(x) if x.denominator==1 and x>=0 else '(%s)'%x if x.denominator==1 else '(%d/%d)'%(x.numerator,x.denominator)
    out=[]
    for k,(G,m) in L.items():
        W,S,r,vs=shortest(G,m); n=len(G)
        sq='['+',\n    '.join('['+', '.join('(%s, [%s])'%(q(d),', '.join(map(q,row))) for d,row in s)+']' for s in S)+']'
        lst='['+', '.join('['+', '.join(map(str,v))+']' for v in vs)+']'
        out.append((k,n,m,r,'['+', '.join(map(q,W))+']',sq,lst,len(vs)))
    txt=''
    for k,n,m,r,W,sq,lst,c in out:
        txt+=f'def {k}Vectors : List (List Int) :=\n  {lst}\n\ntheorem {k}_shortest : Shortest {k} {m} {k}Vectors :=\n  shortest_of_box (b := mkBounds {n} {r} {W}\n    {sq}) (by decide) (by decide)\n    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n\n'
        print(k,r,c)
    open('lat_named.txt','w').write(txt)
