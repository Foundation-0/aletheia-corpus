solutions={}
import numpy as np,itertools as it
H=np.loadtxt('E7',dtype=np.int64)
p=np.tile([0,1,0,0,1,0,1],3)
for row in np.unique(np.loadtxt('final.rows',dtype=np.int64),axis=0):
 I=np.flatnonzero(row)
 x=row[I]
 Y=np.array(list(it.product(*[range(int(v)+1)for v in x])),dtype=np.int64)
 Y=Y[1:-1]
 Y=Y[Y@p[I]%2==0]
 A=np.unique(H[:,I],axis=0)
 v=A@x
 print('x',x,'min',min(v),len(A),len(Y))
 A=A[v.argsort()]
 for k in range(0,len(A),50):
    B=A[k:k+50].T
    t=Y@B
    Y=Y[((t>=0)&(t<=x@B)).all(1)]
    if not len(Y):break
 print(len(Y),'split',Y[:2])
 assert min(v)>0 and row@p%2==0
 solutions[tuple(row)]=set(map(tuple,Y))
from collections import Counter
assert H.shape==(396120,21)
i=np.eye(7,dtype=np.int64)
a,b,c,d,e,f,g=i
t=np.concatenate
rows=[
  (3*e+g, 3*a+e, 2, 4, t([e,e,a]), (2,41)),
  (15*b+e, 5*a+5*e, 1, 28, t([3*b+e,2*a+e,2*a+e]), (3,4)),
  (3*b+3*g, 2*a+d, 6, 0, None, None),
  (3*b+3*e, 5*a+d, 1, 4, t([b+e,d,2*a]), (1,32))
]
found=Counter(map(tuple,np.loadtxt('final.rows',dtype=np.int64)))
assert len(found)==4
for j,(q,m,copies,count,y,zeros) in enumerate(rows,1):
    x=t([q,m,m])
    assert found[tuple(x)]==copies and len(solutions[tuple(x)])==count
    if y is not None:
        assert np.all((0<=y)&(y<=x)) and tuple(y[x>0]) in solutions[tuple(x)]
        assert tuple(int(np.sum(H@u==0)) for u in (y,x-y))==zeros
    print('row',j,'occurrences',copies,'proper summands',count,'regular equalities',zeros)
C=2*i
for j,k in [(0,2),(1,3),(2,3),(3,4),(4,5),(5,6)]: C[j,k]=C[k,j]=-1
orbit=[g];seen={tuple(g)}
for v in orbit:
    for j in range(7):
        u=v-v[j]*C[j]
        if tuple(u) not in seen:seen.add(tuple(u));orbit.append(u)
assert len(seen)==56
steps=[g,e-d,g,d-a-e,b-a,a+e-d,b-a,b+g-e]
def check(U):
    assert all(tuple(v) in seen for v in U)
check(steps)
P=np.array([a*0]+steps).cumsum(axis=0)
q,m=rows[2][:2]
assert min((P+m).ravel())>=0 and np.array_equal(P[-1]+m,q)
R=i.copy()
for j in list(range(7))*9:
    P-=np.minimum.accumulate(P[:,j])[:,None]*C[j]
    R-=R[:,j,None]*C[j]
    check(np.diff(P,axis=0))
assert np.array_equal(R,-i)
assert np.array_equal(P[1:],np.array([g,a,a+g,2*a,2*a+g,2*a+f,2*a+e,2*a+d]))
print('all 63 reflections, minuscule steps, dominance and all 8 vertices verified')
