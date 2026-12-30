import numpy as np
from itertools import product
import sys
def cartan(d):
    A=2*np.eye(d,dtype=np.int64)
    for i in range(1,d):
        j=i-1 if i<d-1 else 2
        A[i,j]=A[j,i]=-1
    return A
def orbit(A,e):
    todo=[e]
    seen={tuple(e)}
    for q in todo:
        for i,b in enumerate(q):
            if b>0:
                v=q-b*A[i]
                if tuple(v) not in seen:
                    seen.add(tuple(v));todo.append(v)
    return np.array(sorted({max(tuple(v),tuple(-v)) for v in todo}))
def grid(K,rsq):
    n=len(K)
    p=[0]*n
    def rec(i,r):
        if i==n:
            yield tuple(p)
        else:
            a=0
            v=2*sum(K[i,j]*p[j] for j in range(i))
            while a*(K[i,i]*a+v)<=r:
                p[i]=a
                yield from rec(i+1,r-a*(K[i,i]*a+v))
                a+=1
    return np.array(list(rec(0,rsq)))
if __name__=='__main__':
 for d in [6,7,8]:
    A=cartan(d)
    D=9-d
    K=np.rint(np.linalg.inv(A)*D).astype(int)
    print(d,K)
    for i in range(d):
        e=np.eye(d,dtype=np.int64)[i]
        if K[i,i]/D>14:continue
        R=orbit(A,e)
        print(i,len(R),K[i,i]/D)
    for r in [10,15,20,25,30]:
        print(r,len(grid(K,r*r*D)))
