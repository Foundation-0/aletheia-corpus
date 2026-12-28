from twisted import *
def make(w,p,which,a):
 f=six if w==6 else eight
 q=([0,1,6] if w==6 else [4,16])[which]
 s,L,K,A,pi,X=list(twists(f,89 if w==6 else 193))[q]
 pp=89 if w==6 else 193
 for i,h in enumerate(L):
   b=min((max(min(x,pp-x) for x in [(z*t)%pp for z in h]),t) for t in range(1,pp))[1]
   L[i]=[(z*b+pp//2)%pp-pp//2 for z in h]
 A,pi=f(*a[:-2])
 B=[{} for _ in range(len(A)*2)]
 for h,(i,j) in enumerate(X):
    for t in range(2):
        B[2*i+t][2*j+(t^s[h])]=(A[i][j]+(-1)**t*(L[0][h]*a[-2]+L[1][h]*a[-1]))%p
 return B,[2*pi[j]+t for j in range(len(pi)) for t in range(2)]
def test(w,p,which,a,y):
 B,pi=make(w,p,which,a)
 basis={}
 def add(row):
    v=sum(1<<x for x in row)
    while v:
        b=v.bit_length()-1
        if b not in basis:basis[b]=v;return True
        v^=basis[b]
    return False
 Y=set(y)
 for row in B:
    for i in range(p):
        if sum((p*j+(x+i)%p in Y) for j,x in row.items())%2:print('odd',row,i);return
        add([p*pi[j]+(-x-i)%p for j,x in row.items()])
 print(len(pi)*p-2*len(basis),add(y),sorted(y))
 return True
if __name__=='__main__':
 a=[59,66,299,330,333,176,395,96]
 p=403
 y=[31*i for i in range(13)]+[6*p+(31*i+31-176-2*96)%p for i in range(13)]
 test(8,p,0,a,y)
