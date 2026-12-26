"""Exact main-term examples and supplementary checks. Run with Python 3.10+."""
from fractions import Fraction as Q
from math import ceil, isqrt, lcm
import sys
if not __debug__:raise RuntimeError("Enable assertions")

pairs=[(Q(79,280),Q(1,20)),(Q(921,3080),Q(3,56)),(Q(67,220),Q(3,55)),
       (Q(23,60),Q(1,12)),(Q(59,140),Q(1,10)),(Q(37,84),Q(3,28))]
ends=[Q(2,7),Q(3,10),Q(1,3),Q(2,5),Q(3,7),Q(1,2)]
def P(p,d):
    j=ceil((p-1)*d)
    return (j*d-Q(j*(j-1),2*(p-1)))/p
def scalar(d):
    m=1//d
    if m>=4:
        return max(Q(1,(m+1)*(m+2)),d-Q(1,m+1))
    for t,(D,B) in zip(ends,pairs):
        if d<=t:return B+max(0,d-D)
def weights(d):
    K=max(16,2*(1//d)+1)
    for p in range(2,K):
        if any(p%j==0 for j in range(2,isqrt(p)+1)):continue
        yield p,P(p,d)
        z=p*p
        while z<K:
            yield z,d/z
            z*=p
def law(c):
    if c<=0:raise ValueError('c must be positive')
    if c>=1:return 1,{c-Q(1,2):Q(1)}
    d=min(c,1-c)
    w=dict(weights(d));s=scalar(d);cdf=Q(0);freq={}
    for t in sorted({s}|{z for z in w.values() if z>s}):
        L=lcm(*(a for a,v in w.items() if v>t))
        if t==s:period=L
        freq[t+max(Q(0),c-Q(1,2))]=Q(1,L)-cdf
        cdf=Q(1,L)
    return period,freq
def verify():
    e=Q(1,4)
    for (D,B),f,k,j in zip(pairs,ends,[4,7,10,3,5,7],[7,10,3,5,7,2]):
        def length(q,x):return sum(max(0,min(x,Q(i,q))-Q(i,q+1)) for i in range(1,q+1))
        assert length(k,e)==B and length(j,D)==B and length(j,f)==B+f-D
        e=f
    assert [B-P(16,D) for D,B in pairs]==[Q(47,13440),Q(53,29568),Q(1,960),Q(1,480),Q(1,320),Q(13,6720)]
    assert [Q(1,(m+1)*(m+2))-P(16,Q(m+3,(m+1)*(m+2))) for m in [4,5,6]]==[0,Q(1,1680),Q(1,4480)]
    L,w=law(Q(3,10))
    assert L==420 and list(w.values())[::-1]==[Q(n,420) for n in (210,140,35,28,6,1)]
    assert list(w)[::-1]==[Q(3,20),Q(1,10),Q(3,40),Q(7,100),Q(13,210),Q(3,55)]
    assert law(Q(3,4))[0]==12
    # Remark "Shape of S" (rem:S-shape): the one-band pattern for m=3,2 gives the corners
    # (t_3,B_3)=(3/10,1/20), (t_2,B_2)=(5/12,1/12); staircases with 2 or 3 bands before d collect more.
    def length(q,x):return sum(max(0,min(x,Q(i,q))-Q(i,q+1)) for i in range(1,q+1))
    def nbands(q,x):return sum(1 for i in range(1,q+1) if Q(i,q+1)<x)
    one=lambda m,d:Q(1,(m+1)*(m+2))+max(0,d-Q(1,m+1)-Q(1,(m+1)*(m+2)))
    assert (Q(1,4)+Q(1,20),Q(1,20))==(Q(3,10),one(3,Q(1,4))) and (Q(1,3)+Q(1,12),Q(1,12))==(Q(5,12),one(2,Q(1,3)))
    for q,d,m in [(7,Q(2,7),3),(10,Q(3,10),3),(5,Q(2,5),2),(7,Q(3,7),2)]:
        assert length(q,d)>one(m,d) and nbands(q,d) in (2,3) and length(q,d)==scalar(d)
    assert pairs[0][0]<Q(3,10) and pairs[3][0]<Q(5,12) and max([4,7,10,3,5,7]+[7,10,3,5,7,2])==10
    print('Shape of S: one-band corners (3/10,1/20), (5/12,1/12) beaten by U_7, U_10 and U_5, U_7.')
    print('Staircase endpoints, finite cutoffs and periods 12 and 420 passed.')
if __name__=='__main__':
    if len(sys.argv)==1:verify()
    for raw in sys.argv[1:]:
        L,w=law(Q(raw))
        print('c',raw,'least period',L)
        for a,f in w.items():print('coefficient',a,'probability',f,'count',L*f)

