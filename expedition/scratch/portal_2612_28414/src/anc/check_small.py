"""Exact endpoint comparisons for Section 9 (complementary pairs and short reflections)."""
from fractions import Fraction as q
if not __debug__: raise RuntimeError('Enable assertions.')
for r in map(q,['2','84/37','60/23','3']):
    T=2-r/2; W=max(2-2*r/3,q(5,6)-11*r/72,r/6); G=max(1-r/4,(7-r)/12)
    assert W>q(1,3) and 4*W>=1+T and G<=2*W-q(1,2) and T<=2*W
    P=T+1-3*W
    sparse=[q(2),2*W+P+T,2*W+(3*P+2*T+2*W)/3]
    assert T-q(1,2)<=G
    assert max(sparse)<=5*W
    for p in (5,7):
        U=2-r/p; A=2-U; B=3-r; h=T-U/2; u=(p-r)/(p-1)
        assert T-q(1,2)<=u
        estimates=[T+(p-2)*G,2*T+(p-4)*G]
        if p==5:
            estimates += [2*T+u,max(U,U+h)+u,q(2),T+q(4,3),U+T,
                          U+h+max((2*T+A)/3,(2*T+B-h)/3,B)]
        else:
            N=(6-r)/3;H=max(A,B); assert u<=5*N/6
            estimates += [4*T-q(1,4),3*T+u+W-q(1,2),3*T+q(1,2),
                          3*T+max(u,W,2*T-1),max(U,U+h)+max(N+A/3,5*N/6+2*T/3),
                          U+h+W+(6-r)/5+8*T/15,U+(5-r)/2+q(3,4)*max(2*H/3,(A+B+H)/4)]
        assert all(type(E)==q and E<=p*W for E in estimates)
        print('r',r,'p',p,'minimum slack',p*W-max(estimates))
