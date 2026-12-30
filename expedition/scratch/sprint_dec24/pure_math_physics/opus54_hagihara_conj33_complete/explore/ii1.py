import sys; sys.path.insert(0,'explore')
from eng import *
def mat_mul(A,B):
    return [[sum((A[i][l]*B[l][j] for l in range(len(B))), S({},A[0][0].T)) for j in range(len(B[0]))] for i in range(len(A))]
def run(q,T,alpha_start):
    k=var('k'); ki=var('k',-1)
    one=S({0:const(1)},T); zero=S({},T)
    be=seq('b',q,T); be1=seq('b',q,T,shift=1)
    al=seq('a',q,T,start=alpha_start); al1=seq('a',q,T,start=alpha_start,shift=1)
    def nu(al): return al*ki
    def mu(be,al): return (be*(-1)*pmul(ki,pmul(ki,ki)) + al*pmul(pmul(ki,ki),pmul(ki,ki)))
    Bv=be-al*ki; Bp=be*(-1)*ki+al*pmul(ki,ki)
    G=[[one,one,zero],[al*ki, one+Bv*ki, Bp*ki],[al, Bv, (one-lift(k,T))+Bp]]
    m0=mu(be,al); n0=nu(al); m1=mu(be1,al1); n1=nu(al1)
    R=[[one,zero,zero],[zero,one,-m0],[n0,zero,one]]
    Ri=[[one,zero,zero],[-(m1*n1),one,m1],[-n1,zero,one]]
    return mat_mul(Ri,mat_mul(G,R))
for name,q,st in (("Euler",1,2),("sqrt",2,1)):
    T=4*q+1
    M=run(q,T,st)
    print("=====",name)
    for i in range(3):
        for j in range(3):
            print(i,j,M[i][j])
