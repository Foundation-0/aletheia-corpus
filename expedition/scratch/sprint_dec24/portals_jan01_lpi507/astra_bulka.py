from fractions import Fraction as F
for p,R in [(2,8),(3,5),(5,3),(7,2),(11,2),(13,2)]:
    P,A,T=[p**j for j in range(R+1)],[0,F(1)],{}
    for n in range(2,P[-1]+1):
        A.append(sum((i//q)*A[i//q]*A[n-i] for i in range(1,n) for q in P if i%q==0)/(n-1))
        if n in P+[p+1,p+2]:
            u=[F(1)]
            for k in range(1,n): u.append(n*sum(u[k-q] for q in P if q<=k)/k)
            T[n]=u[-1]/n
    print(p,T[p+1]==A[p+1],T[p+2]-A[p+2],[(x.numerator*pow(x.denominator,-1,p))%p for r,n in enumerate(P) if r for x in (A[n]/p**((p-2)*r),T[n]/p**((p-2)*r+(p-1)*r*(r-1)//2))])
