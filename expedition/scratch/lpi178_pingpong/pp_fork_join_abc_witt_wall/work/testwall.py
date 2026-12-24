from fractions import Fraction as F
def test(n,s,bins):
    best=(100,)
    for i in range(n*29//100,n):
        z=F(i,n)
        B=max(0,2-(2+F(243,100)+2*(z-1))/(F(1131,100)*z*z))
        a=1+3*sum(z**(k-1)/k for k in range(2,s))
        for l,r in zip(bins,bins[1:]):
            l,r=F(l,100),F(r,100)
            C=a+B-(a/4+B/2)*(l+r)
            off=(a/4+B/2)*l*r
            val=C*(1+off+off**2/2+off**3/6)-F(743,100)*(z+F(1,n))**2
            best=min(best,(val,i,l,r))
    print(n,s,str(best[0]*1000//1),best[1:],flush=True)
for n in [32,48,64,96,128]:
 for s in [18,30]:
    for b in [[0,25,50,100],[0,15,25,40,60,100],[0,10,20,30,50,100]]:
        test(n,s,b)
