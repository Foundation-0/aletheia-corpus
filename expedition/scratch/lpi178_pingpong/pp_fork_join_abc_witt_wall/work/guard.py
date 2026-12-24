from fractions import Fraction as F
def guard(i,l,r,n=64):
    a=10000+sum((30000*i**j)//((j+1)*n**j) for j in range(1,24))
    b=max(0,20000-(-(-(243*n+200*i)*n*10000//(1131*i*i))))
    c=400*(a+b)-(a+2*b)*(l+r)
    o=(a+2*b)*l*r
    return (F(c,4000000)*(1+F(o,400000000)+F(o**2,2*400000000**2))*n**2*10000//((i+1)**2),i,l,r)
for n in (48,64,80,96,128):
 for bins in [[0,25,50,100],[0,15,25,40,60,100],[0,10,20,30,50,100]]:
    print(n,min(guard(i,l,r,n) for i in range(n*29//100,n) for l,r in zip(bins,bins[1:])))
