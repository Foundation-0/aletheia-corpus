from fractions import Fraction as F
def guard(i,l,r,n):
    a=sum((30000*i**j)//((j+1)*n**j) for j in range(1,24))
    b=max(0,20000-(-(-(243*n+200*i)*n*10000//(1131*i*i))))
    h=F(n*n*100,1131*i*i)
    a=10000+int(max(0,1-h*h-F(r,100)*h*(1-h)**2)*a)
    c=400*(a+b)-(a+2*b)*(l+r)
    o=(a+2*b)*l*r
    return (F(c,4000000)*(1+F(o,400000000)+F(o**2,2*400000000**2))*n**2*10000//((i+1)**2),i,l,r)
for n in [80,96,128,160,192,256]:
 for bins in [[0,10,20,30,50,100],[0,10,15,20,25,30,40,50,70,85,100]]:
    print(n,min(guard(i,l,r,n) for i in range(n*29//100,n) for l,r in zip(bins,bins[1:]) if l*n<(i+1)*100))
