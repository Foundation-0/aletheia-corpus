from math import comb
U=1<<100
K=300
def mul(a,b):
    x,y=a
    z,w=b
    return ((x*z-y*w)//U,(x*w+y*z)//U)
def div(a,b):
    x,y=a
    z,w=b
    return ((x*z+y*w)*U//(z*z+w*w),(y*z-x*w)*U//(z*z+w*w))
def expc(x,y):
    a=(x>>14,y>>14)
    r=U,0
    for j in range(15,0,-1):
        z,w=mul(a,r)
        r=U+z//j,w//j
    for _ in range(14):r=mul(r,r)
    return r
def log(n,d):
    return sum(2*U*(n-d)**k//(k*(n+d)**k) for k in range(1,81,2))
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def neg(a):return (-a[0],-a[1])
def inputs():
    c=(1<<K)
    for i in range(K):
        c-=comb(K,i)
        k=(i+1).bit_length()-1
        yield c*(-1)**i*U>>K,-k*log(2,1)-log(i+1,1<<k)
table=list(inputs())
def values(s):
    a=b=c=(0,0)
    for coef,t in table:
        x,y=mul(s,(t,0))
        u=mul((coef,0),expc(x,y))
        a=add(a,u)
        v=mul(u,(t,0))
        b=add(b,v)
        c=add(c,mul(v,(t,0)))
    return a, add(a,neg(mul(s,b))), neg(mul(s,c))
if __name__=="__main__":
    for i in range(1,80):
        s=(3*U//4,i*U)
        for step in range(10):
            a,f,d=values(s)
            h=div(f,d)
            if max(map(abs,h))<U//10**14:
                if U//2<s[0]<U:print(i,tuple(t*10**14//U for t in s),a[0]*1000//U,d[0]*1000//U,flush=True)
                break
            s=add(s,neg(h))
            if not -U<s[0]<2*U or not 0<s[1]<81*U:break
