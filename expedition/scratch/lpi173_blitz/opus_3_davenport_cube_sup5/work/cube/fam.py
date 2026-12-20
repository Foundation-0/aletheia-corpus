from math import gcd
def det3(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
def cof(v):
    v1,v2,v3,v4=v
    return (det3(v2,v3,v4), -det3(v1,v3,v4), det3(v1,v2,v4), -det3(v1,v2,v3))
def odd(m): return [(-m,-(m-2),-m),(-(m-1),m,m),(m,-m,m-1),(m,m,-m)]
def even(m): return [(-m,m-1,-(m-1)),(-(m-1),-m,m),(m,-(m-1),-m),(m,m,m)]
C=lambda m: 8*m**3+(2*m-1)**3
for name,f,ms in [('odd',odd,range(3,22,2)),('even',even,range(2,22,2))]:
    for m in ms:
        D=cof(f(m)); g=0
        for d in D: g=gcd(g,d)
        print(name,m,D,'g',g,'sum',sum(abs(d) for d in D)//g,'C-L',C(m)-sum(abs(d) for d in D)//g)
