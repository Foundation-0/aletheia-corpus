from math import gcd
def rank(a):
    a = [list(r) for r in a]
    h = 0
    for j in range(len(a[0])):
        i = next((i for i in range(h,len(a)) if a[i][j]), None)
        if i is None: continue
        a[h],a[i] = a[i],a[h]
        for k in range(h+1,len(a)):
            if not a[k][j]: continue
            row = [a[h][j]*x-a[k][j]*y for x,y in zip(a[k],a[h])]
            g = gcd(*row) or 1
            a[k] = [x//g for x in row]
        h += 1
    return h

def make(n):
    a,b = ([[0]*n for _ in range(n)] for _ in range(2))
    for i in range(n):
        t = i%4
        a[i][i] = b[i][i] = (1,1,-1,-1)[t]
        a[i][i-1],a[i][(i+1)%n] = (-1,-1,-1,1)[t],1
        b[i][i-1],b[i][(i+1)%n] = (-1,-1,1,1)[t],(1,1,-1,1)[t]
    return a,b
def mul(a,b):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def coeff(a,b):
    u,v = mul(a,b),mul(b,a)
    for i in range(len(a)):
        u[i][i] -= 1
        v[i][i] -= 1
    return u,v
def pencil(u,v,q):
    return [[x-q*y for x,y in zip(r,s)] for r,s in zip(u,v)]

if __name__ == '__main__':
    print('n  nullity(-2) nullity(+2) nullity(-2,A00=0)')
    for n in range(4,65):
        a,b = make(n)
        u,v = coeff(a,b)
        assert rank(u+v) == rank(list(zip(*u))+list(zip(*v))) == n
        nu = [n-rank(pencil(u,v,q)) for q in (-2,2)]
        assert nu == [1+int(n%8 in (0,2))]*2
        a[0][0] = 0
        p = n-rank(pencil(*coeff(a,b),-2))
        print(n,*nu,p)
