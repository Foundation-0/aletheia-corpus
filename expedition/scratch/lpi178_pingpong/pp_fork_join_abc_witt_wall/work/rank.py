from math import comb
def cert(p):
 def entry(i,j):
    a,t=divmod(i,p)
    if j<2*p:return (comb(j,t)*a**(j-t))%p if j>=t else 0
    e=j-2*p
    return sum(comb(e,t-h)*a**(e-(t-h))*((a-a**p)//p if h==0 else -comb(p,h)//p*a**(p-h)) for h in range(t+1) if t-h<=e)%p
 n=3*p
 rows=[[entry(i,j) for j in range(n)]+[int(j==i) for j in range(n)] for i in range(n)]
 for j in range(n-1):
    u=next(i for i in range(j,n) if rows[i][j])
    rows[j],rows[u]=rows[u],rows[j]
    rows[j]=[x*pow(rows[j][j],-1,p)%p for x in rows[j]]
    for i in range(n):
        if i!=j:rows[i]=[(x-y*rows[i][j])%p for x,y in zip(rows[i],rows[j])]
 return [a[n:] for a in rows[:-1]],[a[n-1] for a in rows[:-1]]
if __name__=='__main__':
 for p in [3,5,7]:
    d,c=cert(p)
    print(p,c)
