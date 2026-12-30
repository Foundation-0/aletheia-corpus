import sys, json, math,itertools
sys.path.insert(0,sys.argv[1])
import verify_door21_killing_cartan_collapse as v
n=int(sys.argv[2]);h={2:6,4:12,6:12,7:18,8:30}[n]
A={tuple(a):c for a,c in json.load(open(f'.work/{n}.json'))}
def big(M):
 for p in v.primes(h):
    while M and M%p==0:M//=p
 return M
d = 5 if n==6 else n
def target(t):
 if n>4:return abs(v.target(A,t,d))
 return v.fact(t)*sum(x*A.get(tuple(u-b for u,b in zip(t,a)),0) for a,x in A.items())
t=(h,)*n
x=target(t)
print(t,x,big(x),[p for p in v.primes(n*h) if p>h and x%p==0],len(A),flush=True)
k=1
m=x
while big(m)>1 and k<n:
 for i in range(1,h+1):
    for j in [h-i,h+i]:
        r=h*n-(n-k)*j
        if r%k or r//k<0:continue
        t=(j,)*(n-k)+(r//k,)*k
        x=target(t)
        if not x: continue
        m=math.gcd(m,x)
        print(t,x,big(m),flush=True)
        if big(m)==1:break
    if big(m)==1:break
 k+=1
print('end',m)
