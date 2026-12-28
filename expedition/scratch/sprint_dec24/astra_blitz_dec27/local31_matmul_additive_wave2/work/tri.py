from proj import *
def evals(x):
 return sum((sum(((j>>i)&(j>>k)&(x>>p)&1)for p,(i,k)in enumerate(ij))%2)<<(j-1) for j in range(1,8))
def triples(P):
 return [(x,y,x^y)for x,y in it.combinations(sorted(P),2) if x^y>y and x^y in P]
A=[x for x in range(1,64)if evals(x).bit_count()==2]
P={red(prod(x,y)):(x,y)for x,y in it.product(A,repeat=2)}
T=[t for t in triples(P) if len(set(P[z][0] for z in t))==len(set(P[z][1] for z in t))==3]
print(len(P),len(T),Counter(Counter(a for t in T for a in t).values()))
def assay(d):
 a=coords(d)
 t=triples(set(a))
 u=set(x for r in t for x in r)
 n=len(echelon(u))
 ok=False
 if n==6:ok=any(len(echelon(r+s+v))==6 for r,s,v in it.combinations(t,3))
 return n,ok,len(u)
print(Counter(map(assay,readset())))
