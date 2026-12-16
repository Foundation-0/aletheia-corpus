from itertools import combinations,product
for n in range(1,4):
 d={}
 for x,y in combinations(list(product('012',repeat=n))[1:],2):
    t=['0'*n,''.join(x),''.join(y)]
    a=tuple(sorted(sum(i!=j for i,j in zip(b,c)) for b,c in combinations(t,2)))
    ok=any(len(set(z))==3 for z in zip(*t))
    if a in d and d[a][0]!=ok:
        print(n,a,t,d[a]);break
    d[a]=(ok,t)
