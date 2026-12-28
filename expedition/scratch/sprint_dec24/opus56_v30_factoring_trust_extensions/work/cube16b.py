import sys,random,importlib.util
sys.argv=['x']
src=open('cube16.py').read().split("for nR,sig")[0]; exec(src)
random.seed(1)
for nR,sig,nX,rho in [(3,(0,2,1),2,(0,1)),(4,(0,1,3,2),2,(0,1)),(3,(0,2,1),3,(0,1,2))]:
    st=[(r,x) for r in range(nR) for x in range(nX)]
    pairs=[(a,b) for a in st for b in st if a!=b]
    best=(0,)
    for t in range(4000 if nR*nX<8 else 400):
        k=random.randint(2,6); steps=random.sample(pairs,k)
        p=model(nR,sig,nX,rho,steps)
        if len(p)>best[0] or (len(p)==best[0] and k<len(best[1])):
            best=(len(p),steps,[q for q in product([0,1],repeat=4) if tuple(map(bool,q)) not in p],{tuple(map(int,k)):v for k,v in p.items()})
    print(nR,sig,nX,rho,best)
