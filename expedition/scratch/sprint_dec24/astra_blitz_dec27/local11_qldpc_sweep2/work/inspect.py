import json,sys,collections,math
def extract(slug,L):
    n=int(slug.split('-')[0])
    p=n//L
    H=json.load(open(slug+'.json'))
    w=len(H['X'][0])
    base=[]
    for rows in H.values():
        R={tuple(sorted(r)) for r in rows}
        while R:
            r=min(R)
            for k in range(p):
                R.remove(tuple(sorted(i//p*p+(i+k)%p for i in r)))
            base.append(r)
    if len(base)!=L-2 or not all(len(r)==w for r in base):raise ValueError("base")
    cols=[i//p for r in base for i in r]
    t=len(cols)
    eq=[]
    up={}
    def root(x):
        while x in up:x=up[x]
        return x
    for i,j in enumerate(cols):
        s,h=root(j),root(L+i//w)
        if s!=h:
            up[s]=h
            v=[0]*t
            v[i]=1
            eq.append(v)
    pairs=[]
    for i,r in enumerate(base[:len(base)//2]):
        for j,s in enumerate(base[len(base)//2:],len(base)//2):
            a=collections.defaultdict(list)
            for u,x in enumerate(r):
                for v,y in enumerate(s):
                    if x//p==y//p:a[(x-y)%p].append((i*w+u,j*w+v))
            for group in a.values():
                if len(group)!=2:print('multi',group)
                while group:
                    x,y=group.pop()
                    z,h=group.pop()
                    pairs.append((x,y,z,h))
                    v=[0]*t
                    v[x]+=1;v[y]-=1;v[z]-=1;v[h]+=1
                    eq.append(v)
    piv=[]
    for j in range(t):
        k=len(piv)
        h=next((i for i in range(k,len(eq)) if abs(eq[i][j])==1),None)
        if h==None: continue
        piv.append(j)
        eq[h],eq[k]=eq[k],eq[h]
        if eq[k][j]<0:eq[k]=[-a for a in eq[k]]
        for i,row in enumerate(eq):
            if i!=k and row[j]:
                eq[i]=[a-row[j]*b for a,b in zip(row,eq[k])]
    if any(any(v) for v in eq[len(piv):]):raise ValueError('nonunit')
    frees=[]
    for j in sorted(set(range(t))-set(piv)):
        v=[0]*t;v[j]=1
        for i,row in zip(piv,eq):v[i]=-row[j]
        frees.append(v)
    print(slug,p,L,w,len(frees),[max(collections.Counter(cols[i:i+w]).values()) for i in range(0,t,w)])
    with open(slug+'.txt','w') as f:
        print(L,w,len(frees),file=f)
        print(*cols,file=f)
        for v in frees:print(*v,file=f)
for name in ['160-44-10','168-46-10','184-50-10','192-52-10','208-56-10','232-62-12','240-64-12','248-66-12','256-68-12','264-70-12','280-74-12','288-76-12','296-78-12','112-32-8','104-30-8','128-40-8']:
 try:extract(name,8)
 except Exception as exc:print(name,'failed',exc)
