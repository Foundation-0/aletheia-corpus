s=open('ex4.py').read()
a=s.index("def starviol(d):"); b=s.index("def bases(d):")
new='''@lru_cache(None)
def starviol(d):
    """no-singleton Maxwell-passing star violators"""
    out=set()
    for p in range(0,D(d+1)+1):
        g=0
        while D(g)<=p+g: g+=1
        for x in range(g,d+2):
            for rest in parts(d+1-x,min(d+1-x,p+x),2):
                r=(p+x,)+rest
                W=sum(max(0,D(n-p)-n) for n in r)
                need=sum(comb(n,2) for n in r)-D(p)
                for n1 in range(max(2,-(-need//(p+1))),W):
                    out.add(tuple(sorted((n1,)+r,reverse=True)))
    return frozenset(out)
'''
open('ex4.py','w').write(s[:a]+new+s[b:])
