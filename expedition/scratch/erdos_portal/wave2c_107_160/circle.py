from itertools import combinations
from math import comb
from collections import Counter

def circle(s):
    T=[sum(comb(s-1,i) for i in range(h)) for h in range(s+1)]
    for r in range(3,s+1):
        options=[]
        for i in range(r):
            opts=[]
            for turn in range(r-1):
                side={(i+t)%r for t in range(1,turn+1)}
                for x in (range(2,s-1) if turn else [1]):
                    for y in range(2 if turn else 1,s-x+1 if turn else s-r+2):
                        value=comb(x+y-2,x-1) if turn else T[y]
                        score=[0]*(1<<r)
                        for m in range(1<<r):
                            if not m&(1<<i):continue
                            other={k for k in range(r) if k!=i and m&(1<<k)}
                            score[m]=max(x if other<=side else 1, y if not side&other else 1)-1
                        if all(m.bit_count()+score[m]<=s for m in range(1<<r)):
                            opts.append((value,score,turn,x,y))
            options.append(sorted(opts,reverse=True))
        hist=Counter()
        top=options[0][0][0]
        def back(i,slack,mass,trace):
            hist[i]+=1
            if i==r:
                print('FAIL',s,r,mass,trace)
                raise SystemExit
            for v,vec,k,x,y in options[i]:
                if mass+v+(r-i-1)*top<=2**(s-1):break
                if all(a<=b for a,b in zip(vec,slack)):
                    back(i+1,[b-a for a,b in zip(vec,slack)],mass+v,trace+[(k,x,y)])
        back(0,[s-m.bit_count() for m in range(1<<r)],0,[])
        print(s,r,top,len(options[0]),hist,flush=True)
for s in range(4,10):circle(s)
