import sys
def odd(b):
    s=0
    while b%2==0: b//=2; s+=1
    return b,s
def divs(o):
    return [d for d in range(3,o+1,2) if o%d==0]
def nbrs(b,N):
    o,s=odd(b)
    out=[]
    for d in divs(o):
        for a in (b-d,b+d):
            if 1<=a<=N: out.append(a)
    return out
def test(N,order,pick):
    used=set(); fails=0
    evens=[b for b in range(2,N+1,2) if odd(b)[0]>1]
    if order=='inc': ev=evens
    elif order=='dec': ev=evens[::-1]
    elif order=='s_desc': ev=sorted(evens,key=lambda b:(-odd(b)[1],b))
    elif order=='s_desc_dec': ev=sorted(evens,key=lambda b:(-odd(b)[1],-b))
    elif order=='deg': ev=sorted(evens,key=lambda b:(len(nbrs(b,N)),b))
    for b in ev:
        cand=[a for a in nbrs(b,N) if a not in used]
        if not cand: fails+=1; continue
        a = min(cand) if pick=='min' else max(cand) if pick=='max' else min(cand,key=lambda a:abs(a-b))
        used.add(a)
    return fails
for order in ['inc','dec','s_desc','s_desc_dec','deg']:
    for pick in ['min','max','close']:
        bad=[N for N in range(2,400) if test(N,order,pick)]
        print(order,pick,len(bad),bad[:8])
