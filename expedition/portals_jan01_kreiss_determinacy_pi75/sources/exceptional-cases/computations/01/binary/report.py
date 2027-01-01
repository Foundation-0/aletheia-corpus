from binary import *
import json
def classes(i):
    L,orders,A,E,F,P=table(i)
    changes={}
    for h,pairs in P.items():
        G,_=components(L,F,pairs)
        orbit={tuple(sorted(F[a][0] for a in c)) for c in G.values() if len(c)>1}
        if orbit:
            H=bal([x*r for x,r in zip(h,[r for r in orders for i in range(r)])])
            assert H not in changes
            changes[H]=[[siglabel(*x) for x in C] for C in sorted(orbit)]
    print(i,len(A),len(F),len(P),len(changes))
    return dict(orders=orders,generic=[[siglabel(*x) for x in D] for D in F.values()],
            walls=[[list(h),changes[h]] for h in sorted(changes)])
with open('chambers.json','w') as f:
    json.dump({j:classes(j) for j in range(16,23)},f,separators=(',',':'))
