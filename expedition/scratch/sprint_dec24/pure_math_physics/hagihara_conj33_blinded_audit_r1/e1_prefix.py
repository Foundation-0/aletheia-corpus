"""Optional exact E1 extension. All three consecutive g-values share one positive denominator."""
import json

out = []
for u,v,w in [(1,1,1),(1,0,0),(0,1,0),(0,0,1),(1,2,3),(3,-1,2)]:
    a,b,c = u,3*v,9*w
    def sign(x):
        return (x>0)-(x<0)
    changes = [i for i,left,right in [(1,a,b),(2,b,c)] if sign(left)!=sign(right)]
    for n in range(5998):
        den = (n+1)*(2*n+1)
        d = 3*den*c+3*(2-n)*(2*n+1)*b+(2*n-53)*(n+1)*a
        if sign(d)!=sign(c):
            changes.append(n+3)
        a,b,c = den*b,den*c,d
    out.append(dict(init=[u,v,w],last_index=6000,count=len(changes),
                    last_changes=changes[-10:],last_gaps=[y-x for x,y in zip(changes[-10:],changes[-9:])]))
print(json.dumps(out,indent=2))
