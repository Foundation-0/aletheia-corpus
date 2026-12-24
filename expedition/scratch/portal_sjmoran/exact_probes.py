"""Small independent calculations. No network or third-party source execution."""
from fractions import Fraction as Q
from itertools import product, combinations
import json
def check(ok):
    if not ok:raise ValueError("identity mismatch")
def coulomb():
    # Rational Pythagorean parametrization sqrt(1+y^2)=(1+t^2)/(1-t^2).
    rows=[]
    for t in (Q(1,10),Q(1,5),Q(1,3)):
        y=2*t/(1-t*t); r=(1+t*t)/(1-t*t)
        q=2*y*(1-y)**2/r**3
        terms=[(1,y,r,1),(-1,y,r,1),(0,y-1,1-y,q)]
        w=[Q(charge)/dist**3 for _,_,dist,charge in terms]
        total=sum(w)
        for j in range(2):check(sum(v*pt[j] for v,pt in zip(w,terms))==0)
        H=[[sum(c*(3*p[i]*p[j]-(i==j)*p[2]**2)/p[2]**5 for p in terms for c in [p[3]]) for i in range(2)] for j in range(2)]
        sx=(1-y)/(1+y*y)
        check(H==[[total*(3*sx-1),0],[0,total*(2-3*sx)]])
        # Solve intercept via symmetric normal equations for arbitrary sample values.
        for vals in product(range(2), repeat=3):
            mean=sum(v*a for v,a in zip(w,vals))/total
            # At three noncollinear sites the affine fit is the interpolant.
            base=Q(vals[0]+vals[1],2)
            linear=base+y*(vals[2]-base)
            check(linear==mean)
        # Small perturbation of pole mass breaks the affine-reproduction test on linear y.
        check(sum(v*pt[1] for v,pt in zip(w,terms))+(y-1)*Q(1,100)/(1-y)**3!=0)
        rows.append(dict(y=str(y),q=str(q),hxx=str(H[0][0]),hyy=str(H[1][1]),w=str(total)))
    return rows
def bits():
    bad=badzero=0
    for a,b in product(range(64),repeat=2):
        dot=sum((2*(a>>i&1)-1)*(2*(b>>i&1)-1) for i in range(6))
        check(dot==6-2*(a^b).bit_count())
        bad+=dot!=6-2*((a^b)^1).bit_count()
    words=list(product((-1,0,1),repeat=4))
    for x,y in product(words,repeat=2):
        s=sum(a*b for a,b in zip(x,y))
        A,B,M=[sum(int(c)<<i for i,c in enumerate(z)) for z in ([a>0 for a in x],[b>0 for b in y],[a*b!=0 for a,b in zip(x,y)])]
        check(s==M.bit_count()-2*((A^B)&M).bit_count())
        badzero+=s!=4-2*(A^B).bit_count()
    return dict(binary_pairs=4096,bit_flip_detected=bad,ternary_pairs=6561,unmasked_errors=badzero)
def dp(x,edges,k):
    # TP counts directed upper-triangle positives once. Predicted mass counts the whole square.
    states={(0,0,0):Q(0)}
    for _ in range(k):
        nxt={}
        for (i,p,t),loss in states.items():
            for j in range(i+1,len(x)+1):
                v=x[i:j];key=(j,p+len(v)**2,t+sum(i<=a<b<j for a,b in edges))
                cost=loss+sum(z*z for z in v)-Q(sum(v)**2,len(v))
                if key not in nxt or cost<nxt[key]:nxt[key]=cost
        states=nxt
    V=sum(a*a for a in x)-Q(sum(x)**2,len(x))
    return max((Q(2*t,p+len(edges))+1-s/V)/2 for (j,p,t),s in states.items() if j==len(x))
def exhaustive(x,edges,k,square=True):
    best=Q(-1)
    for cuts in combinations(range(1,len(x)),k-1):
        b=[sum(i>=c for c in cuts) for i in range(len(x))]
        den=sum(b[i]==b[j] and (square or i<j) for i in range(len(x)) for j in range(len(x)))
        hit=sum(b[i]==b[j] for i,j in edges)
        err=sum((z-Q(sum(t for t,u in zip(x,b) if u==g),b.count(g)))**2 for z,g in zip(x,b))
        val=(Q(2*hit,den+len(edges))+1-err/sum((a-Q(sum(x),len(x)))**2 for a in x))/2
        best=max(val,best)
    return best
def partitions():
    x=[0,1,3,7,8,11]; pairs=list(combinations(range(6),2));changed=0;example=None
    for c in range(1,25):
        E=[e for i,e in enumerate(pairs) if ((c*7919)>>i)&1] or [pairs[0]]
        for k in [2,3,4]:
            val=dp(x,E,k);check(val==exhaustive(x,E,k))
            alt=exhaustive(x,E,k,False)
            if val!=alt:
                changed+=1
                if not example:example=dict(edges=E,k=k,full_square=str(val),unordered=str(alt))
    return dict(cases=72,changed=changed,example=example)
def signed():
    # One frozen row with two neighbor weights 1,2 and a fixed anchor.
    ties=cases=0
    for a,b,h in product([-1,1], repeat=3):
        for t in map(Q,['0','1/3','1/2','3/4','1']):
            z=t*(a+2*b)/3+(1-t)*h
            energy=lambda x:t*((x-a)**2+2*(x-b)**2)/3+(1-t)*(x-h)**2
            check((1 if z>=0 else -1)==(1 if energy(1)<=energy(-1) else -1))
            ties+=int(not z); cases+=1
    # Isolate paper/code ties on a regular graph and test the anchored two-cycle.
    h=(1,-1)
    def update(x,t,anchor,tie):
        fields=[t*x[1-i]+(1-t)*anchor[i] for i in range(2)]
        return tuple((1 if v>0 else -1 if v<0 else tie) for v in fields)
    check(update(h,Q(1,2),h,-1)==(-1,-1))
    check(update(h,Q(1,2),h,1)==(1,1))
    x=update(h,Q(3,4),h,1)
    check(x!=h and update(x,Q(3,4),h,1)==h)
    return dict(cases=cases,ties=ties,paper_tie=[-1,-1],code_tie=[1,1],cycle=[h,x,h])
if __name__=='__main__':
    print(json.dumps(dict(RK=coulomb(),B=bits(),N=partitions(),G=signed()),indent=2))
