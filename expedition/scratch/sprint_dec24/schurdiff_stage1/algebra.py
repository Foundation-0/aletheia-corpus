"""Exact local certificates and independent saved GPU pivot check."""
from fractions import Fraction as Q
from math import log, prod, comb
from inventory import check


def update(c,k,noise,scale=Q(1)):
    p = noise+scale**2*c[k][k]
    return p, [[x-scale**2*c[i][k]*c[k][j]/p for j,x in enumerate(row)] for i,row in enumerate(c)]


def d4():
    a,s,b = Q(3,5),Q(4,5),Q(5,13)
    rho = Q(25,144)
    base = [[2*a*a+s*s,a*a/5],[a*a/5,a*a+s*s]]
    conditional = [[s*s,Q(0)],[Q(0),s*s]]
    direct = (1+2*rho)*(1+rho)-(rho/5)**2
    paths = []
    for order in ((0,1),(1,0)):
        c,d = base,conditional
        factors = []
        for k in order:
            p,c = update(c,k,1-(b/a)**2,b/a)
            q,d = update(d,k,1-(b/a)**2,b/a)
            factors.append(p/q)
        check(factors[0]==1+(2-order[0])*rho and prod(factors)==direct,'D4 direction')
        paths.append(factors)
    stale = paths[0][0]*paths[1][0]
    check(direct==Q(32761,20736) and stale-direct==Q(25,20736),'D4 endpoint')
    return dict(paths=[[str(x) for x in row] for row in paths],ratio=str(direct),overshoot=str(stale-direct))


def d7():
    joint = [Q(1,2),Q(0),Q(0),Q(1,2)]
    indep = [Q(1,4)]*4
    for p in (joint,indep):
        check(sum(p)==1 and p[0]+p[1]==p[0]+p[2]==Q(1,2),'D7 marginal')
    tv = sum(abs(x-y) for x,y in zip(joint,indep))/2
    contrast = [p[0]-p[1]-p[2]+p[3] for p in (joint,indep)]
    check(tv==Q(1,2) and contrast==[1,0],'D7 dependence')
    return dict(tv=str(tv),contrast=list(map(int,contrast)))


def rational65():
    # Exact normalized 65-row Gram. Independent 2D precision inverse
    # checks every remaining pair at every prefix of a nine-site commit.
    u = [((1-t*t)/(1+t*t),2*t/(1+t*t)) for t in (Q(i-32,16) for i in range(65))]
    c = [[x*a+y*b for x,y in u] for a,b in u]
    lam = Q(1,10)
    p = [Q(100-i%11,101) for i in range(65)]
    chosen,denoms = [],[]
    a,b,d = Q(1),Q(0),Q(1)
    for _ in range(9):
        # Maximize exp(2*score), keeping exact ties leftmost.
        k = max((i for i in range(65) if i not in chosen),key=lambda i:p[i]**2*(lam+c[i][i]))
        chosen.append(k)
        pivot,c = update(c,k,lam)
        denoms.append(pivot)
        x,y = u[k]
        a,b,d = a+x*x/lam,b+x*y/lam,d+y*y/lam
        det = a*d-b*b
        check(prod(denoms)==lam**len(chosen)*det,'Gram determinant')
        for i,(x,y) in enumerate(u):
            f,g = (x*d-y*b)/det,(y*a-x*b)/det
            check(all(c[i][j]==f*r+g*s for j,(r,s) in enumerate(u)),'Woodbury inverse')
    return dict(indices=chosen,pivots=list(map(str,denoms)))


def fixture(f):
    c,lp = f['gram'],f['logp']
    check(len(c)==len(lp)==65 and all(len(row)==65 for row in c),'Gram shape')
    check(all(abs(c[i][i]-1)<2e-6 and lp[i]<=0 for i in range(65)),'unit features')
    check(all(abs(c[i][j]-c[j][i])<1e-6 for i in range(65) for j in range(65)),'symmetry')
    check(len(f['indices'])==len(f['diag'])==9,'quota')
    picks = []
    for k,diag in zip(f['indices'],f['diag']):
        check(len(diag)==65 and all(abs(d-c[i][i])<2e-5 for i,d in enumerate(diag)),'GPU diagonal')
        best = max((i for i in range(65) if i not in picks),key=lambda i:lp[i]+.5*log(.1+c[i][i]))
        check(k==best,'GPU pivot')
        picks.append(k)
        _,c = update(c,k,.1,1.)
    spaced = []
    for gap in range(8,0,-1):
        for i in sorted(range(65),key=lambda i:-lp[i]):
            if len(spaced)<9 and all(abs(i-j)>=gap for j in spaced):
                spaced.append(i)
    check(spaced==f['pact'],'PACT spacing')


def tail(w,n):
    check(0<=w<=n,'sign counts')
    return Q(sum(comb(n,i) for i in range(w,n+1)),2**n)


def holm(p):
    out,prev = [None]*len(p),Q(0)
    for j,i in enumerate(sorted(range(len(p)),key=p.__getitem__)):
        prev = min(Q(1),max(prev,(len(p)-j)*p[i]))
        out[i] = prev
    return out


def stats_checks():
    check(tail(0,0)==1 and tail(3,4)==Q(5,16) and tail(8,8)==Q(1,256),'tail oracle')
    check(6*tail(152,256)<Q(1,100)<=6*tail(151,256),'Holm boundary')
    check(holm([Q(1,500),Q(1,1000)]+[Q(1)]*4)==[Q(1,100),Q(3,500)]+[1]*4,'Holm exact')
    check(holm([Q(1,1000)]*2+[1]*4)==[Q(3,500)]*2+[1]*4,'Holm monotone')
