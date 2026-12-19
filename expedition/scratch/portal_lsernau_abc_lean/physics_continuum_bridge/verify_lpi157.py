"""Exact finite witnesses for LPI-157. Run with python3 -I -B verify_lpi157.py."""
from fractions import Fraction as Q
from itertools import accumulate, combinations, product
from math import prod

def check(condition, label):
    if not condition:
        raise ValueError(label)

def transpose(a):
    return list(map(list, zip(*a, strict=True)))

def mul(a, b):
    return [[sum(x*y for x,y in zip(row,col,strict=True)) for col in transpose(b)] for row in a]

def det(a):
    if not a:
        return Q(1)
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in a[1:]]) for j,x in enumerate(a[0]))

def network(resistances):
    n = len(resistances)
    l = [[Q(0)]*(n+1) for _ in range(n+1)]
    for i,r in enumerate(resistances):
        check(r > 0, 'nonpositive resistance')
        for a,b in product((i,i+1),repeat=2):
            l[a][b] += (1 if a == b else -1)/r
    return l

def kron(l, keep):
    # Eliminate one interior node at a time from the ungrounded matrix.
    for k in reversed(range(len(l))):
        if k in keep:
            continue
        check(l[k][k] > 0, 'nonpositive pivot')
        rest = [i for i in range(len(l)) if i != k]
        l = [[l[i][j]-l[i][k]*l[k][j]/l[k][k] for j in rest] for i in rest]
    return l

def gram(t):
    return [[min(x,y) for y in t] for x in t]

def chain(d, repo=None):
    t = list(accumulate(d))
    n = len(d)
    g = gram(t)
    diff = [[Q((i==j)-(i==j+1)) for j in range(n)] for i in range(n)]
    b = mul(transpose(diff),[[x/r for x in row] for row,r in zip(diff,d)])
    eye = [[Q(i==j) for j in range(n)] for i in range(n)]
    check(mul(g,b)==mul(b,g)==eye and det(g)==prod(d), 'inverse/determinant')
    l = network(d)
    if repo:
        edges = [((i,i+1),1/r) for i,r in enumerate(d)]
        check(repo['laplacian'](n+1,edges)==l and repo['inverse'](g)==b,'continuum mismatch')
    check([r[1:] for r in l[1:]]==b and all(sum(r)==0 for r in l), 'ground')
    for size in range(1,n+1):
        for taps in combinations(range(1,n+1),size):
            k = kron(l,(0,)+taps)
            u = [t[i-1] for i in taps]
            kb = [r[1:] for r in k[1:]]
            check(mul(kb,gram(u))==[r[:size] for r in eye[:size]],'tap reduction')
            if taps==(n,):
                check(k==[[1/t[-1],-1/t[-1]],[-1/t[-1],1/t[-1]]],'endpoints')
    return g,b

def augmented(g,v,h):
    return [r+[x] for r,x in zip(g,v)]+[v+[h]]

def seam1(repo):
    ds = (Q(1,2),Q(2,3),Q(3,2))
    cases = [d for n in range(1,5) for d in product(ds,repeat=n)]
    for d in cases:
        chain(d,repo)
    g,b = chain(ds,repo)
    v = [Q(1),Q(2),Q(5)]
    e = mul(mul([v],b),transpose([v]))[0][0]
    check(e==sum(x*x/r for x,r in zip([1,1,3],ds))==Q(19,2),'energy')
    for h in (e-1,e,e+1):
        check(det(augmented(g,v,h))==prod(ds)*(h-e),'Schur slack')
    check(det(gram([Q(1),Q(1)]))==0,'singular clock')
    print('1 chains',len(cases),'tap sets',sum(2**len(d)-1 for d in cases),
          'E',e,'augmented dets',[str(det(augmented(g,v,e+j))) for j in (-1,0,1)])

def seam2():
    # Spectrum of A^(-1/2) B A^(-1/2) for A=diag(4,1), B=[[40,12],[12,10]].
    c = [[Q(10),Q(6)],[Q(6),Q(10)]]
    check(c[0][0]+c[1][1]==4+16 and det(c)==4*16,'relative spectrum')
    logs = (Q(2),Q(4))
    mean = sum(logs)/2
    check(sum(x*x for x in logs)==20 and sum((x-mean)**2 for x in logs)==2
          and 2*mean**2==18,'affine split in log(2)^2 units')
    # Bures trace square root in dimension two squared, for determinants 4,4.
    p,q,z = ([[Q(4),0],[0,Q(1)]],[[Q(1),0],[0,Q(4)]],[[Q(5,2),Q(3,2)],[Q(3,2),Q(5,2)]])
    for x in (p,q):
        xz = mul(x,z)
        check(det(xz)==16 and 4*(xz[0][0]+xz[1][1]+8)==82>9**2,'Bures CN')
    check((Q(3,2)-1)**2+(Q(3,2)-2)**2==Q(1,2),'Bures midpoint')
    for r in (7,8,9):
        v = Q(1,2*r)
        h = [[6*r,-1,-1],[-1,Q(1,8)+v,v],[-1,v,v-Q(1,4*r)]]
        check(det(h)==Q(r-8,16*r),'AeST inertia')
    print('2 affine 20 = 2 + 18, Bures sqrt(82) > 9, AeST det signs - 0 +')

def seam3():
    g = [[Q(1 if i==j else -1) for i in range(3)] for j in range(3)]
    check(sum(map(sum,g))==-3 and det(g)==-4,'tripod')
    cm = []
    for arms,power in (([0,Q(1),Q(1,2),Q(1,3)],1),([0,1,1,1],2)):
        d2 = [[Q(0 if i==j else (x+y)**power) for i,x in enumerate(arms)] for j,y in enumerate(arms)]
        cm.append(det([[0,1,1,1,1]]+[[1]+r for r in d2]))
    check(cm==[Q(4,3),-32],'star conventions')
    print('3 tripod -3 det -4, Cayley-Menger',*cm)

def seam4():
    levels = []
    for p in (2,3,1801):
        a = p**128
        beta_over_log2 = Q(1,512*a)
        check(beta_over_log2*256*a==Q(1,2),'tilt')
        levels.append(beta_over_log2*p)
    budget = 20*263*211815584*25*160*1800*129
    check(levels[0]>levels[1]>levels[2] and 2**69<budget<2**70,'budget')
    check(8105-2*5888+4000-70-256==3,'surplus')
    print('4 half tilt, first levels vary, budget',budget)

def triple(sets, value):
    return sum((-1)**(k+1)*value(set().union(*group)) for k in (1,2,3)
               for group in combinations(sets,k))

def span(s):
    return max(s)-min(s)

def seam5():
    intervals = [(i,j) for i in range(5) for j in range(i,5)]
    for sets in product(intervals,repeat=3):
        check(triple(sets,span)==min(j for i,j in sets)-max(i for i,j in sets),'signed overlap')
    vals = []
    for h in (1,2,3):
        sets = [{(x,0),(x,h)} for x in (0,1,2)]
        vals.append(triple(sets,lambda s:sum(span(t) for t in zip(*s))))
    check(vals==[-1,0,1],'parallel segments')
    for a,b,c in ((3,4,5),(5,12,13),(7,24,25)):
        p = [(0,0),(a,0),(0,b)]
        check(a*a+b*b==c*c,'side lengths')
        edges = [(a,0),(-a,b),(0,-b)]
        zonotope = {(sum(x for x,y in group),sum(y for x,y in group))
                    for k in range(4) for group in combinations(edges,k)}
        check(zonotope=={(x-u,y-v) for (x,y),(u,v) in product(p,repeat=2)},'difference body')
    print('5 interval triples',len(intervals)**3,'disjoint segment I3',*vals)

def seam6():
    t = Q(3,4)
    check(2*t/(1+t*t)==Q(24,25) and (1-t*t)/(1+t*t)==Q(7,25),'spin')
    # Compare coefficients from highest to lowest.
    check([1,3-3,1-9,3]==[1,0,-2*2**2,2**2*t],'Kerr cubic')
    check(4-3*2+2*1==0 and 8-Q(2*(3+4),5)**2==Q(4,25),'resonance/Pell')
    for n in range(1,129):
        sigma = lambda k: (1-Q(-1,2)**k)/(3*2**k)
        x,y = 2**n*sigma(n),2**(n+1)*sigma(n+1)
        check(2*y+x==2*(-2)**n*(y-x)==1,'Sabra fluxes')
        check(3*sigma(n).numerator==2**n-(-1)**n and sigma(n).denominator==4**n,'Sabra reduction')
        u = Q(1,2**n)
        check((2*u/(1+u*u)).denominator==2**(2*n)+1,'spin denominator')
    print('6 Kerr factor, resonance, Pell, 128 Sabra and spin identities')

if __name__=='__main__':
    import sys
    from runpy import run_path
    # Optional trusted copy of continuum's Thomson study verifier.
    seam1(run_path(sys.argv[1]) if len(sys.argv)>1 else None)
    for test in (seam2,seam3,seam4,seam5,seam6):
        test()
