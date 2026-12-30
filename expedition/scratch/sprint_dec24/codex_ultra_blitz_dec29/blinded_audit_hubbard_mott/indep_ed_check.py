"""CPU bitstring audit. Run after indep_mott_verifier.py, which exports
two residual polynomials. No import from either verifier or submission.
"""
import gzip
import json
from fractions import Fraction as F
from itertools import product
from random import Random

BASE='[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hubbard_mott_blinded_r1/'
USET=[2,4,6,8,12]

def demand(ok,info):
    if not ok:
        raise ArithmeticError(info)

def states(n):
    return [i for i in range(4**n) if i.bit_count()==n]

def act(bits,ops):
    # Application order, mode numbers start at one. Positive creates.
    sign=1
    for op in ops:
        flag=1<<(abs(op)-1)
        if bool(bits&flag)==(op>0):
            return 0,0
        if (bits&(flag-1)).bit_count()&1:
            sign=-sign
        bits^=flag
    return bits,sign

def square(d):
    return [[0]*d for _ in range(d)]

def dense(n,t,u):
    edges=[(0,1)] if n==2 else [(0,1),(0,2),(1,3),(2,3)]*t
    basis=states(n)
    idx={x:k for k,x in enumerate(basis)}
    A=square(len(basis))
    D=[]
    for k,z in enumerate(basis):
        pairs=[((z>>(2*j))&1,(z>>(2*j+1))&1) for j in range(n)]
        D.append(sum(x*y for x,y in pairs))
        A[k][k]=u*D[-1]
        ph4=u*sum((2*x-1)*(2*y-1) for x,y in pairs)
        demand(4*A[k][k]-ph4==n*u,'PH mismatch')
        for x,y in edges:
            for a,b in [(x,y),(y,x)]:
                for s in [1,2]:
                    new,w=act(z,[-(2*a+s),2*b+s])
                    if w:
                        A[idx[new]][k]-=w
    demand(A==list(map(list,zip(*A))),'not Hermitian')
    return A,D

def characteristic(H,D,matrices=()):
    # Faddeev-LeVerrier recursion supplies both the determinant
    # and tr(D adj(zI-H)), with no diagonalization roundoff.
    n=len(H)
    sparse=[[(j,v) for j,v in enumerate(row) if v] for row in H]
    B=[[int(i==j) for j in range(n)] for i in range(n)]
    char=[1]
    doc=[]
    forms=[[] for A in matrices]
    for k in range(1,n+1):
        doc.append(sum(B[i][i]*m for i,m in enumerate(D)))
        for series,A in zip(forms,matrices):
            series.append(sum(B[j][i]*x for i,row in enumerate(A) for j,x in enumerate(row) if x))
        new=square(n)
        for i,links in enumerate(sparse):
            r=new[i]
            for j,m in links:
                part=B[j]
                for h,x in enumerate(part):
                    r[h]+=m*x
        c,rem=divmod(-sum(new[i][i] for i in range(n)),k)
        demand(rem==0,'nonintegral char')
        char.append(c)
        for i in range(n):
            new[i][i]+=c
        B=new
    demand(not any(map(any,B)),'Cayley-Hamilton')
    return char,doc,forms

def evaluate(p,x):
    v=0
    for c in p:
        v=v*x+c
    return v

def rempoly(p,f):
    p=p.copy()
    while len(p)>=len(f):
        q=p[0]
        for j,c in enumerate(f):
            p[j]-=q*c
        p.pop(0)
    return p

def polybox(p,l,h):
    a=b=0
    for v in p:
        terms=(l*a,l*b,h*a,h*b)
        a,b=min(terms)+v,max(terms)+v
    return a,b

def ground(n,t,u):
    H,D=dense(n,t,u)
    p,d,_=characteristic(H,D)
    f=[1,-u,-4] if n==2 else [1,-3*u,2*u*u-16*t*t,24*u*t*t]
    demand(not any(rempoly(p,f)),'missing ground factor')
    l,h=F(-32),F(0)
    demand(evaluate(f,l)*evaluate(f,h)<0,'bad starting interval')
    for _ in range(245):
        m=(l+h)/2
        if evaluate(f,m)*evaluate(f,l)>0:
            l=m
        else:
            h=m
    demand(evaluate(f,l)*evaluate(f,h)<0,'root not isolated')
    # Descartes: p(h-y), n even, has one sign change. Use an integer
    # rescaling to avoid large denominators in the shift.
    a,b=h.numerator,h.denominator
    coef=[1]
    power=1
    for c in p[1:]:
        power*=b
        coef=[a*x-y for x,y in zip(coef+[0],[0]+coef)]
        coef[0]+=c*power
    demand(coef[0]<0<min(coef[1:]),'not a simple ground level')
    dp=[c*(len(H)-k) for k,c in enumerate(p[:-1])]
    numer=polybox(rempoly(d,f),l,h)
    denom=polybox(rempoly(dp,f),l,h)
    demand(denom[0]*denom[1]>0,'singular projector')
    ratios=[x/y/n for x in numer for y in denom]
    demand(0<min(ratios)<=max(ratios)<F(1,2) and
           max(ratios)-min(ratios)<F(1,10**20),'projector accuracy')
    return (l/n,h/n),(min(ratios),max(ratios))

def textnum(box):
    a,b=[v*10**10//1 for v in box]
    demand(a==b,'decimal boundary')
    return ('-' if a<0 else '')+str(abs(a)//10**10)+'.'+str(abs(a)%10**10).zfill(10)

def lines():
    with open(BASE+'REPORT.md',encoding='utf8') as f:
        return ['']+f.read().splitlines()

def entries(r,k):
    return [x.strip() for x in r[k].strip('|').split('|')]

def finite():
    r=lines()
    for i,u in enumerate(USET):
        lower=F(r[19+i].split('`')[1])
        for j,(n,t) in enumerate(((2,1),(4,1),(4,2))):
            energy,doc=ground(n,t,u)
            row=entries(r,129+3*i+j)
            demand(int(row[0])==u and F(row[4])==F(u,4),'ED label')
            for pos,shift in ((2,0),(3,F(u,4))):
                x,y=map(F,row[pos][1:-1].split(', '))
                demand(x<energy[0]-shift<energy[1]-shift<y,('ED interval',u,j,pos))
            demand(energy[0]>lower or energy[1]<lower,'energy unresolved')
            comparisons=[]
            for k in range(85,94):
                fields=entries(r,k)
                if int(fields[0])==u:
                    v=int(fields[1])
                    lb=F(fields[3].strip('`'))
                    arr=[e+(v-u)*z-lb for e in energy for z in doc]
                    demand(min(arr)>0 or max(arr)<0,'offset unresolved')
                    comparisons.append(str(v)+('+' if min(arr)>0 else '-'))
            status=[]
            for base in (63,73):
                fields=entries(r,base+i)
                for ends in fields[2:4]:
                    a,b=(F(0),F(ends[5:])) if ends.startswith('D <=') else map(F,ends[1:-1].split(', '))
                    if a<=doc[0]<=doc[1]<=b:
                        status.append('in')
                    elif doc[1]<a:
                        status.append('below')
                    elif doc[0]>b:
                        status.append('above')
                    else:
                        raise ArithmeticError('unresolved D')
            print(u,('dimer','OBC','PBC')[j],textnum(energy),textnum(doc),
                  'energy',('+' if energy[0]>lower else '-'),'offset',','.join(comparisons),'D',','.join(status))
    print('ED intervals 30/30 OK, all energies and D rounded toward minus infinity')
    # Odd 21 x 21 counterexample to using the free infinite endpoint on all tori.
    x=F(22,7*42)
    y=x-x**3/6+x**5/120
    top=4*(y**2-1/y**2)/441
    demand(top<F('-1.6228')<F(r[24].split('`')[1]),'odd torus test')
    chord=(199*F(r[24].split('`')[1])+F(r[19].split('`')[1]))/200
    demand(top+F(1,400)<F('-1.6203')<chord,'internal point')
    print('L=21 free e < -1.6228, at U=1/100 e < -1.6203, strict violations')

# Exact matrix test. Embed the full 70-dimensional half-filled plaquette
# Hilbert space into a 10x10 torus with empty surroundings. Keep all virtual
# states, including particles outside the plaquette, until both legs act.
L=10
ACTIVE=[(0,0),(1,0),(0,1),(1,1)]
ALL=list(product(range(L),repeat=2))
SELF=ACTIVE+[c for c in ALL if c not in ACTIVE]
IDX={p:j for j,p in enumerate(SELF)}
VEC=states(4)
SIZE=len(VEC)

def point(g,x,y):
    if g>=4:
        x=-x
    for _ in range(g%4):
        x,y=-y,x
    return x,y

def site(c,x,y):
    return IDX[((c[0]+x)%L,(c[1]+y)%L)]

def transform(g,c):
    a,b=point(g,2*c[0]-1,2*c[1]-1)
    return ((a+1)//2%L,(b+1)//2%L)

def unitary(g):
    col=[]
    for z in VEC:
        targets=[2*IDX[transform(g,ACTIVE[i//2])]+1+i%2 for i in range(8) if z>>i&1]
        y,w=act(0,targets[::-1])
        col.append((VEC.index(y),w))
    return col

TRANS=[unitary(g) for g in range(8)]
def add_mat(A,B,m=1):
    for i,r in enumerate(B):
        for j,v in enumerate(r):
            A[i][j]+=m*v

def d4sum(A):
    res=square(SIZE)
    for perm in TRANS:
        for i,(x,s) in enumerate(perm):
            for j,(y,t) in enumerate(perm):
                res[x][y]+=s*t*A[i][j]
    return res

def sym(A):
    return [[A[i][j]+A[j][i] for j in range(SIZE)] for i in range(SIZE)]

def words(p):
    # E(p) on a ket, in right-to-left order.
    for spins in product((1,2),repeat=len(p)):
        ann=[-2*b-s for (a,b),s in zip(p,spins)]
        cre=[2*a+s for (a,b),s in zip(p,spins)]
        yield ann+cre[::-1]

def bare(sec,seed,c,g):
    def at(x,y):
        return site(c,*point(g,x,y))
    if sec==2:
        p=seed
    else:
        p,tail=seed
        end=at(*tail)
        if sec==0 and end>=4:
            return
    pairs=[(at(a,b),at(i,j)) for a,b,i,j in p]
    if sec==1:
        pairs=[(b,a) for a,b in pairs]
    if any(b>=4 for a,b in pairs):
        return
    if sec==2:
        (left,right),*mid=pairs
        for a,b in product((1,2),repeat=2):
            label=0 if a==b else a
            sign=-1 if a==b==2 else 1
            for w in words(mid):
                yield label,sign,[-2*right-b]+w+[2*left+a]
    else:
        for s in (1,2):
            for w in words(pairs):
                op=2*end+s
                yield s,1,([-op]+w if sec==0 else w+[op])

def responses(sec,seeds,c):
    out={}
    for i,seed in enumerate(seeds):
        for g in range(8):
            hits=[]
            for spin,coeff,ops in bare(sec,seed,c,g):
                for j,z in enumerate(VEC):
                    y,s=act(z,ops)
                    if s:
                        hits.append(((spin,y),j,s*coeff))
            if hits:
                out[i,g]=hits
    return out

def proj(tag,g,h):
    # Two real components for the planar representation, one otherwise.
    # h labels the pre-rotation of a column. Use g times its inverse.
    x,y=point(g,*point((-h)%4,1,0))
    a,b=point(g,*point((-h)%4,0,1))
    det=x*b-a*y
    if tag=='E':
        return (x,y)
    axis=1 if x else -1
    return ({'A1':1,'B1':axis,'A2':det,'B2':axis*det}[tag],)

def frame(block):
    cols=block['cols']
    low=[[int(n,16) for n in r] for r in block['L']]
    # Gram contraction with no symmetry shortcut for column pairs.
    M=[[sum(x*y for x,y in zip(a,b)) for a in low] for b in low]
    terms={}
    for j,(i,h) in enumerate(cols):
        for g in range(8):
            for part,f in enumerate(proj(block['irrep'],g,h)):
                if f:
                    terms.setdefault((i,g),[]).append((j,part,f))
    return M,terms

def add_products(sec,stuff,images,A):
    M,links=stuff
    by_out={}
    for key,hits in images.items():
        for idx,t,f in links.get(key,()):
            for out,j,z in hits:
                bag=by_out.setdefault((out,t),{})
                item=j,idx
                bag[item]=bag.get(item,0)+z*f
    for ((spin,y),t),bag in by_out.items():
        weight=2 if sec==2 and spin else 1
        terms=[(j,k,z) for (j,k),z in bag.items() if z]
        for i,k,x in terms:
            row=A[i]
            coeff=M[k]
            v=x*weight
            for j,h,z in terms:
                row[j]+=v*z*coeff[h]

def squares8(d):
    # The D4-averaged norm is 1/8 times the sum of component norms.
    # Reduce the sum over centers by the plaquette stabilizer.
    reps={min(transform(g,c) for g in range(8)) for c in ALL}
    total=square(SIZE)
    for sec,blocks in enumerate(d['sectors']):
        frames=list(map(frame,blocks))
        seeds=d['triplets' if sec==2 else 'orbits']
        for c in sorted(reps):
            A=square(SIZE)
            images=responses(sec,seeds,c)
            for frame_data in frames:
                add_products(sec,frame_data,images,A)
            stabilizer=sum(transform(g,c)==c for g in range(8))
            for i,r in enumerate(d4sum(A)):
                for j,x in enumerate(r):
                    demand(x%stabilizer==0,'orbit size')
                    total[i][j]+=x//stabilizer
    return total

def translate_pairs(raw,c):
    return [(site(c,x,y),site(c,z,t)) for x,y,z,t in raw]

def fits(raw):
    # A normal-ordered monomial needs every annihilation site occupied.
    _,_,x,y=raw[0]
    for a,b in ACTIVE:
        p=translate_pairs(raw,(a-x,b-y))
        if all(j<4 for i,j in p):
            yield p

def remainder16(u,v):
    with gzip.open('remainder_%d_%d.json.gz'%(u,v)) as f:
        terms=json.load(f)
    A=square(SIZE)
    if L==2:
        collected={}
        for p,coeff in terms:
            key=tuple(sorted(tuple(i%2 for i in e) for e in p))
            collected[key]=collected.get(key,0)+coeff
        terms=collected.items()
    for p,coeff in terms:
        if not p:
            for j in range(SIZE):
                A[j][j]+=L*L*coeff
        else:
            for q in fits(p):
                if max(i for i,j in q)>=4:
                    continue
                for w in words(q):
                    for j,z in enumerate(VEC):
                        y,s=act(z,w)
                        if s:
                            A[VEC.index(y)][j]+=s*coeff
    return sym(d4sum(A))

def ham_actions(u):
    res={}
    for k,z in enumerate(VEC):
        doublons=sum(z>>(2*i)&3==3 for i in range(4))
        res.setdefault(z,[]).append((k,u*doublons))
        for i,c in enumerate(ACTIVE):
            for dx,dy in [(0,-1),(0,1),(-1,0),(1,0)]:
                j=site(c,dx,dy)
                for s in (1,2):
                    y,f=act(z,[-2*i-s,2*j+s])
                    if f:
                        res.setdefault(y,[]).append((k,-f))
    return res

def comm16(d,u):
    # Use <H i | X j> - <X^* i | H j>, retaining hops off the tile.
    H=ham_actions(u)
    A=square(SIZE)
    for flat,tr,m in d['ward']:
        if tr!=[-2]*3:
            continue  # Pauli sums vanish identically for two spin values
        for reverse in (False,True):
            p=[]
            for k in range(0,len(flat),4):
                a,b,c,e=flat[k:k+4]
                p.append((c,e,a,b) if reverse else (a,b,c,e))
            for q in fits(p):
                for w in words(q):
                    for j,z in enumerate(VEC):
                        y,s=act(z,w)
                        if s:
                            for i,t in H.get(y,()):
                                if reverse:
                                    A[j][i]-=s*t*int(m)
                                else:
                                    A[i][j]+=s*t*int(m)
    return sym(d4sum(A))

def contract(u,t,mats):
    H,D=dense(4,t,u)
    char,_,series=characteristic(H,D,mats)
    f=[1,-3*u,2*u*u-16*t*t,24*u*t*t]
    demand(not any(rempoly(char,f)),'ground factor')
    return [rempoly(q,f) for q in series]

def compare(u,v):
    fname='u8' if u==v else 'docc_u4_v2'
    with gzip.open(BASE+'cert_'+fname+'.json.gz') as f:
        d=json.load(f)
    S=squares8(d)
    R=remainder16(u,v)
    C=comm16(d,u)
    t=2 if L==2 else 1
    H,_=dense(4,t,v)
    rhs=square(SIZE)
    add_mat(rhs,S,2)
    add_mat(rhs,R)
    add_mat(rhs,C)
    factor=16*int(d['scale'])
    demand(any(map(any,C))==(u!=v),'commutator coverage')
    demand(any(map(any,S)) and any(map(any,R)),'empty matrix')
    traces=contract(u,t,[S,R,C,H])
    defect=[2*a+b+c-factor*e for a,b,c,e in zip(*traces)]
    if t==2:
        demand(not any(traces[2]),'periodic commutator does not vanish')
        gap=rhs[0][0]-factor*H[0][0]
        demand(gap and any(defect),'expected folding defect')
        # A nonzero residue can still vanish at a particular cubic root.
        # Test that the defect is coprime to the spectral factor.
        left=[1,-3*u,2*u*u-64,96*u]
        right=defect
        while any(right):
            while right[0]==0:
                right=right[1:]
            right=[F(c,right[0]) for c in right]
            left,right=right,rempoly(left,right)
        demand(len(left)==1,'ground defect not proved')
        print('folded U,V',u,v,'entry (0,0) defect in units of 1/(16S)',gap,'ground commutator zero')
        return
    demand(not any(defect) and any(traces[0]) and any(traces[3]),'ground projection')
    for i in range(SIZE):
        for j in range(SIZE):
            demand(rhs[i][j]==factor*H[i][j],('identity',u,v,i,j,rhs[i][j]-factor*H[i][j]))
    rand=Random(81280+u)
    for _ in range(12):
        a=[rand.randint(-31,31) for _ in VEC]
        def form(B):
            return sum(x*y*B[i][j] for i,x in enumerate(a) for j,y in enumerate(a))
        demand(form(S)>0 and form(rhs)==factor*form(H),'random ket')
    print('U,V',u,v,'matrix OK',SIZE*SIZE,'entries, 12 random kets, nonzero commutator entries',sum(bool(x) for r in C for x in r),flush=True)

if __name__=='__main__':
    finite()
    compare(4,2)
    compare(8,8)
    # Deliberately identify sites modulo two. This preserves the spin
    # Pauli identities but changes contractions of different lattice modes.
    L=2
    ALL=ACTIVE
    compare(4,2)
    compare(8,8)
