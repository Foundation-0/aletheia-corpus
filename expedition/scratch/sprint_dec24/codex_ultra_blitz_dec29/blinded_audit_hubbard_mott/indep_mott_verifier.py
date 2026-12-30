"""Read the blinded data only. All decimals below are text for exact comparison.
Run with python3 -I -B indep_mott_verifier.py (edit ROOT if relocated).
"""
import gzip
import json
from fractions import Fraction as Q
from math import isqrt

ROOT = '[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hubbard_mott_blinded_r1/'
US = (2,4,6,8,12)
OFF = ((2,5),(4,2),(4,8),(6,4),(6,12),(8,6),(8,16),(12,9),(12,24))
JOBS = tuple((u,u) for u in US) + OFF
IR = ('A1','A2','B1','B2','E')
SENT = [-2]*3

class Reject(ValueError):
    pass

def test(ok, why):
    if not ok:
        raise Reject(why)

def forbid(x):
    raise Reject('non-integral token '+x)

def obj(items):
    d = dict(items)
    test(len(d)==len(items),'duplicate JSON key')
    return d

def number(x, base=10):
    test(type(x) is str and x == format(int(x,base),'x' if base==16 else 'd'),'integer encoding')
    return int(x,base)

def read(u,v):
    suffix = 'u%d'%u if u==v else 'docc_u%d_v%d'%(u,v)
    with gzip.open(ROOT+'cert_'+suffix+'.json.gz') as f:
        d=json.load(f,parse_float=forbid,parse_constant=forbid,object_pairs_hook=obj)
    fields=set('model U density scale mu orbits triplets sectors ward'.split())
    if u!=v:
        fields.add('dynamics')
    test(set(d)==fields and d['model']=='2D square Hubbard, t=1, half filling','schema')
    for k,m in [('U',v),('density',1)]+([('dynamics',u)] if u!=v else []):
        q=d[k]
        if k=='U' and type(q) is int:
            q=[q,1]
        test(q==[m,1] and all(type(a) is int for a in q),'wrong '+k)
    test(len(d['sectors'])==3,'sectors')
    return d

# One site is encoded by 128*x+y. Differences stay within [-48,48] in each axis.
def pt(x,y):
    test(type(x) is int and type(y) is int and max(abs(x),abs(y))<=22,'site')
    return 128*x+y

def xy(a):
    x,b=divmod(a+64,128)
    return x,b-64

def edge(x,y,z,t):
    return pt(x,y),pt(z,t)

# Rotation R^g, then four reflections as specified by the serialized labels.
def rot(g,a):
    x,y=xy(a)
    return (a, x-128*y, -a, 128*y-x, y-128*x, 128*x-y, 128*y+x, -128*y-x)[g]

def move(g,p):
    return tuple((rot(g,a),rot(g,b)) for a,b in p)

def anchor(p):
    t=min(p)[0]
    return tuple(sorted((a-t,b-t) for a,b in p))

classes={():()}
def orbit(p):
    if not p:
        return ()
    z=anchor(p)
    if z not in classes:
        images={anchor(move(g,s)) for s in (p,tuple((b,a) for a,b in p)) for g in range(8)}
        key=min(images)
        for im in images:
            classes[im]=key
    return classes[z]

N=orbit(((0,0),))
HOP=orbit(((0,1),))
PAIR=orbit(((0,0),(0,0)))

def bump(d,k,a):
    d[k]=d.get(k,0)+a

# A word uses (creation?, site, dummy spin). A dummy occurs exactly twice,
# once with each orientation. CAR operates directly on adjacent letters.
def line(p,start):
    c=tuple((True,a,i) for i,(a,b) in enumerate(p,start))
    d=tuple((False,b,i) for i,(a,b) in enumerate(p,start))
    return c+d[::-1]

def adj(w):
    return tuple((not c,a,i) for c,a,i in reversed(w))

def order(w,m,out,exchange=-1):
    stack=[(m,w)]
    while stack:
        val,s=stack.pop()
        for k in range(1,len(s)):
            c,b,j=s[k]
            if c and not s[k-1][0]:
                _,a,i=s[k-1]
                left,right=s[:k-1],s[k+1:]
                stack.append((val*exchange,left+(s[k],s[k-1])+right))
                if a==b:
                    rest=left+right
                    if i==j:   # closed spin sum
                        stack.append((2*val,rest))
                    else:
                        stack.append((val,tuple((t,r,i if l==j else l) for t,r,l in rest)))
                break
        else:
            # Reconnect the annihilators to creators. Every adjacent
            # interchange in the reversed annihilator list changes sign.
            h=len(s)//2
            ann=list(reversed(s[h:]))
            p=[]
            for _,a,i in s[:h]:
                z=0
                while ann[z][2]!=i:
                    z+=1
                if z&1:
                    val*=exchange
                p.append((a,ann.pop(z)[1]))
            bump(out,orbit(p),val)

# Use disjoint internal spin names on the two sides of every product.
def column(sec,seed,g,offset,trace=False):
    p,r=seed
    middle=line(move(g,p),offset)
    if sec==2:
        a,b=r
        return ((True,rot(g,a),0),)+middle+((False,rot(g,b),0 if trace else 1),)
    f=middle+((False,rot(g,r),0),)
    return f if sec==0 else adj(f)

def product(sec,s,t,g,exchange=-1):
    out={}
    # Twice the Hilbert-Schmidt product minus the product of traces.
    for trace,factor in ([(False,1)] if sec!=2 else [(False,2),(True,-1)]):
        x=column(sec,s,0,2,trace)
        y=column(sec,t,g,10,trace)
        if trace: # the traces have independent external spin sums
            y=tuple((c,a,17 if i==0 else i) for c,a,i in y)
        order(adj(x)+y,factor,out,exchange)
    return out

def comm(p,u):
    # Each undirected bond which touches the support is visited once.
    sites={a for pair in p for a in pair}
    bonds={tuple(sorted((a,a+d))) for a in sites for d in (1,-1,128,-128)}
    w=line(p,3)
    out={}
    for i,j in bonds:
        for a,b in ((i,j),(j,i)):
            h=line(((a,b),),0)
            order(h+w,-1,out)
            order(w+h,1,out)
    test(u%2==0,'odd dynamics')
    for i in sites:
        h=line(((i,i),(i,i)),0)
        order(h+w,u//2,out)
        order(w+h,-u//2,out)
    return out

def pauli(p,tr):
    test(len(tr)==3 and all(type(x) is int and 0<=x<len(p) for x in tr)
         and len(set(tr))==3,'Pauli indices')
    out={}
    for i in range(3):
        for step in (-1,1):
            q=list(p)
            for j,k in enumerate(tr):
                q[k]=(p[k][0],p[tr[(i+j*step)%3]][1])
            bump(out,orbit(q),1)
    return out

def gram(rows):
    n=len(rows)
    a=[[0]*n for _ in range(n)]
    for j,r in enumerate(rows):
        test(len(r)==j+1 and r[j]>0,'bad factor')
        for i in range(j+1):
            a[j][i]=a[i][j]=sum(map(int.__mul__,rows[i],r))
    return a

def eliminate(a):
    """Exact symmetric Schur complements, with a fast integral path.
    Return the pivot list. Work on the lower triangle after symmetry check.
    """
    n=len(a)
    test(all(len(r)==n for r in a) and all(a[j][i]==a[i][j]
          for j in range(n) for i in range(j)),'asymmetric')
    piv=[]
    for k in range(n):
        p=a[k][k]
        test(p>=0,'negative pivot')
        piv.append(p)
        if not p:
            test(all(r[k]==0 for r in a[k+1:]),'zero pivot coupling')
            continue
        root=isqrt(p) if type(p) is int else 0
        col=[r[k] for r in a[k+1:]]
        fast=root and root*root==p and all(type(z) is int and z%root==0 for z in col)
        if fast:
            y=[z//root for z in col]
        else:
            y=[Q(z,p) for z in col]
        for idx,r in enumerate(a[k+1:]):
            f=y[idx] if fast else col[idx]
            for j in range(idx+1):
                r[k+1+j]-=f*y[j]
    return piv

# Fourier column D(g)^T e_1, for the two group labels that occur.
def kernel(name,g,h):
    if name=='E':
        # g,h=0,1 correspond to e_x, -e_y
        return tuple((-1)**(g+h)*xy(rot(k,(128,1)[h]))[g] for k in range(8))
    sign=1 if name[0]=='A' else -1
    ref=1 if name[1]=='1' else -1
    return tuple(sign**(g+h)*c for c in (1,sign,1,sign,ref,ref,sign*ref,sign*ref))

WEIGHT={(n,g,h):kernel(n,g,h) for n in IR for g in range(2) for h in range(2)}
def weight_table(blocks,count):
    test(sorted(b['irrep'] for b in blocks)==sorted(IR),'irreps')
    mixed={}
    for b in blocks:
        test(set(b)=={'irrep','cols','L'},'block schema')
        cols=b['cols']
        test(len(cols)==len(b['L'])>0 and len(set(map(tuple,cols)))==len(cols),'order')
        for i,k in cols:
            test(type(i) is int and type(k) is int and 0<=i<count and k in (0,1),'bad column')
        rows=[[number(x,16) for x in r] for r in b['L']]
        a=gram(rows)
        piv=eliminate([r.copy() for r in a])
        test(piv==[r[-1]**2 for r in rows],'LDL reconstruction')
        for i,(s,g) in enumerate(cols):
            for j in range(i+1):
                t,h=cols[j]
                # A real Gram gives equal weights to adjoint terms.
                val=a[i][j] * (1+(i!=j))
                vect=WEIGHT[b['irrep'],g,h]
                key=(s,t)
                if key not in mixed:
                    mixed[key]=[0]*8
                row=mixed[key]
                for l,x in enumerate(vect):
                    row[l]+=val*x
    return mixed

def basis(d):
    odd=[(tuple(edge(*r) for r in p),pt(*a)) for p,a in d['orbits']]
    vec=[(tuple(edge(*r) for r in p[1:]),edge(*p[0])) for p in d['triplets']]
    for b in (odd,vec):
        test(len(set(b))==len(b) and max(len(p) for p,r in b)<=3,'seed list')
    return odd,odd,vec

def accumulate(r,p,v):
    for k,m in p.items():
        bump(r,k,m*v)

def lower(r,mu,scale):
    test(scale>0,'scale')
    charge=sum(abs(v-(mu if k==N else 0))<<len(k) for k,v in r.items() if k)
    if N not in r:
        charge+=2*abs(mu)
    return Q(r.get((),0)+mu-charge,scale),charge

def vacuum(d):
    # At zero particles only the creation sector with empty internal
    # E can contribute. Evaluate the norm of each transformed column
    # directly on one-particle states, independently of relative weights.
    seeds=basis(d)[1]
    total=0
    for b in d['sectors'][1]:
        name=b['irrep']
        acts={}
        for i,(j,g) in enumerate(b['cols']):
            p,a=seeds[j]
            if p:
                continue
            # Sum over the group with f(k)=D_11(k). Orthogonality
            # gives an overall dim/8 after the norm.
            for k in range(8):
                x,y=xy(rot(k,128))
                z,w=xy(rot(k,1))
                det=x*w-y*z
                f={'E':x,'A1':1,'A2':det,'B1':x*x-y*y,'B2':det*(x*x-y*y)}[name]
                for t,h in enumerate(b['L'][i]):
                    bump(acts,(t,rot(k,rot(g,a))),f*int(h,16))
        total+=(2 if name=='E' else 1)*sum(i*i for i in acts.values())
    test(total%4==0,'vacuum integrality')
    return -total//4

def solve(d,u,v):
    scale=number(d['scale'])
    mu=number(d['mu'])
    test(scale>0 and scale*v%2==0,'nonintegral target')
    # two positive directions and their two adjoints
    r={HOP:-4*scale,PAIR:scale*v//2}
    seeds=basis(d)
    for sec,blocks in enumerate(d['sectors']):
        b=seeds[sec]
        table=weight_table(blocks,len(b))
        for (i,j),row in table.items():
            for g,vk in enumerate(row):
                if vk:
                    accumulate(r,product(sec,b[i],b[j],g),-vk)
    stat=0
    for flat,tr,w in d['ward']:
        test(len(flat)%4==0 and 0<len(flat)<=20,'row length')
        p=tuple(edge(*flat[j:j+4]) for j in range(0,len(flat),4))
        if tr==SENT:
            test(u!=v,'unexpected dynamics')
            stat+=1
            term=comm(p,u)
        else:
            term=pauli(p,tr)
        accumulate(r,term,-number(w))
    test(r[()]==vacuum(d),"vacuum mismatch")
    val,charge=lower(r,mu,scale)
    return val,charge,r,stat

def decimals(q,label,d,up=False):
    a=Q(label)
    gap=(a-q if up else q-a)*10**d
    test(0<=gap<1,'rounding '+label+' for scaled floor '+str(q*10**d//1))

def machin(p):
    # Argument of (5+i)^4 / (239+i) is pi/4. Bound both arctans
    # with adjacent partial sums in opposite directions.
    def atan(b,n):
        return sum(Q((-1)**j,(2*j+1)*b**(2*j+1)) for j in range(n))
    x,y=1,0
    for _ in range(4):
        x,y=5*x-y,x+5*y
    test(239*x+y==239*y-x>0,'quadrant')
    test(0<p<16*atan(5,16)-4*atan(239,5),'pi lower')
    return -16/p**2

PARAM=((2478,401),(1767,101),(1280,101),(986,101),(664,61))
def af(u,param):
    m,n=param
    a=Q(m,1000)
    g=Q(4)/a-a/2
    b=g+a
    test(g>0 and b*b==8+g*g and n>0 and n%2==1,'Taylor parameters')
    # Distribution of x is 16 cos^2(r) cos^2(s).
    # The moments obey j^2 M_j=4(2j-1)^2 M_(j-1).
    # Repeatedly multiply by (8-x) via forward differences, retaining
    # two moments at each order for the two required integrals.
    work=[1]
    for j in range(1,n+2):
        t,v=divmod(4*(2*j-1)**2*work[-1],j*j)
        test(v==0,'moment recurrence')
        work.append(t)
    data=[]
    for j in range(n+1):
        data.append(work[:2])
        work=[8*h-k for h,k in zip(work,work[1:])]
    # Nested form, ratio of adjacent binomial coefficients in absolute value.
    A=B=Q(0)
    for j in range(n,-1,-1):
        factor=Q(2*j+1,2*j+2)/(b*b)
        A,B=data[j][0]+factor*A,data[j][1]+factor*B
    mag=g*A/(2*b)
    test(0<mag<Q(1,2) and B>0,'trial determinant')
    return u*(Q(1,4)-mag**2)-B/b

def chalk():
    with open(ROOT+'REPORT.md',encoding='utf8') as f:
        return ['']+f.read().splitlines()

def row(r,n):
    return [s.strip() for s in r[n].strip('|').split('|')]

def fraction_at(r,n,i=1):
    return Q(r[n].split('`')[i])

def check_printed(r,u,v,val,d,ns):
    if u==v:
        j=US.index(u)
        fields=row(r,11+j)
        test(int(fields[0])==u and fraction_at(r,19+j)==val,'energy claim')
        decimals(val,fields[1],15)
        ph=fraction_at(r,19+j,3)
        test(ph+Q(u,4)==val,'PH shift')
        decimals(ph,r[19+j].split()[-1],15)
        if j<4:
            han=Q((-1221,-913,-705,-565)[j],1000)
            test(Q(fields[2])==han<val,'Han')
            decimals(val-han,fields[3],6)
        test(Q(fields[4])==Q(BENCH[j][0],10000),'benchmark')
        decimals(Q(fields[4])-val,fields[5],6,True)
        counts=fields[7:9]
    else:
        k=85+OFF.index((u,v))
        fields=row(r,k)
        test([int(x) for x in fields[:2]]==[u,v] and fraction_at(r,k)==val,'stationary claim')
        decimals(val,fields[2],12)
        counts=fields[4:6]
        test(int(fields[6])==ns,'stationary count')
    test(counts==[str(len(d['orbits']))+' + '+str(len(d['triplets'])),str(len(d['ward'])-ns)],'counts')

BENCH=((-11763,2),(-8603,2),(-6568,3),(-5247,2),(-3693,2))
def ends(points,u,top):
    lo=max([((v-top)/(k-u),k) for k,v in points.items() if k>u],default=(None,None))
    hi=min(((top-v)/(u-k),k) for k,v in points.items() if k<u)
    return lo,hi

def verify_curves(r,results,verbose=True):
    p=Q(3141592653589793,10**15)
    e=machin(p)
    test(fraction_at(r,24)==e,'free')
    decimals(e,r[24].split('`')[2].split()[1],15)
    energies={0:e,**{u:results[u,u] for u in US}}
    slopes=[]
    for j,(a,b) in enumerate(zip((0,)+US,US)):
        h=(energies[b]-energies[a])/(b-a)
        slopes.append(h)
        interval,s=row(r,34+j)
        test(interval==f'[{a}, {b}]' and s.endswith(f' (U - {a})'),'interval')
        decimals(energies[a],s.split()[0],9)
        decimals(h,s.split()[2],9)
    test(all(x>y for x,y in zip([Q(1,4)]+slopes,slopes+[0])),'slope order')
    seen=[]
    for i in range(42,51):
        cells=row(r,i)
        for t,s in zip(cells[::2],cells[1::2]):
            if t:
                z=Q(t)
                seen.append(z)
                j=next(k for k,b in enumerate(US) if z<=b)
                a=((0,)+US)[j]
                decimals(energies[a]+(z-a)*slopes[j],s,9)
    test(sorted(seen)==[Q(i,2) for i in range(25)],'grid')
    for j,u in enumerate(US):
        en,err=BENCH[j]
        trial=af(u,PARAM[j])
        for base,top in [(63,Q(en+2*err,10000)),(73,trial)]:
            z=row(r,base+j)
            test(int(z[0])==u and top>=energies[u],'top')
            decimals(top,z[1],9,True)
            pool=energies.copy()
            for k in range(2):
                (lo,plus),(hi,minus)=ends(pool,u,top)
                t=z[2+k]
                if lo is None:
                    test(t.startswith('D <= '),'only upper')
                    decimals(hi,t[5:],6,True)
                else:
                    left,right=t[1:-1].split(', ')
                    decimals(lo,left,6)
                    decimals(hi,right,6,True)
                    test(lo<=hi,'bracket order')
                if k:
                    test(z[4]==f'{plus}, {minus}','active constraints')
                for (s,v),q in results.items():
                    if u==s and v!=u:
                        pool[v]=max(q,pool.get(v,q))
        if verbose:
            print('AF upper U',u,'ceil x 10^15',-((-trial)*10**15//1),'brackets OK')
    if verbose:
        print('Machin',e,'5 chords 25 samples 20 brackets OK')

# Differential tests on the decoded certificate. Only the changed summands
# have to be recomputed, since the residual BEFORE the norm is linear.
kills={}
def kill(tag,fn):
    try:
        fn()
    except Reject:
        bump(kills,tag,1)
    else:
        raise RuntimeError('survived '+tag)

def mutations(d,u,v,val,r):
    scale,mu=map(number,(d['scale'],d['mu']))
    vac=vacuum(d)
    def check(target=val,delta=(),s=scale):
        copy=r.copy()
        for term,x in delta:
            accumulate(copy,term,x)
        test(copy[()]==vac,'vacuum mismatch')
        test(lower(copy,mu,s)[0]==target,'bound mismatch')
    check()
    for step in (-1,1):
        kill('numerator',lambda:check(Q(val.numerator+step,val.denominator)))
        kill('denominator',lambda:check(Q(val.numerator,val.denominator+step)))
    # Two direct attacks on the assembled matrix, independent of LL^T.
    b=d['sectors'][1][0]
    A=gram([[int(t,16) for t in row] for row in b['L']])
    test(A[1][0]!=0,'coupling required')
    A[0][0]*=-1
    kill('indefinite',lambda:eliminate(A))
    A[0][0]=0
    kill('null-column',lambda:eliminate(A))
    B=basis(d)[0]
    i,g=b['cols'][-1]
    test(g==0 and b['irrep']=='A1','diagonal test')
    a=B[i]
    p={}
    for k in range(8):
        accumulate(p,product(1,a,a,k),1)
    # Last diagonal L_nn increased by 1, so only G_nn changes.
    kill('factor',lambda:check(delta=[(p,-2*int(b['L'][-1][-1],16)-1)]))
    one=B[b['cols'][0][0]]
    q=product(1,one,one,0)
    kill('orbit-weight',lambda:check(delta=[(q,A[1][0])]))
    broken=product(1,one,one,0,exchange=1)
    kill('CAR',lambda:check(delta=[(q,A[1][0]),(broken,-A[1][0])]))
    kill('hopping',lambda:check(delta=[({HOP:2},scale)]))
    kill('interaction',lambda:check(delta=[({PAIR:v},scale//2)]))
    flat,t,w=d['ward'][0]
    op=pauli(tuple(edge(*flat[j:j+4]) for j in range(0,len(flat),4)),t)
    kill('Ward',lambda:check(delta=[(op,2*int(w))]))
    if u!=v:
        total={}
        wrong={}
        for flat,t,w in d['ward']:
            if t==SENT:
                p=tuple(edge(*flat[j:j+4]) for j in range(0,len(flat),4))
                accumulate(total,comm(p,u),int(w))
                accumulate(wrong,comm(p,u+2),int(w))
        kill('commutator-sign',lambda:check(delta=[(total,2)]))
        kill('commutator-U',lambda:check(delta=[(total,1),(wrong,-1)]))
    else:
        ph=val-Q(u,4)
        kill('PH',lambda:check(ph+Q(u,2)))

def extra(r,values):
    kill('pi',lambda:machin(Q(3141592653589794,10**15)))
    for u,(q,n) in zip(US,PARAM):
        kill('even-Taylor',lambda:af(u,(q,n-1)))
    for i,j,direction,places in [(k,1,1,9) for k in range(34,39)]+[(k,1,-1,9) for k in range(73,78)]:
        tmp=r.copy()
        s=row(tmp,i)[j].split()[2 if i<39 else 0]
        z=Q(s)*10**places+direction
        sign='-' if z<0 else ''
        v,w=divmod(abs(int(z)),10**places)
        tmp[i]=tmp[i].replace(s,sign+str(v)+'.'+str(w).zfill(places))
        test(tmp[i]!=r[i],'mutation failed to edit report')
        kill('chord' if i<39 else 'trial',lambda:verify_curves(tmp,values,False))
    kill('late-negative',lambda:eliminate([[1,1],[1,0]]))
    kill('late-null',lambda:eliminate([[1,1,1],[1,1,2],[1,2,4]]))
    test(eliminate([[4,2],[2,1]])==[4,0] and eliminate([[3,1],[1,2]])==[3,Q(5,3)],'PSD controls')

def export(u,v,r):
    # Expanded residual only, as input to a separate Fock-space check.
    records=[[[[*xy(a),*xy(b)] for a,b in k],n] for k,n in sorted(r.items()) if n]
    with open('remainder_%d_%d.json.gz'%(u,v),'wb') as f:
        f.write(gzip.compress(json.dumps(records).encode('ascii'),mtime=0))

def main():
    # Independently check every Fourier weight by group convolution.
    for (name,g,h),weights in WEIGHT.items():
        def F(action):
            x,y=xy(action(128))
            z,w=xy(action(1))
            return {'A1':1,'A2':x*w-y*z,'B1':x*x-y*y,'B2':x*w+y*z,'E':x}[name]
        for k,a in enumerate(weights):
            inv=0 if not h else 3
            expected=sum(F(lambda t:rot(j,t))*F(lambda t:rot(j,rot(g,rot(k,rot(inv,t))))) for j in range(8))
            test((2 if name=='E' else 1)*expected==8*a,'Fourier kernel')
    report=chalk()
    values={}
    npiv=blocks=0
    for u,v in JOBS:
        d=read(u,v)
        val,c,r,ns=solve(d,u,v)
        check_printed(report,u,v,val,d,ns)
        values[u,v]=val
        # Max diameter of all raw seed images, including opposite rotations.
        rad=max(abs(z) for b in basis(d) for p,q in b for i in
                ([t for a in p for t in a]+(list(q) if type(q) is tuple else [q])) for z in xy(i))
        width=2*rad+1
        for flat,tr,w in d['ward']:
            width=max(width,max(max(flat[j::2])-min(flat[j::2]) for j in (0,1))+1+2*(tr==SENT))
        if u==v:
            test(width<=(21,13,11,9,9)[US.index(u)],'energy window')
        npiv+=sum(len(b['cols']) for s in d['sectors'] for b in s)
        blocks+=sum(map(len,d['sectors']))
        print('U',u,'V',v,val,'charge',c,'lambda',r[()],'mu',d['mu'],
              'stationary',ns,'width',width,'nonzero',sum(x!=0 for x in r.values()),flush=True)
        if (u,v) in ((8,8),(4,2)):
            export(u,v,r)
        mutations(d,u,v,val,r)
    print('blocks',blocks,'positive pivots',npiv)
    verify_curves(report,values)
    extra(report,values)
    print('mutations',kills)
    test(sum(kills.values())>=60,'mutation coverage')
    print(sum(kills.values()),'killed, 0 survived')
    print('14/14 exact lower bounds OK')

if __name__=='__main__':
    main()
