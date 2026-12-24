"""Exact object checks. No evaluation of proposal text or mathematical code."""
from fractions import Fraction as F
from math import gcd,isqrt,comb,factorial
from itertools import combinations, product
from collections import Counter,deque
from pathlib import Path
import re,json

PASS='PASS_EXACT'
PART='PARTIAL'
FAIL='FAIL'

def require(ok,msg):
    if not ok: raise ValueError(msg)

def integer(x):
    require(x.denominator==1,'integer required')
    return int(x)

def rational(x):
    require(type(x) is str and len(x)<110 and re.fullmatch(r'-?\d+(/\d+)?',x),'invalid rational')
    return F(x)

UNIT=1<<150

def down(x):
    return F((x*UNIT).__floor__(),UNIT)

def field(points,c,s,r=F(0)):
    # Absolute entrywise center errors and Jacobian variation on the square.
    x,y=c
    gx=gy=A=B=D=eg=ej=F(0)
    for a,b,q in points:
        u,v=a-x,b-y
        R=u*u+v*v
        L=R-2*r*(abs(u)+abs(v))
        require(L>0,'box meets pole bound')
        def weight(z):
            f=q/z**(s//2)
            if s%2==0:return f,F(0)
            l=F(isqrt(UNIT**2*z.denominator//z.numerator),UNIT)
            return f*l,f/UNIT
        w,err=weight(R)
        gx+=w*u
        gy+=w*v
        A+=w*(s*u*u/R-1)
        B+=w*s*u*v/R
        D+=w*(s*v*v/R-1)
        eg+=err*max(abs(u),abs(v))
        ej+=err*(s+1)+2*r*s*(s+5)*sum(weight(L))*max(1,1/L)
    return gx,gy,A,B,D,eg,ej

def certify(points,initial,s):
    c=initial
    for _ in range(24):
        g,h,A,B,D,_,_=field(points,c,s)
        det=A*D-B*B
        if not det:return
        z=(down(c[0]-(D*g-B*h)/det),down(c[1]-(A*h-B*g)/det))
        if max(map(abs,z))>10**50:return
        if max(abs(a-b) for a,b in zip(z,c))<F(1,1<<75):break
        c=z
    r=F(1,1<<60)
    g,h,A,B,D,eg,ej=field(points,c,s,r)
    if min(A,D)<=ej or (A-ej)*(D-ej)<=(abs(B)+ej)**2:return
    # C is inverse of rational midpoint approximation. Bound Krawczyk image.
    bound=max(abs(D*g-B*h),abs(A*h-B*g))+(max(A,D)+abs(B))*(eg+2*r*ej)
    if bound<r*(A*D-B*B):return c

def sites(d):
    alpha,n=map(integer,d[:2])
    require((n==5 and alpha in (1,2) or n==4 and 1<=alpha<=9) and len(d)>=2+3*n,'sites format')
    p=list(zip(*[iter(d[2:2+3*n])]*3))
    require(min(q for _,_,q in p)>0,'charge')
    signs=set()
    for i,(x,y,_) in enumerate(p):
        a,b,_=p[(i+1)%n]
        for j,(u,v,_) in enumerate(p):
            if j not in (i,(i+1)%n):
                z=(a-x)*(v-y)-(b-y)*(u-x)
                require(z,'collinearity')
                signs.add(z>0)
    require(len(signs)==1,'nonconvex')
    boxes=[]
    seeds=list(zip(*[iter(d[2+3*n:])]*2))
    if len(d)!=8+3*n:
        # The site/charge tuple is complete even when the seed list is defective.
        seeds.append(tuple(sum(row[j] for row in p)/n for j in (0,1)))
    for c in seeds:
        try:z=certify(p,c,alpha+2)
        except ValueError:continue
        if z and all(max(abs(a-b) for a,b in zip(z,v))>F(2,1<<60) for v in boxes):boxes.append(z)
    return (PASS if len(boxes)==3 else PART if len(boxes)==2 else FAIL,
            dict(minima=len(boxes),centers=[[str(x),str(y)] for x,y in boxes],radius='1/2^60'))

def dual(d):
    n,*v=map(integer,d)
    require(len(v)==5 and any(v) and n>=512,'weak or invalid dual')
    z=sum(a*b*(n if i==j else -2*4**abs(i-j)) for i,a in enumerate(v) for j,b in enumerate(v))
    require(z<=0,f'positive quadratic form {z}')
    return PART,dict(excluded=n,quadratic=z)

def disk(d):
    sums=[F(0)]*5
    n=0
    while d:
        m,k=map(integer,d[:2])
        require(0<m<=500 and 1<=k<=16 and len(d)>=k+2,'disk format')
        a=[F(1)]+d[2:k+2]
        d=d[k+2:]
        n+=2*m*k
        p=[0]
        for j in range(1,5):
            p.append(-sum(a[i]*p[j-i] for i in range(1,min(j,k+1)))-(j*a[j] if j<=k else 0))
            sums[j]+=m*p[-1]
        while len(a)>1:
            require(abs(a[-1])<a[0],'Schur test fails')
            a=[a[0]*x-a[-1]*y for x,y in zip(a[:-1],a[:0:-1])]
            a=[x/a[0] for x in a]
    require(sums[1:]==[-4,-16,-64,-256],f'Newton sums {list(map(str,sums[1:]))[:200]}')
    return PART,dict(middle=n,D=n+2)

def gram(d):
    M,q,n=map(integer,d[:3])
    b=d[3:]
    require(2<=M<=4 and 2<=q<=20 and 2*M<=n<=10**12 and len(b)==M,'gram parameters')
    for k in range(1,M+1):
        z=F(0)
        for v in product(range(k+1),repeat=k):
            if sum((i+1)*u for i,u in enumerate(v))!=k:continue
            t=F(comb(n-2*k+sum(v),sum(v))*factorial(sum(v)))
            for u,a in zip(v,b):t*=a**u/factorial(u)
            z+=t
        require(z==1,f'tile coefficient {k} = {z}')
    e=F(1,q)
    col=[e]+[-a*q**(2*i+1) for i,a in enumerate(b)]
    G=[[4*e*e*(i==j)-sum(col[k-i]*col[k-j] for k in range(max(i,j),M+1))
        for j in range(M+1)] for i in range(M+1)]
    pivots=[]
    while G:
        p=G[0][0]
        require(p>0,f'Gram pivot {p}')
        pivots.append(str(p))
        G=[[x-y*row[0]/p for x,y in zip(row[1:],G[0][1:])] for row in G[1:]]
    c=n*e**(2*M)
    return PART,dict(pivots=pivots,c=str(c),below=c<F(2,3*M))

def tree(d):
    a=list(map(integer,d))
    require(len(a)==19 and min(a)>=0 and max(a)<7 and len(set(a[12:]))<7,'tree format')
    group={0}
    edges=list(zip(a[:12:2],a[1:12:2]))
    for _ in range(6):
        for i,j in edges:
            if i in group or j in group:group.update([i,j])
    require(len(group)==7,'disconnected')
    letters=[a[12:]]
    for i,j in edges:
        t=list(range(7))
        t[i],t[j]=j,i
        letters.append(t)
    queue=deque([(127,[])])
    seen={127}
    while queue:
        x,w=queue.popleft()
        if x.bit_count()==1:
            return PASS if len(w)>26 else PART if len(w)>=24 else FAIL,dict(rt=len(w),word=w)
        for k,t in enumerate(letters):
            y=0
            for i in range(7):
                if x>>i&1:y|=1<<t[i]
            if y not in seen:
                queue.append((y,w+[k]))
                seen.add(y)
    raise ValueError('no reset')

def row(d):
    K,b,R,C,*slacks=d
    # If x has two distance-one neighbors, they must vary the same
    # coordinate with different symbols. A fourth word is then impossible.
    require(K==1 and len(slacks)==2,'need both and only k=0,1 cases')
    require(b>=F(4,9) and C==2*(1+R) and C<F(10,3),'tail or constant')
    for k,z in enumerate(slacks):
        require(z==R-F(k,3)-b*(1-F(k,2)) and z>=0,'slack')
    return PASS,dict(asymptotic=str(C),size='>=4')

def code(d):
    n,m=map(integer,d[:2])
    require(1<=n<=6 and 2<=m<=12 and len(d)==2*m+2,'code size')
    words=list(map(integer,d[2::2]))
    require(len(set(words))==m and 0<=min(words)<=max(words)<3**n,'words')
    X=[tuple(x//3**i%3 for i in range(n)) for x in words]
    for triple in combinations(X,3):
        require(any(len(set(a))==3 for a in zip(*triple)),'nontrifferent')
    w=d[3::2]
    A=sum(x*x for x in w)
    require(A>0,'zero weights')
    z=F(0)
    for v in product(range(4),repeat=n):
        y=sum(a*(-1)**sum(b!=0 and b!=i+1 for i,b in zip(x,v)) for x,a in zip(X,w))
        z+=y**4/2**sum(b!=0 for b in v)
    Q=z/(3**n*A**2)
    return PASS if Q>F(55,18) else FAIL,dict(ratio=str(Q))

def delta(s,p,m):
    # Direct summation via p-free factorials mod p^2, O(sp+mp).
    mod=p*p
    units=[1]
    vals=[0]
    for j in range(1,(s+m)*p+1):
        v=0
        while j%p==0:j//=p;v+=1
        vals.append(vals[-1]+v)
        units.append(units[-1]*j%mod)
    def C(n,k):
        v=vals[n]-vals[k]-vals[n-k]
        if v>=2:return 0
        return p**v*units[n]*pow(units[k]*units[n-k],-1,mod)%mod
    return (sum(C(p,j)*pow(-4,p-j,mod)*C(2*j,j)*C(m*p+s*j,s*j) for j in range(p+1))+4-2*C(m+s,s))%mod

def lift(d):
    s,p=map(integer,d)
    require(3<=s<=7 and 3<=p<=30000 and all(p%i for i in range(2,isqrt(p)+1)),'invalid s,p')
    z=delta(s,p,1)
    require(z==0,f'Delta mod p^2 = {z}')
    return (PART if (s,p) in {(4,7),(5,23),(5,743),(6,13)} else PASS),dict(s=s,p=p,residue=z)

def wall(d):
    q,*r=map(integer,d)
    require(q in (3,5,7,11) and len(r)==q-2,'wall dimensions')
    ans=[]
    for s in range(3,q+1):
        z=-sum(comb(2*j,j)*pow(j*4**(j-1),-1,q) for j in range(1,(q+1)//2) if s*j>=q)%q
        require(delta(s,q,q-1)==q*z,'base digit mismatch')
        ans.append(z)
    require(r==ans,f'expected {ans}')
    return PASS,dict(q=q,digits=ans,tail=ans[-1])

def pyramid(d):
    a,b,c,H,t,u,alpha=d
    require((a,b,c)==(2,3,-1) and H>0 and H!=2 and 0<t<1 and a*H*t*t+b*t+c==0,'isotropy')
    require(0<u<1 and t!=u,'invalid sample')
    x=(1-u)/(2*(1+H*u*u))
    v=1-2*x
    require(alpha==1/min(x,v)-2,'threshold')
    return PASS,dict(H=str(H),t=str(t),u=str(u),physical=str(alpha),mode='horizontal' if x<v else 'vertical')

def disphenoid(d):
    H,x,y,z,alpha=d
    require(H>0 and H!=1 and x==y==1/(2+H) and z==H*x and alpha==1/min(x,z)-2,'spectrum or threshold')
    return PASS,dict(H=str(H),physical=str(alpha))

KINDS=[{'sites':sites},{'dual':dual,'gram':gram,'disk':disk},{'tree':tree},
       {'row':row,'code':code},{'lift':lift,'wall':wall},{'pyramid':pyramid,'disphenoid':disphenoid}]

def check(r):
    cid=r['custom_id'].removeprefix('F-')
    rec=dict(id=cid)
    try:
        msg=r['result']['message']
        raw=''.join(b['text'] for b in msg['content'] if b['type']=='text')
        obj=json.loads(raw)
        kind=obj['kind']
        rec.update(kind=kind,data=obj['data'])
        fn=KINDS[int(cid[1])-1][kind]
        require(isinstance(obj['data'],list) and len(obj['data'])<=128,'array')
        d=list(map(rational,obj['data']))
        verdict,details=fn(d)
        rec.update(verdict=verdict,details=details)
    except (ArithmeticError,ValueError,KeyError,IndexError,TypeError) as e:
        rec.update(verdict=FAIL,reason=str(e)[:200])
    return rec

def select(rows):
    picks={}
    for v in rows:
        if v['verdict']==FAIL:continue
        k=v['kind']
        det=v['details']
        if k=='lift' and v['verdict']==PART:continue
        if k=='tree' and det['rt']<26:continue
        if k=='gram' and not det['below']:continue
        if k=='disk' and det['middle']>576:continue
        key=(k,det.get('q'),det.get('mode'),k=='disphenoid' and F(det['H'])>1,det.get('p'))
        score=(v['verdict']==PASS,det.get('excluded',0),-det.get('middle',0),det.get('rt',0))
        if key not in picks or score>picks[key][0]:picks[key]=(score,v['id'])
    return [cid for score,cid in sorted(picks.values(),reverse=True)[:12]]

def run():
    rows=sorted([check(json.loads(line)) for line in Path('stage1_results.jsonl').read_text().splitlines() if line.strip()],key=lambda x:x['id'])
    require([x['id'] for x in rows]==[f'P{i}-{j:02}' for i in range(1,7) for j in range(1,13)],'incomplete')
    superseded=[]
    if Path('fill_results.jsonl').exists():
        for line in Path('fill_results.jsonl').read_text().splitlines():
            if not line.strip():continue
            r=json.loads(line)
            rec=check(r)
            i=next(i for i,v in enumerate(rows) if v['id']==rec['id'])
            require(not rows[i].get('data') and rows[i]['verdict']==FAIL,'overwrite guard')
            superseded.append(rows[i])
            rec['source']=r['custom_id']
            rows[i]=rec
    return dict(counts=Counter(r['verdict'] for r in rows),verdicts=rows,selected=select(rows),superseded=superseded)
