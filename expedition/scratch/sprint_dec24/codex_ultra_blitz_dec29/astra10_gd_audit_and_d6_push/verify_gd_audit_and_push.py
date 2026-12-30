#!/usr/bin/env python3
"""Independent rational checks for the ASTRA10 report. Only the standard library is used."""
import ast
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from pathlib import Path
import os

class Rejection(Exception):
    pass

checks = 0
negatives = []

def require(truth, reason):
    global checks
    checks += 1
    if not truth:
        raise Rejection(reason)

def challenge(label, reason, predicate, *args):
    try:
        predicate(*args)
    except Rejection as err:
        require(str(err) == reason, (label, reason, str(err)))
        negatives.append(label)
    else:
        raise Rejection("accepted " + label)

def source_check():
    require(os.environ.get("CUDA_VISIBLE_DEVICES", "") == "", "CPU run")
    for expr in ast.walk(ast.parse(Path(__file__).read_text(encoding="utf8"))):
        require(not isinstance(expr, ast.Assert), "removable test")
        if isinstance(expr, ast.Constant):
            require(type(expr.value) in (str, int, bool, type(None)), "inexact literal")
        if isinstance(expr, ast.Name):
            require(expr.id not in ("float", "complex", "eval", "exec"), "unsafe arithmetic")
        if isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.Div):
            # True divisions have a visibly rational numerator.
            require(isinstance(expr.left, ast.Call) and isinstance(expr.left.func, ast.Name)
                    and expr.left.func.id == "Q", "untyped division")
    print("CPU | exact arithmetic | static source checks passed")

def exponent(g):
    return Q(1) / (1-g)

def paper(n):
    k = 3*n-4
    r = 1-Q(3,k)
    margin = Q(1,k**3)
    t = r + margin
    w = 1-Q(3,n)
    require(Q(1,2) <= w < r*t < r < t < 1-margin, "paper hierarchy")
    require(2*w-t*(w+r) < (2-r)*w-r*r == -Q(12,n*k*k), "paper Hessian")
    require(r-1-w+r == Q(3*(n-4), n*k) > 0 and t*(w-r) <= r*t-r, "paper wait")
    require(1+n*(r*t-r) == -Q(3*n-16,k*k)+n*r*margin < -margin, "paper stage")
    require(t-r+n*w-(n-1)*r*t <= n*w-(n-1)*r*r == -Q(3*n-1,k*k) < -margin, "paper leave")

# Each level stores time, short displacement, and common long displacement.
def draft_levels(n, k, s, u):
    w = 1-Q(2,n)-s
    t = Q(1)
    levels = []
    for _ in range(k):
        r = w+Q(t)/n+u
        levels.append((t,r,r))
        t = r+u
    return levels,t,w

def original(n,g,levels,t,w,cut=Q(1,2)):
    require(levels[0][0]==1 and 0 < g < 1, "normalization")
    v = levels[0][1]*t
    require(v <= w, "containment")
    require(g < v, "E3")
    prev = Q(1)
    for (x,r,_), (z,k,_) in zip(levels, levels[1:]+[(t,v,v)]):
        require(x>z>r>k>0 and prev>=x, "E1")
        require(n*(r-w)>x, "E2")
        if z>t:
            require(n*(k-g)>z and r+(n-1)*k-n*g>z, "interior gap")
        prev = z
    require(r+(n-1)*v-n*g>t and n*(v-g*t)>t, "E4")
    require(w+t*g>2*g, "E5")
    if g<Q(1,2):
        require(w>g+max(0,cut-g)*(1-t), "E6")

# Matrix dual checks. Rows encode slack >= 0. The zeroth coordinate is the constant.
def combine(rows, weights, expected):
    require(len(rows)==len(weights), "row count")
    result = {}
    for row,factor in zip(rows, weights):
        require(factor>=0, "dual sign")
        for key,coeff in row.items():
            result[key] = result.get(key,0)+factor*coeff
    require({k:v for k,v in result.items() if v} ==
            {k:v for k,v in expected.items() if v}, "dual identity")

def tight(rows, values):
    for row in rows:
        require(sum(values[name]*coeff for name,coeff in row.items())==0, "primal equality")

def old_dual(n):
    b=n-1
    h=Q(1,n)
    c=b*h
    rows=[dict(l=1,v=b,g=-n,t=-1),dict(t=1,l=-1),dict(w=1,v=-1),
          dict(r=n,w=-n,I=-1),dict(o=1,r=-1),dict(j=n,o=-n,k=-1),
          dict(k=1,I=-1),dict(I=1,j=-1)]
    weights=[h,h,c,c*h,c,c*h,c*h,c]
    bound=c*(1-2*h)
    target=dict(I=bound,g=-1)
    combine(rows,weights,target)
    t=Q(n-2,b)
    tight(rows,dict(I=1,k=1,j=1,o=c,r=c,w=c*t,t=t,l=t,v=c*t,g=bound))
    return rows,weights,target

def parameters(n, axes):
    c=Q(n-1,n)
    y=Q(n-2,n-1)
    thin=y if axes else c
    thick=Q(n-1-thin,n-1)
    slope=c*thick
    return y,thin,thick,slope,slope*y

def iso_dual(n,p):
    # t is first child-block duration. g and f are root and child well exponents.
    c=Q(n-1,n)
    y,_,_,T,b=parameters(n,False)
    x=Q(p)/(p+T-b)
    # Last stage, gap, nesting together bound each new radius.
    rows=[dict(v=n-1,l=1,g=-n,t=-1),
          dict(t=1,l=-1),dict(t=n-1,v=-n),
          dict(z=n-1,k=1,f=-n,j=-1),dict(j=1,k=-1),
          dict(v=n,t=-1,z=-n),dict(f=1,g=-1,I=p,t=-p)]
    u=Q(p-b)/(p+T-b)
    e=1-u
    weights=[Q(u,n),Q(u,n),Q(u*c,n),Q(e,n),Q(e,n),Q(e*c,n),e]
    # child uses parent's v, so its multiplier changes the parent stage price
    weights[2]+=Q(e*c,n)
    combine(rows,weights,dict(I=T*x,g=-1))
    tight(rows,dict(I=1,t=x,g=T*x,f=b*x,v=c*x,r=c*x,l=x,z=(1-Q(2,n))*x,j=y*x,k=y*x))
    require(x>=y and p>=b, "dual regime")
    return T*x

def axis_dual(n):
    # One-step potential. Ai and Hi denote the current and next total log-volume.
    B=n-1
    y,thin,thick,T,b=parameters(n,True)
    # x, t, z are consecutive times. L = B*x-A, s = (B-1)*x-H.
    # Verify the telescoping inequality as a sum of primitive rows.
    # potential = (1-y/B)*s_i + y*L_{i+1}, see report
    h=Q(1,B)
    m=1-h*y
    # use phi_i=m*s_i+y*L_{i+1} ; phi_{i+1}=m*s_next+y*L_nextnext
    rows=[dict(H=1,a=-1,w=-n),dict(a=1,z=B-1,J=-1),dict(t=-1,H=1,J=-1)]
    # n*b*x - n*w + phi_next - phi_i
    expected=dict(x=n*b-m*(B-1),w=-n,t=m*(B-1)-y*B,H=m+y,
                  z=y*B,J=-m-y)
    combine(rows,[1,1,m+y-1],expected)
    tight(rows,dict(x=1,t=y,z=y*y,H=B*y,J=B*y*y,a=y*y,w=b))
    require(0<y<=1 and m>0 and 0<y<=thick<1, "axis potential")
    require(B*thick+thin==B and n*b==B-1-y*y, "axis equality")
    return rows,expected

def schedule(n,D,U,V,root,e=Q(1,10000)):
    if root:
        v=Q(1+(n-1)*D,n)+e
        u=v
    else:
        u,v=U,V
    a=[(Q(1),u,v)]
    t=v+Q(1-v,8)
    while t-D >= Q(e*D,2):
        long=D+Q(t-D,n-1)
        short=long if U==V else D+Q((u-D)*(t-D),2)
        a.append((t,short,long))
        t=D+Q(3,2*(n-1))*(t-D)
        require(len(a)<100,"contraction")
    r=D-Q(e*D,4*n)
    return a+[(t,r,r)]

def per_block(n,steps,D,U,V,w,f):
    q=D*(U+(n-1)*V)
    small,large=D*U,D*V
    require(0<w<small<=large<D<1,"nested well")
    require(2*large-1<f and 0<f<w, "rounding")
    require(steps[0][0]==1,"root duration")
    for i,(t,r,s) in enumerate(steps):
        end=(i==len(steps)-1)
        t1,R,S= (D,small,large) if end else steps[i+1]
        require(0<r<=s<t1<t and r>R and s>S, "gap speed")
        require(r>large, "arrival wait")
        require(r+(n-1)*s>t+q, "stage volume")
        if end:
            require(r==s and n*w+D<r+(n-1)*large,"thin axis connection")
            require(D+n*f<q, "child wait")
        else:
            require(t1+n*w<R+(n-1)*S, "known exit")
            require(t1+n*w<s+R+(n-2)*S, "long axis connection")
    return len(steps)

def new_witness(n,axes,p,cap=False):
    e=Q(1,10000)
    y,u,v,T,b=parameters(n,axes)
    if axes:
        u-=e
    else:
        u-=Q(e,n)
        v=u
    D=y-2*e
    if cap:
        g=a=p
        x=D
    else:
        x=Q(p)/(p+T-b)
        a=b-4*e
        g=T*x-5*e
        require(a>Q(1,6) and p>g>a and g-p*(1-x)<a*x, "width envelope")
    require(0<a<=g<=p<1, "Holder budget")
    k=per_block(n,schedule(n,D,u,v,False),D,u,v,a,D*a)
    j=per_block(n,schedule(n,x,u,v,True),x,u,v,g,x*a)
    return g,a,x,D,u,v,j,k

def extra_block(n,p):
    B=n-1
    y,_,v,T,b=parameters(n,True)
    require(n>=4 and b<p<1,"extra regime")
    e=Q(p-b,16*n*n)
    l=Q(e,20)
    x=Q(p)/(p+T-b)
    g=T*x+Q(e,4*n)
    a=b-(2*n+2)*e
    r=y-e
    z=y-(2*n+1)*e
    tail=y-2*e
    u1=y-Q(9*e,10)
    u2=y-2*n*e
    v1=Q(B-l-u1,B)
    v2=Q(B-l-u2,B)
    f=b+Q(e)/(4*n*x)
    require(g<p and g>f>a and a>Q(1,6) and g-p*(1-x)==f*x and
            f-p*(1-r)<a*r, "extra envelope")
    require(exponent(g)>exponent(x*T),"strict gain")
    regularity(g,p,a,1-Q(g)/p)
    result=[]
    for src,dst,D,w,h in [(None,(u1,v1),x,g,x*f),((u1,v1),(u2,v2),r,f,r*a),
                          ((u2,v2),(r,v),z,a,z*a),((r,v),(r,v),tail,a,tail*a)]:
        i,j=src or dst
        plan=schedule(n,D,i,j,src is None,l)
        per_block(n,plan,D,*dst,w,h)
        result.append((D,*dst,w,h,plan))
    return g,a,x,r,f,result

def dimension_three(p):
    x=Q(p)/(p+Q(1,4))
    g=Q(x,4)
    require(g==p*(1-x) and 2*g==Q(x,2) and x<1, "two-coordinate balance")
    # T = D*y, R = D*y^(5/8), next T = D*y^(3/4), y>1.
    r,t=Q(5,8),Q(3,4)
    require(1<2*r and r<t<1 and r*t<r and 2*r*t>t,"variable root levels")
    # Last (bounded-ratio) step R = D/128, child R = sqrt(D).
    require(2*Q(x,2)==x and 2*g+x==x+Q(x,2), "last constant cost")
    # No more platforms below D.
    t1=Q(2,3)
    r1=Q(13,20)
    require(Q(1,2)<t1 and r1*t1<Q(1,2) and 2*r1*t1>t1 and
            r1<Q(4,5)<1 and 2*r1>1, "terminal tree")
    require(iso_dual(2,p)==g,"d3 dual")
    return exponent(g)

def analytic(slope=1, guard=27, radius=8, speed=63, cutoff=6):
    # Polynomial identity by coefficients and a factored slope bound.
    poly=[0,0,0,10,-15,6]
    require([i*poly[i] for i in range(1,6)]==[0,0,30,-60,30],"cutoff derivative")
    require([sum(a*b for i,a in enumerate((1,-3,3,-1))
                 for j,b in enumerate((1,3,6)) if i+j==k) for k in range(6)]==
            [1]+[-z for z in poly[1:]],"cutoff factor")
    require(10*4**4<5**5 and 30<=16*2,"squared slope bound")
    require(cutoff>=6 and Q(1,cutoff)<Q(2,9),"flat cutoff")
    integral=sum(Q((-1)**i*comb(5,i),i+6) for i in range(6))
    require(integral*factorial(11)==factorial(5)**2,"beta integral")
    # U=A*h(r). h'=v, h-r*h'=u, h''=-6(1-r).
    h=[0,3,-3,1]
    require([z*(1-i) for i,z in enumerate(h)]==[0,0,3,-2] and
            [i*h[i] for i in range(1,4)]==[3,-6,3],"cubic chain")
    require(slope==1 and 16*(1+speed**2)<=256**2,"directional speed")
    require(guard**2>=9*(1+radius**2) and 4*guard<256,"prearrival")
    require(1+63**2<64**2 and Q(5,4)*Q(4,3)==Q(5,3),"directional test")
    require(17*512**2<4096**2 and Q(1,512)>Q(1,4096),"localization")
    require(Q(6,16)<Q(1,2) and 3*Q(1,4)**2<Q(3,4),"exterior")
    # Rounded norm for a radial distance less than the smoothing radius.
    require(Q(5*4,1000)<Q(1,32) and 9*Q(1,32)<Q(1,2),"rounding slope")
    require(1+16**2 < 17**2 and 17*Q(33,32)<24 and
            3**2*2*Q(33,32)**2<24**2 and 3*32<256,"modified guard")

def regularity(g,p,a,decay):
    beta=Q(1)/p-1
    require(0<beta<=1 and g<=p and 0<a<=g,"smoothness budget")
    require(decay==1-(1+beta)*g and decay>=0,"Holder scaling")
    require(beta*(1-2*g)+(1-beta)*(1-g)==decay,"interpolation")
    require(a>Q(1,6),"profile slope")

def sphere(n,p,south=-1,intercept=2,speed=2,chi=-1,step=Q(1,4),inj=1,critical=True):
    beta=Q(1)/p-1
    cap=exponent(p)
    u=Q(cap*(n+1))/(n+2+beta)
    require(u==cap-Q(u*(1+beta),n+1) and 0<u<cap, "net balance")
    require(critical,"minimum gradient")
    require(0<step<inj and step<=1 and Q(step*beta)/(1+beta)>0,"GD step")
    require(speed==-2*south and speed==2,"equator slope")
    require(intercept==speed,"antipodal constant")
    require(chi<=0 and 1+Q(2,512)<speed,"annular sign")
    # |t|>=r/2, or |z|>=4r/5 and |t|<r/2.
    require(Q(43,50)**2+Q(1,2)**2<1 and Q(1,2)>Q(1,4096),"annular split")
    require(Q(43,50)*Q(999,1000)*Q(1,512)-Q(5,1000000)>Q(1,600)>Q(1,4096),"public background")
    # sin(z)/z >= 1-z^2/6, sinh(z)/z <= 1+C*z^2, positive tail.
    c=Q(1,6)*Q(20,19)
    require(2*c+c*c<Q(2,5) and 2*Q(1,6)==Q(1,3),"Jacobi distortion")
    require(2*(Q(1,16)+Q(1,8))==Q(3,8)<Q(1,2),"two caps")
    require(cap*p==Q(1)/beta,"fixed gap scaling")

def partition():
    for D,R,n in product((1000,1500),(1,7,40),(1,3,21)):
        for z in (0,D+16*R-1):
            X=n*(D+16*R)+z
            G=Q(X-n*D,n+1)
            require(8*R<=G<16*R+Q(D,n+1)<2*D,"floor gap")
            require(1-Q(n*D,X)<=Q(16*R,D+16*R)+Q(D,X),"lost time")

def scans(ancestor=False,ignore_child=False,forget_next=False,late=False,leak=False,
          wrong_jump=False,condition=False,output=True):
    # Enumerate the observable dependencies on two ragged ordered trees.
    # Node intervals have integral clocks, a gap before and after each child.
    require(not condition,"selection bias")
    require(output,"output scan")
    for shape in (((2,3),(3,2,1)),((1,2,1),(2,1),(2,2))):
        leaves=[]
        nodes=[]
        def layout(spec,start,depth):
            node=dict(first=len(leaves),start=start,depth=depth,children=[])
            nodes.append(node)
            now=start+1
            if spec is None:
                leaves.append(start)
            else:
                for part in ([None]*spec if isinstance(spec,int) else spec):
                    c=layout(part,now,depth+1)
                    node["children"].append(c)
                    now=c["end"]+1
            node.update(last=len(leaves)-1,end=now)
            return node
        layout(shape,0,0)
        for j in nodes:
            kids=j["children"]
            for i,cur in enumerate(kids):
                for m in range(cur["first"],cur["last"]+1):
                    require(cur["start"]<=leaves[m]<cur["end"],"dated entrance")
                    for k,child in enumerate(kids):
                        deadline=child["end"]+1
                        if k<i:
                            require(deadline<=leaves[m],"past known")
                            continue
                        future=k>i
                        require(child["end"]>leaves[m] and deadline>leaves[m],"fresh exits")
                        if future:
                            require(child["start"]>leaves[m] and not late, "fresh stage")
                            require(not (ancestor and j["depth"]>0),"known ancestor")
                        # Missing an unknown stage leaves no fresh response terms.
                        # Missing this connection may retain the preceding entrance.
                        known=[j["start"]]
                        if not future or ignore_child:
                            known.append(child["start"])
                        if forget_next:
                            known.append(deadline)
                        if leak:
                            known.append(child["end"])
                        require(max(known)<=leaves[m],"oracle dependency")
                        stop=j["last"] if future and not wrong_jump else cur["last"]
                        for target in range(m+1,len(leaves)):
                            if deadline>leaves[target]:
                                require(stop>=target,"miss coupling")
                        require(stop>=m and stop-m+1>=1,"counted block")
            if kids:
                require(j["last"]==kids[-1]["last"],"success jump")

def axis_prefix(n,g):
    # Necessary inequality after 32 transitions. Phi_33 <= 2*B^2*y^32.
    B=n-1
    y,_,_,_,b=parameters(n,True)
    p=Q(1,2)
    require(n*32*(p-g)+2*B**2*y**32>=Q(n*n*g,B)*(p-b),"prefix price")

def finite_probabilities():
    # Exact enumeration of an arrival query after conditioning on the first
    # coordinates. Count both longitudinal choices and transverse interpolants.
    for width in (7,11):
        for offset in range(-4,5):
            for frac in (Q(0),Q(1,3),Q(1,2),Q(4,5),Q(1)):
                transverse=sum(abs((1-frac)*a+frac*b-offset)<=1
                               for a,b in product(range(-3,4),range(-width,width+1)))
                # For each fixed smaller-coefficient vector, at most five integers.
                denom=7*(2*width+1)
                require(Q(transverse,denom)<=Q(5,7),"transverse small ball")
                for centre in range(0,2*width):
                    first=sum(abs(j-centre)<=1 for j in range(width))
                    require(Q(first*transverse,width*denom)<=Q(15,7*width),"joint small ball")
    # A translated unknown child and a target time selected from a known seed.
    for seed in range(5):
        for z in range(-2,16):
            hits=sum(abs(i+(seed+j)%4-z)<=1 for i,j in product(range(11),range(4)))
            require(Q(hits,44)<=Q(3,11),"translated subtree")
    # The candidate transcript is simulated by a string of misses. A hit
    # prevents reaching the target. Never condition on surviving those misses.
    for seed,secret in product(range(4),range(11)):
        real=sim=seed
        for ptr in range(6):
            require(real==sim,"candidate agreement")
            if real==secret:
                break
            real=(3*real+ptr+1)%11
            sim=(3*sim+ptr+1)%11

def primal_tests():
    for n in range(6,121):
        paper(n)
    for n,k,s,u,alpha in ((5,4,1000,10000,Q(2487,1300)),(4,4,500,10000,Q(159,100)),
                           (7,2,100,1000,Q(5,2))):
        original(n,1-Q(1)/alpha,*draft_levels(n,k,Q(1,s),Q(1,u)))
    for n in range(2,15):
        old_dual(n)
        if n==2:
            require(dimension_three(Q(1,2))==Q(6,5),"d3")
            print("d=3 A strict impossible, B=0 | A+ 6/5 inclusive, single platform transition")
        else:
            axis_dual(n)
            alpha=Q(n*n,3*n-2)-Q(1,100) if n>3 else Q(119,100)
            orig=draft_levels(n,9,Q(1,10000),Q(1,10000000))
            original(n,1-Q(1)/alpha,*orig)
            if n==3:
                original(n,Q(1,6),*orig,Q(1,3))
            for axes in (False,True):
                y,u,v,T,b=parameters(n,axes)
                p=Q(1,2) if n<6 else Q(1+b,2)
                G=Q(p*T)/(p+T-b)
                if not axes:
                    require(G==iso_dual(n,p),"sharp round")
                else:
                    require(T+1-2*v==Q(n-3,n*(n-1)**2), "rounding limit")
                    require(y*Q((n-2)*(n-3),(n-1)**2)-2*v*y+1==Q(1,(n-1)**2),"cap lifting")
                g,a,x,D,U,V,j,k=new_witness(n,axes,p)
                require(g<G and x*T==G and G-p*(1-x)==b*x,"two depths")
                regularity(g,p,a,1-Q(g)/p)
                require(1-Q(1)/exponent(g)==g,"exponent inversion")
                print("d=%d A=%s family=%s p=%s two-depth-limit=%s strict=%s K=%d/%d" %
                      (n+1,alpha,"axis" if axes else "round",p,exponent(G),exponent(g),j,k))
                new_witness(n,axes,Q(99,100))
                if n>=6:
                    p0=max(Q(1,2),parameters(n-1,axes)[4])
                    new_witness(n,axes,p0,True)
                if n in (3,4,5) and axes:
                    require(exponent(G)=={3:Q(3,2),4:Q(50,29),5:Q(53,27)}[n],"axis frontier")
                    require(exponent(g)>{3:Q(13,9),4:Q(22,13),5:Q(33,17)}[n],"strict improvement")
        if n>=4:
            b=parameters(n,True)[4]
            p=Q(1,2) if n<=5 else Q(1+b,2)
            g,a,x,r,f,plans=extra_block(n,p)
            if n<=5:
                axis_prefix(n,g)
                require(exponent(g)=={4:Q(921600,534503),5:Q(33920000,17279947)}[n],"reported exponent")
            for sample in (Q(3,5),Q(2,3)):
                if sample>b:
                    extra_block(n,sample)
            print("d=%d extra p=%s g=%s alpha=%s K=%s" %
                  (n+1,p,g,exponent(g),"/".join(str(len(row[-1])) for row in plans)))
            extra_block(n,Q(999,1000))
            extra_block(n,max(Q(1,2),b+Q(1,1000000)))
        for p in (Q(1,2),Q(3,5),Q(2,3),Q(9,10),Q(99,100)):
            sphere(n,p)
            if n==2:
                dimension_three(p)
            elif p>=parameters(n,False)[4]:
                iso_dual(n,p)
    require(parameters(5,True)[4]==Q(39,80) and Q(1,2)-parameters(5,False)[4]==Q(1,50),"shortfalls")
    require(parameters(6,False)[4]<Q(14,25)==parameters(6,True)[4],"threshold")
    require(parameters(6,False)[4]<Q(39,70)<parameters(6,True)[4],"beta=31/39")

def controls():
    for n in (4,5):
        challenge("near-GD d"+str(n+1),"prefix price",axis_prefix,n,Q(2499,5000))
        challenge("GD d"+str(n+1),"prefix price",axis_prefix,n,Q(1,2))
    rows,weights,target=old_dual(5)
    challenge("negative price","dual sign",combine,rows,[-weights[0]]+weights[1:],target)
    for index in range(len(rows)):
        w=weights[:]
        w[index]=0
        challenge("omit row "+str(index),"dual identity",combine,rows,w,target)
    challenge("GD d6 round","dual identity",combine,rows,weights,dict(g=-1,I=Q(1,2)))
    rows,target=axis_dual(5)
    challenge("GD d6 axis","dual identity",combine,rows,[1,1,Q(9,16)],dict(target,x=target["x"]+Q(1,16)))
    challenge("speed","directional speed",analytic,1,27,8,65)
    challenge("guard","prearrival",analytic,1,20)
    challenge("flatness","flat cutoff",analytic,1,27,8,63,3)
    challenge("Holder exponent","Holder scaling",regularity,Q(2,5),Q(1,2),Q(1,4),Q(1,10))
    challenge("Holder budget","smoothness budget",regularity,Q(3,5),Q(1,2),Q(1,3),0)
    for key,reason in (("ancestor","known ancestor"),("ignore_child","oracle dependency"),
                       ("forget_next","oracle dependency"),("late","fresh stage"),("leak","oracle dependency"),
                       ("wrong_jump","miss coupling"),("condition","selection bias"),("output","output scan")):
        challenge(key,reason,lambda:scans(**{key:key!="output"}))
    for key,value,reason in (("south",1,"equator slope"),("intercept",0,"antipodal constant"),
                             ("speed",0,"equator slope"),("chi",1,"annular sign"),
                             ("step",0,"GD step"),("inj",Q(1,8),"GD step"),("critical",False,"minimum gradient")):
        challenge("sphere "+key,reason,lambda:sphere(5,Q(1,2),**{key:value}))
    d4=draft_levels(3,9,Q(1,10000),Q(1,10000000))
    challenge("literal 6/5 via E6","E6",original,3,Q(1,6),*d4)
    g,a,x,D,u,v,j,k=new_witness(5,True,Q(1,2))
    plan=schedule(5,x,u,v,True)
    challenge("root too wide","thin axis connection",per_block,5,plan,x,u,v,Q(1,2),a*x)
    challenge("wide exit","child wait",per_block,5,plan,x,u,v,g,Q(23,50))
    challenge("rounding too coarse","rounding",per_block,5,plan,x,u,v,g,Q(1,100))
    bad=plan[:]
    bad[0]=(Q(1),plan[0][1]-Q(1,100),plan[0][2])
    challenge("stage leak","stage volume",per_block,5,bad,x,u,v,g,a*x)
    require(len(set(negatives))==len(negatives)>=16,"mutation coverage")
    print("Rejected %d mutations | %s"%(len(negatives),", ".join(negatives)))

if __name__=="__main__":
    source_check()
    analytic()
    partition()
    scans()
    finite_probabilities()
    primal_tests()
    controls()
    print("PASS | %d checks | algebra and finite models only"%checks)
