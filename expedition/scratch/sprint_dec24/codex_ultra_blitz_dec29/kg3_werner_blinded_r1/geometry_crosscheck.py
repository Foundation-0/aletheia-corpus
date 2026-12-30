"""Independent control integrals and high precision, scalar node synthesis."""
from fractions import Fraction as R
from pathlib import Path
from math import sin,cos,pi,fsum,factorial,isqrt
import gzip,json

def require(ok):
    if not ok:
        raise ArithmeticError('control check')

def pn(n,x):
    a,b=1,x
    for k in range(1,n):
        a,b=b,((2*k+1)*x*b-k*a)/(k+1)
    return b if n else a

def integral(n,x):
    return (pn(n-1,x)-pn(n+1,x))/(2*n+1)

def circ(theta,r,h,c,s,reverse):
    co,si=cos(theta),sin(theta)
    return ((c*r*co+s*h,r*si,-s*r*co+c*h),
            (-c*r*si*reverse,r*co*reverse,s*r*si*reverse))
def dot(p,q):
    return sum(x*y for x,y in zip(p,q))

def controls():
    for a,ra,b,rb,c,s in ((0,1,0,1,R(3,5),R(4,5)),
                           (R(3,5),R(4,5),R(-5,13),R(12,13),R(-4,5),R(3,5))):
        require(a*a+ra*ra==b*b+rb*rb==c*c+s*s==1)
        print('cap heights',a,b,'axis dot',c)
        for degree in (1,2,3,5,7,12):
            expected=degree*(degree+1)*integral(degree,R(a))*integral(degree,R(b))*pn(degree,c)
            def mean(u,v,arc,rev):
                left=[circ(i*arc/u,float(ra),float(a),1,0,1) for i in range(u)]
                right=[circ(rev*j*arc/v,float(rb),float(b),float(c),float(s),rev) for j in range(v)]
                return fsum(pn(degree,dot(x,y))*dot(dx,dy) for x,dx in left for y,dy in right)/(u*v)
            values=[mean(53,47,2*pi,1),-mean(53,47,2*pi,-1)]
            if a==b==0 and degree%2:
                values.append(mean(23,27,pi,1))
            err=max(abs(v-float(expected)) for v in values)
            require(err<2e-14)
            print('n',degree,'mean line exact',expected,'full/neg reversed/half',*values,'max err',err)

# Evaluate Fourier polynomials by scalar complex Horner at 206 fractional
# bits. Pi from Machin with >220 correct bits. No trig tables or node packing.
U=1<<206
def rnd(a,b=U):
    return (a+b//2)//b
def at(d):
    return sum(R((-1)**j,(2*j+1)*d**(2*j+1)) for j in range(56))
angle=16*at(5)-4*at(239)
def cm(a,b):
    x,y=a;r,s=b
    return rnd(x*r-y*s),rnd(x*s+y*r)
def scalar_node(side,j):
    theta=angle*j/side['M']
    z=rnd(U*theta.numerator,theta.denominator)
    # exp(i theta), 94 terms
    v=(U,0)
    for k in range(93,0,-1):
        a,b=v
        v=U-rnd(b*z,k*U),rnd(a*z,k*U)
    z2=cm(v,v)
    P=[];D=[]
    for row in side['coef']:
        h=(0,0); dh=(0,0)
        for i in range(638,-1,-2):
            p,q=cm(h,z2)
            r,s=cm(dh,z2)
            h=p+row[i]*U,q-row[i+1]*U
            dh=r+(i+1)*row[i+1]*U,s+(i+1)*row[i]*U
        P.append(cm(h,v)[0]);D.append(cm(dh,v)[0])
    L=dot(P,P)
    t=dot(P,D)
    r=isqrt(L)
    return tuple(rnd(x*U,r) for x in P),tuple(rnd((d*L-x*t)*U,L*r) for x,d in zip(P,D))

def spots():
    doc=json.loads(gzip.decompress((Path.home()/'.cache/aletheia-snaps/kg3_werner_blinded_r1/kg3_certificate.json.gz').read_bytes()))
    vals=json.loads(Path('spots.json').read_text())
    err=[0,0];cnt=0
    for pair,side,j,p,d in vals:
        if pair not in [0,1,9,15,23,35,40,44,45]:
            continue
        a,b=scalar_node(doc['pairs'][pair][1][side],j)
        for r,(x,y) in enumerate(((a,p),(b,d))):
            err[r]=max(err[r],max(abs(s-(t<<116)) for s,t in zip(x,y)))
        cnt+=1
    require(cnt==72 and max(err)<1<<116)
    print('90-bit vs scalar 206-bit, nodes',cnt,'max errors in 90-bit ulps times 10^12 (rounded up)',*[(x*10**12+2**116-1)>>116 for x in err])
controls()
spots()
