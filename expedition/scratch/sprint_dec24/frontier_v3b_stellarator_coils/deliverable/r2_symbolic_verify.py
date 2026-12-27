"""Vacuum near-axis checks by metric orthogonality, without the R1 elimination.
Frenet frame (t,n,b=t cross n), increasing arclength, G>0, positive flux.
"""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import json
from pathlib import Path
import numpy as np
import sympy as sp
from scipy import optimize,signal

def check(ok,name):
    if not ok:
        raise ArithmeticError(name)
    print('OK',name,flush=True)

def zero(expr,name):
    value=sp.factor(expr)
    check(value==0,name+'   '+str(value))

def exact():
    # Polar variables: c,s = cos(theta),sin(theta).
    c,s,a,t,da,sig,ds,w=sp.symbols('c s a t da sigma ds w',real=True)
    th=lambda v:c*sp.diff(v,s)-s*sp.diff(v,c)
    J=sp.Matrix([[0,-1],[1,0]])
    v=sp.Matrix([a*c,(s+sig*c)/a])
    A=da*v.diff(a)+ds*v.diff(sig)+w*th(v)+t*J*v
    z=-v.dot(A)/2
    # T dot x_theta at order r^2. T = (partial_l + w partial_theta)x.
    zero(th(z)+A.dot(th(v))-(ds+w*(1+sig**2+a**4)+2*t*a**2)*(s*s+c*c)/(2*a**2),
         'signed Riccati residual')
    L,Q,S,U=sp.symbols('L Q S U',nonnegative=True)
    # Q=int q^2, S=int sigma^2, U=int tau^2, H=int q*tau (signed).
    H=sp.Symbol('signed_H',real=True)
    zero(U*(L+Q+S)**2-4*L*H**2-
         (U*((L-Q)**2+S*(2*L+2*Q+S))+4*L*(Q*U-H**2)),
         'nonnegative gap by Cauchy-Schwarz')
    # Spin the normal pair by angle gamma. Angle in the spun frame decreases
    # by gamma. Sum of rotation rate and frame connection is gauge invariant.
    frame,spin,iota,connection=sp.symbols('frame spin iota connection')
    zero((iota-frame-spin)+(connection+spin)-(iota-frame+connection),'frame change')

    N=sp.Symbol('N',positive=True,integer=True)
    d,x,y,h,j=sp.symbols('d R Z h j',real=True)  # h,j = cos(N phi), sin(N phi)
    D=lambda f:N*(h*sp.diff(f,j)-j*sp.diff(f,h))
    # Unit cylindrical basis rotates. Form the first three derivatives.
    b=sp.Matrix([1+d*x*h,0,d*y*j])
    def advance(X):
        return D(X)+sp.Matrix([-X[1],X[0],0])
    b1=advance(b)
    b2=advance(b1)
    b3=advance(b2)
    cross=b1.cross(b2)
    den=cross.dot(cross).expand()
    num=cross.dot(b3).expand()
    speed2=b1.dot(b1).expand()
    K=(N**2-1)*x
    T=-N*(N**2-1)*y
    zero(den.coeff(d,1)/2-3*speed2.coeff(d,1)/2-K*h,'curvature')
    zero(num.coeff(d,1)-T*h,'torsion')
    weighted=(num.coeff(d,2)+T*h*(speed2.coeff(d,1)/2-den.coeff(d,1))).expand()
    # Quadratic polynomial mean over one harmonic.
    avg=(weighted.subs({h:0,j:1})+weighted.subs({h:1,j:0}))/2
    zero(weighted-weighted.coeff(h,2)*h**2-weighted.coeff(j,2)*j**2,'pure squares')
    zero(avg+K*T/(2*(N**2-1)),'mean torsion including arclength')
    # Exact counterexample to omitting the frame winding. At d=1,
    # N=8, R1=3/5 and Z1=-3/5, clear the unit-circle relation.
    def on_axis(expr):
        reduced=sp.rem(expr.subs({N:8,d:1,x:sp.Rational(3,5),y:-sp.Rational(3,5)}),j**2+h**2-1,j)
        check(not reduced.has(j),'depends on cosine only')
        # h=(1-z)/(1+z), 0 <= z < infinity. Check the other endpoint too.
        u=sp.Symbol('u')
        poly=sp.Poly(sp.cancel(reduced.subs(h,(1-u)/(1+u))).as_numer_denom()[0],u)
        return reduced.subs(h,-1)>0 and all(a>0 for a in poly.all_coeffs())
    normal=cross.cross(b1)
    check(on_axis(-h*normal[0]+j*normal[2]),'projected normal winds +8')
    check(on_axis(den+num) and on_axis(den-num),'kappa > 0, |tau| < 1')
    check(on_axis(36-speed2),'length divided by 2pi < 6')
    # Linearise the metric equations in d directly. Index 0 and 1 denote
    # Taylor coefficients. w=O(d^2), so it drops out of the first variation.
    e,X,Y,X0,B,C,F=sp.symbols('eta X Y X0 B2c C F',real=True)
    v0=sp.Matrix([e*c,s/e])
    v1=sp.Matrix([-e*c*K*h,(s*K*h-2*e**2*T*j*c/N)/e])
    A1=D(v1)+T*h*J*v0
    z1=-v0.dot(A1)/2
    # |T|^-1 gives B2=k X2 + eta^2 cos^2 - D Z2 - |A|^2/2.
    cc,ss=c*c-s*s,2*c*s
    harmonic=lambda f:(f.subs({c:1,s:0})-f.subs({c:0,s:1}))/2
    sine=lambda f:sp.expand(f).coeff(c,1).coeff(s,1)/2
    mean=lambda f:(f.subs({c:1,s:0})+f.subs({c:0,s:1}))/2
    x0c=B-e**2/2
    x1c=harmonic(D(z1))-K*h*x0c
    x1s=sine(D(z1))
    det=lambda a,b:a[0]*b[1]-a[1]*b[0]
    def area(v,u):
        return det(v,th(u))+2*det(u,th(v))
    def solve_y(u,f):
        sol=sp.solve([f.subs({c:1,s:0}),f.subs({c:0,s:1})],(C,F),dict=True)[0]
        return u.subs(sol)
    u0=sp.Matrix([X0+x0c*cc,C*cc+F*ss])
    u0=solve_y(u0,area(v0,u0)+e*c)
    u1=sp.Matrix([X*h+x1c*cc+x1s*ss,Y*j+C*cc+F*ss])
    u1=solve_y(u1,area(v1,u0)+area(v0,u1))
    A2=D(u1)+T*h*J*u0+sp.Matrix([z1,0])
    # Cancel Z3 by commuting partial_r and partial_theta in the two
    # orthogonality equations. Only the first harmonic remains.
    radial=-2*e*c*z1+2*A1.dot(u0)+A2.dot(v0)
    angular=-e*c*th(z1)+A1.dot(th(u0))+A2.dot(th(v0))
    compat=sp.expand(3*angular-th(radial))
    reduce_circle=lambda f:sp.rem(f,s*s+c*c-1,s)
    compat=reduce_circle(compat)
    xeq=compat.subs({s:1,c:0,h:0,j:1})
    yeq=compat.subs({s:0,c:1,h:1,j:0})
    sol=sp.solve([xeq,yeq],(X,Y),dict=True)[0]
    zero(compat.subs(sol),'both orthogonality equations')
    B1=(X*h+K*h*X0-mean(D(z1))).subs(sol)
    zero(B1-e**2*K*h/(1+e**4),'first variation of B20')
    io=sp.factor(-2*e**2*(avg-K*T)/(1+e**4))
    ratio=(2*N**2-1)/(2*(N**2-1))
    zero(io**2-(2*B1.subs(h,1)*T*ratio)**2,'squared invariant')
    zero(io-2*B1.subs(h,1)*T*ratio,'orientation before taking amplitudes')
    check(io.subs({x:1,y:1,N:2,e:1})<0,'positive signed limit fails at R=Z=1')
    print('Absolute limit',ratio,'Signed multiplier = -sign(R Z)')


def numerical(rc,zs,nfp,e,B,n):
    # Sample the entire axis in cylindrical components over one period.
    mode=nfp*np.arange(len(rc))
    phi=np.pi*2*np.arange(n)/(n*nfp)
    def r(j):
        return np.cos(np.outer(phi,mode)+j*np.pi/2)@(mode**j*rc)
    def z(j):
        return np.sin(np.outer(phi,mode)+j*np.pi/2)@(mode**j*zs)
    v=np.stack((r(1),r(0),z(1)),1)
    acc=np.stack((r(2)-r(0),2*r(1),z(2)),1)
    jerk=np.stack((r(3)-3*r(1),3*r(2)-r(0),z(3)),1)
    speed=np.linalg.norm(v,axis=1)
    normal=np.cross(v,acc)
    square=np.sum(normal**2,axis=1)
    k=np.sqrt(square)/speed**3
    t=np.sum(normal*jerk,axis=1)/square
    # Winding in the (R,-Z) section, positive in the direction e_phi x e_R.
    N=np.cross(normal,v)
    phase=np.unwrap(np.angle(np.r_[N[:,0]-1j*N[:,2],N[0,0]-1j*N[0,2]]))
    frame=round(nfp*(phase[-1]-phase[0])/(2*np.pi))
    def diff(m):
        u=np.arange(m)
        delta=u[:,None]-u
        d=np.sin(delta*np.pi/m)
        np.fill_diagonal(d,1)
        D=.5*(-1.)**delta/d
        if m%2==0:
            D*=np.cos(delta*np.pi/m)
        np.fill_diagonal(D,0)
        return D
    D=diff(n)*nfp/speed[:,None]
    a=e/k
    q=a*a
    def equation(u):
        sig=u[:-1]
        return np.r_[D@sig+u[-1]*(1+sig**2+q**2)+2*q*t,sig[0]]
    sol=optimize.root(equation,np.zeros(n+1),tol=1e-11)
    check(np.max(abs(equation(sol.x)))<1e-9,'periodic Riccati')
    sig,w=sol.x[:-1],sol.x[-1]
    P=diff(8)
    th=np.pi*np.arange(8)/4
    c,s=np.cos(th),np.sin(th)
    C,S=np.cos(2*th),np.sin(2*th)
    ds=lambda f:D@f+w*(f@P.T)
    x=a[:,None]*c
    y=(s+sig[:,None]*c)/a[:,None]
    m1=ds(x)-t[:,None]*y
    m2=ds(y)+t[:,None]*x
    shift=-(x*m1+y*m2)/2
    remainder=(e*c)**2-ds(shift)-(m1*m1+m2*m2)/2
    xc=(B-remainder@C/4)/k
    xs=-(remainder@S/4)/k
    def compatibility(u,details=False):
        X,Y=u.reshape(2,n)
        yc=Y+(xs-sig*(X-xc))/q
        ys=(-e*a/2-X-xc+sig*xs)/q
        f=X[:,None]+np.outer(xc,C)+np.outer(xs,S)
        g=Y[:,None]+np.outer(yc,C)+np.outer(ys,S)
        a1=ds(f)-t[:,None]*g+k[:,None]*shift
        a2=ds(g)+t[:,None]*f
        radial=-2*e*c*shift+2*(m1*f+m2*g)+a1*x+a2*y
        angular=-e*c*(shift@P.T)+m1*(f@P.T)+m2*(g@P.T)+a1*(x@P.T)+a2*(y@P.T)
        if details:
            return f,g,a1,a2
        return ((3*angular-radial@P.T)@np.stack((c,s),1)).T.ravel()
    residual=compatibility(np.zeros(2*n))
    matrix=np.stack([compatibility(b)-residual for b in np.eye(2*n)],axis=1)
    u=np.linalg.solve(matrix,-residual)
    check(abs(compatibility(u)).max()<1e-8,'second order metric constraints')
    b20=k*u[:n]+remainder.mean(1)
    mean=np.average(b20,weights=speed)
    f,g,p,h=compatibility(u,True)
    # Jacobian divided by r, evaluated on the truncated surface.
    def jac_min(radius):
        U=x+2*radius*f
        V=y+2*radius*g
        W=2*radius*shift
        X=(x+radius*f)@P.T
        Y=(y+radius*g)@P.T
        Z=radius*shift@P.T
        jac=(U*Y-V*X)*(1-radius*e*c+radius**2*(ds(shift)-k[:,None]*f))
        jac+=(V*Z-W*Y)*radius*(m1+radius*p)+(W*X-U*Z)*radius*(m2+radius*h)
        return jac.min()
    return dict(n=n,frame=frame,iota_N=w*speed.mean(),iota=w*speed.mean()+frame,
                B20mean=mean,B20range=np.ptp(signal.resample(b20,2048)),
                Vpp=4*np.pi**2*speed.mean()*(3*e**2-4*mean),
                min_k=k.min(),rms_bound=speed.mean()*np.sqrt(np.average(t*t,weights=speed)),
                max_bound=speed.mean()*np.max(abs(signal.resample(t,2048))),sample_min_jac=jac_min(1/6))

def audit():
    data=json.loads(Path(__file__).with_name('flat_b20_axis.json').read_text())
    params=[data[k] for k in ('rc','zs','nfp','etabar','B2c')]
    rows=[numerical(*params,n) for n in (81,101,121)]
    for row in rows:
        print(json.dumps(row))
        check(row['frame']==0 and abs(row['iota']-.42)<1e-6 and row['B20range']<1e-7
              and row['Vpp']<0 and row['rms_bound']>=abs(row['iota_N']),'flat axis')
    # Published examples, including a nonzero normal winding.
    for values,target in [
            (([1,.155,.0102],[0,.154,.0111],2,.64,-.00322),-.42047335181),
            (([1,.173,.0168,.00101],[0,.159,.0165,.000985],2,.632,-.158),-.4237239957),
            (([1,.17,.01804,.001409,5.877e-5],[0,.1581,.01820,.001548,7.772e-5],4,1.569,.1348),2.855863048815)]:
        row=numerical(*values,73)
        print(json.dumps(row))
        check(abs(row['iota_N']-target)<1e-8,'reference reduced transform')

if __name__=='__main__':
    exact()
    audit()
