#!/usr/bin/env python3
"""Independent Wave 7 checks. Standard library only, offline, no external code or inputs.

Use physical frame rates and fields instead of canonical momenta. The 5D
stress runs use Decimal. The longer benchmark replays and 4D controls use
floats. No step projects the data back onto a constraint.
"""
import math
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from itertools import product

getcontext().prec = 44
SQ = math.sqrt


def need(ok, message):
    if not ok:
        raise ArithmeticError(message)


def rk4(fun, state, dt):
    half = dt/2
    def move(speed, h):
        return tuple(x+h*v for x, v in zip(state, speed, strict=True))
    a = fun(state)
    b = fun(move(a, half))
    c = fun(move(b, half))
    d = fun(move(c, dt))
    return tuple(x+dt*(p+2*(q+r)+s)/6 for x,p,q,r,s in
                 zip(state,a,b,c,d, strict=True))


def step(fun, state, dt):
    # One Richardson extrapolation of classical RK4, with unchanged endpoint.
    full = rk4(fun, state, dt)
    pair = rk4(fun, rk4(fun, state, dt/2), dt/2)
    return tuple(b+(b-a)/15 for a,b in zip(full,pair, strict=True))


def sphere(r):
    x,y,z = r
    n = 2*x/(y*z), 2*y/(z*x), 2*z/(x*y)
    ric = tuple((v*v-(n[i-1]-n[i-2])**2)/2 for i,v in enumerate(n))
    return n, ric


def invariants(y, cap, q):
    a,x,v,b,l0,l1,l2,l3,t,d,e,f,m,k,u,ph = y
    A,B,C = sorted((x*x,v*v,b*b))
    n, ric = sphere((x,v,b))
    w = (t*(x/v-v/x))**2/2
    scal = sum(ric)-w
    sh = l0*l0+l1*l1+l2*l2+l3*l3 + d*d/2
    rad = e*e+f*f+m*m
    vol = x*v*b
    return (sh+rad-scal-u, sh+rad+abs(scal)+abs(u),
            e*vol-q, k*k-4*u*(1-u/cap)/3, l0+l1+l2+l3,
            A,B,C,w,n,sh,rad,vol)


def rates(y, cap):
    # lengths, trace-free principal rates, w/a, b*w_dot/(2a),
    # longitudinal electric, transverse electric, magnetic, K, E(phi), phi
    a,x,v,b,l0,l1,l2,l3,t,d,e,f,m,k,u,ph = y
    n, (rx,ry,rz) = sphere((x,v,b))
    delta = (x/v-v/x)**2
    skew = t*t*((x/v)**2-(v/x)**2)/2
    spin = d*d/2
    longitudinal, transverse, mag = e*e, f*f, m*m
    force = (t*t*delta/2-spin-longitudinal,
             -rx-skew+mag, -ry+skew+mag, -rz+spin-transverse)
    mean = sum(force)/4
    shear = l0,l1,l2,l3
    h0,h1,h2,h3 = (k/4+j for j in shear)
    stretch = tuple(g-mean-k*j for g,j in zip(force,shear,strict=True))
    phi_rate = sum(s*s for s in shear)+spin+(2*(longitudinal+transverse)+mag+u)/3
    return (a*h0, x*h1, v*h2, b*h3, *stretch,
            2*d/b-h0*t, -2*t*delta/b-2*e*f-(h1+h2+2*h3)*d,
            -(h1+h2+h3)*e, e*d-n[2]*m-(h0+h1+h2)*f, n[2]*f-(h1+h2)*m,
            (2*u/cap-1)*phi_rate, -3*k*phi_rate/2, phi_rate)


def exact():
    # Identity tests over Q, including states away from the constraint.
    count = 0
    for x,y,b in product(map(F,('1/7','1/2','1','3/2','11')), repeat=3):
        A,B,C = sorted((x*x,y*y,b*b))
        n,ric = sphere((x,y,b))
        num = sum(ric)*A*B*C
        gap = 2*(A+B-C)**2
        need(num == 8*A*B-gap, 'curvature identity')
        need(6*C*C-num == 4*C*(2*C-A-B)+2*(A-B)**2, 'largest axis gap')
        # The Schur estimate for the symmetric numerator
        # is proved separately. Check its consequence without radicals.
        need(num**3 <= 216*(A*B*C)**2, 'geometric mean')
        for sign in (-1,1):
            state = (F(2),x,y,b,F(1,3),F(-2,3),F(1,7),F(4,21),
                     F(3,4)*sign,F(5,6),F(1,4),F(-3,5),F(2,9),F(3,8),F(11,3),F(1))
            cap = F(9)
            velocity = rates(state,cap)
            a,x0,y0,b0,s0,s1,s2,s3,t,d,e,f,m,k,u,ph = state
            h = tuple(velocity[i]/state[i] for i in range(4))
            dn = [n[i]*(2*h[i+1]-sum(h[1:])) for i in range(3)]
            dscal = sum(z*(sum(n)-2*j) for z,j in zip(dn,n,strict=True))
            dw = t*velocity[8]*(x/y-y/x)**2 + t*t*((x/y)**2-(y/x)**2)*(h[1]-h[2])
            denergy = 2*sum(state[i]*velocity[i] for i in (4,5,6,7,10,11,12))+d*velocity[9]
            dc = denergy-dscal+dw-velocity[14]
            need(dc == -k*invariants(state,cap,F(1))[0]/2, 'Hamiltonian derivative')
            need(2*k*velocity[13] == 4*(1-2*u/cap)*velocity[14]/3, 'clock derivative')
            need(velocity[10]+sum(h[1:])*e == 0 and sum(velocity[4:8]) == 0, 'flux, trace')
            need((velocity[9]+d*(h[1]+h[2]+2*h[3]))*x*y*b*b/2 ==
                 -b*t*(x*x-y*y)**2/(x*y)-e*x*y*b*b*f, 'torque')
            count += 1
    print('Exact rational off-shell checks:',count,'states. Curvature, two gaps, torque, flux, trace, clock and dC/dt = -KC/2.')
    # Shape with zero curvature gap in the unsimplified estimate 8/C.
    need(8*3*4-2*(3+4-7)**2 == 8*3*4,'8 sharp for curvature')
    for r in (F(1,1000),F(1),F(1000)):
        cap = F(3)
        q2 = cap*r**6+6*r**4
        need((cap+sum(sphere((r,r,r))[1]))*r**6 == q2, 'round equality')
    # Fixed cap=1 and q=1, axes (1/N,N,N). Tiny minimum, admissible.
    for j in (2,100,10**6):
        r = F(1,j),F(j),F(j)
        need(1+sum(sphere(r)[1])-F(1,j*j)>0,'pancake family')


def positive_floor(cap, q, coeff):
    # Return the radius at which cap*r^6 + coeff*r^4 = q^2
    lo,hi = q-q, abs(q)+1
    for _ in range(180):
        r = (lo+hi)/2
        if r**4*(cap*r*r+coeff) < q*q:
            lo = r
        else:
            hi = r
    return (lo+hi)/2


def initial(axes, cap, q, J, twist, f, m, at_cap, weight):
    x,y,b = axes
    zero = x-x
    e = q/(x*y*b)
    d = 2*J/(x*y*b*b)
    u = cap if at_cap else zero
    budget = u+sum(sphere(axes)[1])-(twist*(x/y-y/x))**2/2-d*d/2-e*e-f*f-m*m
    need(budget > 0,'inadmissible initial slice')
    scale = (budget/sum(w*w for w in weight)).sqrt()
    # phi starts at the cap (or zero), and is evolved separately
    pi = D('3.1415926535897932384626433832795028841971694')
    ph = pi*(cap/3).sqrt() if at_cap else zero
    return (zero+1,*axes,*(scale*w for w in weight),twist,d,e,f,m,zero,u,ph)


def monitor(y,cap,q,r6,root):
    dc,scale,dq,dk,tr,A,B,C,w,n,sh,rad,volume = invariants(y,cap,q)
    need(min(y[:4]) > 0, 'lost positive length')
    need(C >= r6*r6 and volume >= r6**3, 'charged floor violation')
    need(sh+rad+w <= (cap+8/C)*(1+type(cap)('1e-6')), 'rate bound')
    err = abs(dc)/scale, abs(dq/q), abs(dk)/cap, abs(tr)/root(cap)
    # Include max structure coefficient, angular connection and clock.
    freq = root(cap)+max(n)+root(sh+rad+w)+abs(y[8])*(y[1]/y[2]+y[2]/y[1])
    return err, freq, min(y[1:4]), max(y[1:4]), volume, abs(dc)


def integrate(y,cap,q,end,spacing,precise):
    root = D.sqrt if precise else SQ
    r6 = positive_floor(cap,q,6)
    t = q-q
    worst = (t,)*4
    minima = (math.inf,)*3
    peak_abs = t
    steps = 0
    left = best_window = None
    min_node = math.inf
    def rhs(z):
        return rates(z,cap)
    while True:
        errs,rate,small,large,vol,raw = monitor(y,cap,q,r6,root)
        worst = tuple(map(max,worst,errs))
        peak_abs = max(peak_abs,raw)
        minima = tuple(map(min,minima,(small,large,vol)))
        dt = min(spacing/rate,end-t)
        if large < min_node:
            min_node = large
            best_window = (left,y,dt)
        if t == end:
            break
        left = (y,dt)
        y = step(rhs,y,dt)
        t += dt
        steps += 1
        need(steps < 1500000,'step budget')
    if not precise:
        # The largest axis can have a cusp where the active axis switches.
        # Refine on both adjacent steps by direct integration to each trial time.
        prev,mid,dt = best_window
        windows = [] if prev is None else [prev]
        if dt > 0:
            windows.append((mid,dt))
        for start,length in windows:
            lo,hi = 0.,length
            def top(h):
                return max(step(rhs,start,h)[1:4])
            for _ in range(44):
                x1,x2 = (2*lo+hi)/3,(lo+2*hi)/3
                f1,f2 = top(x1),top(x2)
                if f1 < f2:
                    hi = x2
                else:
                    lo = x1
                min_node = min(min_node,f1,f2)
        minima = minima[0],min_node,minima[2]
    return y,minima,worst,steps,peak_abs


def decimal_cases():
    # length triplet, cap, q, J, twist ratio, transverse electric, magnetic,
    # initial E=cap?, independent shear direction, endpoint.
    cases = (
        ('hierarchy',('128','1','.0078125'),'1e9','1e-8','.2','.03','12','-3',True, (1,1,1,-3),'.0001'),
        ('spin',('40','25','30'),'10','1e-9','1000000','1.5','.2','-.3',True, (1,-2,2,-1),'1.2'),
        ('pancake',('0.0001','10000','10000'),'1','1','1','1e-10','0','0',True,(1,-3,1,1),'.0005'),
        ('charge',('.351','.36','.355'),'30','.3','.009','-.4','.8','.5',True, (3,-1,-1,-1),'.45'),
        ('tiny',('.001','.0011','.0013'),'1e8','1e-6','1e-10','3','-20','15',False, (3,-1,-1,-1),'.00045'),
        ('axial',('1.1','1.1','1.3'),'30','.3','2','.2','.3','0',False, (2,-1,-1,0),'1.8'),
    )
    print('Decimal precision',getcontext().prec,'digits. Two spacings, extrema over accepted nodes.')
    for name,r,c,q,j,t,f,m,turn,weights,end in cases:
        c,q,j,t,f,m,end = map(D,(c,q,j,t,f,m,end))
        y = initial(tuple(map(D,r)),c,q,j,t,f,m,turn,weights)
        coarse,cm,_,nc,_ = integrate(y,c,q,end,D('.012'),True)
        fine,mins,err,nf,raw = integrate(y,c,q,end,D('.006'),True)
        change = max(abs(x-v)/(1+abs(v)) for x,v in zip(coarse,fine,strict=True))
        shift = max(abs(u/v-1) for u,v in zip(cm,mins,strict=True))
        need(change<D('5e-8') and shift<D('2e-4') and max(err)<D('1e-11'),name+' resolution')
        a,x,v,b = fine[:4]
        jf = fine[9]*x*v*b*b/2
        if name == 'axial':
            need(abs(jf+q*fine[12]*x*v/2-j)<D('1e-9'),'axial total spin')
        print(f'{name:10} T={end} N={nc}/{nf} minAxis={mins[0]:.9g} minMax={mins[1]:.9g} minV3={mins[2]:.9g} Jf={jf:.9g}')
        print(f'  |C|={raw:.3E} relC={err[0]:.3E} relQ={err[1]:.3E} clock={err[2]:.3E} trace={err[3]:.3E} deltaEnd={change:.3E} deltaMin={shift:.3E}')


def replay():
    print('Published initial conditions, independent frame evolution to exact T (binary64).')
    for j,c,beta,q,end,ref in ((2.,30.,.2,.1,12.,.225),(2.,30.,.2,.5,12.,.449),
                                (.4,1000.,.3,.02,4.,.100),(.4,1000.,.05,.1,7.,.244),
                                (0.,30.,.2,.3,8.,.337)):
        R = (2+SQ(4-3*j*j/8))/3
        r = SQ(R)
        b = SQ(R+j*j/(8*R))
        a = r*SQ(2/R-1-j*j/(8*R*R))/b
        x,v = r*math.exp(beta),r*math.exp(-beta)
        z = (R-j*j/(8*R))/(b*b)
        d,e = 2*j/(R*b*b),q/(R*b)
        s = SQ((sum(sphere((x,v,b))[1])-d*d/2-e*e)/((2+z)**2+2+z*z))
        init = (a,x,v,b,(2+z)*s,-s,-s,-z*s,0.,d,e,0.,0.,0.,0.,0.)
        rows = []
        for h in (.036,.018):
            y,mins,err,count,raw = integrate(init,c,q,end,h,False)
            jf = y[9]*y[1]*y[2]*y[3]**2/2
            rows.append((mins[1],jf,err[0],count))
            need(abs(mins[1]-ref)<.001 and max(err)<1e-6,'table replay')
        need(abs(rows[0][0]-rows[1][0])<1e-6,'replay extrema')
        need(abs(rows[0][1]-rows[1][1])<1e-5 and rows[1][2]<1e-8,'spin convergence')
        print(f'J={j} Ec={c} beta={beta} q={q} T={end} floor8={positive_floor(c,q,8):.7f} floor6={positive_floor(c,q,6):.7f}')
        for least,jf,res,n in rows:
            print(f'  N={n} minMax={least:.9f} Jf={jf:.9f} relC={res:.3e}')


def linear(q,cap,h,targets):
    # k=0, L=6. Physical components relative to a unit axial harmonic.
    # X=r*W/a, D=r*Wdot/a, Y=U/r, Z=Udot/r. See report for the action.
    r0 = (3+SQ(9-8*q*q))/4
    inv = 1/r0
    s = inv*SQ((1-(q*inv)**2)/3)
    w = SQ(2/(3*cap))
    L = 6
    unit = 1/SQ(L)
    state = (inv,s,0.,unit,3*s*unit,0.,0.,0.,0.,unit/2,0.,
             0.,inv,0.,0.,0.,0.,0.,inv/2)
    def flow(z):
        j,s,angle = z[:3]
        k = -math.sin(2*angle)/(2*w)
        g = k/3-s
        a = k/3+2*s
        curv = j*j
        e = q*curv
        out = [-g*j, -k*s+(curv-2*e*e)/3, w*(9*s*s-curv+2*e*e)]
        for i in range(3,19,4):
            X,Dw,Y,Z = z[i:i+4]
            out.extend((Dw-3*s*X, -3*g*Dw-(L-2)*curv*X-4*e*Z,
                        Z-g*Y, -(a+g)*Z+e*Dw-L*curv*Y))
        return out
    time = 0.
    maxima = [0.]*4
    error = 0.
    for until in targets:
        while time < until:
            j,s,ang = state[:3]
            dt = min(until-time,h/(4*j+3*abs(s)+abs(math.sin(ang))/w))
            state = step(flow,state,dt)
            time += dt
            j,s,ang = state[:3]
            error = max(error,abs(6*s*s-2*j*j+2*(q*j*j)**2-cap*math.sin(ang)**2))
            maxima = [max(v,abs(state[i]/unit)) for v,i in zip(maxima,range(3,19,4),strict=True)]
        yield state[2]/math.pi,maxima,error


def wave_check():
    for q,c,targets in ((.9,30.,(8.,40.,1000.)),(.5,100.,(3.,)),(.2,300.,(3.,))):
        a,b = [list(linear(q,c,h,targets)) for h in (.024,.012)]
        for t,(p,lo,err),(phase,hi,res) in zip(targets,a,b,strict=True):
            delta = max(abs(x-y)/(1+y) for x,y in zip(lo,hi,strict=True))
            print(f'linear Q={q} T={t} phase={phase:.8f} max|sqrt(6)X| per column:',
                  *(f'{v:.8g}' for v in hi),f' relShift={delta:.2e} |C|={res:.2e}')
            need(delta < .001 and res < 1e-6,'linear refinement')
            if q == .9:
                need(abs(max(hi)/{8.:161,40.:3500,1000.:240000}[t]-1)<.03,'linear benchmark')


def legendre(x, n):
    p = [1.,x]
    for i in range(2,n+1):
        p.append(((2*i-1)*x*p[-1]-(i-1)*p[-2])/i)
    return p


def quad(n):
    for i in range(n):
        x = math.cos(math.pi*(i+.75)/(n+.5))
        for _ in range(12):
            poly = legendre(x,n)
            dp = n*(poly[-2]-x*poly[-1])/(1-x*x)
            step_size = poly[-1]/dp
            x -= step_size
            if abs(step_size)<3e-16:
                break
        yield x,2/((1-x*x)*dp*dp)


def initial_conformal(q,eps,degree):
    # Round conformal seed, TT mixed shear, fixed densitized longitudinal E.
    # Solve for psi-1 by preconditioning with the linearized round operator.
    r = (3+SQ(9-8*q*q))/4
    electric = 2*(q/r)**2
    shear = 2-electric
    peak = shear*eps/(1-eps)
    mu = 2+7*shear+3*electric
    modes = range(0,degree+1,2)
    def data(x):
        return shear+4*peak*x*x*(1-x*x),legendre(x,degree)[::2]
    grid = [(w,*data(x)) for x,w in quad(2*degree+4)]
    def dot(v,z):
        return math.fsum(a*b for a,b in zip(v,z,strict=True))
    coeff = [0.]*len(modes)
    for _ in range(32):
        rhs = []
        for w,S,basis in grid:
            dpsi = dot(coeff,basis)
            psi = 1+dpsi
            rhs.append(w*(S*psi**-7+electric*psi**-3-2*psi+mu*dpsi))
        update = [(2*j+1)*math.fsum(v*row[2][i] for v,row in zip(rhs,grid,strict=True))/
                  (2*(8*j*(j+1)+mu)) for i,j in enumerate(modes)]
        change = max(abs(a-b) for a,b in zip(update,coeff,strict=True))
        coeff = update
        if change < 1e-16:
            break
    area = 2*math.pi*r*r*math.fsum(w*(1+dot(coeff,z))**4 for w,_,z in grid)
    weighted = [a*(8*j*(j+1)+2) for j,a in zip(modes,coeff,strict=True)]
    residual = 0.
    for i in range(251):  # off grid, including equator and pole
        S,basis = data(i/250)
        psi = 1+dot(coeff,basis)
        need(psi>=1-1e-14, 'conformal lower barrier')
        residual = max(residual,abs(2+dot(weighted,basis)-S*psi**-7-electric*psi**-3))
    return area,residual,SQ(8*peak/9)


def prereg():
    print('Initial slices only. Area, dimensionless Hamiltonian residual, shear column scale.')
    for q,c in ((.9,30.),(.5,100.),(.2,300.)):
        floor = 8*math.pi*q*q/(1+SQ(1+2*c*q*q))
        for eps in (.0001,.01,.1):
            coarse = initial_conformal(q,eps,16)
            area,error,fac = initial_conformal(q,eps,28)
            need(abs(area/coarse[0]-1)<1e-12 and area>floor and error<1e-11,'initial constraint')
            print(f'Q={q} Ec={c} eps={eps} floor={floor:.9f} A0={area:.9f} err={error:.2e} r0*D0={fac:.8g}')


def phase_sample(q,c,phase,spacing,twist=False):
    # Clock phase is monotone. Use proper time, localize the final crossing.
    r = (3+SQ(9-8*q*q))/4
    s0 = SQ(1-(q/r)**2)/(SQ(3)*r)
    w = SQ(2/(3*c))
    target = math.pi*phase
    y = (r,s0,0.,0.,0.,1/r if twist else 0.,0.,0.)
    def rhs(y):
        r,s,ang,t,X,Dw,Y,Z = y
        k = -math.sin(2*ang)/(2*w)
        E = c*math.sin(ang)**2
        g = k/3-s
        j = 1/(r*r)
        return (g*r,(1-2*q*q*j)*j/3-k*s, w*(j+3*s*s+E),1.,
                Dw-3*s*X,-3*g*Dw-4*j*(X+q*Z), Z-g*Y, j*(q*Dw-6*Y)-(2*k/3+s)*Z)
    for _ in range(40000):
        r,s,ang = y[:3]
        h = spacing/(4/r+3*abs(s)+abs(math.sin(ang))/w)
        trial = step(rhs,y,h)
        if trial[2] >= target:
            left,right = 0.,h
            for _ in range(45):
                mid = (left+right)/2
                if step(rhs,y,mid)[2] < target:
                    left = mid
                else:
                    right = mid
            return step(rhs,y,right)
        y = trial
    raise ArithmeticError('phase step limit')


def phase_checks():
    print('Expanding-side test: root bracket signs, exit r*s at first scan point')
    for n,c,root,sample in ((1,1,.688087362856,.6885),(1,10,.383819633630,.3842),
                            (1,100,.189535670511,.1897),(1,1000,.089867339446,.0899),
                            (2,10,.186045124289,.1862),(2,100,.073319267349,.0734)):
        lo,hi,point = [phase_sample(q,c,n,.045) for q in (root-1e-7,root+1e-7,sample)]
        need(lo[1]>0>hi[1] and point[1]<0 and point[0]>sample,'threshold test')
        print(f'n={n} Ec={c} near {root:.9f} +/- 1e-7: s={lo[1]:+.4e},{hi[1]:+.4e} sample={sample} rs={point[0]*point[1]:+.7g}')
    for q,c in ((.9,30.),(.5,100.),(.2,300.)):
        for phase in (1.,1.9):
            a,b = [phase_sample(q,c,phase,h,True) for h in (.024,.012)]
            shift = max(abs(u-v)/(1+abs(v)) for u,v in zip(a,b,strict=True))
            print(f'  Q={q} phase={phase} t={b[3]:.8g} signed shear column sqrt(6)*X={SQ(6)*b[4]:.9g} shift={shift:.2e}')
            need(shift<1e-5,'phase target refinement')


def independent_curvature():
    # Sum sectional curvature directly in the invariant basis {Z,X1,X2,X3}
    # with a non-diagonal metric. Allow all three components of the twist.
    count = 0
    for r in ((1,1,1),(3,5,4),(8,2,12),(1,2,200)):
        for twist in ((0,0,0),(0,0,5),(-2,3,4)):
            t = tuple(map(F,twist))
            a = F(5,3)
            u = tuple(F(z*z,4) for z in r)
            ids = range(4)
            g = [[F(0) for _ in ids] for _ in ids]
            ig = [[F(0) for _ in ids] for _ in ids]
            g[0][0],ig[0][0] = a*a,1/(a*a)
            for i in range(3):
                g[0][0] += u[i]*t[i]**2
                g[0][i+1] = g[i+1][0] = u[i]*t[i]
                g[i+1][i+1] = u[i]
                ig[0][i+1] = ig[i+1][0] = -t[i]/a**2
                for j in range(3):
                    ig[i+1][j+1] = t[i]*t[j]/a**2+int(i==j)/u[i]
            # Brackets, lower-index Koszul identity, then full Riemann contraction
            def bracket(i,j):
                if i*j == 0 or i == j:
                    return 0,0
                return 6-i-j,1 if (j-i)%3 == 1 else -1
            def lower(i,j,k):
                p,sign = bracket(i,j)
                return sign*g[p][k]
            G = {(i,j,k):sum((lower(i,j,h)-lower(j,h,i)+lower(h,i,j))*ig[h][k]/2
                              for h in ids) for i,j,k in product(ids,repeat=3)}
            curvature = F(0)
            for i,j,k in product(ids,repeat=3):
                p,sign = bracket(i,j)
                term = sum(G[j,k,h]*G[i,h,i]-G[i,k,h]*G[j,h,i] for h in ids)-sign*G[p,k,i]
                curvature += ig[j][k]*term
            deficit = sum(t[i]**2*(u[i-1]-u[i-2])**2/(2*a*a*u[i-1]*u[i-2]) for i in range(3))
            need(curvature == sum(sphere(tuple(map(F,r)))[1])-deficit,'non-orthogonal curvature')
            count += 1
    print('Direct non-diagonal metric contraction:',count,'exact checks including three-component twists.')


def area_checks():
    q = D('0.73')
    for c in map(D, ('0','1e-35','1e-3','1','30','1e8')):
        z = 2*q*q/(1+(1+2*c*q*q).sqrt())
        need(abs(c*z*z+2*z-2*q*q)<D('1e-40'), 'area quadratic')
        if c < D('1e-30'):
            need(abs(z-q*q)<D('1e-32'),'Maxwell limit')
    # Equal weights, signed normal fluxes. 16*pi*rho is the source term.
    fields = [D(0), D(2)]
    bi = lambda x: 4*((1+x*x).sqrt()-1)
    mean = lambda f: sum(map(f,fields))/2
    need(mean(lambda x:2*x*x) > 2,'Maxwell Jensen')
    need(bi(D(1)) < mean(bi) < bi(D(2).sqrt()),'Born-Infeld Jensen variables')
    need(mean(lambda x:2*x*x/(1+x*x)) < D(1),'nonconvex comparison')
    # A separate theory: b=1, Q=1, r^2=3/4 gives BI source 8/3, R=8/3
    need(abs(bi(D(4)/3)-D(8)/3)<D('1e-40'),'Born-Infeld cylinder')
    need(D(1)*D('.75')**2+2*D('.75')>2, 'clock parameter changes floor')
    need(D('.5')*D('.75')**2+2*D('.75')<2, 'BI fails Maxwell floor for cap 1/2')
    # GR pure trace data on a cylinder at r^2=1/2
    need(F(2)/F(1,2)==2*F(2)**2-F(2,3)*6,'nonmaximal GR test')
    print('Area quadratic, Maxwell and BI flux tests, nonconvex control and pure-trace GR control pass.')


def joint_tail():
    # Analytic longitudinal frequency integral and discrete telescoping tail.
    g = F(3,7)
    for n in (1,7,43,101):
        m = n+100
        series = sum(F(2*l+1,6*l**3*(l+1)**3)/g**6 for l in range(n,m))
        # Compare to a strict integral bound on k-integrated tails.
        need(series < F(1,2)/g**6*(F(1,n**5)+F(1,4*n**4)), 'square tail')
        linear_sum = sum(F(2*l+1,l*l*(l+1)**2) for l in range(n,m))
        need(linear_sum == F(1,n*n)-F(1,m*m), 'thermal tail telescope')
    for k in (1e-8,.01,1.,5.,40.):
        n = 1/math.expm1(2*math.pi*k)
        need(abs(2*math.sinh(math.pi*k)*SQ(n*(n+1))-1)<1e-14,'thermal factor')
    # Integrated square tails and weighted linear terms, no fitted exponent.
    for l in (100,10000):
        def terms(j):
            lam = j*(j+1)
            return (2*j+1)/lam**3,(2*j+1)/lam**2,1/(1+lam)**2
        ratios = tuple(y/x for x,y in zip(terms(l),terms(2*l),strict=True))
        print('UV l=',l,'doubling ratios: integrated square summand, cross envelope, local mixing:',
              *(f'{v:.9f}' for v in ratios))
        need(max(abs(2**p*v-1) for v,p in zip(ratios,(5,3,4),strict=True))<.02,'UV powers')


def main():
    area_checks()
    independent_curvature()
    exact()
    joint_tail()
    prereg()
    phase_checks()
    wave_check()
    decimal_cases()
    replay()
    print('PASS: independent analytic controls and finite numerical checks')


if __name__ == '__main__':
    main()
