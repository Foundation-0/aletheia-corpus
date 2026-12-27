#!/usr/bin/env python3
"""Independent audit. Standard library only. Inputs are the reported data, never solver code.
Use SI unless a variable explicitly carries a unit. The transient uses MPa and A/m².
"""
from pathlib import Path
import hashlib
import json
import math
from functools import lru_cache
from math import (pi, sqrt, exp, expm1, log, sin, cos, tan, sinh, cosh, tanh,
                  asinh, atan, fsum)

ROOT = Path(__file__).resolve().parent
F, R, V = 96485.33212, 8.314462618, 13e-6
TOUGH = {"LLZO": 1e6, "LPSCl": 230000.0}
D = 20e-6
POWER = 6.6


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def close(x, y, tol, what):
    require(math.isfinite(x) and abs(x-y) <= tol*abs(y), what)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def solve(matrix, rhs):
    """Partial pivoting for the small dense systems."""
    a = [list(row)+[value] for row, value in zip(matrix, rhs, strict=True)]
    n = len(a)
    for k in range(n):
        i = max(range(k, n), key=lambda j: abs(a[j][k]))
        a[i], a[k] = a[k], a[i]
        row = a[k]
        require(abs(row[k]) > 1e-25, "singular matrix")
        for r in a[k+1:]:
            if r[k]:
                m = r[k]/row[k]
                for j in range(k+1, n+1):
                    r[j] -= m*row[j]
    out = [0.]*n
    for k in reversed(range(n)):
        out[k] = (a[k][n]-dot(a[k][k+1:n], out[k+1:]))/a[k][k]
    return out


@lru_cache(None)
def quadrature(n):
    """Gauss integration on the unit interval, generated from the recurrence."""
    rule = []
    for i in range(n):
        x = cos(pi*(i+.75)/(n+.5))
        for _ in range(14):
            v, u = 1., x
            for k in range(2, n+1):
                v, u = u, ((2*k-1)*x*u-(k-1)*v)/k
            df = n*(v-x*u)/(1-x*x)
            x -= u/df
            if abs(u/df) < 2e-16:
                break
        rule.append(((1+x)/2, 1/((1-x*x)*df*df)))
    return sorted(rule)


# Fett & Munz, KfK 5290, eqs. 3.1.1-4, 3.1.8. Differentiate the
# truncated opening at fixed x, retaining its final term.
OPENING = (1, -.1437181, .0199656, .0196651, .0118558, .0062537, .0029935,
           .0012562, .0003899, -.0000097, -.0001718, -.0002189, -.0002149,
           -.0001909, -.0001618, -.0001338, -.0001095, -.0000893, -.0000728,
           -.0000595, -.0000487, 0.)
WEIGHT = [1.] + [(2*i+1)*c-(2*i-3)*OPENING[i-1] for i, c in enumerate(OPENING) if i]
LEAD = 2*sqrt(2/pi)


def poly(c, x):
    y = 0.
    for t in reversed(c):
        y = y*x+t
    return y


def primitive(t, shift=0):
    """Integral of 2t h(1-t²) t^(2 shift) from 0 to t."""
    return LEAD*t**(1+2*shift)*poly(PRIM[shift], t*t)


PRIM = [[v/(2*i+2*k+1) for i, v in enumerate(WEIGHT)] for k in (0, 1)]
U = primitive(1)
L = U - primitive(1, 1)


def hat(a, x):
    """Exact weights for affine segments of stress. Zero outside the knots."""
    out = [0.]*len(x)
    if a <= x[0]:
        return out
    root = sqrt(a)
    t = sqrt(1-x[0]/a)
    f, g = primitive(t), primitive(t, 1)
    for k, (left, right) in enumerate(zip(x, x[1:])):
        if left >= a:
            break
        t = sqrt(max(0., 1-right/a))
        h, j = primitive(t), primitive(t, 1)
        total = root*(f-h)
        first = a*(total-root*(g-j))
        out[k] += (right*total-first)/(right-left)
        out[k+1] += (first-left*total)/(right-left)
        f, g = h, j
    return out


def strip_kernel(x, y, rule):
    """Back-face correction to normal stress due to unit half opening.
    Coordinates divided by strip width. Fourier transform parallel to the face.
    See AUDIT_FINDINGS.md for the biharmonic Green function construction.
    """
    values = []
    for k, w in rule:
        b, c = k*y, k*x
        A = (k-b-1)*exp(b-k)+(1-b+(3-2*b)*k)*exp(-k-b)
        B = (2-k+b)*exp(b-k)+(2-b-(3-2*b)*k)*exp(-k-b)
        s, h = sinh(k), cosh(k)
        det = s*s-k*k
        C = (A*(s+k*h)-B*k*s)/det
        E = (A*k*s+B*(s-k*h))/det
        values.append(w*k*(E*(2*cosh(c)+c*sinh(c))-C*(sinh(c)+c*cosh(c))))
    return fsum(values)/(2*pi)


def cardinal(nodes, x):
    return [math.prod((x-t)/(u-t) for t in nodes if t != u) for u in nodes]


def finite(ratio, n, nk, correction=False):
    """Effective quadrature for polynomial tractions via uncracked strip images.
    C_ij = integral of K_i(z) K_j(z) dz is the reciprocal half-opening compliance.
    """
    nodes = [x for x, _ in quadrature(n)]
    def weights(z):
        row = [0.]*n
        for t, w in quadrature(22+n):
            v = sqrt(z)*LEAD*w*poly(WEIGHT, t*t)
            for i, y in enumerate(cardinal(nodes, z*(1-t*t))):
                row[i] += v*y
        return row
    G = [[0.]*n for _ in nodes]
    for z, w in quadrature(n+1):
        q = weights(z)
        for i in range(n):
            for j in range(n):
                G[i][j] += w*q[i]*q[j]
    rule = [(a+(b-a)*x, (b-a)*w) for a, b in ((0, 1), (1, 5), (5, 15), (15, 40))
            for x, w in quadrature(nk)]
    M = [[ratio**2*strip_kernel(ratio*x, ratio*y, rule) for y in nodes] for x in nodes]
    require(max(abs(M[i][j]-M[j][i]) for i in range(n) for j in range(n)) < 1e-8, "reciprocity")
    # Adjoints of the effective load equation f = p + M G f.
    row = solve([[(i == j)-dot(G[i], col) for j, col in enumerate(zip(*M))]
                 for i in range(n)], weights(1))
    if correction:
        # Volume traction q=M^T row. Convert to a polynomial for K_z(q).
        q = [dot(row,col) for col in zip(*M)]
        coefficients = solve([[x**j for j in range(n)] for x in nodes],q)
        def intensity(z):
            return sqrt(z)*fsum(LEAD*w*poly(WEIGHT,t*t)*poly(coefficients,z*(1-t*t))
                                for t,w in quadrature(32))
        return intensity
    return nodes, row


def benchmark(data):
    close(U, data["m0"], 2e-5, "uniform moment")
    close(L, data["m1"], 3e-6, "linear moment")
    close(U/sqrt(pi), data["Y0"], 2e-5, "uniform factor")
    close(L/sqrt(pi), data["Y1"], 3e-6, "linear factor")
    c = POWER/(POWER+1)*(U-LEAD*sum(v/(2*i+3+2/POWER) for i, v in enumerate(WEIGHT)))
    close(c, data["creep"], 3e-6, "creep moment")
    rows = []
    for r in (.04, .2):
        nodes, h = finite(r, 9, 20)
        y, hl = sum(h), dot(h, nodes)
        xx, hh = finite(r, 6, 12)
        close(y, sum(hh), 2e-7, "strip refinement")
        close(hl, dot(hh, xx), 2e-7, "strip linear refinement")
        # KfK 5290 Table 5 and Eq. 3.1.18, plus Tada's trigonometric fit.
        tab = [(0.498, 2.4463, .0700, 1.3187, -3.067),
               (.5416, -5.0806, 24.3447, -32.7208, 18.1214),
               (-.19277, 2.55863, -12.6415, 19.7630, -10.986)]
        fett = [1]+[poly(v, r)/(1-r)**1.5 for v in tab]
        yf = LEAD*sum(v/(2*i+1) for i, v in enumerate(fett))
        lf = LEAD*sum(2*v/((2*i+1)*(2*i+3)) for i, v in enumerate(fett))
        t = pi*r/2
        tada = sqrt(pi*tan(t)/t)*(.752+2.02*r+.37*(1-sin(t))**3)/cos(t)
        close(y, tada, .01, "finite plate vs Tada")
        close(y, yf, .02, "finite plate vs Fett")
        close(hl, lf, .02, "finite ramp vs Fett")
        # The image correction to h(x) is the integral from z=x to 1 of
        # K_z(q) h(x/z)/sqrt(z) dz. Substitute z=x+(1-x)t².
        adj = finite(r,9,20,True)
        tip = {}
        for distance in (.01,1e-4,1e-6):
            increment = 0.
            for t,w in quadrature(24):
                z = 1-distance+distance*t*t
                increment += 2*distance*w*adj(z)*poly(WEIGHT,distance*t*t/z)
            tip[str(distance)] = 1+increment/poly(WEIGHT,distance)
        require(1<tip["1e-06"]<tip["0.0001"]<tip["0.01"], "strip tip asymptote")
        rows.append(dict(H_um=round(20/r), uniform=y, ramp=hl, Y=y/sqrt(pi),
                         strip_over_half_weight=tip,
                         Tada_m0=tada, Fett_m0=yf, Fett_m1=lf,
                         refinement=[abs(y-sum(hh)), abs(hl-dot(hh, xx))],
                         uniform_increase=y/U-1, ramp_increase=hl/L-1))
    return dict(m0=U, m1=L, creep=c, finite=rows, tip_limit=LEAD/2,
                tip_normalised={str(t):poly(WEIGHT,t) for t in (.01,1e-4,1e-6)})


def creep(T, hard=1):
    return exp(-37000/(R*T)-POWER*log(300000*hard))


def diffusion(T):
    return 0.038e-4*exp(-50208/(R*T))


def bv(j, T, resistance):
    return 2*R*T/F*asinh(j*resistance*F/(2*R*T))


def stripping(tc, mpa, radius=1e-6, second=False):
    T, p = tc+273.15, mpa*1e6
    force = p+1./radius
    length = 1/math.hypot(1e5, p/(.3*3.06*3.4e9*3.04e-10))
    transport = diffusion(T)
    if second:
        transport *= 1+250*exp(-4*4184/(R*T))
    # Exact transfer from zero flux at the back to the face.
    excess = expm1(force*V/(R*T))
    diff = transport*excess*tanh(30e-6/length)/length
    collapse = .001*radius*creep(T)*(force*1.5/POWER)**POWER
    return (diff+collapse)*F/(10*V), collapse*F/(10*V), length


def strip_checks(rows):
    out = []
    for r in rows:
        tc, mp = r['T'], r['sigma']
        current, closing, length = stripping(tc, mp)
        close(current, r['limit'], 1e-11, "stripping")
        # Finite difference admittance of a chain with reflecting end.
        # Central second difference on nodes with half control volumes at both ends.
        def chain(n):
            step = 30e-6/n/length
            y = step/2
            for _ in range(n-1):
                y = step+y/(1+step*y)
            return (step/2+y/(1+step*y))/tanh(30e-6/length)
        rich = (4*chain(8192)-chain(4096))/3
        close(rich, 1, 1e-6, "reflecting boundary")
        obs = {3:.2, 7:1}.get(mp)
        out.append(dict(T_C=tc, MPa=mp, total=current, closure=closing,
                        relative_bias=current/obs-1 if obs else None,
                        both_diffusion_terms=stripping(tc,mp,second=True)[0],
                        soft=stripping(tc,mp,.3e-6)[0], mesh_error=rich-1))
    return out


def interval_weights(edges, z):
    prev = primitive(1.)
    row = []
    for x in edges[1:]:
        v = primitive(sqrt(max(0., 1-x/z)))
        row.append((prev-v)*sqrt(z))
        prev = v
    return row


def elastic_cells(edges):
    """Energy derivative integrated over crack lengths for cell-average openings."""
    n = len(edges)-1
    C = [[0.]*n for _ in range(n)]
    for k, (x,y) in enumerate(zip(edges, edges[1:])):
        for t,w in quadrature(12):
            h = interval_weights(edges, x+(y-x)*t*t)
            for i in range(k+1):
                for j in range(k+1):
                    C[i][j] += 2*w*t*(y-x)*h[i]*h[j]/(edges[i+1]-edges[i])
    return C


def panel(x, a, b, same):
    """Closed log-panel integral including the self panel and its reflection."""
    if same:
        def H(t):
            return t*(log(abs(t))-1) if t else 0.
        return H(b-x)+H(b+x)-H(a-x)-H(a+x)
    def G(t):
        return t*(log(x*x+t*t)-2)+2*x*atan(t/x)
    return G(b)-G(a)


class Channel:
    """Finite-volume balance, piecewise constant boundary currents, implicit storage.
    The 10 micron LLZO pulse specimen. No face contact is allowed.
    """
    def __init__(self, n, hard, se="LLZO", um=10):
        self.n = n
        self.a, self.T = um*1e-6, 298.15
        self.asr, conductivity, compliance = ((2e-4, .05, (1-.26**2)/150e9) if se=="LLZO"
                                            else (5e-4, .25, (1-.33**2)/22e9))
        self.d = [.5-.5*cos(pi*i/n) for i in range(n+1)]
        self.mid = [(a+b)/2 for a,b in zip(self.d,self.d[1:])]
        count = n+5
        surf = [.08*expm1(i*log(2501)/count) for i in range(count+1)]
        self.surf = surf
        self.dx = [b-a for a,b in zip(self.d,self.d[1:])]+[b-a for a,b in zip(surf,surf[1:])]
        self.stress = interval_weights(self.d, 1.)
        self.C = [[z*self.a*1e6*compliance for z in row]
                  for row in elastic_cells(self.d)]
        self.K = self.a/conductivity
        self.Z = []
        for side, grid in enumerate((self.d,surf)):
            for l,r in zip(grid,grid[1:]):
                self.Z.append([-self.K/pi*panel((l+r)/2, a,b,side == j)
                               for j, edges in enumerate((self.d,surf))
                               for a,b in zip(edges, edges[1:])])
        self.c1 = 3**((POWER+1)/2)*creep(self.T,hard)/(POWER+2)*F/(V*self.a)
        self.c2 = diffusion(self.T)*F/(R*self.T*self.a)

    def gap(self, u):
        return [self.a*.01+dot(row,u[:self.n]) for row in self.C]

    def step(self, state, current, dt=None, previous=None):
        n, m = self.n, len(self.dx)
        old = self.gap(state) if previous is None else previous
        scale = F/(V*dt) if dt else 0.
        u = list(state)
        vt = 2*R*self.T/F
        for _ in range(60):
            gap = self.gap(u)
            require(min(gap)>1e-9, "contact in transient")
            # Flow toward the mouth, with zero tip flux. Pressure in MPa.
            residual = [self.dx[i]*(scale*(gap[i]-old[i])-u[n+i]) for i in range(n)]
            jac = [[scale*dx*v for v in row]+[0.]*(m+1) for dx,row in zip(self.dx,self.C)]
            for i in range(n):
                jac[i][n+i] = -self.dx[i]
                w = (gap[i]+gap[i-1])*.5 if i else gap[0]
                h = 1e6/self.a/(self.mid[i]-(self.mid[i-1] if i else 0.))
                g = (u[i]-(u[i-1] if i else 5.))*h
                a = self.c1*abs(g)**(POWER-1)*w**(POWER+2)
                b = self.c2*w
                q = (a+b)*g
                dw = ((POWER+2)*a+b)*g/w
                dq = [dw*(v+t)*.5 for v,t in zip(self.C[i],self.C[max(0,i-1)])]
                dq[i] += (POWER*a+b)*h
                residual[i] += q
                if i:
                    dq[i-1] -= (POWER*a+b)*h
                    residual[i-1] -= q
                for k,v in enumerate(dq):
                    jac[i][k] += v
                    if i:
                        jac[i-1][k] -= v
            # Unknown constant of potential is fixed by zero net excess current.
            currents = u[n:-1]
            for i, row in enumerate(self.Z):
                v = [0.]*n+row+[-1.]
                if i < n:
                    j = currents[i]
                    drop = u[i]*1e6*V/F-current*self.K*self.mid[i]
                    v[i] = 1e6*V/F
                else:
                    j = current+currents[i]
                    drop = 5e6*V/F
                f = j*self.asr/vt
                v[n+i] += self.asr/sqrt(1+f*f)
                residual.append(dot(row,currents)-u[-1]+drop+vt*asinh(f))
                jac.append(v)
            residual.append(dot(self.dx,currents))
            jac.append([0.]*n+self.dx+[0.])
            if max(map(abs,residual[:n]))<2e-8 and max(map(abs,residual[n:]))<2e-10:
                return u
            change = solve(jac, residual)
            factor = min(1., 150/max(1.,max(map(abs,change[:n]))))
            u = [x-factor*y for x,y in zip(u,change)]
        raise RuntimeError("transient failed to converge")

    def initial(self, current):
        return self.step([5.]*self.n+[0.]*(len(self.dx)+1),current)

    def intensity(self, state):
        return dot(self.stress,state[:self.n])*sqrt(self.a)*1e6

    def run(self, dc, period, phases, steps, tol=3e-6, accelerate=False):
        """March complete periods. Test the whole pressure and gap state for closure."""
        n = self.n
        base = self.intensity(dc)
        u = dc
        history = []
        for cycle in range(1, 161):
            start = u
            peak, mean, low, gapmin = -1e30, 0., 1e30, 1.
            for frac,j in phases:
                k = max(3,round(frac*steps))
                for _ in range(k):
                    u = self.step(u,j,period*frac/k)
                    K = self.intensity(u)
                    peak, mean, low = max(peak,K), mean+K*frac/k, min(low,K)
                    gapmin = min(gapmin,min(self.gap(u)))
            error = max(abs(a-b) for a,b in zip(start[:n],u[:n]))/max(map(abs,dc[:n]))
            if error<tol:
                return dict(peak=peak/base,mean=mean/base,minimum=low/base,cycles=cycle,
                            closure=error,min_gap_nm=gapmin*1e9,dc=base)
            if accelerate:
                # Anderson mixing of the end-to-start pressure residual.
                diff = [a-b for a,b in zip(u[:n],start[:n])]
                if history:
                    differences = [[a-b for a,b in zip(v,diff)] for v,_ in history]
                    norm = max(dot(v,v) for v in differences)
                    mix = solve([[dot(a,b)+(i==j)*norm*1e-12 for j,b in enumerate(differences)]
                                 for i,a in enumerate(differences)],[-dot(v,diff) for v in differences])
                history.append((diff,u[:n]))
                if len(history)>1:
                    for i in range(n):
                        u[i] += sum(c*(old[i]-u[i]) for c,(_,old) in zip(mix,history[:-1]))
                history = history[-6:]
        raise RuntimeError("no periodic state")


def profile(p):
    c = p["case"]
    close(c["KIc"], TOUGH[p["se"]], 1e-12, "material toughness")
    a = c['a']
    t = [sqrt(max(0.,1-x/a)) for x in p["x"]]+[1.]
    v = p['p']+[c['sigma']]
    require(len(v)==len(t) and all(x<y for x,y in zip(t,t[1:])), "profile nodes")
    # Local cubics through pressure samples, including the prescribed mouth.
    pieces = []
    for i,(lo,hi) in enumerate(zip([0.]+t,t)):
        k = min(max(0,i-2),len(t)-4)
        for r,w in quadrature(8):
            z = lo+(hi-lo)*r
            val = dot(cardinal(t[k:k+4],z),v[k:k+4])
            pieces.append(w*(hi-lo)*val*LEAD*poly(WEIGHT,z*z))
    skin = dot(hat(a,p['skin'][0]),p['skin'][1]) if p['skin'] else 0.
    K = sqrt(a)*fsum(pieces)-skin
    close(skin, p["Kskin"], 5e-5, "profile shielding")
    close(K, p["K"], .0002, "profile K")
    close(K, c["KIc"], .0002, "profile fracture")
    return K


def materials(se, tc, design):
    T = tc+273.15
    scale = exp(33800/R*(1/T-1/298.15))
    k = (.05 if se=="LLZO" else .25)/scale
    asr = 1 if design.startswith("cap") else (2 if se=="LLZO" else 5)
    extra = 5 if design=="soft_interlayer" else 0.
    return T, k, asr*scale*1e-4, extra*scale*1e-4


def root(f, hi):
    lo = 0.
    require(f(hi)>0, "root above bracket")
    if f(0) >= 0:
        return 0.
    for _ in range(55):
        mid = (hi+lo)*.5
        if f(mid)<0:
            lo = mid
        else:
            hi = mid
    return (lo+hi)*.5


def line(se, design, tc, mpa, j):
    T,k,r,film = materials(se,tc,design)
    return mpa*1e6+F/V*(bv(j,T,r)+film*j), F/V*j/k


def balance(s):
    x, v = s['x'], s['s']
    area = fsum((r-l)*(p+q)*.5 for l,r,p,q in zip(x,x[1:],v,v[1:]))
    close(area,s['impulse'],1e-10,"area")
    result = {}
    for H in (100,500):
        tension = s[f'tension_{H}um']*1e6
        net = (H*1e-6-2*D)*tension-2*area
        require(abs(net)<1e-8, "force balance")
        result[str(H)] = dict(force_N_per_m=net, MPa=tension/1e6)
    return result


def optimize(s, joints):
    se, name = s["se"],s["design"]
    target = 10 if name.endswith("_10") else 5
    p = root(lambda mp:stripping(20,mp)[0]-target,40)
    close(p,s["sigma"],1e-10,"sizing pressure")
    b,g = line(se,name,20,p,target*10.02)
    K = TOUGH[se]
    def needed(z):
        return sqrt(z)*(U*b+L*g*z)-K
    onset = root(needed,D)
    uniform = D*needed(D)/(U*sqrt(D))
    close(uniform,s["uniform_impulse"],1e-4,"uniform compression")
    close(uniform/D,s["uniform_level"]*1e6,1e-4,"uniform stress")
    close(onset,s["onset"]*1e-6,5e-5,"skin onset")
    # Different approximation space: cellwise constants and right endpoint
    # constraints. Solve both triangular systems and check weak duality.
    def cells(n):
        edges = [onset+(D-onset)*(i/n)**2 for i in range(n+1)]
        cost = [r-l for l,r in zip(edges,edges[1:])]
        rows, values, rhs = [], [], []
        for i,z in enumerate(edges[1:]):
            integ = [sqrt(z)*primitive(sqrt(max(0.,1-x/z))) for x in edges[:i+2]]
            row = [x-y for x,y in zip(integ,integ[1:])]
            rhs.append(needed(z))
            values.append((rhs[-1]-dot(row[:-1],values))/row[-1])
            rows.append(row)
        dual = [0.]*n
        for i in reversed(range(n)):
            dual[i] = (cost[i]-fsum(dual[j]*rows[j][i] for j in range(i+1,n)))/rows[i][i]
        require(min(dual)>0 and min(values)>0,"discrete primal or dual sign")
        area = dot(cost,values)
        close(dot(dual,rhs),area,2e-11,"discrete optimality")
        return area
    coarse, fine = cells(100),cells(240)
    close(coarse,fine,.001,"graded mesh")
    close(fine,s["impulse"],.0006,"graded cost")
    close(max(s['s']), s['peak']*1e6,1e-10,"peak stress")
    require(min(s["s"])>=0 and s['s'][0]==0 and abs(s['x'][-1]-D)<1e-16, "skin support")
    # Scan the gaps between knots, including the first ramp from zero.
    test = [a+(c-a)*i/8 for a,c in zip(s['x'],s['x'][1:]) for i in range(1,9)]
    gap,z = max(((needed(z)-dot(hat(z,s["x"]),s["s"]))/K,z) for z in test)
    require(gap < .009,"between-knot shortfall")
    gap_z = z
    at_joint = next(row for row in joints if row["se"]==se and row["T"]==20 and row["design"]==name)
    mpa = at_joint["sigma"]
    def floor(z):
        total = dot(hat(z,s["x"]),s["s"])+K
        def diff(j):
            h,r = line(se,name,20,mpa,10*j)
            return sqrt(z)*(U*h+L*r*z)-total
        return root(diff,50.)
    left,right = s["x"][:2]
    off = min(floor(left+(right-left)*i/100) for i in range(1,101))
    return dict(first_ramp_limit=off,balance=balance(s), onset_um=onset*1e6, uniform=uniform, graded=fine,
                coarse=coarse, uniform_extra=uniform/fine-1, saving=1-fine/uniform,
                peak_MPa=max(s["s"])/1e6, design_shortfall_over_toughness=gap, gap_um=gap_z*1e6)


def check_tables(data):
    skins = {(s['se'],s['design']):s for s in data['skins']}
    dimensions = (.5,1,2,5,10,12,14,16,18,20)
    @lru_cache(None)
    def shield(se,design,depth):
        a = depth*1e-6
        if design=='step_skin':
            return U*sqrt(a)*skins[se,"load_line_skin"]["impulse"]/D
        if (se,design) in skins:
            s = skins[se,design]
            return dot(hat(a,s['x']),s['s'])
        return 0.
    def plate(se,name,tc,mpa,um,m0=U,m1=L):
        a = um*1e-6
        head = TOUGH[se]+shield(se,name,um)
        def excess(j):
            b,g = line(se,name,tc,mpa,j)
            return sqrt(a)*(m0*b+m1*g*a)-head
        return root(excess,1e6)/10
    err, out, cases = [], [], []
    require(len(data["joint"])==54 and len(data["flaw"])==108,"study counts")
    for r in data['joint']:
        se, name, tc = r['se'],r['design'],r['T']
        for p, row in ((r['sigma'],r),(5.,r['at_5MPa'])):
            a = min(plate(se,name,tc,p,z) for z in dimensions)
            b = stripping(tc,p,3e-7 if name=='soft_interlayer' else 1e-6)[0]
            err.extend([abs(a/row['plate_floor']-1),abs(b/row['strip']-1),abs(min(a,b)/row['joint']-1)])
            if row is r:
                require(abs(a/b-1)<.0005 or (p==20 and a>=b),"stack crossing")
                out.append([name,se,tc,min(a,b)])
        cases.extend((r[key],r["joint"]) for key in ("coupled_x1","coupled_x10"))
    for r in data['flaw']:
        a = plate(r['se'],r['design'],25,5,r['a'])
        err.append(abs(a/r["floor"]-1))
        cases.append((r,r["floor"]))
    require(max(err)<.00005,"table recalculation")
    for c,floor in cases:
        require(c["ceiling"]<=1 and c['charge']<1e-12 and c['residual']<1e-9,"solution diagnostics")
        require(c["ccd"] is None or c["ccd"]>=floor*(1-1e-6),"CCD vs floor")
    return dict(max_relative_error=max(err), joint=out, sampled=len(cases),
                widening=sum(c["widening"]>0 for c,_ in cases),
                widening_over_1ppm=sum(c["widening"]>1e-6 for c,_ in cases),
                max_ceiling=max(c["ceiling"] for c,_ in cases),
                max_widening_ceiling=max(c["ceiling"] for c,_ in cases if c["widening"]>0),
                max_contact_Pa=1e6*max(c["touching"] for c,_ in cases),
                censored=sum(c["ccd"] is None for c,_ in cases),
                min_finite_ratio=min(c["ccd"]/f for c,f in cases if c["ccd"] is not None))


def buried(s):
    t = s['tension_100um']
    return dict(MPa=t, critical_full_um=2e6*(.23/t)**2/pi,
                K_full_1p5=t*sqrt(pi*.75e-6), K_half_1p5=t*sqrt(pi*1.5e-6),
                K_at_149_full_1p5=149*sqrt(pi*.75e-6))


def finite_designs(data, bench):
    rows = []
    for ref in bench['finite']:
        H = ref['H_um']
        adjoint = finite(20/H,9,20,True)
        # K_z(p) weighted by the adjoint traction. Integrate over crack growth.
        for s in data['skins']:
            if s['design']!='load_line_skin':
                continue
            se = s['se']
            b,g = line(se,s['design'],20,s['sigma'],50.)
            def load(z):
                a = z*D
                return sqrt(a)*(U*b+L*g*a)-dot(hat(a,s['x']),s['s'])
            knots = [0.]+[v/D for v in s['x']]
            increments = []
            for l,r in zip(knots,knots[1:]):
                for t,w in quadrature(6):
                    z = l+(r-l)*t*t
                    increments.append(w*2*t*(r-l)*adjoint(z)*load(z))
            rows.append(dict(se=se,H_um=H,half_over_KIc=load(1)/TOUGH[se],
                             strip_over_KIc=(load(1)+fsum(increments))/TOUGH[se]))
    return rows


def e1scaled(z):
    """exp(z)*E1(z), only used for 0<z<0.03."""
    return exp(z)*(-.5772156649015329-log(z)-
                   fsum((-z)**k/(k*math.factorial(k)) for k in range(1,12)))


def challenge(mode, n):
    """First variation from a compact positive outflow, exact Robin half-space.
    The mouth correction vanishes in the thin entrance limit.
    """
    resistance = 100.
    real = mode=='edge'
    center, radius = (.10,.045) if real else (.5,.1)
    def weight(x):
        return LEAD*.5*poly(WEIGHT,1-x)/sqrt(1-x) if real else 1+.0001*x
    def slope(y):
        u = 1-y
        if real:
            dh = LEAD*.5*fsum((.5-i)*c*u**i for i,c in enumerate(WEIGHT))/u**1.5
            # Principal value of integral h(x)/(x-y) dx from polynomial division.
            v = log((1+sqrt(u))/(1-sqrt(u)))/sqrt(u)
            terms = [v]
            for i,c in enumerate(WEIGHT[1:],1):
                v = u*v-2/(2*i-1)
                terms.append(c*v)
            pv = .5*LEAD*fsum(terms)
        else:
            dh = .0001
            pv = weight(y)*log((1-y)/y)+dh
        image = 0.
        for t,w in quadrature(n):
            x = 1-t*t
            hdt = LEAD*poly(WEIGHT,t*t) if real else 2*t*weight(x)
            image += w*hdt*(2*e1scaled((x+y)/resistance)/resistance-1/(x+y))
        return resistance*dh+(pv+image)/pi
    samples = [(slope(center+radius*(2*x-1)),w*2*radius*(4*x*(1-x))**3)
               for x,w in quadrature(n)]
    gain = -fsum(v*w for v,w in samples)
    require(gain>0 and max(v for v,w in samples)<0, "no shielding counterexample")
    return dict(center=center, radius=radius, gain_per_epsilon=gain,
                largest_sampled_derivative=max(v for v,w in samples))


def widening():
    out = {}
    for model in ['edge','increasing']:
        fine = challenge(model,64)
        close(challenge(model,32)['gain_per_epsilon'],fine['gain_per_epsilon'],1e-9,"Robin refinement")
        out[model] = fine
    return out


def check_pulse(r):
    d = r['duty']
    close(d*r['jpeak']+(1-d)*r['off'],r['jmean'],1e-10,"waveform charge")
    require(0<r['K_mean']<r['K_dc']<r['K_peak'],"pulse ordering")


def pulses(rows):
    require(len(rows)==5,"waveform count")
    out = []
    for r in rows:
        check_pulse(r)
        d = r['duty']
        phases = [(d,r['jpeak']*10),(1-d,r['off']*10)]
        entry = dict(reported_peak=r['K_peak']/r['K_dc'],reported_mean=r['K_mean']/r['K_dc'])
        for n,steps in [(9,24),(16,60)]:
            ch = Channel(n,r['harden'])
            dc = ch.initial(10*r['jmean'])
            q = ch.run(dc,r['period'],phases,steps,accelerate=True)
            require(q['mean']<1<q['peak'],"independent LLZO pulse")
            close(q['dc'],r['K_dc'],.012,"transient DC")
            close(q['peak'],entry['reported_peak'],.012,"transient peak")
            close(q['mean'],entry['reported_mean'],.02,"transient mean")
            entry[str(n)] = q
        out.append(entry)
    extra = []
    # LPSCl. Keep mean 0.75 mA/cm² under discharge intervals and unequal times.
    for n,steps in [(8,16),(14,32)]:
        ch = Channel(n,1,'LPSCl')
        dc = ch.initial(7.5)
        for duty,off in [(.1,-.375),(.1,0.),(.2,-.75)]:
            high = (.75-(1-duty)*off)/duty
            phases = [(duty,10*high),(1-duty,10*off)]
            close(sum(f*j for f,j in phases),7.5,1e-12,"net current")
            q = ch.run(dc,.1,phases,steps,1e-7,True)
            require(q['peak']<1, "LPSCl pulse counterexample")
            extra.append(dict(cells=n,steps=steps,high=high,off=off,duty=duty,**q))
    return dict(LLZO=out,LPSCl=extra)


def controls(data,profiles):
    s, r, p = data['skins'][0], data['pulse'][0], profiles[0]
    trials = [("force balance",balance,dict(s,tension_100um=0)),
              ("pulse ordering",check_pulse,dict(r,K_peak=.99*r['K_dc'])),
              ("material toughness",profile,dict(p,case=dict(p['case'],KIc=p['case']['KIc']*1.01))),
              ("profile K",profile,dict(p,K=-p["K"])),
              ("waveform charge",check_pulse,dict(r,duty=.4)),
              ("stripping",strip_checks,[dict(data['stripping'][0],limit=.2)])]
    rejected = []
    for reason,fn,invalid in trials:
        try:
            fn(invalid)
        except RuntimeError as exc:
            require(str(exc)==reason,"wrong rejection reason")
            rejected.append(reason)
        else:
            raise RuntimeError("accepted "+reason)
    return dict(attempted=len(trials),rejected=rejected,rejection_fraction=len(rejected)/len(trials))



def sensitivity(data):
    out = {}
    for row in data['sensitivity']:
        name = row['design']
        T,k,r,_ = materials('LLZO',25,name)
        sk = next((s for s in data['skins'] if s['se']=='LLZO' and
                   s['design']==('load_line_skin' if name=='step_skin' else name)),None)
        checks = {}
        for case in sorted(row.keys()-{'design'}):
            a = {'flaw_22um':22e-6,'flaw_30um':30e-6}.get(case,D)
            shield = 0.
            if sk:
                x,v = sk['x'],sk['s']
                if name=='step_skin':
                    x,v = [0.,D],[sk['impulse']/D]*2
                shield = dot(hat(a,x),v)
                if a>D:
                    shield -= sqrt(a)*primitive(sqrt(1-D/a))*sk['tension_500um']*1e6
            KIc = 250000 if case=='toughness_quarter' else 1e6
            def intensity(j):
                over = bv(j,T,r*(5 if case=='interface_x5' else 1))
                ohmic = j*a/k*(2 if case=='kappa_half' else 1)
                return sqrt(a)*(U*15e6+F/V*(U*over+L*ohmic))-shield-KIc
            value = root(intensity,1e4)/10
            close(value,row[case],.0001,"sensitivity "+name+" "+case)
            checks[case] = value
        out[name] = checks
    return out


def main():
    inputs = {name:(ROOT/name).read_bytes() for name in ('results.json','profiles.json')}
    data, profiles = (json.loads(b) for b in inputs.values())
    require(len(profiles)==4 and len(data['skins'])==6,"profile counts")
    b = benchmark(data['constants'])
    skins = {s['se']+' '+s['design']:optimize(s,data['joint']) for s in data['skins']}
    thin = next(s for s in data['skins'] if s['se']=='LPSCl' and s['design']=='load_line_skin')
    report = dict(inputs={k:hashlib.sha256(v).hexdigest() for k,v in inputs.items()},
                  weight=b,finite_designs=finite_designs(data,b),widening_examples=widening(),
                  profile_K={p['tag']:profile(p) for p in profiles},skins=skins,buried=buried(thin),
                  strip_at_pulse_pressure=stripping(25,5)[0],
                  stripping=strip_checks(data['stripping']),tables=check_tables(data),sensitivity=sensitivity(data),
                  controls=controls(data,profiles),pulse=pulses(data['pulse']))
    output = json.dumps(report,allow_nan=False,indent=2,sort_keys=True)+'\n'
    (ROOT/'audit_receipt.json').write_text(output)
    print("Independent calculations passed. Six corruptions rejected. See audit_receipt.json for counterexamples.")


if __name__ == '__main__':
    main()
