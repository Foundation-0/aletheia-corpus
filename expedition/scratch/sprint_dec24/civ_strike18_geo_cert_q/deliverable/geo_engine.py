#!/usr/bin/env python3
"""GeoCert-Q engine: exact-rational certified enclosures for an EGS injection-production doublet.

Units: day, tonne, MPa (over hydrostatic), degrees C, MWh.  Numbers are int or Fraction only.

MODEL (k = permeability multiplier, x = recharge multiplier, u = injected t/day, d = drawdown MPa)
  fluidity   lam(T) = 1 + T/25 + T^2/9000      viscosity = 1.79 mPa s / lam(T)
  injector   p_inj = p_res + u / (k Gi lam((T_inj+T_frac)/2))              (no wellbore storage)
  hydraulics SR p_res'   = u - q - l p_res - gF (p_res - p_fault),  q = k Gp lam((T_frac+T_prod)/2) (p_res-p_prod)
             SP p_prod'  = q - v,                                   v = Gw lam(T_prod) (p_prod + d)
             SF p_fault' = gF (p_res - p_fault) - lF p_fault        (gF, l, lF at far-field lam(T0))
  heat       (Cf + c Mf) T_frac' = c u (T_inj - T_frac) + H (T_rock - T_frac) + c b (T0 - T_frac)
             (Cp + c Mp) T_prod' = c q (T_frac - T_prod) + H (T_rock - T_prod)
             Cr T_rock' = H (T_frac - T_rock) + H (T_prod - T_rock) + x Kr (T0 - T_rock)
             Mf = SR p_res + SF p_fault, Mp = SP p_prod (stored water keeps its enthalpy),
             b = l max(-p_res,0) + lF max(-p_fault,0)  (native brine entering at T0)
  Coulomb    CFS = tau0 + kt D - c0 - mu (sig0 - p_fault - kap D),  D = T0 - T_rock
  power      P = c [ v (T_prod-Ta) - u (T_inj-Ta) ],  net_e = eta P - w [ u max(p_inj,0) + v d ]

ENCLOSURE.  A box tube [L(t),U(t)], linear in t on each step, contains the solution if on every face
(Mueller):  U_i' >= sup f_i over the box face x_i = U_i, and symmetrically for L.  Conductances are
bounded over the whole step; what remains is a convex (concave) function of t, so checking both
ends of the step is a proof for the whole step.  The tube width bounds truncation plus rounding.
"""
import hashlib
import json
import multiprocessing
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.join(HERE, "certs")
WORKERS = 12
VB = 25                 # node values are integers / 2^VB
VS = 1 << VB
AB = 32                 # interval coefficients are integers / 2^AB
AS = 1 << AB
TICK = 1024             # time ticks per day
HORIZON = 3650

PLANT = {
    "T0": Fr(190), "Ta": Fr(20), "c": Fr(7, 6000),
    "Gi": Fr(2808, 25), "Gp": Fr(3456, 25), "Gw": Fr(1728, 5),
    "GF": Fr(216, 125), "Gl": Fr(216, 125), "GlF": Fr(216, 625),
    "SR": Fr(3000), "SP": Fr(1000), "SF": Fr(1500),
    "Cf": Fr(2000), "Cp": Fr(2000), "Cr": Fr(40000), "H": Fr(72, 5), "Kr": Fr(6, 5),
    "tau0": Fr(96, 5), "c0": Fr(1), "sig0": Fr(35), "kt": Fr(1, 100),
    "eta": Fr(3, 25), "w": Fr(1, 2736),
    "pfrac": Fr(12), "Tcut": Fr(145), "margin": Fr(1, 20), "dmax": Fr(4),
    "Tinj_min": Fr(60), "Tinj_max": Fr(70),
}
KGS = Fr(432, 5)        # 1 kg/s in t/day
R, P, F, TF, TP, TR = range(6)


def q2s(x):
    x = Fr(x)
    return str(x.numerator) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)


def fdiv(a, b):
    return a // b


def cdiv(a, b):
    return -((-a) // b)


def pair(lo, hi=None):
    """Outward-rounded integer pair at scale 2^AB for the exact interval [lo, hi]."""
    hi = lo if hi is None else hi
    return (fdiv(lo.numerator << AB, lo.denominator), cdiv(hi.numerator << AB, hi.denominator))


def lam(T):
    T = Fr(T)
    return 1 + T / 25 + T * T / 9000


def lam_pair(nlo, nhi, den):
    """fluidity at temperatures nlo/den, nhi/den (integers), outward at 2^AB."""
    f = lambda n: 9000 * den * den + 360 * n * den + n * n
    D = 9000 * den * den
    return (fdiv(f(nlo) << AB, D), cdiv(f(nhi) << AB, D))


def pmul(a, b):
    """product of two non-negative pairs"""
    return ((a[0] * b[0]) >> AB, -((-a[1] * b[1]) >> AB))


def ext(pr, x, up):
    """extreme of g*x for g in the pair (sup if up else inf)"""
    return (pr[1] if (x > 0) == up else pr[0]) * x


def grid(schedule, hmax):
    """Tick grid: geometric refinement after every rate switch, then uniform steps."""
    sw = [int(s[0]) * TICK for s in schedule] + [HORIZON * TICK]
    g = [0]
    for a, b in zip(sw, sw[1:]):
        t, h = a, 2 if a == 0 else 64
        while t < b:
            h = min(h, hmax * TICK)
            rem = b - t
            if h >= hmax * TICK:
                n = cdiv(rem, h)
                for i in range(1, n + 1):
                    g.append(t + rem * i // n)
                t = b
            else:
                t = min(t + h, b)
                g.append(t)
                h = 2 * h
    return g


def propagate(cell, schedule, hmax, frozen=False):
    """Candidate tube for independent face verification.  cell = (klo,khi,xlo,xhi); frozen=True fixes viscosity at T0 (the screen)."""
    pl = PLANT
    klo, khi, xlo, xhi = cell
    l0 = lam(pl["T0"])
    T0 = int(pl["T0"]) * VS
    c = pair(pl["c"])
    H = pair(pl["H"])
    Kr = pair(pl["Kr"] * xlo, pl["Kr"] * xhi)
    Gp = pair(pl["Gp"] * klo, pl["Gp"] * khi)
    Gw = pair(pl["Gw"])
    gF, gl, glF = (pair(pl[n] * l0) for n in ("GF", "Gl", "GlF"))
    S = [pair(pl[n]) for n in ("SR", "SP", "SF")]
    Cr = pair(pl["Cr"])
    l0p = pair(l0)
    g = grid(schedule, hmax)
    L = [0, 0, 0, T0, T0, T0]
    U = list(L)
    out = [(tuple(L), tuple(U), (0, 0, 0, 0))]
    starts = [int(s[0]) * TICK for s in schedule]
    dU = [0] * 6
    dL = [0] * 6
    ph = 0
    for n in range(len(g) - 1):
        dt = g[n + 1] - g[n]
        while ph + 1 < len(starts) and starts[ph + 1] <= g[n]:
            ph += 1
        _, Q, d, Ti = schedule[ph]
        u = pair(Q * KGS)
        cu = pair(Q * KGS * pl["c"])
        dV = Fr(d) * VS
        TiV = Fr(Ti) * VS
        if dV.denominator != 1 or TiV.denominator != 1:
            raise ValueError("control value not representable")
        dV, TiV = int(dV), int(TiV)
        hp = g[n] - g[n - 1] if n else dt
        U1 = [U[i] + dU[i] * dt // hp for i in range(6)]
        L1 = [L[i] + dL[i] * dt // hp for i in range(6)]
        if n and g[n] in starts:
            U1, L1 = list(U), list(L)
        UP, LP = tuple(U), tuple(L)          # tube at the end of the previous step
        U, L = list(U), list(L)              # start values; R and P may jump outward
        quasi = dt >= TICK
        for it in range(400):
            hi = [max(a, b) for a, b in zip(U, U1)]
            lo = [min(a, b) for a, b in zip(L, L1)]
            if frozen:
                gp, gw = pmul(Gp, l0p), pmul(Gw, l0p)
            else:
                gp = pmul(Gp, lam_pair(lo[TF] + lo[TP], hi[TF] + hi[TP], 2 * VS))
                gw = pmul(Gw, lam_pair(lo[TP], hi[TP], VS))
            qlo = max(0, ext(gp, lo[R] - hi[P], False) >> VB)
            qhi = max(0, cdiv(ext(gp, hi[R] - lo[P], True), VS))
            cq = pmul(c, (qlo, qhi))
            b = (gl[0] * max(-hi[R], 0) + glF[0] * max(-hi[F], 0),
                 gl[1] * max(-lo[R], 0) + glF[1] * max(-lo[F], 0))
            cb = pmul(c, (b[0] >> VB, cdiv(b[1], VS)))
            m = (S[0][0 if lo[R] > 0 else 1] * lo[R] + S[2][0 if lo[F] > 0 else 1] * lo[F],
                 S[0][1 if hi[R] > 0 else 0] * hi[R] + S[2][1 if hi[F] > 0 else 0] * hi[F])
            mp = (S[1][0 if lo[P] > 0 else 1] * lo[P], S[1][1 if hi[P] > 0 else 0] * hi[P])
            cap = []
            for base, mm in (("Cf", m), ("Cp", mp)):
                B = pair(pl[base])
                cap.append((B[0] + (min(c[0] * mm[0], c[1] * mm[0]) >> (AB + VB)) - 1,
                            B[1] + (max(c[0] * mm[1], c[1] * mm[1]) >> (AB + VB)) + 2))
            cs = (S[0], S[1], S[2], cap[0], cap[1], Cr)
            worst = 0
            for up in (True, False):
                X0, X1 = (U, U1) if up else (L, L1)
                e = 1 if up else 0
                for i in range(6):
                    C = cs[i]
                    if quasi and i < 2:
                        # Solve the stationary row once to propose a jump.
                        if i == R:
                            a = gp[1 if (X0[P] > X0[R]) == up else 0]
                            b = gF[1 if (X0[F] > X0[R]) == up else 0]
                            nu = u[e]*VS + a*X0[P] + b*X0[F]
                            sq = a+b+gl[1 if (0 > X0[R]) == up else 0]
                        else:
                            a = gp[1 if (X0[R] > X0[P]) == up else 0]
                            b = gw[1 if (-dV > X0[P]) == up else 0]
                            nu, sq = a*X0[R] - b*dV, a+b
                        a0 = max(UP[i], cdiv(nu, sq)+1) if up else min(LP[i], max(fdiv(nu, sq)-1, -dV))
                        worst = max(worst, a0-X0[i] if up else X0[i]-a0)
                        X0[i] = a0 if it < 12 else (max(a0, X0[i]) if up else min(a0, X0[i]))
                    base = X0[i]
                    goal = X1[i]
                    # Each face has form A - B*x. Evaluate it explicitly at
                    # the start and solve the implicit affine row at the end.
                    if i == R:
                        r = u[e]*VS + ext(gp,X0[P]-base,up) + ext(gF,X0[F]-base,up) + ext(gl,-base,up)
                        a = gp[1 if (X1[P]>goal)==up else 0]
                        b = gF[1 if (X1[F]>goal)==up else 0]
                        A, B = u[e]*VS + a*X1[P]+b*X1[F], a+b+gl[1 if (0>goal)==up else 0]
                    elif i == P:
                        r = ext(gp,X0[R]-base,up) + ext(gw,-dV-base,up)
                        a = gp[1 if (X1[R]>goal)==up else 0]
                        b = gw[1 if (-dV>goal)==up else 0]
                        A, B = a*X1[R]-b*dV, a+b
                    elif i == F:
                        r = ext(gF,X0[R]-base,up) + ext(glF,-base,up)
                        a = gF[1 if (X1[R]>goal)==up else 0]
                        A, B = a*X1[R], a+glF[1 if (0>goal)==up else 0]
                    elif i == TF:
                        r = ext(cu,TiV-base,up)+ext(H,X0[TR]-base,up)+ext(cb,T0-base,up)
                        a = cu[1 if (TiV>goal)==up else 0]
                        b = H[1 if (X1[TR]>goal)==up else 0]
                        j = cb[1 if (T0>goal)==up else 0]
                        A, B = a*TiV+b*X1[TR]+j*T0, a+b+j
                    elif i == TP:
                        r = ext(cq,X0[TF]-base,up)+ext(H,X0[TR]-base,up)
                        a = cq[1 if (X1[TF]>goal)==up else 0]
                        b = H[1 if (X1[TR]>goal)==up else 0]
                        A, B = a*X1[TF]+b*X1[TR], a+b
                    else:
                        r = ext(H,X0[TF]-base,up)+ext(H,X0[TP]-base,up)+ext(Kr,T0-base,up)
                        a = H[1 if (X1[TF]>goal)==up else 0]
                        b = H[1 if (X1[TP]>goal)==up else 0]
                        j = Kr[1 if (T0>goal)==up else 0]
                        A, B = a*X1[TF]+b*X1[TP]+j*T0, a+b+j
                    den = C[0 if (r > 0) == up else 1]*TICK
                    y0 = base + (cdiv(dt*r, den) if up else fdiv(dt*r, den))
                    CC = C[0 if (goal > base) == up else 1]*TICK
                    num, den = CC*base + dt*A, CC + dt*B
                    if up:
                        y = max(y0, cdiv(num, den)) + 1
                    else:
                        y = min(y0, fdiv(num, den)) - 1
                    if not up and i < 3:
                        y = max(y, -dV)      # p >= -d is itself a sub-solution
                    if up and i < 3 and not Q and max(UP[:3]) <= 0:
                        y = min(y, 0)        # drawdown alone cannot create overpressure
                    if up and i >= 3:
                        y = min(y, T0)       # T <= T0 is itself a super-solution
                    if up:
                        worst = max(worst, y - X1[i])
                    else:
                        worst = max(worst, X1[i] - y)
                    X1[i] = y if it < 12 else (max(y, X1[i]) if up else min(y, X1[i]))
            if worst <= 0:
                break
            if it >= 2:
                for i in range(6):
                    U1[i] += 4 + (it >> 3) if i < 3 or U1[i] < T0 else 0
                    L1[i] -= 4 + (it >> 3)
                if quasi:
                    for i in range(2):
                        U[i] += 4 + (it >> 3)
                        L[i] -= 4 + (it >> 3)
        else:
            raise RuntimeError("tube iteration did not close at step %d" % n)
        if not Q and max(UP[:3]) <= 0:
            U1[:3] = [min(0, v) for v in U1[:3]]
            U[:2] = [min(0, v) for v in U[:2]]
        dU = [a - b for a, b in zip(U1, UP)]
        dL = [a - b for a, b in zip(L1, LP)]
        out.append((tuple(L1), tuple(U1), (L[R], L[P], U[R], U[P])))
        U, L = U1, L1
    return g, out


# ---------------------------------------------------------------- certified functionals of a tube
RB = VS


def rdn(x, s=RB):
    return Fr(x.numerator * s // x.denominator, s)


def rup(x, s=RB):
    return Fr(cdiv(x.numerator * s, x.denominator), s)


def pos(x):
    return x if x > 0 else Fr(0)


def measure(g, tube, cell, schedule, frozen=False):
    """Exact consequences of a tube: extrema, flow signs, net energy interval (MWh)."""
    pl = PLANT
    klo, khi, xlo, xhi = cell
    c, eta, w = pl["c"], pl["eta"], pl["w"]
    l0 = lam(pl["T0"])
    gl, glF = pl["Gl"] * l0, pl["GlF"] * l0
    SR, SP, SF = pl["SR"], pl["SP"], pl["SF"]
    capmin = pl["Cp"] - c * SP * pl["dmax"]
    Li = [[Fr(v, VS) for v in n[0]] for n in tube]
    Ui = [[Fr(v, VS) for v in n[1]] for n in tube]
    J = [[Fr(v, VS) for v in n[2]] for n in tube]
    starts = [int(s[0]) * TICK for s in schedule]
    pinj_max = -Fr(10 ** 6)
    qok = vok = True
    least = None
    e_lo = e_hi = pw_lo = pw_hi = Fr(0)
    ph = 0
    mids = []
    lk_lo = lk_hi = Fr(0)            # leak-off tonnes since the phase began
    mass0 = (Fr(0), Fr(0))
    N = len(g) - 1

    def mass(n):
        return (SR * Li[n][R] + SP * Li[n][P] + SF * Li[n][F],
                SR * Ui[n][R] + SP * Ui[n][P] + SF * Ui[n][F])
    for n in range(N):
        while ph + 1 < len(starts) and starts[ph + 1] <= g[n]:
            ph += 1
        _, Q, d, Ti = schedule[ph]
        u, h = Q * KGS, Fr(g[n + 1] - g[n], TICK)
        l, uu, l1, u1, j = Li[n], Ui[n], Li[n + 1], Ui[n + 1], J[n + 1]
        rs = (j[0], l1[R], j[2], u1[R])
        plo, phi = (j[1], l1[P]), (j[3], u1[P])
        qok = qok and rs[0] >= phi[0] and rs[1] >= phi[1]
        vok = vok and plo[0] + d >= 0 and plo[1] + d >= 0
        flo, fhi = min(l[TF], l1[TF]), max(uu[TF], u1[TF])
        if frozen:
            rhi, rlo = rup(u / (klo * pl["Gi"] * l0)), rdn(u / (khi * pl["Gi"] * l0))
        else:
            rhi = rup(u / (klo * pl["Gi"] * lam((Ti + flo) / 2)))
            rlo = rdn(u / (khi * pl["Gi"] * lam((Ti + fhi) / 2)))
        pressure = max(rs[2], rs[3]) + rhi
        pinj_max = max(pinj_max, pressure)
        temp = min(l[TP], l1[TP])
        unit = eta*c*(temp-pl["Ta"]) - w*d
        if unit <= 0:
            raise ValueError("nonpositive sale value per tonne")
        sales = pl["Gw"] * (l0 if frozen else lam(temp)) * (min(plo)+d)
        daily = sales*unit - u*(eta*c*(Ti-pl["Ta"]) + w*pos(pressure))
        least = daily if least is None else min(least, daily)
        pw_hi += w * u * h * (pos(rs[2] + rhi) + pos(rs[3] + rhi)) / 2
        pw_lo += w * u * h * (rs[0] + rs[1] + 2 * rlo) / 2
        # leak-off and produced enthalpy
        leak = (gl * min(rs[0], rs[1]) + glF * min(l[F], l1[F]),
                gl * max(rs[2], rs[3]) + glF * max(uu[F], u1[F]))
        lk_lo += h * leak[0]
        lk_hi += h * leak[1]
        tlo, thi = min(l[TP], l1[TP]) - pl["Ta"], max(uu[TP], u1[TP]) - pl["Ta"]
        pr = [a * b for a in leak for b in (tlo, thi)]
        e_lo += c * h * (u * ((l[TP] + l1[TP]) / 2 - Ti) - max(pr))
        e_hi += c * h * (u * ((uu[TP] + u1[TP]) / 2 - Ti) - min(pr))
        # stored-water term  int M dT_prod  around a dyadic midpoint
        mlo = SR * min(rs[0], rs[1]) + SP * min(plo) + SF * min(l[F], l1[F])
        mhi = SR * max(rs[2], rs[3]) + SP * max(phi) + SF * max(uu[F], u1[F])
        mid = (mlo + mhi) / 2
        mids.append(mid)
        qhi = khi * pl["Gp"] * (l0 if frozen else lam((fhi + thi + pl["Ta"]) / 2)) * (max(rs[2:])-min(plo))
        rate = (c * qhi * max(thi + pl["Ta"] - flo, fhi - tlo - pl["Ta"]) + pl["H"] * max(
            max(uu[TR], u1[TR]) - tlo - pl["Ta"], thi + pl["Ta"] - min(l[TR], l1[TR]))) / capmin
        wob = c * h * max(mhi - mid, mid - mlo) * rup(rate)
        e_lo -= wob
        e_hi += wob
        if n + 1 == N or (ph + 1 < len(starts) and g[n + 1] == starts[ph + 1]):
            t0 = Fr(starts[ph], TICK)
            inj = u * (Fr(g[n + 1], TICK) - t0)
            m1 = mass(n + 1)
            pw_hi += w * d * (inj - lk_lo - m1[0] + mass0[1])
            pw_lo += w * d * (inj - lk_hi - m1[1] + mass0[0])
            lk_lo = lk_hi = Fr(0)
            mass0 = m1
    Ta = pl["Ta"]
    e0 = -c * mids[0] * (pl["T0"] - Ta)
    e_lo += e0
    e_hi += e0
    for n in range(1, N):
        k = c * (mids[n - 1] - mids[n])
        e_lo += min(k * (Li[n][TP] - Ta), k * (Ui[n][TP] - Ta))
        e_hi += max(k * (Li[n][TP] - Ta), k * (Ui[n][TP] - Ta))
    mm = mass(N)
    ends = [c * (mids[-1] - m) * (t - Ta) for m in mm for t in (Li[N][TP], Ui[N][TP])]
    e_lo += min(ends)
    e_hi += max(ends)
    return {"MW_min": least / 24, "pinj": pinj_max, "tpmin": min(x[TP] for x in Li), "qok": qok, "vok": vok,
            "E": (e_lo, e_hi), "W": (pw_lo, pw_hi),
            "net": (eta * e_lo - pw_hi, eta * e_hi - pw_lo),
            "pF_end": (Li[N][F], Ui[N][F]), "D_end": (pl["T0"] - Ui[N][TR], pl["T0"] - Li[N][TR])}


def cfs_max(tube, mu, kap, up=True, pf=True, th=True):
    """(max over time of the upper CFS bound, node) or of the lower bound; pf/th switch terms off."""
    pl = PLANT
    base = pl["tau0"] - pl["c0"] - mu * pl["sig0"]
    a = pl["kt"] + mu * kap
    # Compare unscaled integer numerators and reduce only the maximum.
    denom = mu.denominator * a.denominator
    pressure = mu.numerator * a.denominator if pf else 0
    stress = a.numerator * mu.denominator if th else 0
    hot = int(pl["T0"]) * VS
    at = 0
    maximum = None
    for n, node in enumerate(tube):
        value = pressure*node[int(up)][F] + stress*(hot-node[int(not up)][TR])
        if maximum is None or value > maximum:
            maximum, at = value, n
    best = base + Fr(maximum, VS*denom)
    return best, at


# ---------------------------------------------------------------- ceiling: storage-function bound
# For ANY admissible schedule and multipliers y(t) (piecewise linear), nu(t) >= 0, let
#   V = pf If + pr Cr th_r + pp Ip + rR SR p_res + rP SP p_prod + rF SF p_fault + sf If th_f/2 + sp Ip th_p/2
# with If = (Cf + c Mf) th_f, Ip = (Cp + c Mp) th_p, th = T - Ta.  Integrating d/dt V and adding nu*(-CFS) >= 0,
#   net_e <= V(0) + sup(-V(end)) + int sup_state G dt ,
# where G = eta P - pumping + V' - nu CFS.  Pumping is bounded below by viscous dissipation
#   int (u p_inj + v d) >= int (u^2/g_inj + q^2/g_res + v^2/g_well),
# an exact consequence of the mass balances.  G is affine in time on each knot interval, so its
# supremum is convex in time and the trapezoid of end values is an upper bound.
MULT = ("pf", "pp", "pr", "rR", "rP", "rF", "sf", "sp")
XB = 44
XS = 1 << XB


class Jet:
    """Interval enclosure of value, first and second pure derivatives in T_frac and T_prod."""
    __slots__ = ("a",)

    def __init__(self, a):
        self.a = a

    @staticmethod
    def const(x):
        z = (0, 0)
        x = Fr(x)
        return Jet([(fdiv(x.numerator << XB, x.denominator), cdiv(x.numerator << XB, x.denominator)),
                    z, z, z, z])

    def __add__(self, o):
        o = o if isinstance(o, Jet) else Jet.const(o)
        return Jet([(p[0] + r[0], p[1] + r[1]) for p, r in zip(self.a, o.a)])
    __radd__ = __add__

    def __neg__(self):
        return Jet([(-p[1], -p[0]) for p in self.a])

    def __sub__(self, o):
        return self + (-o if isinstance(o, Jet) else Jet.const(-Fr(o)))

    def __mul__(self, o):
        o = o if isinstance(o, Jet) else Jet.const(o)
        a, b = self.a, o.a
        r = [imul(a[0], b[0])]
        for i in (1, 2):
            r.append(iadd(imul(a[i], b[0]), imul(a[0], b[i])))
        for i in (1, 2):
            r.append(iadd(iadd(imul(a[i + 2], b[0]), imul(a[0], b[i + 2])),
                          tuple(2 * z for z in imul(a[i], b[i]))))
        return Jet(r)
    __rmul__ = __mul__

    def recip(self):
        v = self.a[0]
        if v[0] <= 0:
            raise ValueError("reciprocal of a non-positive interval")
        r = (fdiv(XS * XS, v[1]), cdiv(XS * XS, v[0]))
        r2 = imul(r, r)
        r3 = imul(r2, r)
        out = [r]
        for i in (1, 2):
            t = imul(self.a[i], r2)
            out.append((-t[1], -t[0]))
        for i in (1, 2):
            sq = isq(self.a[i])
            t = imul((2 * sq[0], 2 * sq[1]), r3)
            m = imul(self.a[i + 2], r2)
            out.append((t[0] - m[1], t[1] - m[0]))
        return Jet(out)

    def sqpos(self):
        """max(x,0)^2: C^1 with one-sided second derivatives enclosed."""
        v = self.a[0]
        y = (max(v[0], 0), max(v[1], 0))
        out = [imul(y, y)]
        for i in (1, 2):
            t = imul(y, self.a[i])
            out.append((2 * t[0], 2 * t[1]))
        for i in (1, 2):
            sq = isq(self.a[i])
            sq = (sq[0] if v[0] > 0 else 0, sq[1] if v[1] > 0 else 0)
            t = imul(y, self.a[i + 2])
            out.append((2 * (sq[0] + t[0]), 2 * (sq[1] + t[1])))
        return Jet(out)


def imul(a, b):
    w = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(w) >> XB, -((-max(w)) >> XB))


def iadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def isq(a):
    lo = 0 if a[0] <= 0 <= a[1] else min(a[0] * a[0], a[1] * a[1])
    return (lo >> XB, -((-max(a[0] * a[0], a[1] * a[1])) >> XB))


def ham_consts(pt):
    pl = PLANT
    mu, k, x, kap = pt
    l0 = lam(pl["T0"])
    m = pl["c0"] + mu * pl["sig0"] - pl["tau0"]
    a = pl["kt"] + mu * kap
    return {"m": m, "a": a, "mu": mu, "k": k, "x": x, "gF": pl["GF"] * l0, "l": pl["Gl"] * l0,
            "lF": pl["GlF"] * l0, "cap": m / mu, "Dm": (m + mu * pl["dmax"]) / a}


def ham_parts(Tf, Tp, y, s, nu, K, sq, rec):
    """G as a sum of groups; the supremum is the sum of the group maxima.  Works on Fractions
    (sq, rec = exact) and on Jets.  Flows are already maximised in closed form."""
    pl = PLANT
    c, eta, w, H, Ta, T0 = (pl[n] for n in ("c", "eta", "w", "H", "Ta", "T0"))
    pf, pp, pr, rR, rP, rF, sf, sp = y
    dpf, dpp, dpr, dR, dP, dF, dsf, dsp = s
    t0 = T0 - Ta
    tf, tp = Tf - Ta, Tp - Ta
    f2, p2 = tf * tf, tp * tp
    lm = lambda T: 1 + T * Fr(1, 25) + T * T * Fr(1, 9000)
    gi = lm((Tf + pl["Tinj_max"]) * Fr(1, 2)) * (K["k"] * pl["Gi"])
    gp = lm((Tf + Tp) * Fr(1, 2)) * (K["k"] * pl["Gp"])
    gw = lm(Tp) * pl["Gw"]
    ff, fp = tf * sf + pf, tp * sp + pp
    q4 = 1 / (4 * w)
    gU = []
    for Ti in (pl["Tinj_min"], pl["Tinj_max"]):
        Au = (ff - eta) * (c * (Ti - Ta)) + f2 * (-c * sf / 2) + rR
        gU.append(sq(Au) * gi * q4)
    inv = (tf * dpf + f2 * (dsf / 2)) * c
    A = (tp * (c * dpp) + p2 * (c * dsp / 2) + dP) * pl["SP"]
    Av = tp * ((eta - pp) * c) + p2 * (-c * sp / 2) - rP
    Aq = tf * ((pp - pf) * c) + f2 * (-c * sf / 2) + (tf * tp + p2 * Fr(-1, 2)) * (c * sp) + (rP - rR)
    gQ = []
    for out in (True, False):
        en = ff * tf if out else ff * t0
        B = (en + f2 * (-sf / 2)) * (-c * K["l"]) + inv * pl["SR"] + (
            (rF - rR) * K["gF"] - rR * K["l"] + dR * pl["SR"])
        BA = B + A
        sell = sq(Av * gw + BA) * rec(gw) * q4
        # For the box ceiling, relax injector and reservoir permeability
        # separately. The quadratic perspective is convex in conductance.
        rates = [gp]
        if K["k"] == BOX["k"][1]:
            rates.append(gp * (BOX["k"][0] / K["k"]))
        for conductance in rates:
            core = sell + sq(Aq * conductance + B) * rec(conductance) * q4
            gQ.append(core)
            gQ.append(core + BA * (-pl["dmax"]))
    gF = []
    for v in (-pl["dmax"], Fr(0), K["cap"]):
        en = (ff * tf if v > 0 else ff * t0) + f2 * (-sf / 2)
        gF.append(en * (-c * K["lF"] * v) + inv * (pl["SF"] * v) + (
            rR * K["gF"] - rF * (K["gF"] + K["lF"]) + dF * pl["SF"] - nu * K["mu"]) * v)
    gR = []
    for D in (Fr(0), K["Dm"]):
        Tr = T0 - D
        gR.append(ff * (Tf * -1 + Tr) * H + fp * (Tp * -1 + Tr) * H + (Tf + Tp) * (pr * H) + (
            -2 * pr * H * Tr + pr * K["x"] * pl["Kr"] * D + dpr * pl["Cr"] * (Tr - Ta)
            - nu * K["a"] * D + nu * K["m"]))
    gI = [tf * (pl["Cf"] * dpf) + f2 * (pl["Cf"] * dsf / 2) + tp * (pl["Cp"] * dpp)
          + p2 * (pl["Cp"] * dsp / 2)]
    return gU, gQ, gF, gR, gI


def ham_point(Tf, Tp, y, s, nu, K):
    sq = lambda z: z * z if z > 0 else Fr(0)
    return sum(max(g) for g in ham_parts(Tf, Tp, y, s, nu, K, sq, lambda z: 1 / z))


def ham_curv(bx, y, s, nu, K):
    """Upper bounds on -G_ff and -G_pp over the box."""
    one, z = (XS, XS), (0, 0)
    def outer(lo, hi):
        return (lo * XS // 1, -((-hi * XS) // 1))
    f = Jet([outer(*bx[:2]), one, z, z, z])
    p = Jet([outer(*bx[2:]), z, one, z, z])
    parts = ham_parts(f, p, y, s, nu, K, Jet.sqpos, Jet.recip)
    return [Fr(sum(max(-j.a[i][0] for j in g) for g in parts), XS) for i in (3, 4)]


def ham_sup(y, s, nu, K, tol):
    """Bisect until the upper bound is within tol of the best rounded corner."""
    memo = {}

    def G(a, b):
        if (a, b) not in memo:
            memo[a, b] = rup(ham_point(a, b, y, s, nu, K))
        return memo[a, b]
    pl = PLANT
    todo = [((pl["Tinj_min"], pl["T0"], pl["Tcut"], pl["T0"]), None)]
    best = -Fr(10 ** 9)
    n = 0
    while todo:
        bx, inherited = todo.pop()
        n += 1
        a, b, d, e = bx
        cor = max(G(a, d), G(a, e), G(b, d), G(b, e))
        best = max(best, cor)
        # The parent curvature bound still holds on either child.
        if inherited is not None and cor + inherited <= best + tol:
            continue
        mf, mp = ham_curv(bx, y, s, nu, K)
        pf_, pp_ = max(mf, 0) * (b - a) ** 2 / 8, max(mp, 0) * (e - d) ** 2 / 8
        if cor + pf_ + pp_ <= best + tol:
            continue
        if pf_ >= pp_:
            m = (a + b) / 2
            kids = [(a, m, d, e), (m, b, d, e)]
        else:
            m = (d + e) / 2
            kids = [(a, b, d, m), (a, b, m, e)]
        kids.sort(key=lambda t: max(G(t[0], t[2]), G(t[1], t[3])))
        error = (pf_ / 4 + pp_) if pf_ >= pp_ else (pf_ + pp_ / 4)
        todo.extend((kid, error) for kid in kids)
    return rup(best + tol, 1000), n


def quad_range(p, s, lo, hi):
    """range of p t + s t^2/2 on [lo, hi]"""
    v = [p * t + s * t * t / 2 for t in (lo, hi)]
    if s != 0 and lo < -p / s < hi:
        v.append(-p * p / (2 * s))
    return min(v), max(v)


def ceiling_total(knots, y, theta, K):
    """V(0) + sup(-V(end)) + trapezoid of theta."""
    pl = PLANT
    c, Ta = pl["c"], pl["Ta"]
    t0 = pl["T0"] - Ta
    pf, pp, pr, _, _, _, sf, sp = y[0]
    v0 = pl["Cf"] * (pf * t0 + sf * t0 * t0 / 2) + pl["Cp"] * (pp * t0 + sp * t0 * t0 / 2) \
        + pl["Cr"] * pr * t0
    pf, pp, pr, rR, rP, rF, sf, sp = y[-1]
    ef = quad_range(pf, sf, pl["Tinj_min"] - Ta, t0)
    ep = quad_range(pp, sp, pl["Tcut"] - Ta, t0)
    tau = -pl["Cf"] * ef[0] - pl["Cp"] * ep[0] - pl["Cr"] * min(pr * t0, pr * (t0 - K["Dm"]))
    for S, r, e, top in ((pl["SR"], rR, ef, pl["pfrac"]), (pl["SF"], rF, ef, K["cap"]),
                         (pl["SP"], rP, ep, pl["pfrac"])):
        tau += S * max(-p * (r + c * z) for p in (-pl["dmax"], top) for z in e)
    tot = sum((knots[i + 1] - knots[i]) * (theta[2 * i] + theta[2 * i + 1]) / 2
              for i in range(len(knots) - 1))
    return v0 + tau + tot


def plain_budget(K):
    """Elementary first-law ceiling on produced heat (MWh_th): every reservoir and inflow, no dynamics."""
    pl = PLANT
    c, t0, dm = pl["c"], pl["T0"] - pl["Ta"], pl["dmax"]
    return {"fracture_zone": pl["Cf"] * (pl["T0"] - pl["Tinj_min"]),
            "outlet_zone": pl["Cp"] * (pl["T0"] - pl["Tcut"]),
            "rock": pl["Cr"] * K["Dm"],
            "conductive_recharge": K["x"] * pl["Kr"] * K["Dm"] * HORIZON,
            "native_brine_inflow": c * (K["l"] + K["lF"]) * dm * t0 * HORIZON,
            "stored_water": c * (pl["SR"] + pl["SP"] + pl["SF"]) * dm * t0}


# ---------------------------------------------------------------- certificate assembly
CS = 4096               # Coulomb and pressure claims are rounded outward to 1/4096


def const_rate(Q, d=0):
    return [(0, Fr(Q), Fr(d), Fr(60))]


def staged(Qs, d, Ti=None):
    step = HORIZON // len(Qs)
    Ti = Ti or [60] * len(Qs)
    return [(step * i, Fr(q), Fr(d), Fr(t)) for i, (q, t) in enumerate(zip(Qs, Ti))]


ONE = (Fr(1),) * 4
MU0, KAP0 = Fr(3, 5), Fr(3, 40)
BASELINE = const_rate(Fr(83, 4))
ACTIVE = staged([49, 47, 46, 41, 34], 4)
BALANCED = staged([41, 39, 37, 35, 33], 4, [60, 60, 60, 65, 70])
BALANCED[0:1] = [(0, Fr(0), Fr(4), Fr(60)), (1, *BALANCED[0][1:])]
POINTS = {       # mu, k, recharge, kappa ; tuned stage rates
    "worst": ((Fr(29, 50), Fr(4, 5), Fr(4, 5), Fr(39, 500)), [50, 48, 48, 42, 35]),
    "nominal": ((Fr(3, 5), Fr(1), Fr(1), Fr(3, 40)), [Fr(111, 2), Fr(105, 2), 51, 50, 44]),
    "best": ((Fr(31, 50), Fr(6, 5), Fr(6, 5), Fr(9, 125)), [57, 54, Fr(107, 2), 52, 42]),
}
BOX = {"k": (Fr(4, 5), Fr(6, 5), 8), "x": (Fr(4, 5), Fr(6, 5), 4), "mu": (Fr(29, 50), Fr(31, 50), 4),
       "kap": (Fr(9, 125), Fr(39, 500))}


def cells(name):
    a, b, n = BOX[name]
    return [(a + (b - a) * i / n, a + (b - a) * (i + 1) / n) for i in range(n)]


def pack_schedule(s):
    return [[int(t), q2s(Q), q2s(d), q2s(Ti)] for t, Q, d, Ti in s]


def pack_tube(g, tube):
    return {"grid": g, "L": [[n[0][i] for n in tube] for i in range(6)],
            "U": [[n[1][i] for n in tube] for i in range(6)],
            "jump": [[n[2][i] for n in tube[1:]] for i in range(4)]}


def up_(x, s=CS):
    return q2s(rup(x, s))


def dn_(x, s=CS):
    return q2s(rdn(x, s))


def run_claims(m):
    if not (m["qok"] and m["vok"]):
        raise RuntimeError("flow reversal not excluded")
    return {"net_MW_e_min": dn_(m["MW_min"]), "p_inj_max": up_(m["pinj"]), "T_prod_min": dn_(m["tpmin"]),
            "heat_MWh": [dn_(m["E"][0], 1), up_(m["E"][1], 1)],
            "pump_MWh": [dn_(m["W"][0], 1), up_(m["W"][1], 1)],
            "net_MWh_e": [dn_(m["net"][0], 1), up_(m["net"][1], 1)]}


def solve_run(job):
    cell, sched, hmax, frozen = job
    g, tube = propagate(cell, sched, hmax, frozen)
    m = measure(g, tube, cell, sched, frozen)
    return g, tube, m


def breach_day(g, tube, mu, kap, **kw):
    for n in range(len(tube)):
        v, _ = cfs_max(tube[n:n + 1], mu, kap, up=False, **kw)
        if v > 0:
            return Fr(g[n], TICK)
    return None


def safe_until(g, tube, mu, kap, **kw):
    last = None
    for n in range(len(tube)):
        v, _ = cfs_max(tube[n:n + 1], mu, kap, **kw)
        if v >= 0:
            return last
        last = Fr(g[n], TICK)
    return last


def point_run(sched, pt, hmax):
    """packed run at a single parameter point"""
    mu, k, x, kap = pt
    cell = (k, k, x, x)
    g, tube, m = solve_run((cell, sched, hmax, False))
    return {"schedule": pack_schedule(sched), "tube": pack_tube(g, tube),
            "claims": dict(run_claims(m), cfs_max=up_(cfs_max(tube, mu, kap)[0]))}, g, tube


def cert1(_=None):
    sched = const_rate(45)
    gA, A, mA = solve_run((ONE, sched, 5, False))
    gB, B, mB = solve_run((ONE, sched, 5, True))
    a = PLANT["kt"] + MU0 * KAP0
    pA, pB = mA["pF_end"], mB["pF_end"]
    return {"kind": "isothermal_blindness", "mu": q2s(MU0), "kappa": q2s(KAP0), "k": "1", "recharge": "1",
            "schedule": pack_schedule(sched),
            "coupled": pack_tube(gA, A), "frozen_viscosity": pack_tube(gB, B),
            "claims": {
                "screen_cfs_max": up_(cfs_max(B, MU0, KAP0, th=False)[0]),
                "screen_p_inj_max": up_(mB["pinj"]),
                "coupled_safe_until_day": q2s(safe_until(gA, A, MU0, KAP0)),
                "coupled_breach_by_day": q2s(breach_day(gA, A, MU0, KAP0)),
                "coupled_cfs_end_min": dn_(cfs_max(A[-1:], MU0, KAP0, up=False)[0]),
                "viscosity_only_cfs_max": up_(cfs_max(A, MU0, KAP0, th=False)[0]),
                "thermoelastic_only_breach_by_day": q2s(breach_day(gB, B, MU0, KAP0)),
                "viscosity_share_MPa": [dn_(MU0 * (pA[0] - pB[1])), up_(MU0 * (pA[1] - pB[0]))],
                "thermoelastic_share_MPa": [dn_(a * mA["D_end"][0]), up_(a * mA["D_end"][1])],
                "coupled_run": run_claims(mA)}}


# Rational endpoints selected offline. Rebuild both trajectories from scratch.
BRACKETS = {"mu": (Fr(1231, 2048), Fr(615, 1024)),
            "Q": (Fr(7861, 256), Fr(126019, 4096)),
            "k": (Fr(4214, 4096), Fr(4198, 4096))}


def cliff(name):
    safe, bad = BRACKETS[name]
    sides = []
    for v in (safe, bad):
        p = {"mu": MU0, "Q": Fr(31), "k": Fr(1)}
        p[name] = v
        k = p["k"]
        if name != "mu" or v == safe:  # friction has no feedback into the pre-slip state
            g, tube = propagate((k, k, Fr(1), Fr(1)), const_rate(p["Q"]), 2)
        side = {"mu": q2s(p["mu"]), "Q": q2s(p["Q"]), "k": q2s(p["k"]), "tube": pack_tube(g, tube)}
        if v == safe:
            top = cfs_max(tube, p["mu"], KAP0)[0]
            if top >= 0:
                raise ValueError("cliff side not safe")
            side["cfs_max"] = up_(top)
        else:
            side["breach_by_day"] = q2s(breach_day(g, tube, p["mu"], KAP0))
        sides.append(side)
    return {"parameter": name, "safe": sides[0], "breach": sides[1],
            "relative_width": q2s(abs(bad - safe) / max(bad, safe))}


def cell_job(job):
    ik, ix = job
    k, x = cells("k")[ik], cells("x")[ix]
    kap_hi = BOX["kap"][1]
    rec = {"k": [q2s(z) for z in k], "recharge": [q2s(z) for z in x]}
    nets = {}
    for tag, sched in (("baseline", BASELINE), ("active", ACTIVE), ("balanced", BALANCED)):
        g, tube, m = solve_run((k + x, sched, 14, False))
        nets[tag] = m["net"]
        if tag == "balanced":
            rec["balanced_p_res_max"] = up_(Fr(max(max(n[1][R], n[2][2]) for n in tube), VS))
        rec[tag] = {"tube": pack_tube(g, tube), "claims": dict(
            run_claims(m), cfs_max_by_mu=[up_(cfs_max(tube, mu[0], kap_hi)[0]) for mu in cells("mu")])}
    rec["gain_MWh_e_min"] = dn_(nets["active"][0] - nets["baseline"][1], 1)
    rec["gain_fraction_min"] = dn_(nets["active"][0] / nets["baseline"][1] - 1, 10000)
    rec["balanced_gain_MWh_e_min"] = dn_(nets["balanced"][0] - nets["baseline"][1], 1)
    rec["balanced_gain_fraction_min"] = dn_(nets["balanced"][0] / nets["baseline"][1] - 1, 10000)
    return rec


def aux_job(name):
    pt = POINTS["worst"][0]
    scheds = {
        "faster_fixed_rate": const_rate(22),
        "drawdown_constant_rate": const_rate(39, 4),
        "active_at_corner": ACTIVE,
        "active_with_recirculation": staged([s[1] for s in ACTIVE], 4, [60, 60, 60, 70, 70])}
    run, g, tube = point_run(scheds[name], pt, 8)
    b = breach_day(g, tube, pt[0], pt[3])
    if b is not None:
        run["claims"]["breach_by_day"] = q2s(b)
    return name, run


def noninteger(_):
    raise ValueError("integer hint required")


def load_hints():
    with open(os.path.join(HERE, "dual_hints.json"), encoding="ascii") as fh:
        records = json.load(fh, parse_float=noninteger, parse_constant=noninteger)["points"]
    for name in POINTS:
        p = records[name]
        times = p["knots"]
        if (not all(type(t) is int for t in times) or times[0] != 0 or times[-1] != HORIZON
                or not all(a < b for a, b in zip(times, times[1:]))
                or len(p["nu"]) != 2*(len(times)-1) or len(p["y"]) != len(times)
                or not all(type(z) is int for z in p["nu"])
                or not all(len(row) == 8 and all(type(z) is int for z in row) for row in p["y"])):
            raise ValueError("bad multiplier data")
    return records


def sup_job(a):
    return ham_sup(*a)[0]


def point_job(job):
    pt, sched = job
    return point_run(sched, pt, 8)[0]


def cert4(pool):
    out = []
    hints = load_hints()
    pending = {}
    for name, (pt, rates) in POINTS.items():
        for tag, sched in (("tuned", staged(rates, 4)), ("robust", ACTIVE), ("balanced", BALANCED)):
            pending[name, tag] = pool.apply_async(point_job, ((pt, sched),))
    for name in ("worst", "nominal", "best"):
        pt, rates = POINTS[name]
        K = ham_consts(pt)
        kn = hints[name]["knots"]
        y = [[Fr(v, 1 << 32) for v in row] for row in hints[name]["y"]]
        nu = [Fr(v, 1 << 32) for v in hints[name]["nu"]]
        if min(nu) < 0 or (name == "best" and min(row[2] for row in y) < 0):
            raise ValueError("multiplier sign")
        jobs = []
        for i in range(len(kn) - 1):
            s = [(b - a) / (kn[i + 1] - kn[i]) for a, b in zip(y[i], y[i + 1])]
            for e in (0, 1):
                jobs.append((y[i + e], s, nu[2 * i + e], K, Fr(1, 20)))
        theta = pool.map(sup_job, jobs, 1)
        top = rup(ceiling_total(kn, y, theta, K), 1)
        runs = {}
        for tag in ("tuned", "robust", "balanced"):
            runs[tag] = pending[name, tag].get()
            net = Fr(runs[tag]["claims"]["net_MWh_e"][0])
            runs[tag]["efficiency_min"] = q2s(net / top)
        bud = plain_budget(K)
        out.append({"point": name, "mu": q2s(pt[0]), "k": q2s(pt[1]), "recharge": q2s(pt[2]),
                    "kappa": q2s(pt[3]), "knots": kn, "y": hints[name]["y"], "nu": hints[name]["nu"],
                    "theta": [q2s(t) for t in theta], "ceiling_MWh_e": q2s(top),
                    "budget_MWh_th": {k: up_(v, 1) for k, v in bud.items()},
                    "budget_ceiling_MWh_e": up_(PLANT["eta"] * sum(bud.values()), 1),
                    "max_rock_cooling_K": up_(K["Dm"]), "runs": runs})
    return {"kind": "first_law_coulomb_ceiling", "multiplier_order": list(MULT), "points": out}


def write_cert(name, body):
    body["plant"] = {k: q2s(v) for k, v in PLANT.items()}
    body["horizon_days"] = HORIZON
    text = json.dumps(body, sort_keys=True, separators=(",", ":"))
    dg = hashlib.sha256(text.encode("ascii")).hexdigest()
    with open(os.path.join(CERT_DIR, name + ".json"), "w", encoding="ascii") as fh:
        fh.write('{"body":%s,"sha256":"%s"}\n' % (text, dg))
    return dg


def dispatch(job):
    f, a = job
    return globals()[f](a)


def main():
    os.makedirs(CERT_DIR, exist_ok=True)
    nk, nx = BOX["k"][2], BOX["x"][2]
    jobs = [("cliff", n) for n in ("mu", "Q", "k")] + [("cert1", None)]
    jobs += [("aux_job", n) for n in ("faster_fixed_rate", "drawdown_constant_rate", "active_at_corner",
                                      "active_with_recirculation")]
    jobs += [("cell_job", (i, j)) for i in range(nk) for j in range(nx)]
    with multiprocessing.get_context("fork").Pool(WORKERS) as pool:
        res = pool.map(dispatch, jobs, 1)
        c4 = cert4(pool)
    cap = Fr(c4["points"][0]["ceiling_MWh_e"])
    c4["guarantee_fraction_min"] = {
        tag: q2s(min(Fr(row["active" if tag == "robust" else tag]["claims"]["net_MWh_e"][0]) for row in res[8:]) / cap)
        for tag in ("robust", "balanced")}
    box_cap = Fr(c4["points"][-1]["ceiling_MWh_e"])
    c4["uniform_ceiling_MWh_e"] = q2s(box_cap)
    c4["uniform_fraction_min"] = {
        tag: q2s(Fr(value)*cap/box_cap) for tag, value in c4["guarantee_fraction_min"].items()}
    c3 = {"kind": "robust_schedule_gain", "schedules": {"baseline": pack_schedule(BASELINE),
                                                        "active": pack_schedule(ACTIVE), "balanced": pack_schedule(BALANCED)},
          "box": {n: [q2s(BOX[n][0]), q2s(BOX[n][1])] for n in BOX},
          "splits": {n: BOX[n][2] for n in ("k", "x", "mu")}, "cells": res[8:], "corner_runs": dict(res[4:8])}
    net = lambda c, t, i: Fr(c[t]["claims"]["net_MWh_e"][i])
    c3["summary"] = {
        "min_gain_MWh_e": q2s(min(Fr(c["gain_MWh_e_min"]) for c in res[8:])),
        "min_gain_fraction": q2s(min(Fr(c["gain_fraction_min"]) for c in res[8:])),
        "worst_active_minus_best_baseline": q2s(min(net(c, "active", 0) for c in res[8:])
                                                - max(net(c, "baseline", 1) for c in res[8:]))}
    for field in ("balanced_gain_MWh_e_min", "balanced_gain_fraction_min"):
        c3["summary"][field] = q2s(min(Fr(c[field]) for c in res[8:]))
    for name, body in (("cert1", res[3]), ("cert2", {"kind": "seismic_cliffs", "kappa": q2s(KAP0),
                       "cliffs": res[:3]}), ("cert3", c3), ("cert4", c4)):
        print(name, write_cert(name, body))
    return 0


if __name__ == "__main__":
    sys.exit(main())
