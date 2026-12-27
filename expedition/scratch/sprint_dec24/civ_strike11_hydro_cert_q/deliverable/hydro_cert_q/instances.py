"""Problem instances. Every number is an exact Fraction in SI units (metres, seconds)."""
from fractions import Fraction as Q

G = Q(981, 100)


def steady_loss(L, D, f, V):
    return f * L * V * V / (2 * G * D)


def profile(top, N):
    """Conduit elevation falling linearly from `top` at the reservoir to 0 at the valve."""
    return [top * (1 - Q(i, N)) for i in range(N + 1)]


def linear(Tc):
    return [(Q(0), Q(1)), (Tc, Q(0))]


def two_stage(Tc, tk, yk):
    return [(Q(0), Q(1)), (tk, yk), (Tc, Q(0))]


# ----- certificate 1: long high-head penstock, load rejection -------------------
C1 = dict(L=Q(12000), D=Q(3, 2), f=Q(16, 1000), a=Q(1200), H0=Q(450), V0=Q(3),
          Tc=Q(8), top=Q(400), burst=Q(780), hvap=Q(-10))


def cert1_spec(N):
    c = C1
    loss = steady_loss(c["L"], c["D"], c["f"], c["V0"])
    return dict(kind="reservoir_valve", N=N, bits=40, L=c["L"], D=c["D"], g=G,
                f=(c["f"],) * 2, a=(c["a"],) * 2, href=(c["H0"],) * 2,
                K2=c["V0"] ** 2 / (c["H0"] - loss), z=profile(c["top"], N),
                hvap=c["hvap"], cavity=False, schedule=linear(c["Tc"]), steps=N * 12 // 5)


# ----- certificate 2: pump trip on a rising main with a valley ------------------
C2 = dict(L=Q(1200), D=Q(3, 5), f=Q(16, 1000), a=Q(1100), HR=Q(80), V0=Q(1),
          trip=Q(1, 5), hvap=Q(-10), dip=Q(80), rating=Q(250))


def cert2_spec(N, cavity):
    c = C2
    z = [-c["dip"] * Q(i, N) * (1 - Q(i, N)) for i in range(N + 1)]
    return dict(kind="pump_reservoir", N=N, bits=40, L=c["L"], D=c["D"], g=G,
                f=(c["f"],) * 2, a=(c["a"],) * 2, href=(c["HR"],) * 2, V0=c["V0"],
                trip_time=c["trip"], z=z, hvap=c["hvap"], cavity=cavity, steps=6 * N)


# ----- certificates 3 and 4: friction-controlled gravity transmission main ------
MAIN = dict(L=Q(8000), D=Q(4, 5), f=Q(18, 1000), a=Q(1000), H0=Q(62), K2=Q(4, 3),
            Tc=Q(96), top=Q(30), hvap=Q(-10))
KNEE = (Q(16), Q(11, 50))
BOX = dict(a=(Q(950), Q(1050)), f=(Q(153, 10000), Q(207, 10000)),
           H0=(Q(6014, 100), Q(6386, 100)))
CUTS = dict(a=8, f=6, H0=2)


def main_spec(N, bits, a, f, h, schedule, steps):
    m = MAIN
    return dict(kind="reservoir_valve", N=N, bits=bits, L=m["L"], D=m["D"], g=G, f=f, a=a,
                href=h, K2=m["K2"], z=profile(m["top"], N), hvap=m["hvap"], cavity=False,
                schedule=schedule, steps=steps)


def breakpoints(key):
    lo, hi = BOX[key]
    n = CUTS[key]
    return [lo + (hi - lo) * Q(i, n) for i in range(n + 1)]


def closing_steps(N, a_hi):
    """Steps after which the valve is shut for every wave speed up to a_hi."""
    x = MAIN["Tc"] * a_hi * N / MAIN["L"]
    return -((-x.numerator) // x.denominator)


C4 = dict(N=16, bits=40, steps=320, tau_knee=Q(11, 50), quantum=Q(1, 65536), coarse=Q(1),
          rupture_allow=Q(255, 2), cavitation_allow=Q(163))


def cert4_spec(tk):
    m = MAIN
    return main_spec(C4["N"], C4["bits"], (m["a"],) * 2, (m["f"],) * 2, (m["H0"],) * 2,
                     two_stage(m["Tc"], tk, C4["tau_knee"]), C4["steps"])
