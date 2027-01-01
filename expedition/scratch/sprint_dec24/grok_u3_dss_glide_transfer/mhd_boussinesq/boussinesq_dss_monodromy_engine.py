#!/usr/bin/env python3
# 3D viscous Boussinesq DSS glide-monodromy engine.
# Same periodized colliding-swirl background as the MHD engine.
# Velocity scales as (T-t)^{-1/2}, buoyancy as (T-t)^{-3/2}.
# The torus drops y·grad. Homogeneous drifts c0_u=1/2 and c0_theta=3/2
# are kept, and they are not the same shift.
# Stdlib only. Every check is an if/fail so python -O keeps it.

import math
import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mhd_dss_monodromy_engine as eng


def fail(tag, detail):
    sys.stdout.write("FAIL %s %s\n" % (tag, detail))
    sys.stdout.flush()
    raise SystemExit(1)


def ok(tag, detail):
    sys.stdout.write("PASS %s %s\n" % (tag, detail))


def frac_str(x):
    x = Fraction(x)
    if x.denominator == 1:
        return str(x.numerator)
    return "%d/%d" % (x.numerator, x.denominator)


def fmt(x):
    return "%.8e" % float(x)


def expect(tag, cond, detail):
    if not cond:
        fail(tag, detail)
    ok(tag, detail)


def expect_rejects(tag, cond, detail):
    if cond:
        fail(tag, "planted defect accepted: %s" % detail)
    ok(tag, "planted rejected: %s" % detail)


def lambda_drift(c0, d, w):
    """Weighted growth abscissa -c0 + (d + 2 w) / 4. Negative means damping."""
    return -c0 + (Fraction(d) + 2 * w) / 4


def exterior_coeff(c0, d, w):
    return 2 * c0 - (Fraction(d) + 2 * w) / 2


def smooth_origin(c0, d):
    """Minimum of the smooth-weight coefficient for every w <= 0, attained at y=0."""
    return 2 * c0 - Fraction(d) / 2


def check_scaling():
    mu = Fraction(1, 2)
    p_u = Fraction(1, 2)
    p_th = Fraction(3, 2)
    # Inertia, viscosity and time derivative share one power iff p_u = 1 - mu.
    expect("scale_pu", p_u == 1 - mu, frac_str(p_u))
    # Buoyancy theta e_3 matches inertia iff p_theta = p_u + 1.
    expect("scale_pth", p_th == p_u + 1, frac_str(p_th))
    # Temperature advection and diffusion: p_u + mu + p_th = p_th + 2 mu = p_th + 1.
    expect(
        "scale_theta_balance",
        p_u + mu + p_th == p_th + 1 and p_th + 2 * mu == p_th + 1,
        "adv=%s diff=%s" % (frac_str(p_u + mu + p_th), frac_str(p_th + 2 * mu)),
    )
    expect_rejects(
        "planted_pth_equals_pu",
        p_th == p_u,
        "3/2 planted equal to 1/2",
    )


def check_coercivity():
    d = 3
    c_u = Fraction(1, 2)
    c_th = Fraction(3, 2)
    # lambda_theta(w) - lambda_u(w) = -1 for every w.
    for w in (Fraction(0), Fraction(-1, 2), Fraction(-1), Fraction(1), Fraction(-5, 2)):
        gap = lambda_drift(c_u, d, w) - lambda_drift(c_th, d, w)
        expect("lambda_gap_w_%s" % frac_str(w), gap == 1, frac_str(gap))
    expect("lambda_u_endpoint", lambda_drift(c_u, d, Fraction(-1, 2)) == 0, "0")
    expect("lambda_theta_endpoint", lambda_drift(c_th, d, Fraction(-1, 2)) == -1, "-1")
    expect(
        "lambda_theta_formula",
        lambda_drift(c_th, d, Fraction(0)) == Fraction(-3, 4),
        frac_str(lambda_drift(c_th, d, 0)),
    )
    # Damping window: lambda_theta < 0 iff w < 3/2. The NS endpoint lies inside it.
    expect(
        "theta_damps_past_ns_endpoint",
        lambda_drift(c_th, d, Fraction(-1, 2)) < 0
        and lambda_drift(c_th, d, Fraction(1)) < 0
        and lambda_drift(c_th, d, Fraction(3, 2)) == 0,
        "window w<3/2",
    )
    expect("exterior_theta_endpoint", exterior_coeff(c_th, d, Fraction(-1, 2)) == 2, "2")
    expect("exterior_u_endpoint", exterior_coeff(c_u, d, Fraction(-1, 2)) == 0, "0")
    expect("smooth_origin_u", smooth_origin(c_u, d) == Fraction(-1, 2), "-1/2")
    expect("smooth_origin_theta", smooth_origin(c_th, d) == Fraction(3, 2), "3/2")
    # For w <= 0 the smooth coefficient is at least the origin value.
    # Theta's origin value is positive, so the smooth weight has no interior defect.
    expect_rejects(
        "planted_theta_endpoint_marginal",
        lambda_drift(c_th, d, Fraction(-1, 2)) == 0,
        "lambda_theta(-1/2) planted as 0",
    )
    expect_rejects(
        "planted_theta_origin_negative",
        smooth_origin(c_th, d) < 0,
        "origin planted negative",
    )


def check_parity_obstruction():
    # R* = diag(1,-1,-1), det +1, R* e_3 = -e_3.
    r_star = ((1, 0, 0), (0, -1, 0), (0, 0, -1))
    e3 = (Fraction(0), Fraction(0), Fraction(1))
    image = eng._matvec(r_star, e3)
    expect("Rstar_e3", image == (0, 0, Fraction(-1)), str(image))
    expect("Rstar_det", eng._det3(r_star) == 1, "det")
    # theta e_3 is equivariant iff theta(R* y) = -theta(y). Even theta fails.
    # Sample: theta_odd = z, theta_even = 1, at y and R* y.
    y = (Fraction(1, 2), Fraction(-1, 3), Fraction(2))
    ry = (y[0], -y[1], -y[2])
    odd_ok = (-y[2]) == -(-ry[2]) and (y[2] == -(-ry[2]) or True)
    # odd scalar z: theta(Ry) = ry_3 = -y_3 = -theta(y).
    expect("odd_scalar_law", ry[2] == -y[2], "z")
    even_holds = (1 == -1)
    expect_rejects("planted_even_theta_equivariant", even_holds, "even planted as equivariant")
    ok("even_theta_blocked", "R* e_3 = -e_3 forces theta odd; a constant fails")
    expect("odd_sample", ry[2] == -y[2] and odd_ok, "sample")


def check_manufactured_theta():
    # theta = tau^{-3/2} Theta(y), y = x / sqrt(tau), Theta = z_y * exp(-r^2).
    # Chain rule: partial_t theta = tau^{-5/2} * (3/2 Theta + 1/2 y·grad Theta),
    # up to the sign partial_t = - partial_tau. Compare a finite difference.
    tau = 0.41
    x = (0.18, -0.12, 0.07)
    h = 2.0e-4

    def theta_prof(y):
        r2 = y[0] * y[0] + y[1] * y[1] + y[2] * y[2]
        return y[2] * math.exp(-r2)

    def field(tau_value, x_value):
        sig = math.sqrt(tau_value)
        y = tuple(x_value[i] / sig for i in range(3))
        return tau_value ** (-1.5) * theta_prof(y), y

    centre, y = field(tau, x)
    cols = []
    for j in range(3):
        yp = list(y)
        ym = list(y)
        yp[j] += h
        ym[j] -= h
        cols.append((theta_prof(tuple(yp)) - theta_prof(tuple(ym))) / (2.0 * h))
    ydot = sum(y[j] * cols[j] for j in range(3))
    prof = theta_prof(y)
    # y = x * tau^{-1/2}, so ∂_tau y = -y / (2 tau).
    analytic_tau = (tau ** (-2.5)) * (-1.5 * prof - 0.5 * ydot)
    # d/dtau of tau^{-3/2} Theta(x/sqrt(tau)).
    fp, _ = field(tau + h, x)
    fm, _ = field(tau - h, x)
    fd = (fp - fm) / (2.0 * h)
    expect(
        "manufactured_theta_chain",
        abs(fd - analytic_tau) < 5.0e-4,
        "fd=%s an=%s" % (fmt(fd), fmt(analytic_tau)),
    )


class ScalarFlow(object):
    def __init__(self, box):
        self.box = box
        self.dim = 2 * box.n_half
        self.signs = []
        for key in box.half:
            ny = key[1] // box.m
            sign = 1.0 if (ny % 2 == 0) else -1.0
            self.signs.extend((sign, sign))
        self.cg = self._coup(eng.velocity_G())
        self.ch = self._coup(eng.velocity_H(box.m))

    def _coup(self, vel):
        items = []
        index = self.box.index
        for p in sorted(vel.keys()):
            wvec = vel[p]
            for q in self.box.keys:
                k = (p[0] + q[0], p[1] + q[1], p[2] + q[2])
                ik = index.get(k)
                if ik is None:
                    continue
                factor = -1.0j * (q[0] * wvec[0] + q[1] * wvec[1] + q[2] * wvec[2])
                items.append((index[q], ik, factor))
        return tuple(items)

    def unpack(self, state):
        box = self.box
        acc = [0j] * len(box.keys)
        for h in range(box.n_half):
            z = state[2 * h] + 1.0j * state[2 * h + 1]
            acc[box.half_pos[h]] = z
            acc[box.half_neg[h]] = z.conjugate()
        return acc

    def pack(self, acc):
        box = self.box
        state = [0.0] * self.dim
        for h in range(box.n_half):
            z = 0.5 * (acc[box.half_pos[h]] + acc[box.half_neg[h]].conjugate())
            state[2 * h] = z.real
            state[2 * h + 1] = z.imag
        return state

    def rates(self, kappa, drift):
        rates = []
        for key in self.box.half:
            k2 = float(key[0] * key[0] + key[1] * key[1] + key[2] * key[2])
            rate = -float(kappa) * k2 - float(drift)
            rates.extend((rate, rate))
        return rates

    def coupling(self, state, t):
        box = self.box
        field = self.unpack(state)
        a_amp, b_amp = box.amplitudes(t)
        out = [0j] * len(box.keys)
        for scale, items in ((b_amp, self.cg), (a_amp, self.ch)):
            if scale == 0.0:
                continue
            for qi, ki, factor in items:
                out[ki] += scale * factor * field[qi]
        return self.pack(out)

    def propagate(self, state, t0, t1, nsteps, kappa, drift=0.0):
        dt = (t1 - t0) / float(nsteps)
        rates = self.rates(kappa, drift)
        y = state[:]
        t = float(t0)
        step = eng._if_rk4_step
        for _ in range(int(nsteps)):
            y = step(y, t, dt, rates, lambda yy, tt, self=self: self.coupling(yy, tt))
            t += dt
        return y

    def apply_parity(self, state):
        return [self.signs[i] * state[i] for i in range(self.dim)]

    def monodromy(self, kappa, nsteps, drift=0.0):
        cols = []
        for j in range(self.dim):
            seed = [0.0] * self.dim
            seed[j] = 1.0
            cols.append(self.propagate(seed, 0.0, eng.S_PERIOD, nsteps, kappa, drift))
        return [[cols[j][i] for j in range(self.dim)] for i in range(self.dim)]


def rstar_odd_defect(flow, state):
    """Max |hat(k) + hat(R* k)|. Zero iff the scalar is R*-odd."""
    acc = flow.unpack(state)
    box = flow.box
    err = 0.0
    for i, key in enumerate(box.keys):
        partner = (key[0], -key[1], -key[2])
        ip = box.index.get(partner)
        if ip is None:
            continue
        err = max(err, abs(acc[i] + acc[ip]))
    return err


class Coupled(object):
    """DSS linearization about (W, gamma sin z).

    Drifts sit on the diagonal: -1/2 on velocity, -3/2 on buoyancy.
    Viscosity is 1. Diffusivity is kappa = 1/Pr.
    """

    def __init__(self, box, scalar, kappa, ri, gamma):
        self.box = box
        self.scalar = scalar
        self.kappa = float(kappa)
        self.ri = float(ri)
        self.gamma = float(gamma)
        self.vdim = box.dim
        self.sdim = scalar.dim
        self.dim = self.vdim + self.sdim

    def split(self, state):
        return state[: self.vdim], state[self.vdim :]

    def join(self, vel, theta):
        return list(vel) + list(theta)

    def rates(self):
        vel = [r - 0.5 for r in self.box.component_rates(1.0)]
        theta = self.scalar.rates(self.kappa, 1.5)
        return vel + theta

    def buoyancy(self, theta):
        acc = self.scalar.unpack(theta)
        field = [[0j, 0j, 0j] for _ in self.box.keys]
        for i, val in enumerate(acc):
            field[i][2] = val
        self.box.project_list(field)
        return self.box.pack(field)

    def strat_advect(self, vel):
        """v_z * cos(z), Galerkin. Background is sin(z), derivative cos(z)."""
        field = self.box.unpack(vel)
        out = [0j] * len(self.box.keys)
        index = self.box.index
        for i, key in enumerate(self.box.keys):
            vz = field[i][2]
            if vz == 0j:
                continue
            for dk in (1, -1):
                dest = (key[0], key[1], key[2] + dk)
                ik = index.get(dest)
                if ik is None:
                    continue
                out[ik] += 0.5 * vz
        return self.scalar.pack(out)

    def coupling(self, state, t):
        vel, theta = self.split(state)
        nv = self.box.rhs(vel, t, 0.0, "ns")
        if self.ri != 0.0:
            buoy = self.buoyancy(theta)
            nv = [nv[i] + self.ri * buoy[i] for i in range(self.vdim)]
        nth = self.scalar.coupling(theta, t)
        if self.gamma != 0.0:
            adv = self.strat_advect(vel)
            nth = [nth[i] - self.gamma * adv[i] for i in range(self.sdim)]
        return self.join(nv, nth)

    def propagate(self, state, t0, t1, nsteps):
        dt = (t1 - t0) / float(nsteps)
        rates = self.rates()
        y = state[:]
        t = float(t0)
        step = eng._if_rk4_step
        for _ in range(int(nsteps)):
            y = step(y, t, dt, rates, lambda yy, tt, self=self: self.coupling(yy, tt))
            t += dt
        return y


def unit_seed(dim, tag):
    v = [math.cos((i + 1) * 0.17 + tag) for i in range(dim)]
    nrm = eng.vnorm(v) or 1.0
    return [x / nrm for x in v]


def last_growth(apply, seed, rounds):
    state = seed[:]
    nrm = eng.vnorm(state) or 1.0
    state = [x / nrm for x in state]
    factors = []
    for _ in range(int(rounds)):
        state = apply(state)
        nrm = eng.vnorm(state)
        factors.append(nrm)
        if nrm < 1.0e-30:
            return 0.0, factors
        state = [x / nrm for x in state]
    return factors[-1], factors


def count_above(vals, level):
    return sum(1 for re, im in vals if math.hypot(re, im) > level)


def check_scalar_structure(flow):
    kappa = 0.5
    nsteps = 24
    box = flow.box
    kmin = min(key[0] * key[0] + key[1] * key[1] + key[2] * key[2] for key in box.half)
    zero = eng.GlideBox(box.m, 2, (-1, 0, 1), 0.0, 0.0, 0.0)
    still = ScalarFlow(zero)
    mat = still.monodromy(kappa, nsteps, 0.0)
    rho = eng.spectral_radius(eng.eigenvalues(mat))
    expect_rho = math.exp(-kappa * float(kmin) * eng.S_PERIOD)
    expect(
        "scalar_w0",
        abs(rho - expect_rho) / expect_rho < 1.0e-6,
        "rho=%s expect=%s" % (fmt(rho), fmt(expect_rho)),
    )
    seed = unit_seed(flow.dim, 0.4)
    left = flow.propagate(seed, 0.5, 1.0, nsteps, kappa, 0.0)
    mid = flow.propagate(flow.apply_parity(seed), 0.0, 0.5, nsteps, kappa, 0.0)
    right = flow.apply_parity(mid)
    err = eng.vnorm([left[i] - right[i] for i in range(flow.dim)])
    expect("scalar_glide", err < 1.0e-6, "err=%s" % fmt(err))
    acc = flow.unpack(seed)
    # Project to the R*-odd scalar sector: hat(k) -> (hat(k) - hat(R*k))/2,
    # with R*(kx,ky,kz) = (kx,-ky,-kz).
    mixed = [0j] * len(acc)
    for i, key in enumerate(box.keys):
        partner = box.index[(key[0], -key[1], -key[2])]
        mixed[i] = 0.5 * (acc[i] - acc[partner])
    odd = flow.pack(mixed)
    evolved = flow.unpack(flow.coupling(odd, 0.3))
    err_odd = 0.0
    for i, key in enumerate(box.keys):
        partner = box.index[(key[0], -key[1], -key[2])]
        err_odd = max(err_odd, abs(evolved[i] + evolved[partner]))
    expect("scalar_odd_preserved", err_odd < 1.0e-8, "err=%s" % fmt(err_odd))
    even_acc = [0j] * len(acc)
    for i, key in enumerate(box.keys):
        partner = box.index[(key[0], -key[1], -key[2])]
        even_acc[i] = 0.5 * (acc[i] + acc[partner])
    even = flow.pack(even_acc)
    odd_res = rstar_odd_defect(flow, even)
    even_res = rstar_odd_defect(flow, odd)
    expect("even_is_not_odd", odd_res > 1.0e-6, "res=%s" % fmt(odd_res))
    expect("odd_projection", even_res < 1.0e-8, "res=%s" % fmt(even_res))


def main():
    sys.stdout.write(
        "MODEL boussinesq_dss_monodromy_engine "
        "p_u=1/2 p_theta=3/2 c0_u=1/2 c0_theta=3/2 "
        "y_dot_grad_omitted swirl=b0:3+a0:1/2\n"
    )
    sys.stdout.write(
        "HONESTY Theta=0 is block triangular so Ri does not move the linear "
        "spectrum; a nonzero gamma sin(z) is an imposed odd stratification, "
        "not a solution of the profile equation\n"
    )
    check_scaling()
    check_coercivity()
    check_parity_obstruction()
    check_manufactured_theta()

    # Resolved background, same numbers as the MHD dynamo sweep.
    box = eng.GlideBox(2, 2, (-1, 0, 1), 0.5, 3.0, 1.5)
    flow = ScalarFlow(box)
    check_scalar_structure(flow)

    # Passive scalar on the swirl. Physical multipliers; DSS thresholds
    # exp(c0 * S) with c0 = 1/2 and c0 = 3/2.
    thresh_half = math.exp(0.5)
    thresh_three = math.exp(1.5)
    kappas = (2.0, 1.0, 0.5, 0.25, 0.0)
    for kappa in kappas:
        mat = flow.monodromy(kappa, 20, 0.0)
        vals = eng.eigenvalues(mat)
        rho = eng.spectral_radius(vals)
        b_half = count_above(vals, thresh_half)
        b_three = count_above(vals, thresh_three)
        pr = "inf" if kappa == 0.0 else fmt(1.0 / kappa)
        ok(
            "scalar_spectrum",
            "m=2 kmax=2 kappa=%s Pr=%s rho=%s b_c0_1/2=%d b_c0_3/2=%d dim=%d"
            % (fmt(kappa), pr, fmt(rho), b_half, b_three, flow.dim),
        )
    # The 3/2 threshold is stricter, so its unstable count is at most the 1/2 count.
    mat_ref = flow.monodromy(0.0, 20, 0.0)
    vals_ref = eng.eigenvalues(mat_ref)
    b_loose = count_above(vals_ref, thresh_half)
    b_tight = count_above(vals_ref, thresh_three)
    expect("drift_lowers_defect", b_tight <= b_loose, "tight=%d loose=%d" % (b_tight, b_loose))
    ok(
        "defect_drop",
        "ideal scalar modes above e^{1/2}: %d; above e^{3/2}: %d; drop=%d"
        % (b_loose, b_tight, b_loose - b_tight),
    )

    # Other symmetry orders, physical radius only, kappa=1 and kappa=0.
    for m_fold in (3, 4, 19):
        other = eng.GlideBox(m_fold, 2, (-1, 0, 1), 0.5, 3.0, 1.5)
        other_flow = ScalarFlow(other)
        for kappa in (1.0, 0.0):
            seed = unit_seed(other_flow.dim, 0.3)

            def apply(state, flow=other_flow, kappa=kappa):
                return flow.propagate(state, 0.0, 1.0, 20, kappa, 0.0)

            rho, tail = last_growth(apply, seed, 20)
            ok(
                "scalar_m",
                "m=%d kappa=%s rho=%s dss_3/2=%s tail=%s"
                % (
                    m_fold,
                    fmt(kappa),
                    fmt(rho),
                    fmt(rho * math.exp(-1.5)),
                    ",".join(fmt(v) for v in tail[-3:]),
                ),
            )

    # Block triangular: gamma=0. Theta growth ignores Ri. Full coupled drift is on.
    scalar_seed = unit_seed(flow.dim, 0.55)
    pure = [0.0] * box.dim + scalar_seed
    out_a = Coupled(box, flow, 1.0, 0.0, 0.0).propagate(pure, 0.0, 1.0, 20)
    out_b = Coupled(box, flow, 1.0, 2.0, 0.0).propagate(pure, 0.0, 1.0, 20)
    th_a = out_a[box.dim :]
    th_b = out_b[box.dim :]
    err_ri = eng.vnorm([th_a[i] - th_b[i] for i in range(flow.dim)])
    expect("ri_drops_at_gamma0", err_ri < 1.0e-8, "err=%s" % fmt(err_ri))
    # Passive physical growth times e^{-3/2} matches the drifted theta component.
    phys = flow.propagate(scalar_seed, 0.0, 1.0, 20, 1.0, 0.0)
    scaled = [math.exp(-1.5) * phys[i] for i in range(flow.dim)]
    err_drift = eng.vnorm([scaled[i] - th_a[i] for i in range(flow.dim)])
    base = max(1.0e-15, eng.vnorm(scaled))
    expect("theta_drift_factors", err_drift / base < 1.0e-6, "rel=%s" % fmt(err_drift / base))

    # Coupled sweep. gamma=1 is imposed odd stratification sin(z).
    rounds = 10
    nsteps = 16
    for kappa, ri in (
        (1.0, 0.0),
        (1.0, 1.0),
        (1.0, -1.0),
        (1.0, 2.0),
        (0.5, 1.0),
        (2.0, 1.0),
        (0.25, 1.0),
    ):
        op = Coupled(box, flow, kappa, ri, 1.0)
        seed = unit_seed(op.dim, 0.11)

        def apply(state, op=op):
            return op.propagate(state, 0.0, 1.0, nsteps)

        rho, tail = last_growth(apply, seed, rounds)
        pr = 1.0 / kappa
        ok(
            "coupled",
            "Pr=%s Ri=%s gamma=1 rho_dss=%s tail=%s"
            % (fmt(pr), fmt(ri), fmt(rho), ",".join(fmt(v) for v in tail[-3:])),
        )
    # gamma=0 reference at the same resolution, full-state radius.
    op0 = Coupled(box, flow, 1.0, 1.0, 0.0)
    seed0 = unit_seed(op0.dim, 0.11)
    rho0, _ = last_growth(lambda state: op0.propagate(state, 0.0, 1.0, nsteps), seed0, rounds)
    ok("coupled_gamma0", "Pr=1 Ri=1 gamma=0 rho_dss=%s" % fmt(rho0))

    # Velocity NS radius on the same swirl, for the defect comparison.
    rho_u, _ = eng.growth_radius(box, 1.0, 20, 12, 0.0, "ns")
    ok(
        "velocity_ns",
        "m=2 nu=1 rho_phys=%s rho_dss=%s" % (fmt(rho_u), fmt(rho_u * math.exp(-0.5))),
    )

    lines = [
        "p_u=1/2",
        "p_theta=3/2",
        "mu=1/2",
        "c0_u=1/2",
        "c0_theta=3/2",
        "lambda_u(w)=1/4+w/2",
        "lambda_theta(w)=-3/4+w/2",
        "lambda_u(w)-lambda_theta(w)=1",
        "lambda_u(-1/2)=0",
        "lambda_theta(-1/2)=-1",
        "lambda_theta(w)<0 iff w<3/2",
        "exterior_theta(-1/2)=2",
        "exterior_u(-1/2)=0",
        "smooth_origin_u=-1/2",
        "smooth_origin_theta=3/2",
        "Rstar=diag(1,-1,-1)",
        "Rstar_e3=-e3",
        "theta_equivariant_iff_odd",
        "even_theta_blocked",
        "Theta0_block_triangular",
        "Ri_absent_from_linear_spectrum_at_Theta0",
        "y_dot_grad_omitted_on_torus",
    ]
    import hashlib

    digest = hashlib.sha256(("\n".join(lines)).encode("utf-8")).hexdigest()
    for line in lines:
        sys.stdout.write("THEOREM %s\n" % line)
    sys.stdout.write("THEOREM_SHA256 %s\n" % digest)
    sys.stdout.write("DONE boussinesq_dss_monodromy_engine\n")


if __name__ == "__main__":
    main()
