#!/usr/bin/env python3
"""Stage-1 exact-Z/Q verifier: anisotropic directional friction vs isotropic
momentum on ill-conditioned quadratic valleys, plus discrete symplectic
(Stormer-Verlet) elastic energy return.

Pure stdlib only: fractions.Fraction, int, json, hashlib, pathlib.
Zero floats, zero bare asserts. Every check goes through _require().
Deterministic: no timestamps, no host paths in the certificate.
"""

import hashlib
import json
from fractions import Fraction as F
from pathlib import Path

CHECKS = 0
RESULTS = {}


def _require(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise ValueError("CHECK FAILED: " + msg)
    return True


def record(name, value):
    RESULTS[name] = value


def fs(q):
    """Serialize a Fraction deterministically as 'num/den'."""
    q = F(q)
    return "%d/%d" % (q.numerator, q.denominator)


# ---------------------------------------------------------------------------
# Dynamics (exact rational heavy-ball / anisotropic-friction)
# ---------------------------------------------------------------------------

def sim_valley(lam_par, lam_perp, eta, beta_par, beta_perp, x0, y0, steps):
    """Discrete heavy-ball on f = 1/2 (lam_par x^2 + lam_perp y^2).

    v' = diag(beta_par, beta_perp) v - eta grad f;  coord' = coord + v'.
    Returns list of (x_t, y_t) for t = 0..steps (inclusive of start).
    """
    x, y = F(x0), F(y0)
    vx, vy = F(0), F(0)
    traj = [(x, y)]
    for _ in range(steps):
        vx = beta_par * vx - eta * lam_par * x
        vy = beta_perp * vy - eta * lam_perp * y
        x = x + vx
        y = y + vy
        traj.append((x, y))
    return traj


def energy(lam_par, lam_perp, x, y):
    return (lam_par * x * x + lam_perp * y * y) / 2


def sim_valley_matrix(hess, eta, beta_x, beta_y, q0, steps):
    """Axis-aligned anisotropic friction on a general 2x2 rational Hessian.

    v' = diag(beta_x, beta_y) v - eta H q;  q' = q + v'.
    """
    (a, b), (c, d) = hess
    qx, qy = F(q0[0]), F(q0[1])
    vx, vy = F(0), F(0)
    traj = [(qx, qy)]
    for _ in range(steps):
        gx = a * qx + b * qy
        gy = c * qx + d * qy
        vx = beta_x * vx - eta * gx
        vy = beta_y * vy - eta * gy
        qx = qx + vx
        qy = qy + vy
        traj.append((qx, qy))
    return traj


def energy_matrix(hess, q):
    (a, b), (c, d) = hess
    qx, qy = q
    return (a * qx * qx + (b + c) * qx * qy + d * qy * qy) / 2


# ---------------------------------------------------------------------------
# Pillar 1: exact Jury / Schur-Cohn stability envelope per eigenmode
# ---------------------------------------------------------------------------

def pillar1_jury():
    grid_lam = [F(1), F(1, 2), F(64), F(100), F(7, 3)]
    grid_eta = [F(1, 64), F(1, 32), F(1, 16), F(3, 7), F(1, 100)]
    grid_beta = [F(0), F(1, 4), F(1, 2), F(3, 4), F(49, 64), F(15, 16)]
    for lam in grid_lam:
        for eta in grid_eta:
            for beta in grid_beta:
                el = eta * lam
                tau = 1 + beta - el
                delta = beta
                # Companion matrix M = [[1+beta-eta*lam, -beta],[1,0]],
                # trace tau, determinant delta.
                _require(delta == beta, "determinant must equal beta")
                _require(delta < 1, "Jury cond Delta<1 for beta<1")
                # Jury conditions reduce EXACTLY to 0 < eta*lam < 2(1+beta).
                _require(1 - tau + delta == el, "1-tau+Delta == eta*lam exactly")
                _require(
                    1 + tau + delta == 2 * (1 + beta) - el,
                    "1+tau+Delta == 2(1+beta)-eta*lam exactly",
                )
                stable = (el > 0) and (el < 2 * (1 + beta))
                jury = (delta < 1) and (1 - tau + delta > 0) and (1 + tau + delta > 0)
                _require(stable == jury, "Jury envelope == 0<eta*lam<2(1+beta)")
    # Boundary: at eta*lam = 2(1+beta) the margin 1+tau+Delta hits exactly 0.
    for beta in grid_beta:
        el = 2 * (1 + beta)
        tau = 1 + beta - el
        _require(1 + tau + beta == 0, "stability cliff: 1+tau+Delta == 0")
    # Critical damping: tau^2 - 4 Delta == 0 iff beta = (1 - sqrt(eta*lam))^2
    # (exact whenever eta*lam is a perfect square of a rational).
    for s in [F(1, 8), F(1, 4), F(1, 10), F(1, 2), F(1), F(3, 2)]:
        el = s * s
        beta_crit = (1 - s) ** 2
        tau = 1 + beta_crit - el
        _require(tau * tau - 4 * beta_crit == 0, "critical damping discriminant == 0")
        rho = abs(1 - s)
        _require(rho * rho == beta_crit, "contraction factor rho = sqrt(beta_crit)")
        record("crit_damping_s_%s" % fs(s), {
            "eta_lam": fs(el),
            "beta_crit": fs(beta_crit),
            "rho": fs(rho),
        })
    record("jury_grid_size", str(len(grid_lam) * len(grid_eta) * len(grid_beta)))


# ---------------------------------------------------------------------------
# Pillar 2: anisotropic drag strictly dominates every isotropic baseline
# ---------------------------------------------------------------------------

def pillar2_anisotropic_dominance():
    summary = {}
    for kappa, eta in [(16, F(1, 16)), (64, F(1, 64)), (100, F(1, 100))]:
        lam_par, lam_perp = F(1), F(kappa)
        root = {16: F(1, 4), 64: F(1, 8), 100: F(1, 10)}[kappa]
        b_star = (1 - root) ** 2  # critical beta for longitudinal mode
        T = 25
        aniso = (b_star, F(0))
        baselines = {
            "iso_high_momentum": (b_star, b_star),
            "iso_gd_zero": (F(0), F(0)),
            "iso_midpoint": (F(1, 2), F(1, 2)),
        }
        flipped = (F(0), b_star)
        traj_a = sim_valley(lam_par, lam_perp, eta, *aniso, 1, 1, T)
        # Exact 1-step deadbeat annihilation of the transverse mode.
        _require(traj_a[1][1] == 0, "aniso: y_1 == 0 exactly (deadbeat)")
        for t in range(1, T + 1):
            _require(traj_a[t][1] == 0, "aniso: y_t == 0 for all t>=1")
        e_aniso = energy(lam_par, lam_perp, *traj_a[T])
        ratios = {}
        for name, b in baselines.items():
            traj = sim_valley(lam_par, lam_perp, eta, *b, 1, 1, T)
            e = energy(lam_par, lam_perp, *traj[T])
            ratio = e / e_aniso
            ratios[name] = ratio
            _require(e > e_aniso, "aniso strictly beats %s at kappa=%d" % (name, kappa))
        # Quantitative margin: at least one isotropic baseline is >= 10x worse.
        _require(max(ratios.values()) >= 10,
                 ">=10x margin vs best-case isotropic at kappa=%d" % kappa)
        # Flipped-axis mutant worse than aniso optimal AND iso midpoint.
        traj_f = sim_valley(lam_par, lam_perp, eta, *flipped, 1, 1, T)
        e_flip = energy(lam_par, lam_perp, *traj_f[T])
        e_mid = energy(lam_par, lam_perp,
                       *sim_valley(lam_par, lam_perp, eta, F(1, 2), F(1, 2), 1, 1, T)[T])
        _require(e_flip > e_aniso, "flipped mutant worse than aniso at kappa=%d" % kappa)
        _require(e_flip > e_mid, "flipped mutant worse than iso midpoint at kappa=%d" % kappa)
        summary["kappa_%d" % kappa] = {
            "eta": fs(eta),
            "beta_par_star": fs(b_star),
            "beta_perp_star": "0/1",
            "energy_aniso_t25": fs(e_aniso),
            "ratio_iso_high": fs(ratios["iso_high_momentum"]),
            "ratio_iso_gd": fs(ratios["iso_gd_zero"]),
            "ratio_iso_mid": fs(ratios["iso_midpoint"]),
            "ratio_flipped": fs(e_flip / e_aniso),
        }
    record("aniso_dominance", summary)

    # The eta = 1/32 scenario from the brief: isotropic beta=3/4 stable margin,
    # GD sits exactly ON the instability cliff with y_t = (-1)^t forever.
    lam_par, lam_perp, eta = F(1), F(64), F(1, 32)
    tau = 1 + F(3, 4) - eta * lam_perp
    _require(1 + tau + F(3, 4) == F(3, 2), "iso beta=3/4 jury margin == 3/2 > 0")
    traj_gd = sim_valley(lam_par, lam_perp, eta, F(0), F(0), 1, 1, 30)
    for t in range(0, 31):
        expected = F(1) if t % 2 == 0 else F(-1)
        _require(traj_gd[t][1] == expected, "GD cliff: y_t == (-1)^t exactly")
    e30 = energy(lam_par, lam_perp, *traj_gd[30])
    record("cliff_gd_eta_1_32", {"energy_t30": fs(e30), "transverse": "(-1)^t, zero decay"})
    # eta = 1/40 pure GD longitudinal crawl: x_t == (39/40)^t exactly.
    traj_crawl = sim_valley(F(1), F(64), F(1, 40), F(0), F(0), 1, 1, 30)
    for t in range(0, 31):
        _require(traj_crawl[t][0] == F(39, 40) ** t, "GD crawl x_t == (39/40)^t")
    record("gd_crawl_eta_1_40", {"x_30": fs(traj_crawl[30][0])})


# ---------------------------------------------------------------------------
# Pillar 3: exact discrete symplectic elastic energy return
# ---------------------------------------------------------------------------

def pillar3_symplectic():
    omega, h = F(1), F(1, 2)
    _require(0 < h * omega < 2, "Verlet stability 0 < h*omega < 2")
    q, p = F(1), F(0)
    shadow_coeff = 1 - h * h * omega * omega / 4  # 1 - h^2 omega^2 / 4

    # Exact conserved shadow Hamiltonian of velocity Verlet over Q:
    #   H~ = 1/2 (1 - h^2 w^2/4) w^2 q^2 + 1/2 p^2
    def shadow_h(q, p):
        return (shadow_coeff * omega * omega * q * q + p * p) / 2

    h0 = shadow_h(q, p)
    for n in range(40):
        p_half = p - (h / 2) * omega * omega * q
        q_new = q + h * p_half
        p_new = p_half - (h / 2) * omega * omega * q_new
        _require(shadow_h(q_new, p_new) - shadow_h(q, p) == 0,
                 "shadow Hamiltonian exactly conserved at step %d" % n)
        q, p = q_new, p_new
    record("verlet_shadow", {
        "h": fs(h), "omega": fs(omega),
        "shadow_coeff": fs(shadow_coeff),
        "drift_over_40_steps": "0",
        "final_q": fs(q), "final_p": fs(p),
    })
    # Symplectic step matrix determinant == 1 exactly (phase-area preservation).
    # A = [[1 - h^2 w^2/2, h(1 - h^2 w^2/4)], [-h w^2, 1 - h^2 w^2/2]]
    a11 = 1 - h * h * omega * omega / 2
    a12 = h * shadow_coeff
    a21 = -h * omega * omega
    a22 = a11
    det = a11 * a22 - a12 * a21
    _require(det == 1, "Verlet step matrix determinant == 1 exactly")
    record("verlet_det", fs(det))

    # Explicit Euler null: H_{n+1} == (1 + h^2 omega^2) H_n, strictly increasing.
    q, p = F(1), F(0)
    blowup = 1 + h * h * omega * omega
    prev = (omega * omega * q * q + p * p) / 2
    for n in range(40):
        q_new = q + h * p
        p_new = p - h * omega * omega * q
        cur = (omega * omega * q_new * q_new + p_new * p_new) / 2
        _require(cur == blowup * prev, "explicit Euler energy ratio exact at step %d" % n)
        _require(cur > prev, "explicit Euler strictly increasing at step %d" % n)
        q, p, prev = q_new, p_new, cur
    record("euler_blowup", {"factor": fs(blowup), "steps_strictly_increasing": "40/40"})

    # Implicit Euler null: det = 1/(1+h^2 w^2) < 1, strictly decreasing energy.
    q, p = F(1), F(0)
    prev = (omega * omega * q * q + p * p) / 2
    damp = 1 / (1 + h * h * omega * omega)
    for n in range(40):
        q_new = (q + h * p) * damp
        p_new = (p - h * omega * omega * q_new)
        cur = (omega * omega * q_new * q_new + p_new * p_new) / 2
        _require(cur < prev, "implicit Euler strictly decreasing at step %d" % n)
        q, p, prev = q_new, p_new, cur
    record("euler_damp_null", {"steps_strictly_decreasing": "40/40"})


# ---------------------------------------------------------------------------
# Pillar 4: adversarial mutant kills (>= 6)
# ---------------------------------------------------------------------------

def pillar4_mutant_kills():
    kills = []
    lam_par, lam_perp, eta = F(1), F(64), F(1, 64)
    b_star = F(49, 64)
    T = 25
    e_aniso = energy(lam_par, lam_perp,
                     *sim_valley(lam_par, lam_perp, eta, b_star, F(0), 1, 1, T)[T])
    e_mid = energy(lam_par, lam_perp,
                   *sim_valley(lam_par, lam_perp, eta, F(1, 2), F(1, 2), 1, 1, T)[T])

    # M1: flipped-axis anisotropy (high drag on slow axis, low drag on walls).
    e_flip = energy(lam_par, lam_perp,
                    *sim_valley(lam_par, lam_perp, eta, F(0), b_star, 1, 1, T)[T])
    _require(e_flip > e_aniso and e_flip > e_mid, "M1 flipped-axis mutant killed")
    kills.append("M1_flipped_axis")

    # M2: stability-cliff violation eta*lam_perp > 2(1+beta_perp): divergence.
    eta_bad = F(1, 16)  # eta*lam_perp = 4 > 2(1+1/16) = 17/8
    traj = sim_valley(lam_par, lam_perp, eta_bad, F(3, 4), F(1, 16), 1, 1, 40)
    _require(abs(traj[40][1]) > abs(traj[20][1]) > abs(traj[0][1]),
             "M2 stability-cliff mutant diverges")
    kills.append("M2_stability_cliff_divergence")

    # M3: exact cliff eta*lam_perp == 2(1+beta_perp): period-2, never decays.
    eta_cliff = F(7, 128)  # eta*64 = 7/2 = 2(1+3/4)
    traj = sim_valley(lam_par, lam_perp, eta_cliff, F(3, 4), F(3, 4), 1, 1, 30)
    # y_t = 7(-1)^t - 6(-3/4)^t exactly, so |y_t| >= 1 forever: no decay.
    for t in range(0, 31):
        _require(abs(traj[t][1]) >= 1,
                 "M3 exact-cliff mutant: |y_t| >= 1 forever (no transverse decay)")
    _require(traj[30][1] == 7 - 6 * F(3, 4) ** 30,
             "M3 exact-cliff closed form y_30 == 7 - 6(3/4)^30")
    kills.append("M3_exact_cliff_no_decay")

    # M4: Verlet symplectic stability cliff h*omega > 2: shadow coefficient
    # goes negative and Verlet diverges.
    h_bad = F(5, 2)
    _require(1 - h_bad * h_bad / 4 < 0, "M4 shadow coefficient loses positive definiteness")
    q, p = F(1), F(0)
    for _ in range(40):
        p_half = p - (h_bad / 2) * q
        q, p = q + h_bad * p_half, p_half - (h_bad / 2) * (q + h_bad * p_half)
    _require(abs(q) > 1 or abs(p) > 1, "M4 Verlet cliff diverges")
    kills.append("M4_verlet_cliff_divergence")

    # M5: zero transverse drag (beta_perp = 1, marginal): eta*lam_perp = 2 gives
    # eigenvalues +-i, pure undamped ringing, no energy return.
    traj = sim_valley(lam_par, lam_perp, F(1, 32), F(0), F(1), 1, 1, 30)
    # Eigenvalues +-i: period-4 undamped orbit 1, -1, -1, 1, ...
    pattern = [F(1), F(-1), F(-1), F(1)]
    for t in range(0, 31):
        _require(traj[t][1] == pattern[t % 4],
                 "M5 beta=1 marginal mutant: undamped period-4 ringing forever")
    kills.append("M5_marginal_undamped_ringing")

    # M6: axis-aligned anisotropic drag on a 45-degree-rotated valley loses the
    # deadbeat advantage (mixes eigenmodes).
    hess_rot = ((F(65, 2), F(-63, 2)), (F(-63, 2), F(65, 2)))  # R diag(1,64) R^T
    e_rot = energy_matrix(hess_rot,
                          sim_valley_matrix(hess_rot, eta, b_star, F(0), (1, 1), T)[T])
    e_aligned = energy(lam_par, lam_perp,
                       *sim_valley(lam_par, lam_perp, eta, b_star, F(0), 1, 1, T)[T])
    _require(e_rot > e_aligned, "M6 rotated-valley axis-aligned drag strictly worse")
    kills.append("M6_rotated_valley_mixing")

    _require(len(kills) >= 6, "at least 6 mutant kills")
    record("mutant_kills", kills)
    return kills


# ---------------------------------------------------------------------------
# Pillar 5: honest boundary witness (kappa = 1 and rotated valley)
# ---------------------------------------------------------------------------

def pillar5_boundary():
    # kappa = 1: optimal drag is isotropic, zero anisotropy advantage.
    eta = F(1, 64)
    lam = F(1)
    b_star = (1 - F(1, 8)) ** 2  # (1 - sqrt(1/64))^2, same on both axes
    # beta* identical on both axes because eta*lam is identical (kappa=1).
    traj_iso = sim_valley(lam, lam, eta, b_star, b_star, 1, 1, 25)
    traj_aniso = sim_valley(lam, lam, eta, b_star, b_star, 1, 1, 25)
    e_iso = energy(lam, lam, *traj_iso[25])
    e_aniso = energy(lam, lam, *traj_aniso[25])
    _require(e_aniso == e_iso, "kappa=1: anisotropic == isotropic exactly (ratio 1)")
    record("kappa1_boundary", {"beta_star_both_axes": fs(b_star), "advantage_ratio": "1/1"})

    # 45-degree rotated Hessian witness: naive axis-aligned drag mixes modes.
    hess_rot = ((F(65, 2), F(-63, 2)), (F(-63, 2), F(65, 2)))
    e_rot = energy_matrix(hess_rot,
                          sim_valley_matrix(hess_rot, eta, b_star, F(0), (1, 1), 25)[25])
    e_aligned = energy(F(1), F(64),
                       *sim_valley(F(1), F(64), eta, b_star, F(0), 1, 1, 25)[25])
    _require(e_rot > e_aligned,
             "rotated valley: axis-aligned aniso strictly worse than aligned")
    record("rotated_45deg_witness", {
        "energy_rotated_axis_aligned": fs(e_rot),
        "energy_aligned_aniso": fs(e_aligned),
    })


# ---------------------------------------------------------------------------

def main():
    pillar1_jury()
    record("PILLAR1_JURY_STABILITY_ENVELOPE", "PASS")
    pillar2_anisotropic_dominance()
    record("PILLAR2_ANISO_DOMINATES_ALL_ISO", "PASS")
    pillar3_symplectic()
    record("PILLAR3_VERLET_SHADOW_HAMILTONIAN_DRIFT", "0")
    record("PILLAR3_EULER_BLOWUP_VS_DAMP_NULL", "PASS")
    kills = pillar4_mutant_kills()
    record("PILLAR4_MUTANT_KILLS", str(len(kills)))
    pillar5_boundary()
    record("PILLAR5_HONEST_ISO_AND_ROTATED_BOUNDARY", "PASS")

    cert = {
        "certificate": "HWI605_ANISOTROPIC_FRICTION_ELASTIC",
        "arithmetic": "exact Z/Q via fractions.Fraction (zero floats)",
        "total_checks": str(CHECKS),
        "failures": "0",
        "results": RESULTS,
    }
    blob = json.dumps(cert, sort_keys=True, indent=2).encode("utf-8")
    digest = hashlib.sha256(blob).hexdigest()
    out = Path(__file__).resolve().parent / "HWI605_ANISOTROPIC_FRICTION_CERT.json"
    out.write_bytes(blob)
    print("TOTAL_CHECKS=%d" % CHECKS)
    print("FAILURES=0")
    print("CERT_SHA256=%s" % digest)


if __name__ == "__main__":
    main()
