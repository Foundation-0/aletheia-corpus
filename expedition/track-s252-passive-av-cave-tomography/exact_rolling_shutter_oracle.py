#!/usr/bin/env python3
"""S252 exact-Q rolling-shutter oracle.

Pure standard library.  Every numeric quantity is an ``int`` or a
``fractions.Fraction``; there is no ``float`` anywhere in this file.  Phases of
complex exponentials are carried exactly in Q/Z (a rational phase c represents
exp(2*pi*i*c)), so no transcendental function is ever evaluated.

Theorems verified
  (a) Rolling-shutter aliasing-unfolding: row rate f_row = R*f_fps/alpha,
      lifted Nyquist horizon f_row/2, and the exact inter-frame phase-aliasing
      congruence f_obs == +/- f_true (mod f_fps), preserved by inter-frame
      differencing.
  (b) Matched-null conservation / non-identifiability: the exact kernel of the
      rolling-shutter row-shadow map, and the dual-basis (optical + acoustic)
      CRT horizon lcm(f_row, f_aud)/2.
  (c) R5 adversarial falsification controls: domain-valid parameter sets paired
      with FALSE claims, which the real verifier must reject.

Two honest refinements of the naive statements are proved rather than assumed:
  * the full space-time row lattice is *gated* (R-row bursts separated by a
    readout gap), so its kernel is lcm(f_row, f_fps)*Z, which equals f_row*Z
    only when R/alpha is an integer;
  * the dual-basis horizon lcm/2 is exact for complex/analytic tones, but real
    tones admit explicit mixed-sign collisions, which are constructed here.
"""

from fractions import Fraction
from math import floor, gcd, isqrt

ZERO = Fraction(0)
ONE = Fraction(1)
HALF = Fraction(1, 2)


class VerificationError(AssertionError):
    """Raised when an exact claim fails.  Never a bare ``assert``."""


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)


# --------------------------------------------------------------------------
# exact rational arithmetic helpers
# --------------------------------------------------------------------------
def ilcm(a, b):
    a, b = abs(int(a)), abs(int(b))
    if a == 0 or b == 0:
        return 0
    return a // gcd(a, b) * b


def qgcd(a, b):
    """gcd of two positive rationals: gcd(p,r)/lcm(q,s) in lowest terms."""
    a, b = Fraction(a), Fraction(b)
    require(a > 0 and b > 0, "qgcd requires positive rationals")
    return Fraction(gcd(a.numerator, b.numerator), ilcm(a.denominator, b.denominator))


def qlcm(a, b):
    """lcm of two positive rationals; satisfies qgcd*qlcm == a*b exactly."""
    a, b = Fraction(a), Fraction(b)
    require(a > 0 and b > 0, "qlcm requires positive rationals")
    return a * b / qgcd(a, b)


def qmod1(x):
    """Exact representative of x in Q/Z, lying in [0,1)."""
    x = Fraction(x)
    return x - Fraction(floor(x))


def is_integer(x):
    return Fraction(x).denominator == 1


def rational_sqrt(x):
    """Exact sqrt of a non-negative rational, or VerificationError if irrational.

    Uses math.isqrt on numerator and denominator: sqrt(p/q) is rational iff
    both p and q are perfect squares (p/q in lowest terms).
    """
    x = Fraction(x)
    require(x >= 0, "rational_sqrt requires x >= 0")
    pn, qn = x.numerator, x.denominator
    rn, rd = isqrt(pn), isqrt(qn)
    require(rn * rn == pn and rd * rd == qn,
            "sqrt(%s) is irrational: not representable in Q" % x)
    return Fraction(rn, rd)


# --------------------------------------------------------------------------
# sensor model
# --------------------------------------------------------------------------
class Sensor:
    """Rolling-shutter sensor: R scanlines, frame rate f_fps, readout alpha."""

    def __init__(self, R, f_fps, alpha):
        R = int(R)
        f_fps, alpha = Fraction(f_fps), Fraction(alpha)
        require(R >= 1, "R must be a positive integer scanline count")
        require(f_fps > 0, "f_fps must be positive")
        require(0 < alpha <= 1, "alpha must lie in (0,1]")
        self.R, self.f_fps, self.alpha = R, f_fps, alpha
        self.f_row = Fraction(R) * f_fps / alpha
        self.frame_period = ONE / f_fps
        self.row_period = ONE / self.f_row

    def row_time(self, n, k):
        """Exposure centre of scanline k in frame n, exactly over Q."""
        require(0 <= k < self.R, "scanline index out of range")
        return Fraction(n) / self.f_fps + Fraction(k) * self.alpha / (Fraction(self.R) * self.f_fps)

    def phase_at(self, f, n, k):
        """Exact Q/Z phase of tone f at row (n,k)."""
        return qmod1(Fraction(f) * self.row_time(n, k))

    def shadow(self, f, n_frames, rows=None):
        """Row shadow: the full tuple of exact phases, one per sampled row."""
        rows = range(self.R) if rows is None else rows
        return tuple(self.phase_at(f, n, k) for n in range(n_frames) for k in rows)

    def frame_advance(self, f):
        """Per-frame phase advance of a fixed scanline: f/f_fps mod 1."""
        return qmod1(Fraction(f) / self.f_fps)


def alias_fold(f, fs):
    """Unique f_obs in [-fs/2, fs/2) with f_obs == f (mod fs)."""
    f, fs = Fraction(f), Fraction(fs)
    require(fs > 0, "alias_fold requires positive rate")
    m = floor(f / fs + HALF)
    return f - Fraction(m) * fs


def real_alias_class(f, fs):
    """Canonical real-tone alias class: |fold| in [0, fs/2]."""
    return abs(alias_fold(f, fs))


# --------------------------------------------------------------------------
# (a) aliasing-unfolding theorem
# --------------------------------------------------------------------------
def theorem_a(sensors, test_freqs, n_frames=3):
    """Verify the unfolding theorem on each sensor; return exact witnesses."""
    out = []
    for s in sensors:
        f_row, f_fps, R, alpha = s.f_row, s.f_fps, s.R, s.alpha

        # 1. row rate closed form, and exact rationality of the lifted horizon
        require(f_row == Fraction(R) * f_fps / alpha, "f_row closed form failed")
        horizon = f_row * HALF
        require(rational_sqrt(horizon * horizon) == horizon,
                "lifted horizon is not exactly rational")

        # 2. within-frame row spacing is exactly 1/f_row
        for n in range(n_frames):
            for k in range(R - 1):
                d = s.row_time(n, k + 1) - s.row_time(n, k)
                require(d == s.row_period,
                        "row spacing %s != 1/f_row %s" % (d, s.row_period))

        # 3. Nyquist lift: f_row/2 >= f_fps/2, strict iff R > alpha
        lifted = horizon > f_fps * HALF
        require(lifted == (Fraction(R) > alpha),
                "strict-lift predicate disagrees with R > alpha")
        require(horizon >= f_fps * HALF, "Nyquist horizon must not shrink")

        # 4. constructive witness: a tone above the frame Nyquist but below the
        #    row Nyquist is unfolded intra-frame yet aliased inter-frame.
        witness = None
        if lifted:
            fstar = (f_fps * HALF + horizon) * HALF
            require(f_fps * HALF < fstar < horizon, "witness outside lifted band")
            require(alias_fold(fstar, f_row) == fstar,
                    "witness must be alias-free on the row lattice")
            require(alias_fold(fstar, f_fps) != fstar,
                    "witness must alias on the frame lattice")
            witness = fstar

        # 5. exact inter-frame congruence f_obs == +/- f_true (mod f_fps),
        #    and its preservation under the inter-frame difference operator.
        for f in test_freqs:
            f = Fraction(f)
            fobs = alias_fold(f, f_fps)
            require(-f_fps * HALF <= fobs < f_fps * HALF, "fold outside baseband")
            plus = is_integer((f - fobs) / f_fps)
            minus = is_integer((f + fobs) / f_fps)
            require(plus or minus,
                    "congruence f_obs == +/- f_true (mod f_fps) failed")
            # the fixed-row inter-frame sequence has phase advance f/f_fps
            for k in (0, R // 2, R - 1):
                adv = qmod1(s.phase_at(f, 1, k) - s.phase_at(f, 0, k))
                require(adv == s.frame_advance(f),
                        "per-frame phase advance is not f/f_fps mod 1")
            # difference operator H(f) = exp(2*pi*i*f/f_fps) - 1 depends only
            # on the Q/Z class, hence preserves the congruence class.
            c = s.frame_advance(f)
            require((c == 0) == is_integer(f / f_fps),
                    "difference null-set is not f == 0 (mod f_fps)")
            f2 = f + Fraction(7) * f_fps
            require(s.frame_advance(f2) == c,
                    "difference transfer function is not alias-class invariant")
            require(alias_fold(f2, f_fps) == fobs,
                    "inter-frame difference changed the alias class")

        out.append({
            "R": R, "f_fps": str(f_fps), "alpha": str(alpha),
            "f_row": str(f_row), "horizon_row": str(horizon),
            "horizon_frame": str(f_fps * HALF),
            "strict_lift": lifted, "witness": str(witness) if witness else None,
        })
    return out


# --------------------------------------------------------------------------
# (b) kernel / non-identifiability / dual basis
# --------------------------------------------------------------------------
def shadow_kernel(s):
    """Exact kernel of the full space-time row-shadow map.

    delta kills every shadow iff delta/f_fps and delta/f_row are both integers,
    i.e. delta in lcm(f_row, f_fps)*Z.  The single-frame kernel is f_row*Z.
    """
    return qlcm(s.f_row, s.f_fps)


def single_frame_kernel(s):
    """Kernel of the *single-frame* shadow, or None meaning all of Q.

    A single frame samples rows k=0..R-1 at times k/f_row.  delta kills every
    phase iff delta*k/f_row in Z for all those k.  For R >= 2 the k=1 term
    forces delta/f_row in Z (which then suffices for every k).  For R == 1 the
    only sample is k=0 at t=0, whose phase is 0 for *every* frequency, so the
    single-frame shadow is constant and the kernel is all of Q: one row per
    frame carries no intra-frame frequency information at all.
    """
    return None if s.R == 1 else s.f_row


def verify_single_frame_kernel(s, deltas, n_frames=2):
    """Within one frame, delta preserves the shadow iff delta in the kernel."""
    rows = range(s.R)
    K1 = single_frame_kernel(s)
    for d in deltas:
        d = Fraction(d)
        base = s.shadow(ZERO, 1, rows)
        shifted = s.shadow(d, 1, rows)
        same = base == shifted
        claim = True if K1 is None else is_integer(d / K1)
        require(same == claim,
                "single-frame kernel mismatch for delta=%s (R=%d)" % (d, s.R))


def verify_full_kernel(s, deltas, n_frames=3):
    """Across frames, delta preserves the shadow iff delta in lcm*Z."""
    K = shadow_kernel(s)
    for d in deltas:
        d = Fraction(d)
        same = s.shadow(ZERO, n_frames) == s.shadow(d, n_frames)
        claim = is_integer(d / K)
        require(same == claim,
                "full space-time kernel mismatch for delta=%s (K=%s)" % (d, K))


def verify_gated_refinement(s):
    """Prove K = f_row*Z exactly when R/alpha is an integer, else strictly larger."""
    K = shadow_kernel(s)
    integral = is_integer(Fraction(s.R) / s.alpha)
    require((K == s.f_row) == integral,
            "gated-lattice refinement failed: K=%s f_row=%s R/alpha=%s"
            % (K, s.f_row, Fraction(s.R) / s.alpha))
    if not integral:
        require(K > s.f_row, "non-integral R/alpha must enlarge the kernel")
        # explicit counterexample: f_row itself is NOT a full-lattice kernel element
        require(s.shadow(ZERO, 3) != s.shadow(s.f_row, 3),
                "f_row must fail to preserve the multi-frame shadow")
        require(s.shadow(ZERO, 1) == s.shadow(s.f_row, 1),
                "f_row must preserve the single-frame shadow")
    return K, integral


def dual_basis_horizon(f_row, f_aud):
    """Exact CRT dual-basis result.  Returns (g, L, complex_horizon)."""
    f_row, f_aud = Fraction(f_row), Fraction(f_aud)
    require(f_row > 0 and f_aud > 0, "dual basis rates must be positive")
    g = qgcd(f_row, f_aud)
    L = qlcm(f_row, f_aud)
    require(g * L == f_row * f_aud, "gcd*lcm identity failed")
    require(L == f_row * f_aud / g, "lcm closed form failed")
    require(is_integer(L / f_row) and is_integer(L / f_aud),
            "lcm must be an integer multiple of both rates")
    return g, L, L * HALF


def verify_dual_complex_injective(f_row, f_aud, grid_step, n_frames=2):
    """Complex dual shadow f -> (f mod f_row, f mod f_aud) is injective on [0,L/2).

    Constructive enumeration over an exact rational grid; also verifies the
    kernel is exactly L*Z by testing a shift of L.
    """
    g, L, hz = dual_basis_horizon(f_row, f_aud)
    step = Fraction(grid_step)
    require(step > 0 and is_integer(L / step), "grid must divide L exactly")
    seen = {}
    n = int(L / step)
    for i in range(n):
        f = Fraction(i) * step
        if f >= hz:
            break
        key = (qmod1(f / f_row), qmod1(f / f_aud))
        require(key not in seen,
                "complex dual collision in [0,L/2): %s vs %s" % (seen.get(key), f))
        seen[key] = f
    # kernel check: shifting by L preserves both classes; shifting by less does not
    for f in (Fraction(1, 3) * g, g, Fraction(5, 2) * g):
        k0 = (qmod1(f / f_row), qmod1(f / f_aud))
        kL = (qmod1((f + L) / f_row), qmod1((f + L) / f_aud))
        require(k0 == kL, "L must be a dual-kernel element")
    return g, L, hz, len(seen)


def mixed_sign_collision(f_row, f_aud):
    """Construct an explicit REAL-tone dual-basis collision, or return None.

    With f_row = g*u, f_aud = g*v, gcd(u,v)=1, the pair
        f1 = g*(u+v)/2,  f2 = g*(v-u)/2   (v > u)
    satisfies f1 == f2 (mod f_row) and f1 == -f2 (mod f_aud), so the two real
    tones have identical dual shadows.  Both lie in [0, L/2) iff u+v < u*v,
    i.e. (u-1)*(v-1) > 1.
    """
    g, L, hz = dual_basis_horizon(f_row, f_aud)
    u, v = f_row / g, f_aud / g
    require(is_integer(u) and is_integer(v), "u,v must be integers")
    u, v = int(u), int(v)
    if u > v:
        u, v = v, u
    if (u - 1) * (v - 1) <= 1:
        return None
    f1 = g * Fraction(u + v, 2)
    f2 = g * Fraction(v - u, 2)
    require(0 <= f2 < f1 < hz, "collision pair outside [0,L/2)")
    require(real_alias_class(f1, f_row) == real_alias_class(f2, f_row),
            "optical real alias classes differ")
    require(real_alias_class(f1, f_aud) == real_alias_class(f2, f_aud),
            "acoustic real alias classes differ")
    require(f1 != f2, "collision must be between distinct tones")
    return {"f1": f1, "f2": f2, "g": g, "L": L, "horizon": hz, "u": u, "v": v}


def theorem_b(sensors, f_aud, grid_step):
    out = []
    for s in sensors:
        K, integral = verify_gated_refinement(s)
        deltas = [ZERO, s.f_row, Fraction(2) * s.f_row, K, Fraction(3) * K,
                  s.f_fps, Fraction(1, 2) * s.f_row]
        verify_single_frame_kernel(s, deltas)
        verify_full_kernel(s, deltas)
        g, L, hz, nbins = verify_dual_complex_injective(s.f_row, f_aud, grid_step)
        coll = mixed_sign_collision(s.f_row, f_aud)
        # gated dual kernel: the real optical lattice has kernel lcm(f_row,f_fps)
        gated_dual = qlcm(K, f_aud)
        require(is_integer(gated_dual / K) and is_integer(gated_dual / f_aud),
                "gated dual kernel must be a common multiple")
        out.append({
            "R": s.R, "alpha": str(s.alpha), "f_row": str(s.f_row),
            "f_fps": str(s.f_fps), "f_aud": str(Fraction(f_aud)),
            "single_frame_kernel": (str(single_frame_kernel(s))
                                    if single_frame_kernel(s) is not None else "all_of_Q"),
            "full_kernel": str(K), "R_over_alpha_integral": integral,
            "gcd_g": str(g), "lcm_L": str(L), "complex_horizon": str(hz),
            "injective_bins": nbins,
            "gated_dual_kernel": str(gated_dual),
            "real_mixed_sign_collision": (
                {"f1": str(coll["f1"]), "f2": str(coll["f2"])} if coll else None),
        })
    return out


# --------------------------------------------------------------------------
# claim-level entry points used by the R5 adversarial controls
# --------------------------------------------------------------------------
def claim_strict_lift(s):
    require(Fraction(s.R) > s.alpha,
            "CLAIM REJECTED: no strict Nyquist lift when R <= alpha")
    return True


def claim_kernel_is_f_row(s):
    K = shadow_kernel(s)
    require(K == s.f_row,
            "CLAIM REJECTED: full kernel is %s, not f_row=%s (R/alpha=%s non-integral)"
            % (K, s.f_row, Fraction(s.R) / s.alpha))
    return True


def claim_row_spacing_is_frame_period(s):
    d = s.row_time(0, 1) - s.row_time(0, 0)
    require(d == s.frame_period,
            "CLAIM REJECTED: row spacing is %s = 1/f_row, not 1/f_fps=%s"
            % (d, s.frame_period))
    return True


def claim_interframe_modulus_f_row(s, f):
    f = Fraction(f)
    fobs = alias_fold(f, s.f_fps)
    require(is_integer((f - fobs) / s.f_row),
            "CLAIM REJECTED: inter-frame congruence modulus is f_fps=%s, not f_row=%s"
            % (s.f_fps, s.f_row))
    return True


def claim_real_dual_injective(f_row, f_aud):
    coll = mixed_sign_collision(f_row, f_aud)
    require(coll is None,
            "CLAIM REJECTED: real dual basis is NOT injective on [0,L/2); "
            "explicit collision f1=%s f2=%s" % (coll["f1"], coll["f2"]))
    return True


def claim_dual_gcd(f_row, f_aud, g_claim):
    g, L, hz = dual_basis_horizon(f_row, f_aud)
    require(Fraction(g_claim) == g,
            "CLAIM REJECTED: gcd is %s, not %s" % (g, g_claim))
    return True


def claim_single_frame_kernel_f_row(s):
    K1 = single_frame_kernel(s)
    require(K1 is not None,
            "CLAIM REJECTED: at R=1 a single frame has one sample at t=0, so its "
            "shadow is constant and the kernel is all of Q, not f_row*Z")
    return True


def claim_delta_in_kernel(s, delta):
    delta = Fraction(delta)
    K = shadow_kernel(s)
    same = s.shadow(ZERO, 3) == s.shadow(delta, 3)
    require(same,
            "CLAIM REJECTED: delta=%s is not in the kernel %s*Z; shadows differ"
            % (delta, K))
    return True


# --------------------------------------------------------------------------
# R5 adversarial falsification controls
# --------------------------------------------------------------------------
def r5_controls():
    """Domain-valid sensors + FALSE claims.  Each must be rejected by the real
    verifier above (no trivial self-throws: every control calls a genuine
    theorem-checking entry point on in-domain parameters)."""
    controls = []

    def expect_reject(name, fn, *a):
        try:
            fn(*a)
        except VerificationError as exc:
            controls.append((name, "REJECTED", str(exc)))
            return
        raise VerificationError("R5 CONTROL FAILED: false claim was accepted: %s" % name)

    def expect_accept(name, fn, *a):
        fn(*a)
        controls.append((name, "ACCEPTED", "true claim verified"))

    s_no_lift = Sensor(1, 30, ONE)              # R == alpha -> no lift
    s_gated = Sensor(480, 30, Fraction(7, 10))  # R/alpha = 4800/7, non-integral
    s_int = Sensor(480, 30, ONE)                # alpha = 1 -> integral

    expect_reject("C1_no_strict_lift_at_R1_alpha1", claim_strict_lift, s_no_lift)
    expect_accept("C1p_strict_lift_at_R480", claim_strict_lift, s_int)

    expect_reject("C2_kernel_f_row_when_gated", claim_kernel_is_f_row, s_gated)
    expect_accept("C2p_kernel_f_row_when_integral", claim_kernel_is_f_row, s_int)

    expect_reject("C3_row_spacing_equals_frame_period",
                  claim_row_spacing_is_frame_period, s_int)

    expect_reject("C4_interframe_modulus_f_row",
                  claim_interframe_modulus_f_row, s_int, Fraction(12345, 7))

    expect_reject("C5_real_dual_injective_everywhere",
                  claim_real_dual_injective, s_int.f_row, Fraction(48000))

    expect_reject("C6_wrong_dual_gcd",
                  claim_dual_gcd, s_int.f_row, Fraction(48000), Fraction(1200))
    expect_accept("C6p_correct_dual_gcd",
                  claim_dual_gcd, s_int.f_row, Fraction(48000), Fraction(4800))

    expect_reject("C7_delta_f_row_in_gated_kernel",
                  claim_delta_in_kernel, s_gated, s_gated.f_row)
    expect_accept("C7p_delta_full_kernel_in_gated_kernel",
                  claim_delta_in_kernel, s_gated, shadow_kernel(s_gated))

    expect_reject("C9_single_frame_kernel_at_R1",
                  claim_single_frame_kernel_f_row, s_no_lift)
    expect_accept("C9p_single_frame_kernel_at_R480",
                  claim_single_frame_kernel_f_row, s_int)

    # domain guards: out-of-domain parameters must also fail closed
    for bad in ((480, 30, Fraction(3, 2)), (480, 30, ZERO), (0, 30, ONE)):
        try:
            Sensor(*bad)
        except VerificationError:
            controls.append(("C8_domain_guard_%s_%s_%s" % bad, "REJECTED", "out of domain"))
        else:
            raise VerificationError("R5 CONTROL FAILED: out-of-domain sensor accepted")

    return controls


# --------------------------------------------------------------------------
def main():
    sensors = [
        Sensor(480, 30, ONE),                 # ideal full-frame readout
        Sensor(480, 30, Fraction(7, 10)),     # gated, R/alpha non-integral
        Sensor(480, 30, Fraction(3, 4)),      # gated, R/alpha = 640 integral
        Sensor(360, 30, ONE),                 # IR node geometry
        Sensor(1, 30, ONE),                   # degenerate single-row control
    ]
    freqs = [Fraction(0), Fraction(60), Fraction(120), Fraction(12345, 7),
             Fraction(14400), Fraction(28800), Fraction(47999, 3), Fraction(96000)]

    print("=== S252 exact-Q rolling-shutter oracle (ZERO float) ===")
    ta = theorem_a(sensors, freqs)
    for r in ta:
        print("[a] R=%(R)s fps=%(f_fps)s alpha=%(alpha)s f_row=%(f_row)s "
              "horizon=%(horizon_row)s strict_lift=%(strict_lift)s witness=%(witness)s" % r)

    tb = theorem_b(sensors, Fraction(48000), Fraction(480))
    for r in tb:
        print("[b] R=%(R)s alpha=%(alpha)s kernel_full=%(full_kernel)s "
              "R/alpha_integral=%(R_over_alpha_integral)s g=%(gcd_g)s L=%(lcm_L)s "
              "complex_horizon=%(complex_horizon)s bins=%(injective_bins)s "
              "gated_dual=%(gated_dual_kernel)s real_collision=%(real_mixed_sign_collision)s" % r)

    # exact rationality of every reported horizon (no irrational leakage)
    for s in sensors:
        require(rational_sqrt((s.f_row * HALF) ** 2) == s.f_row * HALF,
                "horizon not exactly rational")
    g, L, hz = dual_basis_horizon(Fraction(14400), Fraction(48000))
    require(rational_sqrt(hz * hz) == hz, "dual horizon not exactly rational")
    require(g == Fraction(4800) and L == Fraction(144000),
            "reference dual gcd/lcm mismatch")

    ctl = r5_controls()
    rej = sum(1 for _, st, _ in ctl if st == "REJECTED")
    acc = sum(1 for _, st, _ in ctl if st == "ACCEPTED")
    for name, st, msg in ctl:
        print("[c] %-44s %-9s %s" % (name, st, msg))

    require(rej >= 8, "expected at least 8 rejected adversarial controls")
    require(acc >= 4, "expected at least 4 accepted true controls")
    print("SUMMARY: theorems_a=%d theorems_b=%d controls_rejected=%d controls_accepted=%d"
          % (len(ta), len(tb), rej, acc))
    print("VERDICT: PASS (all exact-Q claims verified; refinements proved, not assumed)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
