import sys
from pathlib import Path
P=Path(sys.argv[1]); s=P.read_text()
def sub(a,b,n=1):
    global s
    if s.count(a)!=n: raise SystemExit(f"anchor x{s.count(a)}: {a[:90]!r}")
    s=s.replace(a,b)
def span(a,b,new):
    global s
    if s.count(a)!=1: raise SystemExit(f"span start x{s.count(a)}: {a[:90]!r}")
    i=s.index(a); j=s.index(b,i); s=s[:i]+new+s[j:]

# --- docstring
span('"""Unified Wick-Bernoulli','from __future__','''"""Unified Wick-Bernoulli kernel, and golden ratio (phi) vs pi vs sqrt(2) vs uniform grids.

CPU only, Python 3 standard library, int / fractions.Fraction arithmetic (no floats, no assert statements).

  Part 1A: K(s) = (sqrt(s)/sin(sqrt(s)))^2 = sum_{n>=0} c_n s^n, c_n = (2n-1) * 2^{2n} * |B_{2n}| / (2n)! > 0.
           s > 0 is the elliptic Steklov case, s = 0 is flat, s < 0 is the hyperbolic bounded queue.
  Part 1B: O(1/B^4) constant C_4^(Q5) = t_0^3 (3 t_0 - 8) / (720 (2-t_0)(t_0-1)), and Steklov +2 pi^2 / 15.
  Part 1C: dissipation of one gradient-descent example, equal to (3/4) V(x) at every step.
  Part 2:  what phi does and does not buy, with matched controls:
           - W1: prefix discrepancy. phi beats a 1/16 grid that wraps around. A uniform grid with the
                 same N points ties phi (N = 34, 89) or beats it (N = 21, 55, 113).
           - W2: min of q*||q*alpha|| over q = 1..113. For 1/phi it is 1/phi^2, reached at q = 1.
                 It is NOT the Hurwitz constant 1/sqrt(5), which is the liminf as q grows.
                 The large phi/pi ratio is one event, the convergent 355/113 at q = 113.
           - L1: smooth periodic quadrature (uniform grid exact, phi grid not) and unequal gaps at N = 13.
           - L2: positive rescaling and the norm of 2 + 3*phi, where phi gives no advantage.
"""
''')

# --- exact surds
sub('''# =============================================================================
# PART 1: UNIFIED''','''@dataclass(frozen=True)
class Surd:
    """Exact number a + b*sqrt(d) with rational a, b and d a positive non-square integer."""
    a: Fraction
    b: Fraction
    d: int

    def __sub__(self, o: "Surd") -> "Surd":
        return Surd(self.a - o.a, self.b - o.b, self.d)

    def __mul__(self, o: "Surd") -> "Surd":
        return Surd(self.a * o.a + self.d * self.b * o.b, self.a * o.b + self.b * o.a, self.d)

    def scale(self, k: Fraction) -> "Surd":
        return Surd(self.a * k, self.b * k, self.d)

    def sign(self) -> int:
        """Exact sign, by comparing a^2 with d*b^2."""
        sa = (self.a > 0) - (self.a < 0)
        sb = (self.b > 0) - (self.b < 0)
        if sa == sb or sb == 0:
            return sa
        if sa == 0:
            return sb
        return sa if self.a * self.a > self.d * self.b * self.b else sb

    def approx(self) -> Fraction:
        """Rational value within |b| * 2^-120, for printing and cross-checks only."""
        return self.a + self.b * Fraction(math.isqrt(self.d << 240), 1 << 120)


def surd_small_divisor(alpha: Surd, q: int) -> Surd:
    """Exact q * ||q * alpha||, where ||.|| is the distance to the nearest integer."""
    x = alpha.scale(Fraction(q))
    p = math.floor(x.approx())
    f = x - Surd(Fraction(p), Fraction(0), x.d)
    g = Surd(Fraction(1), Fraction(0), x.d) - f
    require(f.sign() > 0 and g.sign() > 0, f"fractional part not isolated at q={q}")
    near = f if (g - f).sign() > 0 else g
    return near.scale(Fraction(q))


def surd_floor(alpha: Surd, q_lo: int, q_hi: int) -> Tuple[Surd, int]:
    """Exact minimum of q * ||q * alpha|| over q_lo <= q <= q_hi, with the q that reaches it."""
    best, arg = surd_small_divisor(alpha, q_lo), q_lo
    for q in range(q_lo + 1, q_hi + 1):
        v = surd_small_divisor(alpha, q)
        if (v - best).sign() < 0:
            best, arg = v, q
    return best, arg


# =============================================================================
# PART 1: UNIFIED''')

# --- 1A
sub('''    # Verify exact rational values of c_0..c_4: 1, 1/3, 1/15, 2/189, 1/675
    require(
        c_coeffs[:5] == [Fraction(1), Fraction(1, 3), Fraction(1, 15), Fraction(2, 189), Fraction(1, 675)],
        f"unexpected Bernoulli kernel coefficients: {c_coeffs[:5]}",
    )
''','''    # Independent check of all of c_0..c_6: square the sine series and divide, with no Bernoulli numbers.
    # (sin(sqrt(s))/sqrt(s))^2 has coefficients r_n, and sum_j r_j * c_{n-j} must be 1 for n = 0 and 0 after.
    sinc = [Fraction((-1) ** n, math.factorial(2 * n + 1)) for n in range(7)]
    sinc_sq = [sum(sinc[j] * sinc[n - j] for j in range(n + 1)) for n in range(7)]
    for n in range(7):
        conv = sum(sinc_sq[j] * c_coeffs[n - j] for j in range(n + 1))
        require(conv == (1 if n == 0 else 0), f"kernel coefficient c_{n} does not invert (sin/x)^2")
''')
# --- 1B
sub('''    q5_conv_rows: List[Dict[str, Any]] = []
''','''    q5_conv_rows: List[Dict[str, Any]] = []
    c4_errs: List[Fraction] = []
''')
sub('''        q5_conv_rows.append({
            "B": b_cap,''','''        c4_errs.append(diff_to_c4)
        q5_conv_rows.append({
            "B": b_cap,''')
sub('''    b64_err = abs(Fraction(q5_conv_rows[-1]["abs_err_vs_C4_Q5"]))
    require(b64_err < Fraction(2, 10**5), f"B=64 C4 error too large: {b64_err}")
''','''    require(c4_errs[-1] < Fraction(2, 10**5), f"B=64 C4 error too large: {q_str_dec(c4_errs[-1], 7)}")
    drops = [c4_errs[i] / c4_errs[i + 1] for i in range(len(c4_errs) - 1)]
    require(Fraction(45, 10) < drops[0] < Fraction(46, 10)
            and all(Fraction(39, 10) < r < Fraction(42, 10) for r in drops[1:]),
            f"C4 error does not fall about 4x per doubling: {[q_str_dec(r, 2) for r in drops]}")
''')
sub('''            "C4_Q5_convergence_B2_to_B64": q5_conv_rows,
''','''            "C4_Q5_convergence_B2_to_B64": q5_conv_rows,
            "C4_Q5_error_drop_per_doubling": [q_str_dec(r, 2) for r in drops],
''')
# --- 1C
span('''    # --- 1C: Dissipative''','''    return {
        "bernoulli_kernel_c0_to_c6"''','''    # --- 1C: Dissipation of One Gradient-Descent Example ---
    # V(x) = (1/2) * (mu * x1^2 + L * x2^2) with mu=1/2, L=3/2, eta=1 (< 2/L = 4/3).
    # Both coordinates shrink by a factor of size 1/2 (1 - eta*mu = 1/2, 1 - eta*L = -1/2), so V falls by 1/4
    # and the dissipation (V(x_k) - V(x_{k+1})) / eta equals (3/4) * V(x_k). That is zero only at x = 0.
    mu_q, l_q, eta_q = Fraction(1, 2), Fraction(3, 2), Fraction(1)
    coercive_c = Fraction(1) - (l_q * eta_q) / 2  # 1/4 > 0

    def dissipation_step(x1: Fraction, x2: Fraction) -> Tuple[Fraction, Fraction, Fraction]:
        v_cur = (mu_q * x1 * x1 + l_q * x2 * x2) / 2
        g1, g2 = mu_q * x1, l_q * x2
        gnorm2 = g1 * g1 + g2 * g2
        x1_n, x2_n = x1 - eta_q * g1, x2 - eta_q * g2
        v_nxt = (mu_q * x1_n * x1_n + l_q * x2_n * x2_n) / 2
        sdot = (v_cur - v_nxt) / eta_q
        require(sdot == Fraction(3, 4) * v_cur, f"dissipation is not (3/4) V at ({x1}, {x2})")
        require(sdot >= coercive_c * gnorm2, f"dissipation lower bound failed at ({x1}, {x2})")
        return sdot, x1_n, x2_n

    x1, x2 = Fraction(4), Fraction(2)
    sigma_dots: List[Fraction] = []
    for k in range(8):
        sdot, x1, x2 = dissipation_step(x1, x2)
        if k > 0:
            require(sdot == sigma_dots[-1] * Fraction(1, 4), f"exact 1/4 decay failed at k={k}")
        sigma_dots.append(sdot)
    require(sigma_dots[0] == Fraction(21, 4), f"unexpected starting dissipation {sigma_dots[0]}")
    # (3/4) V is diagonal, so it is positive away from 0 once it is positive on both axes.
    zero, one = Fraction(0), Fraction(1)
    at_rest = dissipation_step(zero, zero)[0]
    on_axes = (dissipation_step(one, zero)[0], dissipation_step(zero, one)[0])
    vanishes_iff_rest = at_rest == 0 and min(on_axes) > 0
    require(vanishes_iff_rest, "dissipation must vanish at equilibrium and only there")

''')
sub('"vanishes_iff_equilibrium": True','"vanishes_iff_equilibrium": vanishes_iff_rest')

# --- Part 2 header
sub('# PART 2: PHI-KEYSTONE vs PI-KEYSTONE CONTINUUM AUDIT (EXACT-Q, NEGATIVE CONTROLS)','# PART 2: PHI vs PI vs SQRT(2) vs UNIFORM GRIDS')
span('''    # --- W1 (PHI STRICTLY WINS)''','''    # --- L1 (PHI''','''    # --- W1: Prefix Discrepancy, Against a Wrapped Grid AND a Matched Uniform Grid ---
    # {k/16} wraps after 16 points, so beating it only shows that phi does not repeat.
    # The fair comparison is {k/N} with the same N. Any N points that include 0 have D* >= 1/N (the i = 0
    # term), and {k/N} attains 1/N, so phi can tie the matched grid but can never beat it.
    # What phi keeps: one fixed step works for every N, while {k/N} must be rebuilt when N changes.
    sqrt2_mid = Fraction(math.isqrt(2 << 160), 1 << 80)
    w1_rows: List[Dict[str, Any]] = []
    for n_pts in (21, 34, 55, 89, 113):
        pts_phi = [frac_part(k * inv_phi_mid) for k in range(n_pts)]
        pts_rat = [frac_part(Fraction(k, 16)) for k in range(n_pts)]
        d_phi = exact_star_discrepancy(pts_phi)
        d_rat = exact_star_discrepancy(pts_rat)
        d_unif = exact_star_discrepancy([Fraction(k, n_pts) for k in range(n_pts)])
        d_pi = exact_star_discrepancy([frac_part(k * pi_mid) for k in range(n_pts)])
        d_sqrt2 = exact_star_discrepancy([frac_part(k * sqrt2_mid) for k in range(n_pts)])
        n_uniq_phi = len(set(pts_phi))
        n_uniq_rat = len(set(pts_rat))
        require(n_uniq_phi == n_pts and n_uniq_rat == 16 and d_phi < d_rat, f"W1 failed at N={n_pts}")
        require(d_unif == Fraction(1, n_pts) and min(d_phi, d_pi, d_sqrt2, d_rat) >= d_unif,
                f"matched uniform grid is not optimal at N={n_pts}")
        # Ties are exact: D* is 1/N at both ends of the phi bracket, and it is convex in between.
        d_ends = [exact_star_discrepancy([frac_part(k * a) for k in range(n_pts)])
                  for a in (phi_lo - 1, phi_hi - 1)]
        tie = d_phi == d_unif
        require(all((d == d_unif) == tie for d in d_ends), f"tie not stable across the phi bracket at N={n_pts}")
        require(tie == (n_pts in (34, 89)), f"matched-grid verdict changed at N={n_pts}")
        require((d_pi < d_phi) == (n_pts == 113), f"pi-vs-phi discrepancy verdict changed at N={n_pts}")
        require((d_sqrt2 < d_phi) == (n_pts == 113), f"sqrt2-vs-phi discrepancy verdict changed at N={n_pts}")
        w1_rows.append({
            "N": n_pts,
            "D_star_phi": q_str_dec(d_phi, 5),
            "D_star_uniform_k_over_N": q_str_dec(d_unif, 5),
            "D_star_sqrt2": q_str_dec(d_sqrt2, 5),
            "D_star_pi": q_str_dec(d_pi, 5),
            "D_star_rat_1_16": q_str_dec(d_rat, 5),
            "phi_vs_uniform": "tie" if tie else "uniform wins",
            "unique_phi": n_uniq_phi,
            "unique_rat": n_uniq_rat,
        })

    # --- W2: Finite Small-Divisor Floor min q * ||q * alpha||, Split Where pi Changes ---
    # q -> 1/16 is included only to show that a rational step reaches exactly 0 (at q = 16).
    min_phi_sd = Fraction(10)
    arg_phi = 0
    min_pi_sd = Fraction(10)
    arg_pi = 0
    min_rat_sd = Fraction(10)
    arg_rat = 0
    pi_floor_at: Dict[int, Fraction] = {}
    q_seen: List[int] = []
    inv_phi = Surd(Fraction(-1, 2), Fraction(1, 2), 5)
    inv_phi_sq = Surd(Fraction(3, 2), Fraction(-1, 2), 5)
    require(inv_phi * inv_phi == inv_phi_sq, "1/phi^2 must equal (3 - sqrt(5))/2")
    tiny = Fraction(1, 10**15)
    for q in range(1, 114):
        v_phi = q * dist_to_int(q * inv_phi_mid)
        v_pi = q * dist_to_int(q * pi_mid)
        v_rat = q * dist_to_int(Fraction(q, 16))
        require(abs(v_phi - surd_small_divisor(inv_phi, q).approx()) < tiny, f"phi small divisor wrong at q={q}")
        if v_phi < min_phi_sd:
            min_phi_sd, arg_phi = v_phi, q
        if v_pi < min_pi_sd:
            min_pi_sd, arg_pi = v_pi, q
        if v_rat < min_rat_sd:
            min_rat_sd, arg_rat = v_rat, q
        pi_floor_at[q] = min_pi_sd
        q_seen.append(q)
    require(q_seen == list(range(1, 114)), f"small-divisor window is not 1..113 (ends at {q_seen[-1]})")
    require(min_rat_sd == 0 and arg_rat == 16, "W2 rational resonance check failed")

    # Exact floors for the two quadratic irrationals.
    phi_floor, phi_arg = surd_floor(inv_phi, 1, 113)
    sqrt2_floor, sqrt2_arg = surd_floor(Surd(Fraction(-1), Fraction(1), 2), 1, 113)
    require(phi_arg == arg_phi == 1 and phi_floor == inv_phi_sq, "phi floor must be exactly 1/phi^2, at q = 1")
    require(sqrt2_arg == 2 and sqrt2_floor == Surd(Fraction(6), Fraction(-4), 2),
            "sqrt(2) floor must be exactly 6 - 4*sqrt(2), at q = 2")

    # 1/phi^2 (finite floor) is not 1/sqrt(5) (Hurwitz constant, the liminf). They are linked by
    # F_n * ||F_n / phi|| = (1 - (-1)^n / phi^(2n)) / sqrt(5) for n >= 2, which alternates around 1/sqrt(5).
    inv_sqrt5 = Surd(Fraction(0), Fraction(1, 5), 5)
    require((inv_sqrt5 - inv_phi_sq).sign() > 0, "1/phi^2 must be strictly below 1/sqrt(5)")
    fib_prev, fib = 1, 1
    power = inv_phi_sq * inv_phi_sq  # phi^(-2n) at n = 2
    fib_rows: List[Dict[str, Any]] = []
    for n in range(2, 12):
        bracket = Surd(Fraction(1), Fraction(0), 5) - power.scale(Fraction((-1) ** n))
        exact = surd_small_divisor(inv_phi, fib)
        require(exact == bracket * inv_sqrt5, f"Fibonacci identity failed at n={n}")
        require((inv_sqrt5 - exact).sign() == (-1) ** n, f"side of 1/sqrt(5) wrong at n={n}")
        fib_rows.append({"q": fib, "q_norm": q_str_dec(exact.approx(), 6)})
        fib_prev, fib = fib, fib_prev + fib
        power = power * inv_phi_sq

    # pi: one jump at q = 7 (22/7) and one at q = 113 (355/113, just before the partial quotient 292).
    pi_quotients: List[int] = []
    lo, hi = pi_iv.lo, pi_iv.hi
    for _ in range(5):
        a_lo, a_hi = math.floor(lo), math.floor(hi)
        require(a_lo == a_hi, "pi bracket too wide for its continued fraction")
        pi_quotients.append(a_lo)
        lo, hi = 1 / (hi - a_hi), 1 / (lo - a_lo)
    require(pi_quotients == [3, 7, 15, 1, 292], f"unexpected pi partial quotients {pi_quotients}")
    require(arg_pi == 113 and abs(min_pi_sd - 113 * abs(113 * pi_mid - 355)) < tiny, "pi floor must come from 355/113")
    pi_steps = [q for q in range(2, 114) if pi_floor_at[q] < pi_floor_at[q - 1]]
    require(pi_steps == [7, 113], f"pi floor steps at unexpected q: {pi_steps}")
    require(all(q * dist_to_int(q * pi_mid) > min_pi_sd for q in range(114, 1001)), "pi floor must hold to q = 1000")

    phi_f, sqrt2_f = phi_floor.approx(), sqrt2_floor.approx()
    windows: List[Dict[str, Any]] = []
    for q_max in (6, 112, 113):
        pf = pi_floor_at[q_max]
        windows.append({
            "q_range": f"1..{q_max}",
            "min_q_norm_pi": q_str_dec(pf, 6),
            "phi_over_pi": q_str_dec(phi_f / pf, 2),
            "sqrt2_over_pi": q_str_dec(sqrt2_f / pf, 2),
        })
    require([(w["phi_over_pi"], w["sqrt2_over_pi"]) for w in windows]
            == [("2.70", "2.42"), ("6.16", "5.54"), ("112.13", "100.74")], f"window ratios changed: {windows}")
    pi_jump = pi_floor_at[112] / pi_floor_at[113]
    phi_over_sqrt2 = phi_f / sqrt2_f
    require(Fraction(1818, 100) < pi_jump < Fraction(1820, 100), "355/113 jump must be about 18.19x")
    require(Fraction(111, 100) < phi_over_sqrt2 < Fraction(112, 100), "phi/sqrt(2) floor ratio must be about 1.11x")

    # Typical step: exact share of alpha in [0, 1] whose floor over q = 1..113 is below c. The set is a union
    # of intervals |alpha - p/q| < c/q^2, so its length is computed exactly and no random sampling is used.
    def share_below(c: Fraction) -> Fraction:
        ivs = sorted((Fraction(p, q) - c / (q * q), Fraction(p, q) + c / (q * q))
                     for q in range(1, 114) for p in range(q + 1))
        total, end = Fraction(0), Fraction(0)
        for a, b in ivs:
            a, b = max(a, end), min(b, Fraction(1))
            if b > a:
                total += b - a
                end = b
        return total

    med_lo, med_hi = Fraction(763, 10**4), Fraction(764, 10**4)
    require(share_below(med_lo) < Fraction(1, 2) < share_below(med_hi), "median floor must lie in (0.0763, 0.0764)")
    phi_over_median = (phi_f / med_hi, phi_f / med_lo)
    require(Fraction(499, 100) < phi_over_median[0] and phi_over_median[1] < Fraction(501, 100),
            "phi/median floor ratio must be about 5.0x")
    share_pi = share_below(min_pi_sd)
    require(Fraction(24, 1000) < share_pi < Fraction(25, 1000), "pi must sit in the lowest 2.5 percent")

''')

# --- L1
sub('# --- L1 (PHI STRICTLY LOSES — NEGATIVE CONTROL): Smooth Periodic Quadrature & Laplacian Symmetry ---','# --- L1 (phi loses): Smooth Periodic Quadrature & Unequal Gaps ---')
sub('''    #    - Uniform pi-grid {k/N}: exact sum = 0''','''    #    - Uniform grid {k/N}: exact sum = 0''')
sub('''        require(err_unif < Fraction(1, 10**12), f"Uniform pi-grid quadrature''','''        # Closed form, using sin(pi*y) = cos(2*pi*(y/2 - 1/4)):
        # sin(pi*a) * sum_{k<N} cos(2*pi*k*a) = sin(N*pi*a) * cos((N-1)*pi*a)
        quarter = Fraction(1, 4)
        kernel = abs(exact_cos_2pi_frac(n_q * inv_phi_mid / 2 - quarter)
                     * exact_cos_2pi_frac((n_q - 1) * inv_phi_mid / 2))
        scaled = n_q * err_phi * exact_cos_2pi_frac(inv_phi_mid / 2 - quarter)
        require(abs(scaled - kernel) < Fraction(1, 10**12), f"phi-grid sum misses its closed form at N={n_q}")
        require(err_unif < Fraction(1, 10**12), f"Uniform grid quadrature''')
sub('"uniform_pi_grid_err": "0 (exact < 1e-12)"','"uniform_grid_err": "0 (roots of unity; computed < 1e-12)"')
sub('''            f"Fibonacci 2-gap ratio != phi: {q_str_dec(gap_ratio, 8)}")
''','''            f"Fibonacci 2-gap ratio != phi: {q_str_dec(gap_ratio, 8)}")
    mid_gap = (g_max + g_min) / 2
    require(sum(g > mid_gap for g in gaps_13) == 8 and all(min(g_max - g, g - g_min) < tiny for g in gaps_13),
            "N=13 grid must have 8 long and 5 short gaps")
''')
# --- L2
span('''    # --- L2 (PHI''','''    return {
        "W1_phi''','''    # --- L2 (no advantage for phi): Positive Rescaling & the Norm of 2 + 3*phi ---
    # 1. Scaling both sides of lhs <= rhs by a positive number never changes the answer, so a mixture of a
    #    pi base and a phi base gains nothing over either one. A negative scale is the control: it does.
    k_mix = Fraction(3, 7) * pi_mid + Fraction(4, 7) * phi_lo
    require(phi_hi < k_mix < pi_iv.lo, "k_mix must lie strictly between phi and pi")
    pairs = ((3, 6), (6, 3), (-2, 5), (4, 4), (0, -1))
    require(all((k_mix * a <= k_mix * b) == (a <= b) for a, b in pairs), "positive rescaling changed an inequality")
    require(any((-k_mix * a <= -k_mix * b) != (a <= b) for a, b in pairs), "negative-scale control did not fire")

    # 2. y = 2 + 3*phi has norm N(a + b*phi) = a^2 + a*b - b^2 = 1 and trace 2a + b = 7, so
    #    z = 4*cos^2(theta) = y/2 satisfies z^2 - (7/2) z + 1/4 = 0. Those coefficients are not integers, so z is
    #    not an algebraic integer. If theta/pi were rational, z = 2 + 2*cos(2*theta) would be one.
    norm_v120 = 2 * 2 + 2 * 3 - 3 * 3
    y = Surd(Fraction(7, 2), Fraction(3, 2), 5)
    y_conj = Surd(y.a, -y.b, 5)
    require(y * y_conj == Surd(Fraction(norm_v120), Fraction(0), 5), "V120 Niven obstruction check failed: norm")
    z = y.scale(Fraction(1, 2))
    z_trace, z_norm = 2 * z.a, (z * Surd(z.a, -z.b, 5)).a
    niven_blocked = z.b != 0 and (z_trace.denominator != 1 or z_norm.denominator != 1)
    require(z_trace == Fraction(7, 2) and z_norm == Fraction(1, 4) and niven_blocked,
            "V120 Niven obstruction check failed: minimal polynomial")

''')
span('''        "W1_phi_wins''','''        "L1_phi_loses''','''        "W1_prefix_discrepancy": {
            "verdict": "phi beats the wrapped 1/16 grid; the matched uniform grid ties or beats phi in every row",
            "rows": w1_rows,
        },
        "W2_finite_small_divisor_floor": {
            "verdict": "phi floor is 1/phi^2 (q = 1); the phi/pi ratio depends on the window and jumps at q = 113",
            "q_range": f"{q_seen[0]}..{q_seen[-1]}",
            "phi_floor_exact": "1/phi^2 = (3 - sqrt(5))/2",
            "min_q_norm_phi": q_str_dec(phi_f, 6),
            "arg_phi": arg_phi,
            "sqrt2_floor_exact": "6 - 4*sqrt(2)",
            "min_q_norm_sqrt2": q_str_dec(sqrt2_f, 6),
            "arg_sqrt2": sqrt2_arg,
            "min_q_norm_pi": q_str_dec(min_pi_sd, 6),
            "arg_pi": arg_pi,
            "min_q_norm_rat_1_16": str(min_rat_sd),
            "arg_rat": arg_rat,
            "hurwitz_constant_1_over_sqrt5": q_str_dec(inv_sqrt5.approx(), 6),
            "fibonacci_q_approach_to_1_over_sqrt5": fib_rows,
            "pi_partial_quotients": pi_quotients,
            "pi_floor_steps_at_q": pi_steps,
            "windows": windows,
            "pi_floor_drop_q112_to_q113": q_str_dec(pi_jump, 2),
            "phi_over_sqrt2": q_str_dec(phi_over_sqrt2, 2),
            "median_floor_uniform_alpha": f"in ({q_str_dec(med_lo, 4)}, {q_str_dec(med_hi, 4)})",
            "phi_over_median": q_str_dec(phi_over_median[0], 1),
            "share_of_alpha_with_floor_below_pi": q_str_dec(share_pi, 4),
        },
''')
sub('"L1_phi_loses_smooth_quadrature_and_spectral_symmetry"','"L1_smooth_quadrature_and_gap_symmetry"')
sub('''            "verdict": "PHI_STRICTLY_LOSES (NEGATIVE CONTROL)",
            "quad''','''            "verdict": "uniform grid wins",
            "quad''')
sub('"breaks_toeplitz_dft_eigenbasis": True','"gaps_all_equal": g_max == g_min')
sub('"L2_phi_loses_adelic_base_rescue_and_v120_niven"','"L2_rescaling_and_v120_niven"')
sub('''"verdict": "PHI_STRICTLY_LOSES (NEGATIVE CONTROL)"''','''"verdict": "no advantage for phi"''')
sub('"two_base_gauge_rescaling_invariant": True','"positive_rescaling_preserves_order": True')
sub('"v120_niven_obstructed": True','"v120_niven_obstructed": niven_blocked')
sub('def part2_phi_vs_pi_keystone_audit','def part2_phi_controls'); 
sub('part2_phi_vs_pi_keystone_audit()','part2_phi_controls()')
sub('"part_2_phi_vs_pi_keystone_continuum_audit"','"part_2_phi_vs_pi_sqrt2_uniform"')
P.write_text(s)
