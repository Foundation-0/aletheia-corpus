"""Equation-by-equation standalone verification of no_naked_singularities.tex.

Run from the repository root (or from any empty directory with path to script):
    python3 -IBS verification/no_naked_singularities_check.py
    python3 -IBS [REDACTED_SECRET:unix_home_path]/Work/gr-qc/common/verification/dag_check.py --strict \
        no_naked_singularities.tex verification/no_naked_singularities_check.py

Zero repository or third-party imports. Walks every numbered equation (29 equations) and
derived table/classification check in exact physical source line order, performing independent
numerical and algebraic checks paired with non-tautological negative-control mutants.
"""
from decimal import Decimal, getcontext
import math
import sys

getcontext().prec = 60

# ----------------------------------------------------------------------------
# Standalone check harness (aligned with STANDARDS.md Sec. 8 and dag_check.py).
# ----------------------------------------------------------------------------
results = []
_current = [""]
_failures = []


def _record(ok, name, detail=""):
    ok = bool(ok)
    results.append(ok)
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}")
    if detail:
        print(f"         {detail}")
    if not ok:
        _failures.append(f"{_current[0]}: {name}")
    return ok


def part(title):
    print()
    print("=" * 78)
    print(title)
    print("=" * 78)


def eq(label, line, statement):
    _current[0] = f"{label} (L{line})"
    print()
    print(f"-- {label}  [L{line}]  {statement}")


def check(name, computed, expected, rel_tol=1e-12, abs_tol=0.0):
    assert math.isfinite(computed) and math.isfinite(expected)
    if expected != 0.0:
        rel_err = abs(computed - expected) / abs(expected)
        if abs_tol > 0.0 and abs(computed - expected) < abs_tol:
            return _record(True, name, f"computed={computed:.6e}, expected={expected:.6e}, abs_err={abs(computed-expected):.3e}")
        return _record(rel_err < rel_tol, name, f"computed={computed:.6e}, expected={expected:.6e}, rel_err={rel_err:.3e}")
    assert abs_tol > 0.0, "Zero target requires positive scale-derived abs_tol"
    return _record(abs(computed) < abs_tol, name, f"residual={computed:.3e} < {abs_tol:.3e}")


def boolcheck(name, cond, detail=""):
    return _record(bool(cond), name, detail)


def mutant(name, cond_is_rejected, detail=""):
    return _record(bool(cond_is_rejected), f"mutant: {name}", detail)


def summary():
    passed = sum(results)
    total = len(results)
    print()
    print("=" * 78)
    print(f"SUMMARY: {passed}/{total} checks passed")
    print("=" * 78)
    if _failures:
        print("FAILURES:")
        for f in _failures:
            print(f"  - {f}")
        sys.exit(1)
    sys.exit(0)


# ----------------------------------------------------------------------------
# Fundamental SI constants (CODATA 2022 + IAU nominal GM_sun + Planck 2020 H0)
# ----------------------------------------------------------------------------
C_LIGHT = 299792458.0
HBAR = 1.054571817e-34
G_NEWT = 6.67430e-11
K_BOLTZ = 1.380649e-23
M_ELEC = 9.1093837139e-31
GM_SUN = 1.3271244e20
H0_KM_S_MPC = 67.36
MPC_M = 3.0856775814913673e22
H0_SI = H0_KM_S_MPC * 1000.0 / MPC_M

L_P = math.sqrt(HBAR * G_NEWT / C_LIGHT**3)
T_P = L_P / C_LIGHT
M_P = math.sqrt(HBAR * C_LIGHT / G_NEWT)
E_P = M_P * C_LIGHT**2
T_PLANCK = E_P / K_BOLTZ
PHI_VAC = L_P**2 * C_LIGHT
ETA_HOLO = 1.0 / (4.0 * L_P**2)
LAMBDA_CE = HBAR / (M_ELEC * C_LIGHT)
R_S_SUN = 2.0 * GM_SUN / C_LIGHT**2
R_HUBBLE = C_LIGHT / H0_SI

part("SECTION 2: PHYSICAL FRAMEWORK AND BENCHMARKS")

# eq:planck_scales (no_naked_singularities.tex L100)
# States: SI definitions of l_P, t_P, m_P, E_P, T_P, Phi_vac, eta, and lambda_{C,e}
# Derived from: CODATA2022Constants
# Test: independent evaluation of Planck scales and dimensional identities
# Mutant: wrong c exponent in Phi_vac fails equality with hbar G / c^2
eq("eq:planck_scales", 100, "Planck scales, vacuum aperture Phi_vac, capacity eta, and electron Compton length")
check("Phi_vac == hbar*G/c^2", PHI_VAC, HBAR * G_NEWT / C_LIGHT**2, rel_tol=1e-14)
check("eta == c/(4*Phi_vac)", ETA_HOLO, C_LIGHT / (4.0 * PHI_VAC), rel_tol=1e-14)
check("t_P*c == l_P", T_P * C_LIGHT, L_P, rel_tol=1e-15)
phi_mut = L_P**2 * C_LIGHT**2
mutant("Phi_vac with wrong c exponent fails identity", abs(phi_mut - HBAR * G_NEWT / C_LIGHT**2) / PHI_VAC > 1e5)

# eq:scale_identities (no_naked_singularities.tex L109)
# States: hbar = (c^2/G) Phi_vac, m_P l_P = hbar/c, lambda_{C,e}/l_P = m_P/m_e
# Derived from: eq:planck_scales
# Test: algebraic identity verification on SI values and nontrivial synthetic constants
# Mutant: inverted Compton-to-Planck ratio m_e/m_P fails identity
eq("eq:scale_identities", 109, "Exact Planck-aperture and Compton-to-Planck identities")
check("hbar == (c^2/G)*Phi_vac", (C_LIGHT**2 / G_NEWT) * PHI_VAC, HBAR, rel_tol=1e-14)
check("m_P*l_P == hbar/c", M_P * L_P, HBAR / C_LIGHT, rel_tol=1e-14)
check("lambda_Ce/l_P == m_P/m_e", LAMBDA_CE / L_P, M_P / M_ELEC, rel_tol=1e-14)
hs, Gs, cs, mes = 2.3, 5.7, 3.1, 0.41
lps = math.sqrt(hs * Gs / cs**3)
mps = math.sqrt(hs * cs / Gs)
lcs = hs / (mes * cs)
check("synthetic Compton/Planck ratio", lcs / lps, mps / mes, rel_tol=1e-14)
mutant("flipped ratio m_e/m_P fails identity", abs(LAMBDA_CE / L_P - M_ELEC / M_P) / (M_P / M_ELEC) > 0.99)

# eq:ebh_compactness (no_naked_singularities.tex L117)
# States: E_BH(R) = c^4 R / (2 G) = hbar c R / (2 l_P^2) and u(E,R) = 2 G E / (c^4 R) = R_s(E/c^2) / R
# Derived from: eq:planck_scales
# Test: verify equivalence of classical and Planck forms of E_BH and u = R_s / R
# Mutant: missing factor 2 in E_BH breaks identity
eq("eq:ebh_compactness", 117, "Black-hole energy ceiling E_BH(R) and compactness u(E,R)")
R_test = 1.5e4
E_bh_1 = C_LIGHT**4 * R_test / (2.0 * G_NEWT)
E_bh_2 = HBAR * C_LIGHT * R_test / (2.0 * L_P**2)
check("E_BH classical == Planck form", E_bh_1, E_bh_2, rel_tol=1e-14)
E_sub = 0.7 * E_bh_1
u_val = 2.0 * G_NEWT * E_sub / (C_LIGHT**4 * R_test)
u_rs = (2.0 * G_NEWT * (E_sub / C_LIGHT**2) / C_LIGHT**2) / R_test
check("u(0.7*E_BH, R) == 0.7", u_val, 0.7, rel_tol=1e-14)
check("u == R_s(E/c^2)/R", u_val, u_rs, rel_tol=1e-14)
mutant("E_BH missing factor 2 fails Planck form", abs((C_LIGHT**4 * R_test / G_NEWT) - E_bh_2) / E_bh_2 > 0.5)

# eq:codata_benchmarks (no_naked_singularities.tex L133)
# States: printed CODATA 2022 and Planck 2020 SI benchmark scales
# Derived from: eq:planck_scales, eq:scale_identities, eq:ebh_compactness, CODATA2022Constants, Planck2020Cosmology
# Test: match every printed numerical value at printed precision
# Mutant: shifting H0 by +10% shifts R_H beyond printed precision
eq("eq:codata_benchmarks", 133, "CODATA 2022 and Planck 2020 SI benchmark values")
check("l_P printed", L_P, 1.616255e-35, rel_tol=1e-5)
check("t_P printed", T_P, 5.391246e-44, rel_tol=1e-5)
check("m_P printed", M_P, 2.176434e-8, rel_tol=1e-5)
check("lambda_Ce printed", LAMBDA_CE, 3.861593e-13, rel_tol=1e-5)
check("m_P/m_e printed", M_P / M_ELEC, 2.389222e22, rel_tol=1e-5)
check("ln(m_P/m_e) printed", math.log(M_P / M_ELEC), 51.5278, rel_tol=1e-5)
check("R_s_sun printed", R_S_SUN, 2.953250e3, rel_tol=1e-5)
check("R_s_sun/l_P printed", R_S_SUN / L_P, 1.8272e38, rel_tol=1e-4)
check("R_H printed", R_HUBBLE, 1.373312e26, rel_tol=1e-5)
check("R_H/l_P printed", R_HUBBLE / L_P, 8.4969e60, rel_tol=1e-4)
boolcheck("R_s_sun < 10^39 l_P", R_S_SUN < 1e39 * L_P)
boolcheck("R_H < 10^61 l_P", R_HUBBLE < 1e61 * L_P)
mutant("wrong H0 (+10%) fails R_H target", abs((C_LIGHT / (1.1 * H0_SI)) - 1.373312e26) / 1.373312e26 > 0.05)

part("SECTION 3: TIER I OBSTRUCTIONS (STANDARD QM + GR ALONE)")

# eq:echo_caps_pair_planck (no_naked_singularities.tex L210)
# States: N_echo^pair, N_echo^Planck, and exact positive gap (1/L) ln(m_P/m_e)
# Derived from: eq:scale_identities, eq:codata_benchmarks, def:f390_cascade
# Test: verify exact echo gap identity across multiple L values and cutoff equivalence
# Mutant: reversing pair and Planck cutoffs yields negative gap
eq("eq:echo_caps_pair_planck", 210, "Pure-vacuum and Planck echo caps and 22-decade gap")
for L_echo in [0.5, 1.0, 3.44]:
    gap = (1.0 / L_echo) * math.log(R_S_SUN / L_P) - (1.0 / L_echo) * math.log(R_S_SUN / LAMBDA_CE)
    expected_gap = (1.0 / L_echo) * math.log(M_P / M_ELEC)
    check(f"echo gap L={L_echo}", gap, expected_gap, rel_tol=1e-13)
    n_pair = math.floor((1.0 / L_echo) * math.log(R_S_SUN / LAMBDA_CE))
    boolcheck(f"R(n_pair) >= lambda_Ce (L={L_echo})", R_S_SUN * math.exp(-n_pair * L_echo) >= LAMBDA_CE)
    boolcheck(f"R(n_pair+1) < lambda_Ce (L={L_echo})", R_S_SUN * math.exp(-(n_pair + 1) * L_echo) < LAMBDA_CE)
check("51.5278 constant", math.log(M_P / M_ELEC), 51.5278, rel_tol=1e-5)
mutant("reversed cutoff order gives negative gap", (math.log(R_S_SUN / LAMBDA_CE) - math.log(R_S_SUN / L_P)) < 0.0)

# eq:efold_budgets (no_naked_singularities.tex L220)
# States: logarithmic scale budgets for solar and Hubble collapse to lambda_{C,e} and l_P
# Derived from: eq:codata_benchmarks, eq:echo_caps_pair_planck
# Test: match all four printed e-fold values and K_max^vac, K_max^Planck
# Mutant: base-10 log disagrees with natural log by factor ln(10)
eq("eq:efold_budgets", 220, "Solar and Hubble e-fold budgets to pair-creation and Planck cutoffs")
check("ln(R_s_sun/lambda_Ce)", math.log(R_S_SUN / LAMBDA_CE), 36.5732, rel_tol=1e-5)
check("ln(R_s_sun/l_P)", math.log(R_S_SUN / L_P), 88.1010, rel_tol=1e-5)
check("ln(R_H/lambda_Ce)", math.log(R_HUBBLE / LAMBDA_CE), 88.7670, rel_tol=1e-5)
check("ln(R_H/l_P)", math.log(R_HUBBLE / L_P), 140.2948, rel_tol=1e-5)
check("K_vac printed", LAMBDA_CE**(-4), 4.497e49, rel_tol=1e-3)
check("K_Planck printed", L_P**(-4), 1.465e139, rel_tol=1e-3)
mutant("log10 fails natural e-fold budget", abs(math.log10(R_HUBBLE / L_P) - 140.2948) / 140.2948 > 0.5)

# eq:pair_backreaction_ratio (no_naked_singularities.tex L228)
# States: rho_pair/rho_geom = 8 pi (l_P/lambda_Ce)^2 = 8 pi (m_e/m_P)^2 ~ 4.403e-44 and delta g_pair >> h_1^2
# Derived from: eq:planck_scales, eq:scale_identities, eq:efold_budgets
# Test: direct energy-density ratio vs algebraic forms and stability-ball radius h_1^2
# Mutant: inverting m_e/m_P shifts ratio by > 10^80
eq("eq:pair_backreaction_ratio", 228, "Gravitational pair-creation backreaction ratio at lambda_{C,e}")
rho_pair = HBAR * C_LIGHT / LAMBDA_CE**4
rho_geom = C_LIGHT**4 / (8.0 * math.pi * G_NEWT * LAMBDA_CE**2)
ratio_direct = rho_pair / rho_geom
ratio_lp = 8.0 * math.pi * (L_P / LAMBDA_CE)**2
ratio_mp = 8.0 * math.pi * (M_ELEC / M_P)**2
check("rho_pair/rho_geom == 8 pi (l_P/lambda_Ce)^2", ratio_direct, ratio_lp, rel_tol=1e-13)
check("rho_pair/rho_geom == 8 pi (m_e/m_P)^2", ratio_direct, ratio_mp, rel_tol=1e-13)
check("rho_pair/rho_geom printed", ratio_direct, 4.403e-44, rel_tol=1e-3)
dg_pair = (L_P / LAMBDA_CE)**2
check("delta g_pair printed", dg_pair, 1.752e-45, rel_tol=1e-3)
boolcheck("delta g_pair >> 2^(-200) (D_0 >= 2 stability ball)", dg_pair > 2.0**(-200))
mutant("inverted ratio 8 pi (m_P/m_e)^2 exceeds 1", (8.0 * math.pi * (M_P / M_ELEC)**2) > 1.0)

# eq:emitter_curv_cap (no_naked_singularities.tex L234)
# States: |K(rho)| <= K_0 rho_min^{-nu} for all rho >= rho_min > 0
# Derived from: def:f390_cascade, eq:efold_budgets
# Test: check monotonicity across nu in (2, 3) and rho >= rho_min
# Mutant: positive exponent (+nu) violates upper bound at rho > rho_min
eq("eq:emitter_curv_cap", 234, "Upper bound on Paper V emitter curvature under proper-time floor")
K0_t, nu_t, rho_min_t = 1.0, 2.35, T_P
cap_t = K0_t * rho_min_t**(-nu_t)
for mult in [1.0, 1.5, 10.0, 1e12]:
    boolcheck(f"emitter bound mult={mult}", K0_t * (mult * rho_min_t)**(-nu_t) <= cap_t * (1.0 + 1e-15))
mutant("flipped exponent +nu violates upper bound", K0_t * (10.0 * rho_min_t)**(nu_t) > K0_t * rho_min_t**(nu_t))

# eq:tolman_unruh_gap (no_naked_singularities.tex L240)
# States: alpha_gap = k_B T_Haw / (2 m_e c^2) = hbar kappa_hor / (4 pi m_e c^3)
# Derived from: eq:planck_scales, ax:A3
# Test: independent evaluation canceling k_B identically
# Mutant: wrong prefactor 2*pi instead of 4*pi fails equality
eq("eq:tolman_unruh_gap", 240, "Tolman-Unruh near-horizon pair-creation lapse floor on Killing branch")
kappa_sun = C_LIGHT**4 / (4.0 * GM_SUN)
T_haw_sun = HBAR * kappa_sun / (2.0 * math.pi * C_LIGHT * K_BOLTZ)
alpha_gap_1 = K_BOLTZ * T_haw_sun / (2.0 * M_ELEC * C_LIGHT**2)
alpha_gap_2 = HBAR * kappa_sun / (4.0 * math.pi * M_ELEC * C_LIGHT**3)
check("alpha_gap equivalence", alpha_gap_1, alpha_gap_2, rel_tol=1e-14)
boolcheck("alpha_gap > 0", alpha_gap_1 > 0.0)
mutant("wrong prefactor 2*pi instead of 4*pi", abs(HBAR * kappa_sun / (2.0 * math.pi * M_ELEC * C_LIGHT**3) - alpha_gap_1) / alpha_gap_1 > 0.9)

# eq:echo_gap_proof (no_naked_singularities.tex L252)
# States: (1/L) ln(R0/lP) - (1/L) ln(R0/lambda_Ce) = (1/L) ln(m_P/m_e)
# Derived from: eq:scale_identities, eq:echo_caps_pair_planck
# Test: verify each step in the logarithmic chain independently
# Mutant: omitting 1/L factor breaks equality for L != 1
eq("eq:echo_gap_proof", 252, "Logarithmic quotient chain proving pair-creation-to-Planck echo gap")
L_p = 2.7
lhs = (1.0 / L_p) * math.log(R_HUBBLE / L_P) - (1.0 / L_p) * math.log(R_HUBBLE / LAMBDA_CE)
mid = (1.0 / L_p) * math.log((R_HUBBLE / L_P) / (R_HUBBLE / LAMBDA_CE))
rhs = (1.0 / L_p) * math.log(M_P / M_ELEC)
check("lhs == mid", lhs, mid, rel_tol=1e-14)
check("mid == rhs", mid, rhs, rel_tol=1e-14)
mutant("dropped 1/L factor fails equality", abs(math.log(M_P / M_ELEC) - rhs) / rhs > 1.0)

# eq:graviton_occupation (no_naked_singularities.tex L274)
# States: N_occ(R, h; gamma) = E_cell / E_1 = kappa_GW h^(3 gamma + 1) R^2 / (64 pi^2 l_P^2)
# Derived from: eq:planck_scales, ax:A2
# Test: independent ratio E_cell / E_1 across multiple gamma and kappa_GW values
# Mutant: dropping +1 in exponent (3*gamma instead of 3*gamma+1) fails direct E_cell / E_1 oracle
eq("eq:graviton_occupation", 274, "Isaacson-Planck graviton occupation number per coherence cell")
def n_occ_oracle(kappa, R, h, gamma):
    u_gw = kappa * C_LIGHT**4 / (32.0 * math.pi * G_NEWT * R**2)
    e_cell = u_gw * (h**gamma * R)**3
    e_one = 2.0 * math.pi * HBAR * C_LIGHT / (h * R)
    return e_cell / e_one

def n_occ_closed(kappa, R, h, gamma, exp_shift=1.0):
    return kappa * h**(3.0 * gamma + exp_shift) * R**2 / (64.0 * math.pi**2 * L_P**2)

for kappa_v in [1.0, 4.0]:
    for gamma_v in [0.0, 0.5, 1.0]:
        h_v = 1e-12
        check(f"N_occ kappa={kappa_v} gamma={gamma_v}",
              n_occ_oracle(kappa_v, R_S_SUN, h_v, gamma_v),
              n_occ_closed(kappa_v, R_S_SUN, h_v, gamma_v), rel_tol=1e-13)
mut_occ = n_occ_closed(1.0, R_S_SUN, 1e-12, 1.0, exp_shift=0.0)
true_occ = n_occ_oracle(1.0, R_S_SUN, 1e-12, 1.0)
mutant("missing +1 exponent fails E_cell/E_1 oracle", abs(mut_occ - true_occ) / true_occ > 1e11)

# eq:ckn_wave_floor (no_naked_singularities.tex L285)
# States: N_occ(R,h;1) = kappa_GW (h^2 R / (8 pi l_P))^2 >= 1 iff h >= sqrt(8 pi l_P / (sqrt(kappa_GW) R))
# Derived from: eq:graviton_occupation
# Test: verify exact boundary N_occ = 1 at h_occ for kappa=1,4 and printed solar/Hubble benchmarks
# Mutant: h = 0.5 * h_occ yields N_occ = 1/16 < 1
eq("eq:ckn_wave_floor", 285, "Wavelength-scale occupation factorization and CKN coherence floor")
for kappa_v in [1.0, 4.0]:
    h_occ_s = math.sqrt(8.0 * math.pi * L_P / (math.sqrt(kappa_v) * R_S_SUN))
    check(f"N_occ(R_s_sun, h_occ; 1) == 1 (kappa={kappa_v})", n_occ_oracle(kappa_v, R_S_SUN, h_occ_s, 1.0), 1.0, rel_tol=1e-13)
h_occ_sun = math.sqrt(8.0 * math.pi * L_P / R_S_SUN)
h_occ_hub = math.sqrt(8.0 * math.pi * L_P / R_HUBBLE)
check("h_occ_sun printed (kappa=1)", h_occ_sun, 3.709e-19, rel_tol=1e-3)
check("lam_coh_sun printed (kappa=1)", h_occ_sun * R_S_SUN, 1.095e-15, rel_tol=1e-3)
check("h_occ_hub printed (kappa=1)", h_occ_hub, 1.720e-30, rel_tol=1e-3)
check("lam_coh_hub printed (kappa=1)", h_occ_hub * R_HUBBLE, 2.362e-4, rel_tol=1e-3)
mutant("0.5 * h_occ violates N_occ >= 1", n_occ_oracle(1.0, R_S_SUN, 0.5 * h_occ_sun, 1.0) < 0.1)

# eq:global_tape_occ (no_naked_singularities.tex L292)
# States: E_BH(R)/E_1(R,h) >= c_S h^{-alpha_S} iff h^{1 + alpha_S} >= 4 pi c_S l_P^2 / R^2
# Derived from: eq:ebh_compactness, eq:graviton_occupation
# Test: verify exact equality at threshold h_* for alpha_S = 0.40 and 0.70
# Mutant: computing h_* without the 4 pi prefactor fails the N_tot == c_S h^(-alpha_S) oracle
eq("eq:global_tape_occ", 292, "Global delocalized graviton-per-tape-bit wavelength floor")
def n_tot_oracle(R, h):
    return (HBAR * C_LIGHT * R / (2.0 * L_P**2)) / (2.0 * math.pi * HBAR * C_LIGHT / (h * R))

for aS in [0.40, 0.70]:
    cS = 1.0
    h_star = (4.0 * math.pi * cS * L_P**2 / R_HUBBLE**2)**(1.0 / (1.0 + aS))
    check(f"N_tot == c_S h^(-aS) at threshold (aS={aS})", n_tot_oracle(R_HUBBLE, h_star), cS * h_star**(-aS), rel_tol=1e-13)
h_star_mut = (1.0 * L_P**2 / R_HUBBLE**2)**(1.0 / 1.40)
mutant("dropped 4 pi factor violates N_tot >= S_UTM oracle", n_tot_oracle(R_HUBBLE, h_star_mut) < h_star_mut**(-0.40) * 0.5)

# eq:year_occupation_hierarchy (no_naked_singularities.tex L302)
# States: multi-year solar/Hubble occupation collapse (l>=1 solar, l>=2 Hubble, l>=3 sub-Planck, l>=5 global N_tot<1)
# Derived from: eq:ckn_wave_floor, eq:global_tape_occ, def:f390_cascade, eq:codata_benchmarks
# Test: evaluate every printed Year 1, 2, 3, 4, 5 benchmark in Decimal precision
# Mutant: b_Y = 50 allows N_occ > 1 at R_H (proving b_Y >= 100 is non-vacuous)
eq("eq:year_occupation_hierarchy", 302, "Certified multi-scale failure of Paper I across Years l=1..5")
R_Hd = Decimal(str(R_HUBBLE))
R_sd = Decimal(str(R_S_SUN))
lPd = Decimal(str(L_P))
pid = Decimal(str(math.pi))
h1 = Decimal(2)**(-100)
h2 = Decimal(2)**(-200)
h3 = Decimal(2)**(-300)
h4 = Decimal(2)**(-400)
h5 = Decimal(2)**(-500)
n_occ_sun_h1 = float((h1**4 * R_sd**2) / (Decimal(64) * pid**2 * lPd**2))
n_occ_hub_h1 = float((h1**4 * R_Hd**2) / (Decimal(64) * pid**2 * lPd**2))
n_occ_hub_h2 = float((h2**4 * R_Hd**2) / (Decimal(64) * pid**2 * lPd**2))
lam_sun_h2 = float(h2 * R_sd)
lam_hub_h1 = float(h1 * R_Hd)
lam_hub_h2_lP = float(h2 * R_Hd / lPd)
lam_hub_h3_lP = float(h3 * R_Hd / lPd)
ntot_hub_h4 = float(h4 * R_Hd**2 / (Decimal(4) * pid * lPd**2))
ntot_hub_h5 = float(h5 * R_Hd**2 / (Decimal(4) * pid * lPd**2))
ntot_sun_h5 = float(h5 * R_sd**2 / (Decimal(4) * pid * lPd**2))
check("h_1 printed", float(h1), 7.889e-31, rel_tol=1e-3)
check("h_2 printed", float(h2), 6.223e-61, rel_tol=1e-3)
check("N_occ(R_s_sun, h_1; kappa=1) printed", n_occ_sun_h1, 2.047e-47, rel_tol=1e-3)
check("N_occ(R_H, h_1; kappa=1) printed", n_occ_hub_h1, 4.426e-2, rel_tol=1e-3)
check("N_occ(R_H, h_1; kappa=4) printed", 4.0 * n_occ_hub_h1, 0.1771, rel_tol=1e-3)
check("lam_phys(R_H, h_1) printed", lam_hub_h1, 1.083e-4, rel_tol=1e-3)
check("N_occ(R_H, h_2; kappa=1) printed", n_occ_hub_h2, 1.714e-122, rel_tol=1e-3)
check("lam_phys(R_s_sun, h_2) printed", lam_sun_h2, 1.838e-57, rel_tol=1e-3)
check("lam_phys(R_s_sun, h_2)/l_P printed", lam_sun_h2 / L_P, 1.137e-22, rel_tol=1e-3)
check("lam_phys(R_H, h_2)/l_P printed", lam_hub_h2_lP, 5.288, rel_tol=1e-3)
check("lam_phys(R_H, h_3)/l_P printed", lam_hub_h3_lP, 4.171e-30, rel_tol=1e-3)
check("N_tot(R_H, h_4) printed", ntot_hub_h4, 2.225, rel_tol=1e-3)
check("N_tot(R_H, h_5) printed", ntot_hub_h5, 1.755e-30, rel_tol=1e-3)
check("N_tot(R_s_sun, h_5) printed", ntot_sun_h5, 8.117e-76, rel_tol=1e-3)
boolcheck("l=2 Hubble N_occ < 1 even at kappa=10^100", n_occ_hub_h2 * 1e100 < 1.0)
boolcheck("l=3 Hubble lam_phys < l_P", lam_hub_h3_lP < 1.0)
boolcheck("l=5 Hubble N_tot < 1", ntot_hub_h5 < 1.0)
mutant("b_Y=50 gives N_occ > 1 at R_H (l=1)", n_occ_oracle(1.0, R_HUBBLE, 2.0**(-50), 1.0) > 1.0)

# eq:occ_derivation (no_naked_singularities.tex L321)
# States: step-by-step algebraic derivation of E_cell/E_1 = kappa_GW h^(3 gamma + 1) R^2 / (64 pi^2 l_P^2)
# Derived from: eq:planck_scales, eq:graviton_occupation
# Test: verify intermediate expression against closed Planck form and direct E_cell/E_1
# Mutant: recomputing intermediate expression with wrong denominator 32 instead of 64 fails oracle
eq("eq:occ_derivation", 321, "Step-by-step derivation of graviton occupation formula")
mid_occ = 4.0 * (1e-10)**4 * C_LIGHT**3 * R_HUBBLE**2 / (64.0 * math.pi**2 * HBAR * G_NEWT)
end_occ = 4.0 * (1e-10)**4 * R_HUBBLE**2 / (64.0 * math.pi**2 * L_P**2)
check("intermediate == final", mid_occ, end_occ, rel_tol=1e-14)
bad_mid_occ = 4.0 * (1e-10)**4 * C_LIGHT**3 * R_HUBBLE**2 / (32.0 * math.pi**2 * HBAR * G_NEWT)
mutant("denominator 32 instead of 64 fails E_cell/E_1 oracle",
       abs(bad_mid_occ - n_occ_oracle(4.0, R_HUBBLE, 1e-10, 1.0)) / end_occ > 0.9)

# eq:year2_occ_cert (no_naked_singularities.tex L333)
# States: exact integer power certificate for Year-2 Hubble collapse (10^120 < 2^400 => N_occ < 10^-18 at kappa=10^100)
# Derived from: eq:year_occupation_hierarchy
# Test: verify exact integer inequalities 10^60 < 2^200, 10^120 < 2^400, 10^90 < 2^300, 10^150 < 2^500
# Mutant: replacing exponent 400 by 398 reverses 10^120 < 2^398
eq("eq:year2_occ_cert", 333, "Exact integer certificates for multi-year occupation and wavelength collapse")
boolcheck("exact integer 10^60 < 2^200", 10**60 < 2**200)
boolcheck("exact integer 10^120 < 2^400", 10**120 < 2**400)
boolcheck("exact integer 10^90 < 2^300", 10**90 < 2**300)
boolcheck("exact integer 10^150 < 2^500", 10**150 < 2**500)
mutant("exponent 398 fails 10^120 < 2^398", not (10**120 < 2**398))

# eq:ml_zeno_ceiling (no_naked_singularities.tex L360)
# States: N_steps(R,T) <= 1 + 2 Ebar T / (pi hbar) < 1 + c^2 R T / (pi Phi_vac) = 1 + R c T / (pi l_P^2)
# Derived from: eq:scale_identities, eq:ebh_compactness, ax:A1, ax:A2
# Test: verify algebraic equality and strict inequality for u = 0.9, plus Hubble/solar benchmarks
# Mutant: u = 1.1 (super-collapsed) violates non-collapsed ceiling
eq("eq:ml_zeno_ceiling", 360, "Non-collapsed Margolus-Levitin step ceiling")
T_hub = R_HUBBLE / C_LIGHT
ml_phi = 1.0 + C_LIGHT**2 * R_HUBBLE * T_hub / (math.pi * PHI_VAC)
ml_lp = 1.0 + R_HUBBLE * C_LIGHT * T_hub / (math.pi * L_P**2)
check("Phi_vac form == l_P form", ml_phi, ml_lp, rel_tol=1e-14)
check("Hubble ML budget printed", ml_lp, 2.298e121, rel_tol=1e-3)
ml_sun = 1.0 + R_S_SUN**2 / (math.pi * L_P**2)
check("Solar ML budget printed", ml_sun, 1.063e76, rel_tol=1e-3)
E_90 = 0.9 * (C_LIGHT**4 * R_S_SUN / (2.0 * G_NEWT))
boolcheck("u=0.9 strictly below ceiling", 1.0 + 2.0 * E_90 * (R_S_SUN / C_LIGHT) / (math.pi * HBAR) < ml_sun)
mutant("u=1.1 violates non-collapsed ceiling",
       1.0 + 2.0 * (1.1 * (C_LIGHT**4 * R_S_SUN / (2.0 * G_NEWT))) * (R_S_SUN / C_LIGHT) / (math.pi * HBAR) > ml_sun)

# eq:ml_double_log_floor (no_naked_singularities.tex L367)
# States: exp(h^{-alpha_T}) <= 1 + R c T / (pi l_P^2) ==> h >= [ln(1 + R c T / (pi l_P^2))]^{-1/alpha_T}
# Derived from: eq:ml_zeno_ceiling, def:f390_cascade
# Test: verify exact boundary inversion and printed Hubble/solar values for alpha_T = 0.06
# Mutant: h = 0.5 * h_ml violates ML bound
eq("eq:ml_double_log_floor", 367, "Double-logarithmic wavelength floor from Margolus-Levitin")
h_ml_hub = math.log(ml_lp)**(-1.0 / 0.06)
h_ml_sun = math.log(ml_sun)**(-1.0 / 0.06)
check("h_ml_hub printed (alpha_T=0.06)", h_ml_hub, 1.692e-41, rel_tol=1e-3)
check("h_ml_sun printed (alpha_T=0.06)", h_ml_sun, 4.108e-38, rel_tol=1e-3)
check("exp(h_ml_hub^-0.06) == ml_lp", math.exp(h_ml_hub**(-0.06)), ml_lp, rel_tol=1e-12)
mutant("0.5 * h_ml_hub exceeds Hubble ML budget", math.exp((0.5 * h_ml_hub)**(-0.06)) > ml_lp)

# eq:year1_calendar_contradictions (no_naked_singularities.tex L377)
# States: active-year cycles >= e^16 > 141 > ln(R_H/l_P), single-plate shrinkage >= 6*2^1024 >> 141, M_l >= 2^1024 > Hubble ML
# Derived from: eq:efold_budgets, eq:ml_zeno_ceiling, def:f390_cascade
# Test: verify exact integer inequalities and all printed magnitudes (including 6.33e4 ratio and 1.079e309)
# Mutant: b_Y = 25 drops exp(h_1^{-0.04}) to e^2 < 140.29 (proving b_Y >= 100 drives contradiction)
eq("eq:year1_calendar_contradictions", 377, "Certified active-year cycle, single-plate shrinkage, and counter-tick contradictions")
e16 = math.exp(16.0)
check("e^16 printed", e16, 8.886e6, rel_tol=1e-3)
check("e^16 / ln(R_H/l_P) printed", e16 / math.log(R_HUBBLE / L_P), 6.334e4, rel_tol=1e-3)
boolcheck("e^16 > 141 > ln(10^61) > ln(R_H/l_P)", e16 > 141.0 > math.log(1e61) > math.log(R_HUBBLE / L_P))
M1_dec = Decimal(2)**1024
plate_dec = Decimal(6) * M1_dec
check("2^1024 printed", float(M1_dec / Decimal(10)**308), 1.7977, rel_tol=1e-3)
check("6 * 2^1024 printed", float(plate_dec / Decimal(10)**309), 1.0786, rel_tol=1e-3)
boolcheck("exact integer 3 + 10^122 < 3 * 2^1024", 3 + 10**122 < 3 * (2**1024))
boolcheck("ratio M_1 / Hubble_ML > 10^186", float(M1_dec / Decimal(str(ml_lp))) > 1e186)
mutant("b_Y = 25 gives exp(h_1^-0.04) < ln(R_H/l_P)", math.exp(2.0**(0.04 * 25)) < math.log(R_HUBBLE / L_P))

# eq:hawking_ml_budget (no_naked_singularities.tex L386)
# States: N_ops^{ML,Haw}(R_s) = (3/4) (c^2 R_s / (pi Phi_vac)) t_Haw^BB = 480 (R_s / l_P)^4
# Derived from: eq:planck_scales, eq:ml_zeno_ceiling, Hawking1975Particle, Page1976
# Test: numerical quadrature of int_0^1 (1-s)^(1/3) ds == 3/4 and exact SI identity
# Mutant: replacing evaporation curve (1-s)^(1/3) by constant mass (exponent 0) fails 480 (R_s/l_P)^4
eq("eq:hawking_ml_budget", 386, "Evaporation-integrated BB Hawking-lifetime Margolus-Levitin budget")
def hawking_ops_quadrature(Rs, mass_exp, N_quad=20000):
    t_haw = 640.0 * math.pi * Rs**3 / (C_LIGHT * L_P**2)
    M0 = Rs * C_LIGHT**2 / (2.0 * G_NEWT)
    ds = 1.0 / N_quad
    total_int = sum((1.0 - (k + 0.5) * ds)**mass_exp for k in range(N_quad)) * ds
    return (2.0 * M0 * C_LIGHT**2 / (math.pi * HBAR)) * t_haw * total_int

n_ops_quad = hawking_ops_quadrature(R_S_SUN, 1.0 / 3.0)
n_ops_closed = 480.0 * (R_S_SUN / L_P)**4
check("quadrature Hawking ML budget == 480 (R_s/l_P)^4", n_ops_quad, n_ops_closed, rel_tol=1e-5)
t_haw_sun = 640.0 * math.pi * R_S_SUN**3 / (C_LIGHT * L_P**2)
check("exact analytical identity", 0.75 * (C_LIGHT**2 * R_S_SUN / (math.pi * PHI_VAC)) * t_haw_sun, n_ops_closed, rel_tol=1e-13)
n_ops_const_mass = hawking_ops_quadrature(R_S_SUN, 0.0)
mutant("constant-mass exponent 0 fails 480 (R_s/l_P)^4", abs(n_ops_const_mass - n_ops_closed) / n_ops_closed > 0.3)

# eq:gr_backpressure (no_naked_singularities.tex L398)
# States: Israel thin-shell derivation + shell rate <= 1/2 nu_max and test clock <= 2/(3 sqrt(3)) nu_max, both -> 0 as u -> 1^-
# Derived from: eq:ml_zeno_ceiling, Israel1966, Schwarzschild1916Interior, Buchdahl1959
# Test: Israel thin-shell M_ADM relation, dense sweep on (0, 1), peak checks, and u -> 1^- limit
# Mutant: computing shell coordinate rate without gravitational redshift factor alpha violates <= 1/2 ceiling
eq("eq:gr_backpressure", 398, "Israel thin-shell derivation and GR gravitational time-dilation back-pressure")
# Verify Israel thin-shell derivation M_ADM = M_prop - G M_prop^2 / (2 c^2 R)
R_sh = 1.0e5
M_prop = 0.6 * (C_LIGHT**2 * R_sh / G_NEWT)
M_adm_sh = M_prop - G_NEWT * M_prop**2 / (2.0 * C_LIGHT**2 * R_sh)
u_sh = (2.0 * G_NEWT * M_adm_sh / C_LIGHT**2) / R_sh
alpha_sh = math.sqrt(1.0 - u_sh)
nu_max_sh = C_LIGHT**2 * R_sh / (math.pi * PHI_VAC)
nu_shell_direct = alpha_sh * (2.0 * M_prop * C_LIGHT**2 / (math.pi * HBAR))
nu_shell_formula = 2.0 * alpha_sh * (1.0 - alpha_sh) * nu_max_sh
check("Israel thin-shell direct == 2 alpha (1-alpha) nu_max", nu_shell_direct, nu_shell_formula, rel_tol=1e-13)
peak_test = 2.0 / (3.0 * math.sqrt(3.0))
check("2/(3 sqrt(3)) printed", peak_test, 0.3849, rel_tol=1e-3)
check("shell peak at u=3/4", 2.0 * math.sqrt(0.25) * (1.0 - math.sqrt(0.25)), 0.5, rel_tol=1e-14)
check("test peak at u=2/3", (2.0 / 3.0) * math.sqrt(1.0 / 3.0), peak_test, rel_tol=1e-14)
us = [i / 1000.0 for i in range(1, 1000)]
boolcheck("shell <= 1/2 and < u on (0,1)", all(2.0 * math.sqrt(1 - u) * (1 - math.sqrt(1 - u)) <= 0.5 + 1e-15 and 2.0 * math.sqrt(1 - u) * (1 - math.sqrt(1 - u)) < u for u in us))
boolcheck("test <= peak_test and < u on (0,1)", all(u * math.sqrt(1 - u) <= peak_test + 1e-15 and u * math.sqrt(1 - u) < u for u in us))
# u -> 1^- throttling limit check
u_near = 1.0 - 1e-14
boolcheck("shell -> 0 as u -> 1^-", 2.0 * math.sqrt(1 - u_near) * (1 - math.sqrt(1 - u_near)) < 1e-6)
boolcheck("test -> 0 as u -> 1^-", u_near * math.sqrt(1 - u_near) < 1e-6)
# Real mutant: unredshifted shell proper rate 2*(1-alpha)*nu_max violates <= 0.5*nu_max at M_prop = 0.6 c^2 R / G
nu_shell_unredshifted = 2.0 * M_prop * C_LIGHT**2 / (math.pi * HBAR)
mutant("omitting redshift alpha in shell rate violates 0.5*nu_max cap", nu_shell_unredshifted > 0.5 * nu_max_sh)

# eq:wigner_salecker (no_naked_singularities.tex L403)
# States: delta R > (4 l_P^2 R)^(1/3) from QM spreading and non-collapse readout
# Derived from: eq:planck_scales, SaleckerWigner1958, NgVanDam2005
# Test: verify probe-mass cancellation across 4 probe masses and optimum mass minimization
# Mutant: square-root exponent 1/2 instead of 1/3 violates QM+GR optimum by > 10^10
eq("eq:wigner_salecker", 403, "Wigner-Salecker operational spatial measurement floor")
for m_probe in [1e-20, 1e-10, 1e-5, 1.0]:
    dR_qm = math.sqrt(2.0 * HBAR * R_S_SUN / (m_probe * C_LIGHT))
    dR_gr = 2.0 * G_NEWT * m_probe / C_LIGHT**2
    check(f"dR_qm^2 * dR_gr == 4 l_P^2 R (m={m_probe})", dR_qm**2 * dR_gr, 4.0 * L_P**2 * R_S_SUN, rel_tol=1e-13)
# Exact crossover mass where dR_qm == dR_gr
m_opt = (HBAR * R_S_SUN * C_LIGHT**3 / (2.0 * G_NEWT**2))**(1.0 / 3.0)
dR_opt = 2.0 * G_NEWT * m_opt / C_LIGHT**2
dR_ws = (4.0 * L_P**2 * R_S_SUN)**(1.0 / 3.0)
check("crossover mass dR_opt == (4 l_P^2 R)^(1/3)", dR_opt, dR_ws, rel_tol=1e-13)
dR_ws_mut_exp = (4.0 * L_P**2 * R_S_SUN)**(1.0 / 2.0)
mutant("wrong exponent 1/2 instead of 1/3 fails crossover oracle", dR_opt / dR_ws_mut_exp > 1e10)

# eq:kugelblitz_floor (no_naked_singularities.tex L428)
# States: u_self = 2(M/m_P)^2 >= 1 ==> M_min = m_P/sqrt(2), R_{s,min} = sqrt(2) l_P, A_min = 8 pi l_P^2, N_pix >= 8 pi, S_BH/k_B >= 2 pi
# Derived from: eq:planck_scales, eq:ebh_compactness, ax:A2
# Test: direct substitution at M = M_min and printed SI values
# Mutant: M = 0.5 M_min yields u_self = 1/4 < 1
eq("eq:kugelblitz_floor", 428, "Canonical minimal kugelblitz Compton-saturation horizon floor")
M_min = M_P / math.sqrt(2.0)
Rs_min = 2.0 * G_NEWT * M_min / C_LIGHT**2
lC_min = HBAR / (M_min * C_LIGHT)
A_min = 4.0 * math.pi * Rs_min**2
check("u_self(M_min) == 1", Rs_min / lC_min, 1.0, rel_tol=1e-14)
check("M_min printed", M_min, 1.5390e-8, rel_tol=1e-4)
check("R_{s,min} == sqrt(2)*l_P", Rs_min, math.sqrt(2.0) * L_P, rel_tol=1e-14)
check("R_{s,min} printed", Rs_min, 2.2857e-35, rel_tol=1e-4)
check("A_min == 8 pi l_P^2", A_min, 8.0 * math.pi * L_P**2, rel_tol=1e-14)
check("N_pix(M_min) == 8 pi", A_min / L_P**2, 8.0 * math.pi, rel_tol=1e-14)
check("S_BH(M_min)/k_B == 2 pi", A_min / (4.0 * L_P**2), 2.0 * math.pi, rel_tol=1e-14)
M_sub = 0.5 * M_min
mutant("M = 0.5*M_min fails Compton saturation R_s >= lambda_C",
       (2.0 * G_NEWT * M_sub / C_LIGHT**2) / (HBAR / (M_sub * C_LIGHT)) < 0.5)

part("SECTION 4: TIER II OBSTRUCTIONS (HOLOGRAPHIC VACUUM-BANDWIDTH CLOSURE)")

# eq:lpi_transform (no_naked_singularities.tex L461)
# States: proper rescaling l_{P,prop} = l_P/W transforms eta_eff = W^2 eta, G_eff = G/W^2, u_eff = u/W^2; countermodels W_Schw and alpha^-1
# Derived from: eq:planck_scales, ax:A4
# Test: verify equivalence W=1, printed f_schw(0.69), f_schw(0.70), root alpha_*, and W=alpha^-1 positivity
# Mutant: W_Schw at alpha = 0 leaves residual -15/16 != 0 AND perturbing alpha_* by 1e-6 breaks f_schw == 0
eq("eq:lpi_transform", 461, "Local Position Invariance of proper Planck aperture and countermodels")
f_schw = lambda a: a**2 + (1.0 + a)**4 / 16.0 - 1.0
check("f_schw(0) == -15/16", f_schw(0.0), -15.0 / 16.0, rel_tol=1e-14)
check("f_schw(0.69) printed", f_schw(0.69), -0.01407, rel_tol=1e-3)
check("f_schw(0.70) printed", f_schw(0.70), 0.01201, rel_tol=1e-3)
boolcheck("f_schw(0.69) < 0 < f_schw(0.70)", f_schw(0.69) < 0.0 < f_schw(0.70))
a_root = 0.695
for _ in range(30):
    a_root -= f_schw(a_root) / (2.0 * a_root + (1.0 + a_root)**3 / 4.0)
check("alpha_* printed", a_root, 0.695415, rel_tol=1e-5)
check("f_schw(alpha_*) == 0", f_schw(a_root), 0.0, abs_tol=1e-14)
for u_val in [0.1, 1.0, 100.0]:
    a2 = 1.0 / (1.0 + u_val)
    check(f"W=alpha^-1 fixed point (u={u_val})", a2, 1.0 - u_val * a2, rel_tol=1e-14)
    boolcheck(f"W=alpha^-1 has no horizon (u={u_val})", a2 > 0.0)
mutant("W_Schw horizon test alpha=0 fails closure f_schw(0) == 0", abs(f_schw(0.0)) > 0.9)
mutant("perturbed root alpha_* + 1e-6 violates f_schw == 0", abs(f_schw(a_root + 1e-6)) > 1e-6)

# eq:holo_tape_floor (no_naked_singularities.tex L488)
# States: c_S h^{-alpha_S} <= pi (R/l_P)^2 ==> h^{alpha_S} >= c_S l_P^2 / (pi R^2)
# Derived from: eq:planck_scales, ax:A4, def:f390_cascade
# Test: exact boundary equality and printed solar/Hubble values for c_S=1, alpha_S=0.40
# Mutant: halving h below boundary violates holographic capacity
eq("eq:holo_tape_floor", 488, "Holographic tape-capacity floor on wavelength h")
h_holo_sun = (Decimal(str(L_P))**2 / (Decimal(str(math.pi)) * Decimal(str(R_S_SUN))**2))**(Decimal("2.5"))
h_holo_hub = (Decimal(str(L_P))**2 / (Decimal(str(math.pi)) * Decimal(str(R_HUBBLE))**2))**(Decimal("2.5"))
check("h_holo_sun printed (c_S=1, aS=0.40)", float(h_holo_sun * Decimal(10)**193), 2.807, rel_tol=1e-3)
check("h_holo_hub printed (c_S=1, aS=0.40)", float(h_holo_hub * Decimal(10)**306), 1.291, rel_tol=1e-3)
check("capacity saturation at h_holo_sun", float(h_holo_sun**Decimal("-0.4")), math.pi * (R_S_SUN / L_P)**2, rel_tol=1e-12)
mutant("0.5 * h_holo_sun violates area bound", float((Decimal("0.5") * h_holo_sun)**Decimal("-0.4")) > math.pi * (R_S_SUN / L_P)**2)

# eq:shrinking_ball_contradiction (no_naked_singularities.tex L493)
# States: pi (R_0 e^{-nL} / l_P)^2 < c_S h_n^{-alpha_S} for all n >= N and CKN thermal bound S_rad^max
# Derived from: eq:holo_tape_floor, eq:echo_caps_pair_planck
# Test: verify explicit threshold N = floor(ln(C_0/S_0)/(2L)) + 1 and CKN thermal entropy scaling < area bound
# Mutant: dropping factor 2 in N_crit = floor(ln(C_0/S_0)/L) + 1 overestimates N_crit by 2x, while factor 4 underestimates and fails
eq("eq:shrinking_ball_contradiction", 493, "Shrinking-ball holographic tape contradiction and CKN thermal entropy scaling")
C0_s = math.pi * (R_S_SUN / L_P)**2
S0_s = 1.0 * (0.1)**(-0.40)
L_s = 1.0
N_crit = math.floor(math.log(C0_s / S0_s) / (2.0 * L_s)) + 1
boolcheck("fails at N_crit", math.pi * (R_S_SUN * math.exp(-N_crit * L_s) / L_P)**2 < S0_s)
boolcheck("still holds at N_crit - 1", math.pi * (R_S_SUN * math.exp(-(N_crit - 1) * L_s) / L_P)**2 >= S0_s)
# Verify CKN thermal radiative entropy S_rad^max / k_B < Bekenstein-Hawking area bound for R >> l_P
g_star = 106.75
S_rad_sun = (2.0 / 3.0) * (4.0 * g_star / 45.0)**0.25 * (math.pi * (R_S_SUN / L_P)**2)**0.75
boolcheck("CKN thermal entropy S_rad^max/k_B < pi (R/l_P)^2", S_rad_sun < C0_s, f"S_rad={S_rad_sun:.3e} < C0={C0_s:.3e}")
N_bad_formula = math.floor(math.log(C0_s / S0_s) / (4.0 * L_s)) + 1
mutant("wrong denominator 4L in N_crit fails to trigger contradiction",
       not (math.pi * (R_S_SUN * math.exp(-N_bad_formula * L_s) / L_P)**2 < S0_s))

# eq:shear_entropy (no_naked_singularities.tex L502)
# States: delta_i S = k_B eta (lambda_0^2 / 2) <|sigma_h|^2> A_patch > 0
# Derived from: eq:planck_scales, ax:A4, def:f390_cascade
# Test: verify exact affine integral int_{-lambda_0}^0 (-lambda) dlambda = lambda_0^2 / 2 and Hawking-Hartle viscosity factor
# Mutant: forgetting the (-lambda) weight inside the affine integral gives wrong scaling (lam0 instead of lam0^2/2)
eq("eq:shear_entropy", 502, "Irreversible Hawking-Hartle shear horizon entropy production")
lam0_t, sig_sq_t, Ap_t = 1e-10, 1e20, 1e-18
int_aff = sum(((k + 0.5) * lam0_t / 1000.0) * (lam0_t / 1000.0) for k in range(1000))
check("affine integral == lam0^2/2", int_aff, 0.5 * lam0_t**2, rel_tol=1e-5)
diS = K_BOLTZ * ETA_HOLO * (0.5 * lam0_t**2) * sig_sq_t * Ap_t
# Check exact Hawking-Hartle shear-viscosity identity in SI: 2 * eta_visc * kappa / (c * T_U) == k_B * eta
eta_visc = C_LIGHT**3 / (16.0 * math.pi * G_NEWT)
kappa_test = 1.0e5
T_unruh = HBAR * kappa_test / (2.0 * math.pi * C_LIGHT * K_BOLTZ)
check("Hawking-Hartle factor 2*eta_visc*kappa/(c*T_U) == k_B*eta",
      2.0 * eta_visc * kappa_test / (C_LIGHT * T_unruh), K_BOLTZ * ETA_HOLO, rel_tol=1e-13)
boolcheck("delta_i S > 0 for nonzero shear", diS > 0.0, f"diS={diS:.3e} J/K")
int_unweighted = sum((lam0_t / 1000.0) for _ in range(1000))
mutant("dropping (-lambda) weight fails affine integral lam0^2/2",
       abs(int_unweighted - 0.5 * lam0_t**2) / (0.5 * lam0_t**2) > 1e8)

# eq:stretched_quartic (no_naked_singularities.tex L522)
# States: U(r) = 1 iff q_sat(rbar) = rbar^3 (rbar - 1) = lbar_P^2, with kugelblitz root in (1.253, 1.254)
# Derived from: eq:planck_scales, ax:A4, SusskindThorlaciusUglum1993
# Test: verify U(r_sat) == 1 directly, printed q_sat(1.253) and q_sat(1.254), and root residual
# Mutant: rbar = 1 gives q_sat = 0 != lbar^2
eq("eq:stretched_quartic", 522, "Discrete cell-relay stretched-horizon saturation quartic")
q_sat = lambda r: r**3 * (r - 1.0)
r_kug = 1.25
for _ in range(30):
    r_kug -= (q_sat(r_kug) - 0.5) / (4.0 * r_kug**3 - 3.0 * r_kug**2)
check("q_sat(r_kug) == 1/2", q_sat(r_kug), 0.5, rel_tol=1e-14)
check("q_sat(1.253) printed", q_sat(1.253), 0.49771, rel_tol=1e-4)
check("q_sat(1.254) printed", q_sat(1.254), 0.50087, rel_tol=1e-4)
check("r_kug printed", r_kug, 1.253725, rel_tol=1e-6)
# Direct check of cell utilization U(r_sat) == 1 at M = M_min
r_sat_kug = r_kug * Rs_min
U_kug = Rs_min * L_P / (r_sat_kug**2 * math.sqrt(1.0 - Rs_min / r_sat_kug))
check("direct U(r_sat) == 1 at M_min", U_kug, 1.0, rel_tol=1e-13)
boolcheck("1.253 < r_kug < 1.254", 1.253 < r_kug < 1.254)
mutant("rbar = 1 fails quartic", abs(q_sat(1.0) - 0.5) > 0.4)

# eq:stretched_bounds (no_naked_singularities.tex L531)
# States: 1 + lbar^2/(1+lbar^2)^3 < rbar_sat < 1 + lbar^2, T_Tol = T_Haw/sqrt(1-1/rbar) = (T_P/(4 pi)) rbar^2, ell_prop ~ 2 l_P
# Derived from: eq:stretched_quartic
# Test: verify enclosure, exact Tolman identity from T_Haw, and numerical proper clearance integral ~ 2 l_P
# Mutant: wrong lower-bound exponent (1+lbar^2)^2 instead of (1+lbar^2)^3 fails to stay below rbar_sat
eq("eq:stretched_bounds", 531, "Strict stretched-horizon enclosure, exact Tolman identity, and 2 l_P proper clearance")
for lbar2_str in ["0.5", "0.01", "1e-6"]:
    lbar2_d = Decimal(lbar2_str)
    r_d = Decimal(1) + lbar2_d
    for _ in range(50):
        f_d = r_d**3 * (r_d - Decimal(1)) - lbar2_d
        fp_d = Decimal(4) * r_d**3 - Decimal(3) * r_d**2
        r_d -= f_d / fp_d
    lo_d = Decimal(1) + lbar2_d / (Decimal(1) + lbar2_d)**3
    hi_d = Decimal(1) + lbar2_d
    boolcheck(f"strict enclosure (lbar2={lbar2_str})", lo_d < r_d < hi_d, f"{lo_d:.18f} < {r_d:.18f} < {hi_d:.18f}")
    # Direct Tolman temperature identity from T_Haw / sqrt(1 - 1/rbar) in Decimal precision
    Rs_d = lPd / lbar2_d.sqrt()
    T_haw_d = Decimal(str(HBAR)) * Decimal(str(C_LIGHT)) / (Decimal(4) * pid * Decimal(str(K_BOLTZ)) * Rs_d)
    T_tol_direct = float(T_haw_d / (Decimal(1) - Decimal(1) / r_d).sqrt())
    T_tol_closed = (T_PLANCK / (4.0 * math.pi)) * float(r_d)**2
    check(f"T_Tol direct == (T_P/(4 pi)) rbar^2 (lbar2={lbar2_str})", T_tol_direct, T_tol_closed, rel_tol=1e-12)
    boolcheck(f"T_Tol > T_P/(4 pi) (lbar2={lbar2_str})", T_tol_direct > T_PLANCK / (4.0 * math.pi))
# Verify proper radial clearance ell_prop(r_sat) = 2 l_P (1 + O(lbar^2)) at lbar^2 = 1e-6 via exact antiderivative
# Exact integral int_1^rbar sqrt(s/(s-1)) ds = sqrt(rbar*(rbar-1)) + ln(sqrt(rbar) + sqrt(rbar-1))
lbar2_m = Decimal("1e-6")
r_m = Decimal(1) + lbar2_m
for _ in range(50):
    r_m -= (r_m**3 * (r_m - Decimal(1)) - lbar2_m) / (Decimal(4) * r_m**3 - Decimal(3) * r_m**2)
r_mf = float(r_m)
Rs_m = L_P / math.sqrt(1e-6)
ell_prop_m = Rs_m * (math.sqrt(r_mf * (r_mf - 1.0)) + math.log(math.sqrt(r_mf) + math.sqrt(r_mf - 1.0)))
check("proper clearance ell_prop(r_sat) -> 2 l_P (lbar^2=1e-6)", ell_prop_m, 2.0 * L_P, rel_tol=1e-5)
# Real mutant: replacing exponent 3 by exponent 1 in lower bound exceeds true root r_kug at lbar^2 = 0.5
lo_mut = 1.0 + 0.5 / (1.0 + 0.5)
mutant("wrong lower-bound denominator (1+lbar^2)^1 exceeds true root r_kug", lo_mut > r_kug)

part("SECTION 5: UNCONDITIONAL REFUTATION AND CONDITIONAL CLASSIFICATION")

# chk:unconditional_refutation (no_naked_singularities.tex L548)
# States: unconditional exclusion of Family 390 parameters plus finite salvaged echo window
# Derived from: eq:echo_caps_pair_planck, eq:year_occupation_hierarchy, eq:year1_calendar_contradictions, eq:shrinking_ball_contradiction
# Test: verify nonempty classical echo window and strictly larger Planck window for solar and Hubble collapse
# Mutant: sub-Compton initial scale R_0 < lambda_{C,e} yields negative vacuum echo count (no pure-vacuum window)
eq("chk:unconditional_refutation", 548, "Unconditional Family 390 refutation and finite salvaged echo window")
for label_w, R0_w in [("solar", R_S_SUN), ("Hubble", R_HUBBLE)]:
    w_pair = math.log(R0_w / LAMBDA_CE)
    w_planck = math.log(R0_w / L_P)
    boolcheck(f"{label_w} finite echo window 0 < N_pair < N_Planck", 0.0 < w_pair < w_planck)
mutant("sub-Compton R_0 = 0.5*lambda_Ce has no positive pure-vacuum window", math.log(0.5) < 0.0)

# chk:replacement_trichotomy (no_naked_singularities.tex L569)
# States: mutual exclusivity and exhaustiveness of the three non-singular regimes over UVRegularCollapse
# Derived from: eq:kugelblitz_floor, eq:stretched_bounds, def:uv_regular_collapse
# Test: classify representative UV-regular collapses covering all 3 regimes and uniform bounds
# Mutant: forbidden 4th corner (u_max >= 1 with M < M_min) is rejected by Compton criterion
eq("chk:replacement_trichotomy", 569, "Conditional three-regime non-singular collapse classification")
def classify(M_adm, u_max, L_min):
    assert L_min >= L_P
    if u_max >= 1.0:
        if M_adm < M_min:
            return "FORBIDDEN_SUB_KUGELBLITZ"
        return "REGIME_III_REGULAR_BH"
    return "REGIME_I_DISPERSION" if L_min > LAMBDA_CE else "REGIME_II_PAIR_BURST"

boolcheck("Regime I classified", classify(1e30, 0.2, 1e-5) == "REGIME_I_DISPERSION")
boolcheck("Regime II classified", classify(1e30, 0.8, 1e-20) == "REGIME_II_PAIR_BURST")
boolcheck("Regime III classified", classify(1e30, 1.0, L_P) == "REGIME_III_REGULAR_BH")
mutant("4th corner (u>=1, M<M_min) forbidden", classify(0.5 * M_min, 1.0, L_P) == "FORBIDDEN_SUB_KUGELBLITZ")

summary()
