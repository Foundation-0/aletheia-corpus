"""Exploratory recomputation (independent, own code) of two numerical claims audited in
lukehutch/gr-qc Papers III-IV: (a) H0* from Hypothesis H1 (Paper IV, Prop. conditional_em_bridge,
eq:conditional_H0_Lambda), (b) the R_s,min = sqrt(2) l_P floor (Paper III, eq:kugelblitz_floor).
Uses CODATA 2018/2022 recommended values (G, m_e, alpha unchanged-or-near between editions).
Run: python3 -I explore_h0star_kugelblitz_recompute.py
"""
from decimal import Decimal as D, getcontext
import math, json
getcontext().prec = 40

c    = D(299792458)                    # exact
hbar = D("1.054571817e-34")            # exact (h/2pi, h exact)
G    = D("6.67430e-11");  uG  = D("0.00015e-11")
me   = D("9.1093837139e-31"); ume = D("0.0000000028e-31")   # CODATA 2022
alpha= D("7.2973525643e-3"); ua  = D("0.0000000011e-3")     # CODATA 2022
Mpc  = D("3.0856775814913673e22")      # IAU: 648000/pi au
pi   = D(str(math.pi))

def H0_kms_Mpc(k3):
    # H1: n_pol*(R/r_e)^3 = pi*(R/l_P)^2  ->  R = (pi/n_pol) r_e^3/l_P^2 ; generalised prefactor k3
    lP2 = hbar*G/c**3
    re  = alpha*hbar/(me*c)
    R   = k3*re**3/lP2
    return c/R*Mpc/1000, R

H0, R = H0_kms_Mpc(pi/2)
closed = 2*G*me**3*c/(pi*alpha**3*hbar**2)*Mpc/1000
ur = (float(uG/G)**2 + (3*float(ume/me))**2 + (3*float(ua/alpha))**2)**0.5  # uncorrelated (upper bound-ish)
out = {
  "H0_star_km_s_Mpc": float(H0), "closed_form_check": float(closed),
  "R_H_star_m": float(R), "rel_unc_uncorrelated": ur, "abs_unc_km_s_Mpc": float(H0)*ur,
}
# convention sensitivity: same H1 logic, different O(1) choices
alts = {
  "k3=pi/2 (paper: ball region / ball cells, n_pol=2, 1 nat per mode)": pi/2,
  "k3=pi (n_pol=1)": pi,
  "k3=3/8 (ball region, cube cells of side r_e, n_pol=2)": D(3)/D(8),
  "k3=pi/(2 ln2) (1 bit per mode vs S_BH in nats)": pi/2/D(str(math.log(2))),
  "k3=pi/2 but l_P -> reduced l_P (8piG)": None,
}
conv = {}
for k,v in alts.items():
    if v is None:
        lP2 = 8*pi*hbar*G/c**3; re = alpha*hbar/(me*c); Rr = (pi/2)*re**3/lP2
        conv[k] = float(c/Rr*Mpc/1000)
    else:
        conv[k] = float(H0_kms_Mpc(v)[0])
out["convention_sensitivity_km_s_Mpc"] = conv
# using alpha(M_Z)^-1 = 127.930 and using reduced Compton wavelength instead of r_e
a_mz = D(1)/D("127.930")
lP2 = hbar*G/c**3
out["alpha_MZ_variant"] = float(c/((pi/2)*(a_mz*hbar/(me*c))**3/lP2)*Mpc/1000)
out["compton_variant"]  = float(c/((pi/2)*(hbar/(me*c))**3/lP2)*Mpc/1000)

# Kugelblitz floor: reduced Compton = Schwarzschild
lP = (hbar*G/c**3).sqrt(); mP = (hbar*c/G).sqrt()
Mmin = mP/D(2).sqrt(); Rs = 2*G*Mmin/c**2
out["kugelblitz"] = {
  "lP_m": float(lP), "Mmin_kg": float(Mmin), "Rs_min_m": float(Rs), "Rs_over_lP": float(Rs/lP),
  "check_compton_eq_Rs": float((hbar/(Mmin*c))/Rs),
  # alternative O(1) criteria
  "Rs_over_lP_if_h_over_Mc_exact": 2*math.sqrt(math.pi),
  "Rs_over_lP_if_GM_over_c2_eq_reduced_compton": 1.0,
  "Rs_over_lP_reduced_planck_length(8piG)": float(D(2).sqrt()/(8*pi).sqrt()),
}

# Large-number lineage: H0* formula <=> Weinberg (1972) coincidence m^3 ~ hbar^2 H0/(G c)
H0si = c/R
mW = (hbar**2*H0si/(G*c))**(D(1)/D(3))
MeV = D("1.602176634e-13")/c**2
out["weinberg_lineage"] = {
  "weinberg_mass_MeV_at_H0star": float(mW/MeV),
  "m_e_over_alpha_MeV": float(me/alpha/MeV),
  "ratio_(m_e/alpha)/m_W_should_be_(pi/2)^(1/3)": float((me/alpha)/mW),
  "(pi/2)^(1/3)": (math.pi/2)**(1/3),
  "m_pi0_MeV_for_reference": 134.9768,
}
print(json.dumps(out, indent=2))
