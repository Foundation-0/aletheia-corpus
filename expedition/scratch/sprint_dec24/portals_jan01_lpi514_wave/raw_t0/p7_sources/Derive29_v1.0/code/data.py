"""Measured numbers used here (status: December 2026) and how well the steps above are known.
PDG 2026 (quark masses, CKM fit, constants); NuFIT 7.0 (normal ordering); Planck/DESI-type value of the dark energy density.
name: (value, error of the data, kind) ; kind 'l' relative errors on the logarithm, 'a' absolute"""
import math
CKM=dict(Vus=(.22517,.00068),Vcb=(.04189,.00075),Vub=(.003763,.000086),gamma=(66.1,1.4))
NU=dict(s12=(.3038,.0055),s13=(.02237,.00056),s23=(.480,.025,.015),dm21=(7.449e-5,.070e-5),dm31=(2.506e-3,.014e-3),dCP=(211.,27.,39.))
S23_3s=(.442,.579)
RHO=(2.24,.02)      # rho_L^(1/4) in meV
MH=(125.20,.11)
# errors of the steps (theory): 1/alpha_i from unknown small splittings at M and v_R ; masses from loops at v_R ; common scale of neutrinos ; m_H from the partners' loops
TH=dict(inv=.25,mass=.005,nu=.05,mH=2.5,top=.0)
