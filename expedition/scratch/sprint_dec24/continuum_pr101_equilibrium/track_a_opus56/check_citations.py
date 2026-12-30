#!/usr/bin/env python3
"""Read-only check that every repo theorem cited in the report exists at the cited line,
plus two exact cross-checks against the double-slit instrument.  Run: python -I -B check_citations.py <expedition root>"""
import importlib.util
import os
import sys
from fractions import Fraction as F
import sympy as sp

R = sys.argv[1]
V = "scratch/sprint_dec24/v17_equilibrium_transport_dissipation/deliverable/lean/EqTransport/"
P = "studies/physics_retrodiction_s1/PhysicsRetrodictionS1.lean"
DS = "publish/continuum/expedition-double-slit-continuum/"
CITES = [(P, 569, "def IsContraction"), (P, 573, "def HasLumpabilityDefect"), (P, 592, "p11_lumpability_commutation_telescope"),
         (P, 622, "p11_exact_lumpability_zero_error"), (P, 845, "p11_general_coarse_graining_monotonicity"),
         (P, 900, "p11_intra_block_strict_capacity_loss"),
         (V + "Markov.lean", 13, "structure IsRates"), (V + "Markov.lean", 71, "theorem kolmogorov"),
         (V + "Markov.lean", 130, "steady_balanced_iff_cycles"), (V + "Current.lean", 76, "def dissipation"),
         (V + "Current.lean", 119, "dissipation_zero_iff"), (V + "Current.lean", 319, "cycle_decomposition"),
         (V + "Entropy.lean", 118, "entropy_ge_dissipation"), (V + "Entropy.lean", 125, "entropy_gt_dissipation"),
         (V + "Entropy.lean", 204, "entropy_zero_iff"), (V + "Log.lean", 10, "def LogGe"),
         (V + "Flow.lean", 248, "no_periodic_orbit"), (V + "Examples.lean", 53, "steady_is_not_balanced"),
         (V + "Examples.lean", 121, "monotone_is_not_gradient"), (V + "Examples.lean", 135, "turn_is_not_a_flow"),
         (DS + "double_slit_continuum_observer.py", 499, "verify_classical_ensemble_bound"),
         (DS + "double_slit_continuum_observer.py", 668, "sorkin_invariant_from_probs"),
         (DS + "double_slit_continuum_observer.py", 771, "quartic_kerr_born_3slit_probs"),
         (DS + "double_slit_continuum_observer.py", 442, "deck_eraser_exact"),
         ("publish/continuum/expedition-synthesis/SYNTHESIS_REPORT.md", 89, "Cubic-Bregman Pythagoras")]
bad = 0
for f, n, s in CITES:
    with open(os.path.join(R, f), encoding="utf8") as h:
        line = h.read().splitlines()[n - 1]
    good = s in line
    bad += not good
    print("PASS" if good else "FAIL", "%s:%d %s" % (f, n, s))
spec = importlib.util.spec_from_file_location("ds", os.path.join(R, DS + "double_slit_continuum_observer.py"))
ds = importlib.util.module_from_spec(spec)
sys.modules["ds"] = ds
spec.loader.exec_module(ds)
one = ds.GaussQ(F(1), F(0))
for eta in (F(0), F(1, 100), F(1, 7)):
    i, k = ds.sorkin_invariant_from_probs(ds.quartic_kerr_born_3slit_probs([one] * 3, eta))
    good = i == 36 * eta and k == 12 * eta / (1 + eta)
    bad += not good
    print("PASS" if good else "FAIL", "repo quartic model, unit amplitudes, eta=%s: I_ABC=%s, kappa_3=%s" % (eta, i, k))
L = sp.Symbol("L")


def ring(n, sign):
    m = 2 * sp.eye(n)
    for i in range(n):
        s = sign if i == n - 1 else 1
        m[i, (i + 1) % n] -= s
        m[(i + 1) % n, i] -= s
    return m.charpoly(L).as_expr()


for n in (3, 4, 5):
    good = sp.expand(ring(2 * n, 1) - ring(n, 1) * ring(n, -1)) == 0
    bad += not good
    print("PASS" if good else "FAIL", "ring of %d: double cover = integer winding sector x half-integer winding sector" % n)
raise SystemExit(1 if bad else 0)
