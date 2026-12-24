Riesz potentials of positive charges at the vertices of a simplex: source and computational checks
====================================================================================================

Companion files of the note

  F. Cordella, "At most one local minimum for Riesz potentials of positive charges at the vertices of a
  simplex, with an application to Maxwell's three-charge problem", draft of 10 December 2026.

Status. The note is a preprint that has not been peer reviewed, and its proofs have not been checked by an
independent mathematician.  The scripts below are the computational checks described in Section 8 of the
note.  They support the statements but prove nothing.  The arguments and the checks were developed with
the assistance of Claude (Anthropic).

Contents
--------
riesz_simplex_minimum.tex        LaTeX source of the note (amsart; compile with pdflatex, two passes)
check_dual_function.py           Lemma A by finite differences; critical points and Hessian formula (4) of
                                 the dual function for n = 3, 4, 5 (mpmath, 40 digits).  Comments in Italian.
check_lemmaA_exact.py            Lemma A with exact SymPy derivatives at 50 digits: formula (8) and the moment
                                 expression of (log(-M''))''; numerical minimisation of (log(-M''))''/E[y^2],
                                 to be compared with the proved bound C(m) of (1).
check_charge_map_det.py          Formula (13) for the Jacobian determinant of the charge map (mpmath).
search_three_charges.py          Direct search for two local minima with three positive charges
                                 (1716 + 1236 configurations), via overlaps of the image of the charge map.
search_minima_simplex.py         Multi-start Newton search for critical points with n = 4 and n = 5 charges
                                 at the vertices of random simplices; counts local minima.
*.log.txt                        Output of each script as run on 10 December 2026.

Running
-------
Python 3 with numpy, scipy, mpmath and sympy.  Each script is self-contained and uses fixed random seeds:

    python check_dual_function.py        (about 0.5 min)
    python check_charge_map_det.py       (a few seconds)
    python check_lemmaA_exact.py         (about 2 min)
    python search_minima_simplex.py      (about 2.5 min)
    python search_three_charges.py       (about 5-10 min)

The logs were produced with Python 3.13, numpy 2.5.3, scipy 1.18.1, mpmath 1.3.0, sympy 1.14.0.
Numbers that depend on double-precision root finding (the two search scripts) may differ slightly on other
platforms; the 40-60 digit checks should reproduce exactly.

Summary of the logged results
-----------------------------
- Formula (8) and the moment formula for (log(-M''))'': relative discrepancy below 4e-44 (k = 2, 3, 4).
- Smallest value found of (log(-M''))''/E[y^2]: 1.001 at m = 0.001, equal to the proved bound C(m) = 1 + m.
- Hessian formula (4): relative error below 2e-12 for n = 3, 4, 5; signatures of Hess V and Hess phi agree.
- Determinant formula (13): ratio of the two sides equal to 1 within 3e-13.
- Three charges: no configuration with two minima among 1716 + 1236; 256 near-fold overlaps of the
  piecewise-linear image checked by root finding, always a single minimum.
- Four charges at the vertices of a tetrahedron: at most one local minimum in 400 configurations (up to 11
  critical points found in one configuration; counts not rigorously certified).
- Five charges in R^4: no local minimum found in 150 configurations (uninformative).

Licence: Creative Commons Attribution 4.0 International (CC BY 4.0).
