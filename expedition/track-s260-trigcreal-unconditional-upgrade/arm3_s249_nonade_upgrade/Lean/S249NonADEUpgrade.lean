-- SPDX-License-Identifier: MIT
/-
S249NonADEUpgrade.lean
Root module for Track S260 / EXP-Q128 Arm 3 (Pure-Init Lean 4.36.0):
  1. S249NonADEUpgrade.NonADECoxeterGeo:
       Homogenized Z[sqrt 2] / Z[phi] norm-obstruction & exact root-shell combinatorics
       for B_n/C_n, F_4 (48 roots), and H_3 (30 roots, Law-4 pentagonal deep hole).
  2. S249NonADEUpgrade.NonADECoxeterVoronoi:
       Branch-free constructive CReal global Weyl-chamber Voronoi optimality & attainment
       for B_2, B_n (all n >= 3), F_4, and H_3.
  3. S249NonADEUpgrade.S249Upgrade:
       1-to-1 unconditional CReal upgrade of all 59 directly-upgradable theorems + 1
       partially-upgraded theorem (leech_conditional_spherical_pi_defect) from S249.
  4. S249NonADEUpgrade.NonADECoxeter:
       Unconditional CReal non-ADE Coxeter root-shell classification (I_2(m), G_2, B_n/C_n,
       F_4, H_3, H_4) and the master theorem `all_irreducible_finite_coxeter_pi_dichotomy`.
-/

import S249NonADEUpgrade.NonADECoxeterGeo
import S249NonADEUpgrade.NonADECoxeterVoronoi
import S249NonADEUpgrade.S249Upgrade
import S249NonADEUpgrade.NonADECoxeter
