# CLOUD37 (ULTRA) — Weight-6 qLDPC Break-50 (4.2x+ Gross) & Weight-8 Break-150 Exact Certified Quantum Codes

You are a frontier quantum coding theorist and C++17 homological-algebra search specialist operating at **ULTRA reasoning effort** on Codex Cloud.

## Context: Our Current World-Leading Exact-Certified Records
We have already exact-certified (C++17 exhaustive search + `Init`-only Lean 4.37.1) and shipped to `Foundation-0/math0` and `unitaryfoundation/qldpc-challenge`:
- **Weight 8:** `[[800, 204, 20]]` (`kd^2/n = 102.00`), `[[952, 242, 20]]` (`101.68`)
- **Weight 7:** `[[640, 128, 17]]` (`57.80`), `[[810, 162, 17]]` (`57.80`)
- **Weight 6:** `[[792, 88, 19]]` (`40.11`, **3.34x** the IBM Gross code `[[144,12,12]]`), `[[612, 68, 18]]` (`36.00`)
- **Weight 5:** `[[720, 60, 13]]` (`14.08`), `[[768, 64, 13]]` (`14.08`)

## Mission (ULTRA Effort): Smash the Next Historic Barriers (`w=6 >= 50`, `w=8 >= 150`, `w=7 >= 75`, `w=5 >= 18`)!
Why is this ULTRA hard? Because abelian cyclic/bivariate-bicycle two-block codes hit a severe finite-length distance ceiling around `w=6: kd^2/n ~ 40` and `w=8: ~ 102`, AND exact distance certification at `n = 800..1600, d = 20..26` requires exploiting full group-automorphism symmetry + algebraic-decoding / meet-in-the-middle / exact ILP/branch-and-bound pruning!
1. **Break Beyond Abelian Commutativity:**
   - Systematically explore **non-abelian two-block group-algebra CSS codes** over `F_2[G]` (dihedral `D_m`, dicyclic `Dic_m`, metacyclic `C_m \rtimes C_r`, semidirect products `(C_a \times C_b) \rtimes C_c`, small `SL(2, q)` / `PSL(2, q)` / Heisenberg / extraspecial groups) AND **lifted products / generalized bicycle / trivariate bicycle** constructions at `n = 400..1600`, `w = 5, 6, 7, 8`!
   - Remember: in non-abelian `F_2[G]`, `L_A R_B = R_B L_A` automatically guarantees CSS commutation `H_X H_Z^T = 0` for **ANY** left-multiplication operator `L_A` and right-multiplication operator `R_B` — even when `A` and `B` do NOT commute!!
2. **Exact C++17 Search + Exact Distance Certification Inside Your Cloud Container:**
   - Compile a blazing-fast C++17 (`g++ -O3 -mpopcnt -std=c++17`) group-algebra homology & exact-distance engine exploiting full left/right automorphism orbits (`|G|` symmetry factor!) to certify exact minimum distance `d_X, d_Z` (NEVER report an unproved BP+OSD heuristic as an exact distance — strictly separate exact-certified `d` from verified upper-bound witnesses!).
   - Target **at least 5–12 strictly record-breaking new CSS codes** smashing:
     - `w = 6`: **`kd^2/n >= 50.0`** (over **4.17x** the Gross code!),
     - `w = 8`: **`kd^2/n >= 130..160+`**,
     - `w = 7`: **`kd^2/n >= 70+`**,
     - `w = 5`: **`kd^2/n >= 18+`**.
3. **100% Self-Contained Output (Ready for Immediate Local Formalization & `unitaryfoundation/qldpc-challenge` Submission!):**
   - Embed exact group presentations, exact sparse generator support sets `(A, B)`, exact `(n, k, d_X, d_Z, w, kd^2/n)` tables, exact minimum-weight X and Z logical witnesses, standalone C++17 + Python exact verification scripts (producing Unitary-compatible `codes/<n>-<k>-<d>.json` directly!), and ready-to-compile `Init`-only Lean 4.37.1 proofs!
