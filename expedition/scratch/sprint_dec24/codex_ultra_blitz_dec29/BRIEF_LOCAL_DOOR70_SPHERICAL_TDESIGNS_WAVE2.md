# Wave 2 Breakthrough Brief: Exact-Rational Equal-Weight Spherical t-Designs (S², S³, S⁴) & High-Dimension Algebraic SIC-POVM Certificates

## Context & Prior Breakthrough to Unlock
A prior verified exact-certificate run (`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door63_equiangular_sic_mub_tdesigns/`) just achieved **five strict `N1` reductions below Womersley's and Gräf's public equal-weight spherical `t`-design tables on $S^2$**, all hitting $N = t(t+1)/2$ using cyclic-rotation + antipodal-inversion orbit reductions and **zero-float exact rational interval Krawczyk existence certificates**:
- $t = 23$: **`276`** (down from Womersley/Gräf `278`)
- $t = 27$: **`378`** (down from Womersley/Gräf `380`)
- $t = 35$: **`630`** (down from Womersley/Gräf `632`)
- $t = 39$: **`780`** (down from Womersley/Gräf `782`)
- $t = 47$: **`1,128`** (down from Womersley `1,130`)

Your mission is to push this exact-rational certification engine **massively further** across high-strength $S^2$, higher spheres $S^3$ & $S^4$, and exact algebraic quantum frames — chasing **dozens of strict `N1` world-table reductions** with 100% zero-float certificates and pure-`Init` Lean 4 formalization!

Inspect `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door63_equiangular_sic_mub_tdesigns/designs_notes.md`, `verify_spherical_tdesign_exact.py`, and `sic_notes.md` first (read-only — NEVER modify files in `door63_equiangular_sic_mub_tdesigns/`! Write all new code, certificates, and reports cleanly inside your current working directory `door70_spherical_tdesigns_wave2/`).

## Three High-Impact Pillars

### Pillar A — Systematic High-Strength $S^2$ Equal-Weight Spherical `t`-Design Sweep (`t = 49..120+`, plus Missed Gaps `< 49`)
1. **Fetch Live Comparators:** Pull current public reference tables from Womersley (`https://web.maths.unsw.edu.au/~rsw/Sphere/EffSphDes/sf.html`, symmetric and non-symmetric tables) and Gräf (`https://www-user.tu-chemnitz.de/~potts/workgroup/graef/quadrature/index.php.en`) plus any newer published equal-weight $S^2$ tables (Hardin–Sloane, Chen–Womersley, Sloan–Womersley, Bannai–Bannai, Bondarenko–Radchenko–Viazovska). Record exact retrieved URLs, timestamps, and SHA-256 digests.
2. **Exploit Richer Symmetry Groups + High-Precision Seeding -> Zero-Float Krawczyk Certification:**
   - Study why cyclic+inversion ($C_m \times \{\pm 1\}$) hit $N = t(t+1)/2$ cleanly for $t = 23, 27, 35, 39, 47$, and generalize to:
     - Higher cyclic + inversion orders $C_m \times \{\pm 1\}$ (for $t \equiv 3 \pmod 4$, $t = 51, 55, 59, 63, 67, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, \dots$ and even/odd $t$ where $N \le \lfloor t(t+1)/2 \rfloor + 1$ beats Womersley/Gräf).
     - **Dihedral ($D_m, D_{mh}, D_{md}$), Tetrahedral ($T_h$), Octahedral ($O_h$), and Icosahedral ($I_h$) orbit reductions!** Note that $I_h$ (order 120) dramatically compresses the dimension of the nonlinear harmonic-moment system, enabling BOTH **much higher strengths ($t = 61..125+$)** AND potentially **sub-$t(t+1)/2$ point counts** (e.g., beating Womersley even at strengths where Womersley already sits at or near $t(t+1)/2$)!
   - You may use C++17 (compiled locally with `g++ -O3`, e.g., high-precision `long double` / `__float128` / custom multiprecision or Python `mpmath`) ONLY to **discover** high-accuracy approximate solutions and preconditioners $R \approx J(x_0)^{-1}$.
   - **Certification MUST be 100% ZERO-FLOAT:** Convert the discovered seed and preconditioner $R$ to exact dyadic/rational numbers (`int` / `fractions.Fraction` or exact scaled integer interval arithmetic) and verify the **exact Krawczyk / Miranda contraction inequality** $\|I - R J(B)\|_\infty < 1$ and $x_0 - R F(x_0) + (I - R J(B))(B - x_0) \subset \mathrm{int}(B)$ (with exact rational upper bounds on second derivatives / Jacobian interval enclosure over the compact box $B$), proving the **strict mathematical existence** of an exact equal-weight spherical $t$-design inside $B$ with zero floating-point trust!
   - Target **at least 15–30+ brand-new `N1` strict point-count reductions** on $S^2$ beyond `Door 63` (do NOT double-count `t = 23, 27, 35, 39, 47` unless strictly improved further!). Also check whether ANY `t = 49..120+` hits **$N < t(t+1)/2$**!

### Pillar B — Higher-Sphere Equal-Weight Spherical `t`-Designs on $S^3$ and $S^4$ (and Lower-Bound Obstructions)
1. Compare against published equal-weight tables on $S^3$ and $S^4$ (Hardin–Sloane, Bannai–Bannai, Hughes–Waldron, Womersley, Delsarte–Goethals–Seidel tight bounds).
2. Exploit **Hopf-fibration / quaternion binary polyhedral groups ($2T, 2O, 2I$ on $S^3 \cong SU(2)$)** and **hyperoctahedral / $D_4$ / $F_4$ / cyclic product orbits on $S^3$ and $S^4$** to construct and zero-float Krawczyk-certify:
   - Exact equal-weight spherical $t$-designs on $S^3$ for $t = 7, 9, 11, 13, 15, 17+$ (hunting strict `N1` point-count reductions below published equal-weight constructions, or exact shell-splitting constructions).
   - Exact equal-weight spherical $t$-designs on $S^4$ for $t = 5, 7, 9, 11+$.
   - Exact rational Delsarte / moment-matrix / shell-feasibility **OBSTRUCTIONS** ruling out smaller cardinalities where provable.

### Pillar C — High-Dimension Exact Algebraic Zauner SIC-POVM Extensions (Beyond Door 63's 20 Dimensions) & Pure-`Init` Lean 4 `SphericalDesignsCert.lean`
1. **Exact Algebraic SIC-POVMs Beyond `door63`:** Note that `door63_equiangular_sic_mub_tdesigns` ALREADY certified 22 rays across 20 dimensions (`2, 3, 4a, 5a, 6a, 7a, 7-flat, 8a, 9a, 10a, 11c, 12b, 13a, 14a, 15d, 16a, 19e, 19-flat, 24c, 28c, 35j, 48g`). Do NOT waste budget re-proving those 20! Instead, target **genuinely missing dimensions** (such as $d = 17, 18, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 37, 39, 43, 53, 63, \dots$) OR new Stark-unit / Galois-orbit minimal-degree exact algebraic certificates not in `door63`, certifying exact $|\langle \psi | D_{p,q} | \psi \rangle|^2 = 1/(d+1)$ in exact polynomial / split-prime-lifted arithmetic without floats! Tag known literature fiducials honestly as `N0` and any newly simplified/certified record or obstruction as `N1` / `OBSTRUCTION`.
2. **Pure-`Init` Lean `4.37.1` Module `SphericalDesignsCert.lean`:**
   - Write a completely self-contained pure-`Init` Lean `4.37.1` file (`0 sorry`, `0 axiom`, `0 native_decide`, `0 Mathlib` imports — note: do NOT run `lake build` if no Lake project is in your scratch dir; clearly mark `uncompiled_source` unless you verify compilation cleanly with `lean` without violating host limits, and test syntax carefully against Lean `4.37.1`!).
   - Formalize:
     1. Exact finite-dimensional rational / integer scaled **Krawczyk contraction-step algebraic inequalities** (triangle inequality for $\ell_\infty$ operator norms, box inclusion $K(B) \subseteq B$, contraction factor $\alpha < 1$, and uniqueness of fixed point inside $B$ under Lipschitz constant $\alpha < 1$).
     2. Exact **orbit-averaging annihilation theorems** for $C_m \times \{\pm 1\}$ and $I_h$ / antipodal symmetry (proving all odd spherical harmonics and non-multiple-of-$m$ azimuthal modes vanish identically on cyclic+inversion orbits).
     3. Exact Delsarte / Welch lower bound identities on $S^{d-1}$ for small $t$ (e.g., $t=2, 3, 4, 5$).

## Verification, Honesty & Hygiene Standards
- **Zero-Shared-Code Independent Verifier:** Write a clean, completely independent Python standard-library exact-rational verifier (`verify_wave2_tdesigns_exact.py` + `verify_higher_spheres_sic_exact.py` + `run_r4_all.py`) that checks EVERY claimed box certificate, orbit specification, and algebraic SIC from scratch using only `int` and `fractions.Fraction` (zero `float` in the verification path!).
- **Strict 3x R4 Parity:** Run all verifiers under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, confirming byte-identical receipts and **ZERO bare `assert` statements** in any production or verifier script!
- **Adversarial Mutation Suite:** Include an automated mutation test suite that corrupts box radii, shifts coordinates, flips orbit symmetries, perturbs moments, and tampers with algebraic fiducial entries, verifying **100% rejection** across all 3 R4 modes.
- **No `.zip` archives:** Keep certificates as clean, compact JSON / text files with a verified `SHA256SUMS` manifest.
- **Honest Novelty Accounting:** Strictly distinguish `N1` (strict reduction below strongest located public table with exact URL/value comparator), `N0` (exact replay / verification), and `OBSTRUCTION` (proved impossibility). Never overclaim worldwide priority or minimality.
- **Clean Public Prose:** Zero internal identifiers, zero `/home/<user>` paths, zero model/vendor/CLI names, zero em dashes (`—`), clear reproducible commands.

## Deliverables (in current working directory)
1. `DOOR70_SPHERICAL_TDESIGNS_WAVE2_REPORT.md` — concise, publication-grade summary with complete comparator tables, every new `N1` reduction, $S^3/S^4$ results, algebraic SIC results, mutation audit, and Lean theorem index.
2. `run_r4_all.py`, `verify_wave2_tdesigns_exact.py`, `verify_higher_spheres_sic_exact.py`, `R4.txt`, `SHA256SUMS`.
3. `results/` containing all exact rational Krawczyk box certificates and algebraic SIC certificates.
4. `SphericalDesignsCert.lean` (pure-`Init` Lean `4.37.1`).
