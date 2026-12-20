# Verification & SOP-27 Upgrade Findings (`cloud3_lattice_riesz_geometry`)

## 1. Baseline Audit & SOP-27 Why-Peel Summary

1. **Baseline Lean 4.36.0 replay:** Extracted `NineWells` (9 theorems) and `OctahedralWells` (7 theorems) from `PART1_LEAN.md` (16 finite `decide +kernel` theorems total). Compiled cleanly with `lean -DwarningAsError=true` (0.805s) and passed `leanchecker -v` and `leanchecker --fresh`.
2. **SOP-27 peel — Planar 9-well & cubic splitting (Theorem 1):**
   - Verified the ball-contraction mechanism behind `NineWells`: on each of the 9 disjoint balls $\overline{B}(p_k, 10^{-12})$, $\nabla^2(V/2)(p_k) \succ I_2$ ($\lambda_{\min} \in \{1.5476, 2.3895\}$), $|\nabla(V/2)(p_k)| \le 5.36 \times 10^{-14} < 5 \times 10^{-13} = \rho/2$, site clearance $> 201/10000 - \rho > 1/50$, and third-derivative variation $< 36 \cdot 4 \cdot 50^5 \cdot \rho = 9/200$, giving $\nabla^2(V/2) \succ \frac{191}{200} I_2$ throughout each ball. Crucially, interior existence uses the strictly positive **outward radial derivative** $\nabla F(q)\cdot(q - p_k) > (\frac{191}{200} - \frac{1}{2})\rho^2 = \frac{91}{200}\rho^2 > 0$ on $\partial B(p_k, \rho)$ (explaining `positive_margin : 191 > 100`), rather than the tighter quadratic energy bound $\frac{191}{400} < \frac{1}{2}$.
   - Discovered exact closed-form collapses of the four-site planar cubic coefficients:
     $$P(t) = \frac{6}{(1 + t)R}, \qquad T(t) = \frac{9(1 - t)}{(1 + t)R^2}, \qquad T(t) - P(t) = \frac{3(1 - 2t)}{R^2} > 0 \qquad (0 < t < \tfrac{1}{2}),$$
     which immediately yields universal strict splitting $0 < \frac{c_1}{3c_3} = \frac{(b-1)P(t)}{(b+1)T(t)} < 1$ for every $b > 1$ ($s > 0$) and every $t \in (0, 1/2)$, replacing 200 rational sample tests with an all-parameter Pure-`Init` Lean proof (`PlanarIsotropyAndSplitting`).
   - Verified uniqueness of the root $y^* \in (\frac{b-1}{b+1}, 1)$ of $(1 - y)(1 + y)^b = 1$ via $\frac{d}{dy}\log((1 - y)(1 + y)^b) = \frac{(b-1) - (b+1)y}{1 - y^2}$.
3. **SOP-27 peel — Asymptotic two-well bound (Theorem 2):**
   - Formalised universal $C_3$ Eisenstein orbit isotropy (`c3_orbit_isotropy`: zero force, zero off-diagonal Hessian, isotropic diagonal $3(b-1)r$) and the exact cleared-denominator Möbius disc identities (`mobius_disc_identities`).
   - Verified why equal charges suffice for all $s > 1$ (force kernel $r^{-(s+1)}$ has finite 2D exterior integral $\int_R^\infty r^{-s}\,dr = R^{1-s}/(s-1)$) while $0 < s \le 1$ uses the disc Riesz equilibrium density $(1 - |z|^2)^{s/2 - 1}$.
4. **SOP-27 peel — Cross-polytope $2^d$ minima & $3k < d + 2$ onset (Theorem 3):**
   - Formalised universal all-dimension equilibrium count $2d + 2\sum_{k=2}^d 2^k \binom{d}{k} = 2(3^d - 1 - d)$ and exact Poincaré–Hopf signed Morse balance $(-1)^{d-1}\cdot 2d$.
   - Formalised universal Taylor-coefficient factorization, $k$-independence of the central threshold $2b = d$, exact interior-onset equivalence $3k < d + 2$, strict monotonicity, central-regime nonpositivity ($3k \ge d + 2, 2b \le d$), vertex-ray positivity ($k = 1, 2b > d$), Descartes at-most-one sign-change lemma, face-barycentre negativity $q(1) < 0$, and exact `(22, 77, 198)` classification across $d = 3 \dots 24$.
   - Proved **universal off-ray exclusion** (`off_ray_force_strict_mono`) and **universal tangential eigenvalue signs** (`active_tangential_eigenvalue_pos` for $\lambda_a > 0$, `inactive_tangential_eigenvalue_neg` for $\lambda_i < 0$) for all integer $b \ge 1$ via clean Pure-`Init` inductions on symmetric power sums $S_n = (q+p)^n + (q-p)^n$ and differences $D_n = (q+p)^n - (q-p)^n$.

## 2. Verification Receipts

### Lean 4.36.0 (`RieszNineWellsCrossPolytope.lean`)
- **Toolchain:** `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` (`import Init` only).
- **Compile (`-DwarningAsError=true`):** PASS (`10.386s`, 0 warnings, 0 errors).
- **Public theorem count:** **49** (`NineWells`: 9, `PlanarIsotropyAndSplitting`: 11, `OctahedralWells`: 7, `CrossPolytopeUniversal`: 22) — upgraded from 16 finite baseline checks to 49 theorems (+33 universal/classification theorems).
- **Axiom audit (`VerifyAxioms.lean`):** ALL 49 theorems strictly `⊆ [propext, Classical.choice, Quot.sound]` (17 with zero axioms); zero `sorry`, `admit`, custom axioms, `native_decide`, or `unsafe`.
- **Kernel replay:** `leanchecker -v RieszNineWellsCrossPolytope` PASS; `leanchecker --fresh RieszNineWellsCrossPolytope` PASS.
- **SHA-256 (`RieszNineWellsCrossPolytope.lean`):** `78cf445b90d134010e9ed107d82bf6c0d2576f1f7156fd57a317246528460f4c`

### Exact Python Oracle (`verify_riesz_nine_wells_cross_polytope.py`)
- **Hygiene:** Pure stdlib (`int`, `fractions.Fraction`), `0` AST `Assert` nodes, `0` float literals, `16` negative controls (10 planar + 3 planar-algebra + 3 cross-polytope).
- **3× R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** PASS, byte-identical stdout and certificate across all three modes.
- **SHA-256 (`verify_riesz_nine_wells_cross_polytope.py`):** `e79ebde2c6b434ea051905e65fd81039acdb906306c59be118f85c27b6d07fb3`
- **SHA-256 (`RIESZ_NINE_WELLS_CROSS_POLYTOPE_CERT.json`):** `a92358bb135a92a19dcd42753b3f3a71e2086ab37ea4c898027a50e3cd47df06`

### Staged Local PR (`Foundation-0/math0`, NOT pushed)
- **Path:** `/tmp/pr_math0_riesz_nine_wells_cross_polytope` (`studies/riesz-nine-wells-cross-polytope/`)
- **Branch:** `feat/riesz-nine-wells-and-cross-polytope-minima`
- **Commit:** `79ea592be3a37b0ed45c64d986f8e7528d1161fa`
- **Author/Committer:** `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (no `Co-Authored-By`, 0 forbidden leaks, `sha256sum -c SHA256SUMS` 9/9 OK).

## 3. LPI-174 Escalation Assessment

**`LPI174_ESCALATE: YES`**
- **Target 1 (Unrestricted planar optimality & beating slope $2$):** Can nested/multiscale three-way splitting of isotropic wells in $\mathbb{R}^2$ beat $M_{2,s}(N) \ge 2N - O_s(\sqrt{N})$ (or even surpass $2N - 5$ at $N = 8$ or $N = 7$ via asymmetric splitting), OR is $2N - O(\sqrt{N})$ / $2N - 5$ asymptotically/locally sharp (e.g. via a planar Euler-characteristic / Betti-number upper bound)? Notice that adding one tiny charge at each isotropic well replaces 1 minimum with 3 minima (net gain $+2$ minima per $+1$ charge — the EXACT same slope $2$ as the triangular lattice!!). Investigating whether **iterated** isotropic splitting (or higher-order $k$-fold angular splitting with $c_k \cos k\theta$ from $N$-gon rings!) can achieve net gain $> 2$ per charge ($M_{2,s}(N) \ge c N$ with $c > 2$) is a prime LPI-174 strike!
- **Target 2 (Transcendence of the 77 cross-polytope interior-onset exponents $3k < d + 2$):** Extending the Gelfond–Schneider / resultant transcendence method from regular simplices to the 77 interior-onset classes on cross-polytopes (and checking if any rational onset exists for general relative central/vertex weights).
