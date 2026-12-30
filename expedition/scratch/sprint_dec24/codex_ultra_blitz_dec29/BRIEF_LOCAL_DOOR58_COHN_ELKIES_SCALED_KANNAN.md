# Door 58 — Exact-Rational Cohn-Elkies Sphere-Packing Certificates (d = 2..36), Sharpness Analysis, & Scaled-Kannan Lattice Enumeration Bounds

## Mission & Civilizational Payoff
Euclidean sphere packing and shortest-vector lattice geometry sit at the foundation of post-quantum lattice cryptography (`ML-KEM`, `ML-DSA`, BKZ/HKZ enumeration), high-dimensional error-correcting codes, and condensed-matter / harmonic analysis (Viazovska 2016/2022). Yet outside the magic dimensions $d \in \{1, 2, 8, 24\}$, Cohn-Elkies linear-programming upper bounds are almost universally reported as **unverified floating-point outputs**, and their connection to **Scaled-Kannan lattice enumeration bounds** (`https://math.hawaii.edu/~bjoern/scaled-kannan.pdf`) and exact Laguerre-polynomial Sturm-verified sign certificates remains scattered or uncertified.

Your mission (`SOP-28` Tangential Aperture — Pure Harmonic Analysis, Geometry of Numbers & Lattice Cryptography):
1. **Build an Exact-Rational, Self-Verifying Cohn-Elkies Sphere-Packing Certificate Atlas across dimensions $d \in \{2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 20, 24, 32, 36\}$** where EVERY upper bound $\Delta(d) \le \Delta_{\mathrm{cert}}(d)$ is backed by an **explicit exact rational polynomial** $p(u) \in \mathbb{Q}[u]$ defining the radial Schwartz function
   $$f(x) = p(\|x\|^2) e^{-\pi \|x\|^2}$$
   whose Fourier transform $\hat{f}(t) = q(\|t\|^2) e^{-\pi \|t\|^2}$ has exact rational polynomial $q(v) \in \mathbb{Q}[v]$ (computed via exact Laguerre polynomial orthogonality in $\mathbb{Q}$!), together with **100% EXACT algebraic sign-change proofs (Sturm sequences / Descartes / exact rational SOS decomposition $q(v) = \sum c_i a_i(v)^2 + v \sum d_j b_j(v)^2$ and $-p(u) = \sum e_i g_i(u)^2 + (u - r_0^2) \sum h_j k_j(u)^2$!)** proving rigorously with ZERO floating-point trust:
   - $f(0) = \hat{f}(0) > 0$,
   - $f(x) \le 0$ for ALL $\|x\| \ge r_0$ (exact algebraic root isolation / SOS on $[r_0^2, \infty)$!),
   - $\hat{f}(t) \ge 0$ for ALL $t \in \mathbb{R}^d$ (exact SOS on $[0, \infty)$!),
   hence proving unconditionally via Poisson summation:
   $$\Delta(d) \le \frac{\pi^{d/2}}{\Gamma(d/2 + 1)} \left(\frac{r_0}{2}\right)^d \quad\text{and Hermite constant}\quad \gamma_d \le r_0^2.$$
2. **Push the Degree & Precision Frontier to Test for Tighter Rigorous Bounds (`N1` Hunt!):**
   - Use high-precision (`mpmath` / `arb`-style or C11+MPFR / Python `decimal` / `scipy` warm-start -> exact rational projection + exact rational SOS rounding!) to push radial Laguerre degrees high enough (`deg 25..65+` depending on $d$) to:
     - Certify the exact sharp magic-dimension bounds in $d = 2, 8, 24$ (verifying how rapidly exact rational Laguerre-Gaussian polynomials converge to $\Delta_8 = \pi^4/384$ and $\Delta_{24} = \pi^{12}/12!$, plus exact modular-form comparison!),
     - Certify **rigorous, zero-float-trust exact-rational upper bounds** across ALL $d \in \{3..12, 16, 20, 32, 36\}$ matching or strictly sharpening published verified rigorous upper bounds (compare honestly against Cohn-Elkies 2003, Cohn-Kumar 2009, Afkhami-Jeddi-Cohn-Hartman-Tajdini 2020, and known exact lattice packings $A_2, D_3, D_4, D_5, E_6, E_7, E_8, \Lambda_9..\Lambda_{12}, \mathrm{BW}_{16}, \Lambda_{20}, \Lambda_{24}, \mathrm{BW}_{32}, P_{36}$!).
   - **Exact Rational Dual Packing vs. Scaled-Kannan Lattice Enumeration (`scaled-kannan.pdf`):**
     - Fetch/read or analyze the exact mathematical content of Bjoern's `scaled-kannan.pdf` (check local cache in `$HOME/Projects/expedition/scratch/sprint_dec24/` first; fetch public PDF if missing) and prove exact-rational connections between certified Hermite-constant upper bounds $\gamma_d \le r_0^2$, Mordell's inequality $\gamma_n \le \gamma_k^{(n-1)/(k-1)}$, and Scaled-Kannan enumeration tree-size bounds for SVP / lattice reduction in cryptographically relevant block sizes ($\beta = 2..36$ and extrapolated $\beta = 50..400$ via Mordell/Rankin)!
   - **Pure-`Init` Lean `v4.37.1` Source Certificate (`CohnElkiesSignCert.lean`, `uncompiled_source` — DO NOT run `lake`!):**
     - Write a clean pure-`Init` Lean `v4.37.1` module formalizing the exact rational Laguerre Fourier eigenfunction identity ($\widehat{L_k^{(\alpha)}(2\pi \|x\|^2) e^{-\pi \|x\|^2}} = (-1)^k L_k^{(\alpha)}(2\pi \|t\|^2) e^{-\pi \|t\|^2}$ in polynomial ring coefficients!), the exact SOS non-negativity soundness theorem ($\sum c_i a_i(u)^2 + (u - r_0^2)\sum d_j b_j(u)^2 \ge 0$ for all $u \ge r_0^2$), and exact Mordell/Hermite scaling inequalities. (Leave compilation to a dedicated `--pool lean` pass later — DO NOT run `lake` here!)

## Mandatory Verification Discipline (`Laws 1-5`, `K-06`)
1. **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`):** Zero GPU usage, zero `lake`/`leanchecker` execution. Keep thread count polite (`<= 6` threads).
2. **ZERO-SHARED-CODE EXACT VERIFIER (`verify_door58_cohn_elkies_exact.py`):**
   - Independently verifies EVERY single dimension's exact rational polynomial certificate `certificates/d<DD>.json` using ONLY exact Python `int` and `fractions.Fraction`:
     - Exact polynomial identity $q(v) = \mathcal{F}_{\mathrm{Laguerre}}[p](v)$ (exact Laguerre basis transformation in $\mathbb{Q}$, zero float!),
     - Exact SOS identity check $q(v) = \sum c_i a_i(v)^2 + v \sum d_j b_j(v)^2$ with exact $c_i, d_j \in \mathbb{Q}_{>0}$ (verified coefficient-by-coefficient in $\mathbb{Q}[v]$!),
     - Exact shifted-SOS identity check $-p(u) = \sum e_i g_i(u)^2 + (u - r_0^2) \sum h_j k_j(u)^2$ with exact $e_i, h_j \in \mathbb{Q}_{>0}$ (verified coefficient-by-coefficient in $\mathbb{Q}[u]$!),
     - Exact positivity $p(0) = q(0) > 0$,
     - Exact rational Hermite bound $\gamma_d \le r_0^2$ and exact symbolic/interval-certified $\Delta(d)$ comparison against best known packings!
   - **Adversarial Mutation Suite (`>= 15` planted faults):** Perturbing a single coefficient by $10^{-30}$, shrinking $r_0^2$ by $10^{-12}$, introducing a negative SOS weight, breaking $p(0) = q(0)$, breaking Laguerre parity -> ALL MUST BE REJECTED!
   - **R4 3-Mode Parity:** `-I -B`, `-I -O -B`, `-I -B -W error` (zero bare `assert`s) -> byte-identical stdout saved to `R4.txt`!
3. **Honest Law-4 Accounting (`N0` vs `N1`):**
   - Explicitly distinguish `N0` (known numerical Cohn-Elkies bounds & known classical Scaled-Kannan theorem) from `N1` (new machine-checkable exact-rational SOS certificates, any strictly tightened certified rational upper bounds, exact Mordell/Scaled-Kannan enumeration constant sharpenings, and pure-`Init` Lean SOS soundness formalization).

## Required Deliverables in Working Directory
1. `certificates/d<DD>.json` for all target dimensions ($d \in \{2..12, 16, 20, 24, 32, 36\}$) containing exact rational $(p, q, r_0^2, \text{SOS witnesses})$.
2. `verify_door58_cohn_elkies_exact.py` + `R4.txt` (`3/3` byte-identical, `>= 15` adversarial mutations rejected).
3. `results/sphere_packing_atlas.csv` + `results/scaled_kannan_bounds.csv`.
4. `CohnElkiesSignCert.lean` + `lakefile.toml` + `lean-toolchain` (pure-`Init` Lean `v4.37.1` `uncompiled_source`).
5. `SHA256SUMS` (`sha256sum -c SHA256SUMS` `100% OK`) + `STAGING.md`.
6. `DOOR58_COHN_ELKIES_KANNAN_REPORT.md` — concise, rigorous report with exact equations, full dimension table, exact gap-to-known-packing ratios, Scaled-Kannan enumeration constants, and honest `N0`/`N1` accounting.
