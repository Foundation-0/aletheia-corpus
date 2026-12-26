You are an autonomous frontier-physics & exact-verification research engineer building a brand-new standalone public repository for `aska-physical`:

- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5q-photonics-abcd-certs`
- **Target GitHub Repo (local init only — DO NOT push, DO NOT create remote, DO NOT call `gh`):** `aska-physical/photonics-abcd-certs`
- **License:** MIT (`LICENSE` file with copyright `aska-physical Contributors`, 2026)

### Mission — Exact Photonic Transfer-Matrix (Abelès/Bragg), Paraxial ABCD Cavity Stability, Fresnel/Brewster/TIR & Stokes–Mueller Cloude-Coherency PSD Certifier
Build an exact, zero-float-verification, zero-external-dependency (`stdlib` Python `int`/`fractions.Fraction` + standalone C11 checked `__int128` verifier) certificate engine covering exact algebraic optics, stratified dielectric photonics, laser resonator stability, and polarization physics:

1. **Exact Fresnel Reflection/Transmission, Energy Conservation ($R + T = 1$), Brewster Zero & Total Internal Reflection (TIR) Certificates:**
   - Using exact Pythagorean incidence/refraction angles ($\cos\theta_i, \sin\theta_i, \cos\theta_t, \sin\theta_t \in \mathbb{Q}_{>0}$ with $\cos^2 + \sin^2 = 1$ and exact rational refractive indices $n_1, n_2 \in \mathbb{Q}_{>0}$ satisfying Snell's law $n_1 \sin\theta_i = n_2 \sin\theta_t$ identically!):
     - Certify exact rational **Fresnel amplitude coefficients** $r_s, t_s, r_p, t_p \in \mathbb{Q}$ and **exact Poynting energy conservation** $R_s + T_s = 1$ and $R_p + T_p = 1$ identically over $\mathbb{Q}$!
     - **Exact Brewster Angle Zero-Reflection Witness:** for $n_1, n_2 \in \mathbb{Q}_{>0}$ (e.g., $n_1 = 1, n_2 = 4/3$ or $n_1 = 1, n_2 = 3/2$ or $n_1 = 3, n_2 = 4$), construct exact $\tan\theta_B = n_2 / n_1$ ($\sin\theta_B = n_2/\sqrt{n_1^2+n_2^2}$, exact rational for Pythagorean $(n_1, n_2) = (3, 4)$ and $(5, 12)$!), proving **$r_p(\theta_B) = 0, R_p(\theta_B) = 0, T_p(\theta_B) = 1$** identically while $R_s(\theta_B) = \left(\frac{n_2^2 - n_1^2}{n_2^2 + n_1^2}\right)^2 > 0$!
     - **Exact TIR Critical-Angle Boundary & Phase-Shift Certificate:** for $n_1 > n_2$, certify $\sin^2\theta_i > (n_2/n_1)^2 \implies$ exact evanescent wavevector $\kappa^2 > 0$ and unimodular complex reflection $|r_s|^2 = |r_p|^2 = 1$ identically over $\mathbb{Q}[\sqrt{d}]$, plus exact razor boundary at $\sin\theta_i = n_2/n_1 \pm 10^{-7}$!

2. **Exact Abelès $2\times 2$ Stratified Dielectric Multilayer & Quarter-Wave Bragg Mirror Stopband Certificates:**
   - Represent lossless stratified dielectric layers at exact rational phase steps (quarter-wave $\phi = \pi/2$, half-wave $\phi = \pi$, and general rational-circle phase $(\cos\phi, \sin\phi) = \left(\frac{1-t^2}{1+t^2}, \frac{2t}{1+t^2}\right)$) as exact $2\times 2$ complex-rational characteristic matrices $M_j \in \mathrm{SL}(2, \mathbb{Q}[i])$ ($\det M_j = 1$ identically!):
     - Certify **exact Abelès unimodularity** $\det M_{\text{stack}} = 1$ and **exact flux conservation** $R + T = 1$ across arbitrary $N$-layer coatings (`N = 2, 4, 8, 16, 32` layers!).
     - **Exact Quarter-Wave Anti-Reflection (AR) Coating Certificate:** single layer with $n_c^2 = n_0 n_s$ (e.g., $n_0 = 1, n_c = 2, n_s = 4$, or $n_0 = 4, n_c = 6, n_s = 9$) achieves **exact $R = 0, T = 1$**!
     - **Exact Distributed Bragg Reflector (DBR) Stopband & Reflectivity Formula:** for $N$ alternating quarter-wave high/low pairs $(n_H, n_L)$, certify the exact closed-form identity:
       $$R_N = \left(\frac{n_0 n_H^{2N} - n_s n_L^{2N}}{n_0 n_H^{2N} + n_s n_L^{2N}}\right)^2$$
       and exact Floquet unit-cell trace $|\operatorname{tr} M_{\text{cell}}| = \left|\frac{n_H}{n_L} + \frac{n_L}{n_H}\right| > 2$ (strictly inside the photonic stopband whenever $n_H \ne n_L$!), certifying exponential transmission suppression $T_N \to 0$ as $N$ grows, PLUS **exact half-wave Fabry–Pérot defect resonance** (inserting a half-wave cavity inside two symmetric Bragg mirrors yields **exact $T = 1, R = 0$** sharp transmission peak right inside the stopband!).

3. **Exact Paraxial Ray-Transfer (ABCD) Optical Cavity Stability & Symplectic Resonance Certificates:**
   - Exact ray-transfer matrices $M \in \mathrm{SL}(2, \mathbb{Q})$ for free space, thin lenses, spherical mirrors, GRIN rational-phase segments, and general two-mirror / four-mirror bow-tie resonators (`g_1 = 1 - L/R_1`, `g_2 = 1 - L/R_2`):
     - Certify exact unimodularity $AD - BC = 1$ and exact **Kogelnik–Li cavity stability inequality** $0 < g_1 g_2 < 1 \iff |\operatorname{tr} M_{\text{rt}}| = |A + D| < 2$!
     - Certify **exact confocal ($g_1 = g_2 = 0$, $M^2 = -I$, period 4)**, **concentric ($g_1 = g_2 = -1$, trace `= 2` marginal stability)**, **planar Fabry–Pérot ($g_1 = g_2 = 1$, parabolic shear)**, **strictly stable resonators** (verified over `1,000` round-trips with exact rational quadratic invariant $x^\top Q x = \text{const}$!), and **strictly unstable resonators** ($g_1 g_2 > 1$ or $g_1 g_2 < 0$, $|\operatorname{tr} M| > 2$, certifying exponential ray divergence!).
     - Certify **exact rational Gaussian-beam self-consistent $q$-parameter** (`1/R`, Rayleigh range $z_R^2 = \frac{4 - (A+D)^2}{4 C^2} > 0$) and sharp instability boundary $g_1 g_2 = 1 + 10^{-7}$!

4. **Exact Polarization Algebra: Jones–Mueller Map & Cloude Physical-Realizability Coherency Matrix ($H(\mathcal{M}) \succeq 0$) Certifier:**
   - Exact $4\times 4$ real rational **Mueller matrices** $\mathcal{M} \in \mathbb{Q}^{4 \times 4}$ for ideal linear polarizers (horizontal, vertical, $\pm 45^\circ$), quarter-wave & half-wave retarders, depolarizers, and cascaded optical trains:
     - Certify **exact Jones-to-Mueller pure-matrix identity** $\operatorname{tr}(\mathcal{M}^\top \mathcal{M}) = 4 \mathcal{M}_{00}^2$ (exact purity index $P_\Delta = 1$!) for every deterministic Jones element and exact **depolarization inequality** $\operatorname{tr}(\mathcal{M}^\top \mathcal{M}) < 4 \mathcal{M}_{00}^2$ for physical depolarizers!
     - Certify the **exact Cloude Hermitian $4\times 4$ Coherency Matrix** $H(\mathcal{M}) = \frac{1}{4} \sum_{i,j=0}^3 \mathcal{M}_{ij} (\sigma_i \otimes \sigma_j^*)$ via **exact Hermitian rational LDL$^*$ factorization** (zero floats!):
       - **Physically realizable optical elements:** $H(\mathcal{M}) \succeq 0$ (all exact rational pivots $\ge 0$, exact rank `1` for pure Jones elements, rank `2..4` for physical depolarizers) AND exact Stokes-cone preservation ($\mathcal{M} s$ has $s_0'^2 \ge s_1'^2 + s_2'^2 + s_3'^2$)!
       - **Exact Non-Physical Over-Polarizing / Negative-Coherency Rejection Witnesses:** construct explicit rational `4×4` matrices that PASS naive Stokes-norm preservation on axis vectors `(1, ±1, 0, 0), (1, 0, ±1, 0), (1, 0, 0, ±1)` AND satisfy $\operatorname{tr}(\mathcal{M}^\top \mathcal{M}) \le 4 \mathcal{M}_{00}^2$, yet **FAIL Cloude coherency PSD** with an exact rational negative-eigenvalue witness $v^* H(\mathcal{M}) v < 0$ (proving the matrix is physically impossible!)!

5. **Exact `binary64` Multilayer Stability Contrast + High-Speed C11 Engine:**
   - Demonstrate an explicit 32-pair high-contrast Bragg stack where `binary64` accumulates measurable drift in $\det M = 1$ and $R + T = 1$, contrasted with exact arithmetic (`0` error identically), plus benchmark C11 `-O3` vs Python on the full verification corpus + `10,000`-point frequency/angle Bragg-and-ABCD sweep!

### Strict Engineering, Verification & Hygiene Standards
- **Zero floats anywhere in verification logic** (only in the isolated non-verifying `binary64` drift contrast demo).
- **Zero shared verification code between Python and C11:**
  - `python/` (stdlib-only, `int`, `fractions.Fraction`, `math.gcd`; **0 bare `assert`** statements anywhere in runtime or verifier code — use explicit `if not ...: raise ValueError(...)`).
  - `c/` standalone C11 (`-std=c11 -O3 -Wall -Wextra -Werror` AND `-fsanitize=address,undefined -fno-omit-frame-pointer`) with checked `__int128` arithmetic (explicit overflow guards!), verifying the exact same serialized canonical certificate corpus independently and producing **byte-for-byte identical verification digest** (`SHA-256`).
- **4-mode Python parity:** run full verification under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, and `python3 -I -O -B -W error` + both C11 builds (`-O3` and ASan/UBSan).
- **Adversarial Mutation & Boundary Audit:**
  - Dedicated mutation harness mutating both **certificate records** AND **source predicates/guards** across Python and C11, achieving **100% mutant kill rate** with `0` sanitizer errors.
- **Peak RSS `< 250 MiB`** (`OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""`).
- **Repository Hygiene & Prose Style:**
  - Initialize clean git repo on branch `main`, write clean, grounded README (natural technical prose, NO hype/marketing fluff, NO internal sprint/track/wave IDs, NO absolute `[REDACTED_SECRET:unix_home_path]` paths anywhere in tracked files, `WEIGHTS=0`, exact Law-4 novelty tag: `N0` optics/physics, `N1` engineering candidate for independent cross-language exact certification).
  - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes 100%.
  - **DO NOT** run `gh`, **DO NOT** push, **DO NOT** touch any file outside `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5q-photonics-abcd-certs` except writing the final receipt.
- **Final Receipt:** Write a compact (`<= 30` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5Q_PHOTONICS_ABCD_CERTS_DEC11.md` containing: repo path, commit SHA, manifest SHA-256, exact record/test counts, verified optics/photonics highlights, 4-mode Python + C11 byte-for-byte digest, exact mutant kill counts, C11 speedup, peak RSS, and Law-4 novelty tag.
