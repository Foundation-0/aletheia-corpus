# Door 58 — Exact-Rational Laguerre-SOS Cohn-Elkies Sphere-Packing Certificates Across Dimensions d = 2..36

## Mission & Pure-Mathematics Motivation
Euclidean sphere packing and Fourier-analytic linear programming bounds (Cohn-Elkies 2003, Cohn-Kumar 2009, Viazovska 2016/2022) are cornerstone results in harmonic analysis and the geometry of numbers. Outside the magic dimensions $d \in \{1, 2, 8, 24\}$, almost all published Cohn-Elkies upper bounds are reported as floating-point solver outputs rather than self-verifying, zero-float-trust exact rational certificates.

Using the exact **rescaled radial variable $s = 2\pi \|x\|^2$**, the generalized Laguerre-Gaussian radial eigenfunctions
$$\phi_k^{(d)}(x) = L_k^{(d/2 - 1)}(2\pi \|x\|^2) e^{-\pi \|x\|^2}$$
are **exact eigenfunctions of the $d$-dimensional Euclidean Fourier transform** with eigenvalue $(-1)^k$:
$$\widehat{\phi_k^{(d)}}(t) = (-1)^k L_k^{(d/2 - 1)}(2\pi \|t\|^2) e^{-\pi \|t\|^2}.$$
Therefore, for ANY rational polynomial $P(s) = \sum_{k=0}^N c_k L_k^{(d/2 - 1)}(s) \in \mathbb{Q}[s]$ with $f(x) = P(2\pi \|x\|^2) e^{-\pi \|x\|^2}$:
1. Its exact Fourier transform is $\hat{f}(t) = Q(2\pi \|t\|^2) e^{-\pi \|t\|^2}$ where **$Q(s) = \sum_{k=0}^N (-1)^k c_k L_k^{(d/2 - 1)}(s) \in \mathbb{Q}[s]$ is ALSO an exact rational polynomial with ZERO transcendental constants!**
2. If $P(0) = Q(0) > 0$, $Q(s) \ge 0$ for all $s \ge 0$, and $P(s) \le 0$ for all $s \ge s_0$ (for an exact rational threshold $s_0 \in \mathbb{Q}_{>0}$, corresponding to radius $r_0 = \sqrt{s_0 / (2\pi)}$), then Poisson summation unconditionally proves:
   $$\Delta(d) \le \frac{\pi^{d/2}}{\Gamma(d/2 + 1)} \left(\frac{r_0}{2}\right)^d = \frac{1}{\Gamma(d/2 + 1)} \left(\frac{s_0}{8}\right)^{d/2}.$$
   **Remarkably, for EVERY even dimension $d = 2m$, $\pi$ cancels completely and the certified density upper bound $\Delta(2m) \le \frac{1}{m!}(s_0 / 8)^m \in \mathbb{Q}$ is an EXACT RATIONAL NUMBER proved solely by polynomial identities in $\mathbb{Q}[s]$!**
3. Both non-negativity conditions admit **100% exact rational Sum-of-Squares (SOS) certificates in $\mathbb{Q}[s]$** (Markov-Lukács theorem on $[0, \infty)$ and $[s_0, \infty)$):
   - $Q(s) = \sum_i \alpha_i a_i(s)^2 + s \sum_j \beta_j b_j(s)^2$ with $\alpha_i, \beta_j \in \mathbb{Q}_{>0}$, $a_i, b_j \in \mathbb{Q}[s]$,
   - $-P(s) = \sum_i \gamma_i g_i(s)^2 + (s - s_0) \sum_j \delta_j h_j(s)^2$ with $\gamma_i, \delta_j \in \mathbb{Q}_{>0}$, $g_i, h_j \in \mathbb{Q}[s]$.
   Verifying an exact rational certificate requires ONLY polynomial multiplication and addition in $\mathbb{Q}[s]$ — **ZERO floating-point trust, ZERO numerical root-finding assumptions!**

## Concrete Goals (`Laws 1-5`)
1. **Exact-Rational Cohn-Elkies SOS Certificate Atlas across 16 Dimensions (`d = 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 20, 24, 32, 36`):**
   - Use high-precision numerical optimization (`mpmath` / `scipy` / custom interior-point or alternating-projection Laguerre LP solver in Python/C11) to find near-optimal radial polynomials $P(s)$ at high Laguerre degrees (`deg 21..55+` as supported by precision & runtime), then round to exact rationals $c_k \in \mathbb{Q}$ with a tiny rigorous slack and construct **explicit exact rational Markov-Lukács SOS decompositions** for BOTH $Q(s)$ on $[0, \infty)$ and $-P(s)$ on $[s_0, \infty)$!
   - Verify convergence to the exact magic-dimension optimal packings in $d = 2$ ($\pi / \sqrt{12}$), $d = 8$ ($\pi^4 / 384$, $E_8$), and $d = 24$ ($\pi^{12} / 12!$, Leech $\Lambda_{24}$), measuring exact certified relative excess $(\Delta_{\mathrm{cert}}(d) / \Delta_{\mathrm{best}}(d) - 1)$ across ALL 16 dimensions!
   - Compare every certified exact-rational bound transparently against both the best known packings ($A_2, D_3, D_4, D_5, E_6, E_7, E_8, \Lambda_9..\Lambda_{12}, \mathrm{BW}_{16}, \Lambda_{20}, \Lambda_{24}, \mathrm{BW}_{32}, P_{36}$) AND published numerical Cohn-Elkies LP limits (Cohn-Elkies 2003, Cohn-Kumar 2009, Afkhami-Jeddi et al. 2020).
2. **Exact-Rational Cohn-Kumar Energy / Universal-Optimality Bonus Check (Dimensions `d = 2, 8, 24`):**
   - Apply the same exact rational Laguerre-SOS machinery to certify exact rational lower bounds for Gaussian potential energy $g_\alpha(r) = e^{-\alpha \pi r^2}$ ($\alpha \in \{1/2, 1, 2\}$) of periodic point configurations in $d = 2, 8, 24$ (comparing against the $A_2, E_8, \Lambda_{24}$ theta series)!
3. **Pure-`Init` Lean `v4.37.1` Source Formalization (`CohnElkiesSOS.lean`, `uncompiled_source` — DO NOT run `lake`!):**
   - Write a clean pure-`Init` Lean `v4.37.1` source module (`import Init` only, zero Mathlib) formalizing:
     - Exact rational polynomial ring arithmetic over $\mathbb{Q}[s]$,
     - Exact Laguerre-basis Fourier involution ($\mathcal{F}^2 = \mathrm{id}$ and eigenvalue $(-1)^k$ on $L_k^{(\alpha)}$ coefficients),
     - Exact Markov-Lukács SOS soundness theorems: if $Q(s) = \sum \alpha_i a_i(s)^2 + s \sum \beta_j b_j(s)^2$ with $\alpha_i, \beta_j \ge 0$, then $Q(s) \ge 0$ for all $s \ge 0$; and if $-P(s) = \sum \gamma_i g_i(s)^2 + (s - s_0) \sum \delta_j h_j(s)^2$ with $\gamma_i, \delta_j \ge 0$, then $P(s) \le 0$ for all $s \ge s_0$,
     - Plus concrete machine-checkable kernel checks for low-degree exact rational certificates in $d = 2, 4, 8$!
   - Leave Lean compilation to a separate `--pool lean` pass later — **DO NOT invoke `lake` or `leanchecker` here!**

## Mandatory Verification & Engineering Discipline (`Laws 1-5`, `K-06`)
1. **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`):** Zero GPU usage, zero `lake`/`leanchecker` calls. Keep thread count polite (`<= 6` threads).
2. **Independent Zero-Shared-Code Exact Rational Verifier (`verify_door58_cohn_elkies_exact.py`):**
   - Reads every `certificates/d<DD>.json` and verifies using ONLY pure Python `int` and `fractions.Fraction`:
     - Exact Laguerre expansion consistency $P(s) = \sum_{k=0}^N c_k L_k^{(d/2-1)}(s)$ and $Q(s) = \sum_{k=0}^N (-1)^k c_k L_k^{(d/2-1)}(s)$ (exact rational polynomial equality!),
     - Exact positivity $P(0) = Q(0) > 0$,
     - Exact coefficient-by-coefficient polynomial equality of the Markov-Lukács SOS certificate for $Q(s)$ on $[0, \infty)$ with strictly positive rational weights $\alpha_i, \beta_j > 0$,
     - Exact coefficient-by-coefficient polynomial equality of the shifted Markov-Lukács SOS certificate for $-P(s)$ on $[s_0, \infty)$ with strictly positive rational weights $\gamma_i, \delta_j > 0$,
     - Exact rational density bound $\Delta_{\mathrm{cert}}(2m) = \frac{1}{m!}(s_0/8)^m$ (and high-precision interval-certified bound for odd $d$!).
   - **Adversarial Mutation Suite (`>= 15` planted faults):** Perturb a Laguerre coefficient by $10^{-30}$, flip a Laguerre sign, shrink $s_0$ by $10^{-12}$, negate an SOS weight, tamper an SOS polynomial coefficient -> ALL MUST BE REJECTED!
   - **R4 3-Mode Parity:** `-I -B`, `-I -O -B`, `-I -B -W error` (zero bare `assert`s!) -> byte-identical stdout saved to `R4.txt`!
3. **Honest Law-4 Accounting (`N0`/`N1`):** Clearly separate `N0` (Cohn-Elkies theorem, known numerical LP limits, known lattice packings) from `N1` (new zero-float-trust exact rational Laguerre-SOS certificate atlas across 16 dimensions, exact rational Gaussian-energy bounds, and pure-`Init` Lean SOS soundness source).

## Required Deliverables in Working Directory
1. `certificates/d<DD>.json` for all 16 dimensions (`d = 2..12, 16, 20, 24, 32, 36`) + `certificates/energy_*.json`.
2. `verify_door58_cohn_elkies_exact.py` + `R4.txt` (`3/3` byte-identical, `>= 15` adversarial mutations rejected).
3. `results/sphere_packing_atlas.csv` + `results/gaussian_energy_bounds.csv`.
4. `CohnElkiesSOS.lean` + `lakefile.toml` + `lean-toolchain` (`uncompiled_source`).
5. `SHA256SUMS` (`sha256sum -c SHA256SUMS` `100% OK`) + `STAGING.md`.
6. `DOOR58_COHN_ELKIES_REPORT.md` — concise, rigorous scientific report with exact equations, full 16-dimension table, comparison against best known packings & numerical LP limits, and honest Law-4 tags.
