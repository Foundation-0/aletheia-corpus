# Build & Self-Publish `aska-physical/radiative-transfer-chandrasekhar-certs` (Exact Enclosure View-Factor Reciprocity, Radiosity Dominance, Discrete-Ordinates Flux Conservation, Diamond-Difference Negativity Obstruction & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`aska-physical/radiative-transfer-chandrasekhar-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/radiative-transfer-chandrasekhar-certs`.

## Mathematical & Radiative Physics Core (Zero-Shared-Code Exact Rational Certificates + Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and numerical obstructions for **radiative heat transfer and Chandrasekhar discrete-ordinates transport**:
1. **Exact Enclosure View-Factor Reciprocity, Summation & Radiosity Conservation Certificates:**
   - For multi-surface diffuse gray enclosures ($N = 3..8$ surfaces) with exact rational surface areas $A_i > 0$, emissivities $\varepsilon_i \in (0, 1] \cap \mathbb{Q}$ ($\rho_i = 1 - \varepsilon_i$), blackbody emissive powers $E_{b,i} \ge 0$, and view-factor matrices $F_{ij} \ge 0$:
     - Certify exact **reciprocity** $A_i F_{ij} = A_j F_{ji}$, exact **enclosure summation** $\sum_j F_{ij} = 1$, and exact **strict diagonal dominance** of the radiosity operator $M = I - \operatorname{diag}(\rho) F$ ($\min_i (M_{ii} - \sum_{j \neq i} |M_{ij}|) = \min_i \varepsilon_i > 0$!), proving unique exact rational equilibrium radiosity $J = M^{-1} (\varepsilon \odot E_b) \ge 0$!
     - Certify exact **First-Law global radiant heat-flux balance** $\sum_{i=1}^N q_i = 0$ where $q_i = A_i \frac{\varepsilon_i}{\rho_i}(E_{b,i} - J_i) = A_i \sum_j F_{ij}(J_i - J_j)$ (`0` rational residual!) and exact **isothermal equilibrium zero-flux law** ($E_{b,1} = \dots = E_{b,N} = E_0 \implies J_i = E_0 \land q_i = 0$ identically!).
     - Construct an explicit **broken-reciprocity / non-stochastic view-factor obstruction** where violating $A_i F_{ij} = A_j F_{ji}$ breaks First-Law energy balance ($\sum q_i \neq 0$) even when row sums equal 1!
2. **Exact Two-Stream / Discrete-Ordinates ($S_2, S_4$) Transport & Eddington Realizability Certificates:**
   - Using exact rational Gauss-like / symmetric quadrature nodes $\mu_m \in (0, 1) \cap \mathbb{Q}$ and weights $w_m > 0$ ($\sum w_m = 1$, symmetric pairs $\pm \mu_m$):
     - Certify exact **Eddington factor realizability bracket** $0 \le f = \frac{K}{J} \le 1$ (with exact $f = 1/3$ for isotropic $S_2$ $\mu = \pm 1/\sqrt{3}$ cleared of roots / exact $S_4$ weights reproducing $\sum w_m \mu_m^2 = 1/3$!) and exact **pure-scattering ($\omega_0 = 1$) flux conservation** $F_{i+1/2} = F_{i-1/2}$ across multi-cell slabs (`0` rational drift!).
     - Certify exact **Beer–Lambert attenuation positivity & monotonicity** in absorbing slabs!
3. **Exact Diamond-Difference Negative-Intensity Obstruction vs Step-Positive Scheme & Binary32 Radiosity Drift:**
   - Prove constructively in exact $\mathbb{Q}$ that the 2nd-order **diamond-difference (DD)** spatial discretization for optical cell width $\Delta\tau$ along direction $\mu > 0$:
     $$I_{i+1/2} = \frac{2\mu - \Delta\tau}{2\mu + \Delta\tau} I_{i-1/2} + \frac{2\Delta\tau}{2\mu + \Delta\tau} S_i$$
     produces **strictly unphysical negative intensities ($I_{i+1/2} < 0$) whenever $\Delta\tau > 2\mu$** on pure-absorber ($S_i = 0$) slabs (exact rational witness!), whereas the **step-upwind (positive) scheme** $I_{i+1/2} = \frac{\mu}{\mu + \Delta\tau} I_{i-1/2} + \frac{\Delta\tau}{\mu + \Delta\tau} S_i$ guarantees strict positivity $I_{i+1/2} > 0$ for EVERY $\Delta\tau > 0$!
   - Exhibit an explicit **binary32 / binary64 enclosure radiosity imbalance witness** at small emissivity $\varepsilon = 10^{-5}$ where float32 breaks $\sum q_i = 0$!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` integer-scaled batched discrete-ordinates transport sweeps (both diamond-difference sign-violation detector & guaranteed-positive step sweep) across multi-cell slabs (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched enclosure radiosity matrix-vector residual & net heat-flux conservation check (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/radiative-transfer-chandrasekhar-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `aska-physical/radiative-transfer-chandrasekhar-certs` (`gh repo create aska-physical/radiative-transfer-chandrasekhar-certs --public --description "Exact rational, enclosure view-factor reciprocity, discrete-ordinates flux, diamond-difference positivity obstruction, and AVX-512F certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8S_RADIATIVE_TRANSFER_CHANDRASEKHAR_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
