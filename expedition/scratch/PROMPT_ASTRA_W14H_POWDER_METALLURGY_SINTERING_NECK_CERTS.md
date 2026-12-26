# Exact Certificate & AVX-512F Verification Engine: `aska-physical/powder-metallurgy-sintering-neck-certs`

Build, verify, and publish a brand-new, self-contained **public Apache-2.0** repository for practical powder metallurgy, ceramic firing, and metal binder-jet / MIM sintering engineering:
- GitHub repo: **`aska-physical/powder-metallurgy-sintering-neck-certs`** (create publicly under `aska-physical` with `gh repo create aska-physical/powder-metallurgy-sintering-neck-certs --public --description "Exact rational certificates and AVX-512F verification kernels for Frenkel-Kuczynski sintering neck growth, non-densifying surface diffusion obstructions, trapped-gas pore limits, and isotropic shrinkage"`).
- Local workspace: `[REDACTED_SECRET:unix_home_path]/Projects/powder-metallurgy-sintering-neck-certs`

## Core Practical Powder Metallurgy & Ceramics Engineering Certificate Domains (Exact `int`/`fractions.Fraction` Oracle — ZERO Floats in Proofs!)
1. **Exact Frenkel–Kuczynski Neck-Growth Scaling Laws & Herring Particle-Size Law:**
   - Exact rationalized power-law neck growth $(x/a)^n = K_m \frac{t}{a^p}$ across the canonical sintering mechanisms:
     - **Viscous flow (Frenkel):** $n = 2, p = 1$;
     - **Evaporation–condensation:** $n = 3, p = 2$;
     - **Volume / lattice diffusion (Kuczynski):** $n = 5, p = 3$;
     - **Grain-boundary diffusion:** $n = 6, p = 4$;
     - **Surface diffusion:** $n = 7, p = 4$.
   - Exact **Herring Scaling Law Theorem**: prove that reducing powder particle radius by rational factor $\lambda = a_2 / a_1 < 1$ accelerates time to reach identical neck ratio $x/a$ by exact factor $\lambda^p$ (e.g., halving particle size speeds grain-boundary sintering by **`16×`** and lattice diffusion by **`8×`**!), and prove exact mechanism dominance crossover as $x/a$ grows!
   - Exact **Non-Densifying Surface-Diffusion Obstruction Theorem**: prove that surface diffusion and evaporation–condensation transport mass from particle surface to neck WITHOUT moving sphere centres ($\Delta L / L_0 = 0$, $\rho = \rho_0$) — growing neck strength while **strictly blocking densification** and consuming the capillary driving force needed by grain-boundary diffusion!
2. **Exact Isotropic Mass-Conservation Shrinkage & Trapped-Gas Closed-Pore Densification Ceiling:**
   - Exact **Green-to-Sintered Shrinkage Conservation**: $\frac{\rho}{\rho_0} = \left(\frac{L_0}{L}\right)^3 \iff \frac{\Delta L}{L_0} = 1 - \left(\frac{\rho_0}{\rho}\right)^{1/3}$ (evaluated at exact rational cubes $\rho_0/\rho = (p/q)^3$ so linear shrinkage is EXACT in $\mathbb{Q}$!), proving exact isotropic dimensional tolerance limits for MIM / binder-jet parts, plus explicit **Anisotropic Gravity/Friction Warping Counterexample** where directional shrinkage ratios break cubic volume conservation!
   - Exact **Closed-Pore Insoluble Trapped-Gas Ceiling (MacKenzie–Shuttleworth / Laplace Balance)**: when a closed spherical pore of initial radius $r_0$ traps insoluble gas at pressure $P_0$, isothermal compression $P_{\mathrm{gas}}(r) = P_0 (r_0 / r)^3$ balances capillary sintering stress $P_{\mathrm{cap}}(r) = 2\gamma / r$ at exact equilibrium pore radius $r_{\mathrm{eq}}^2 = \frac{P_0 r_0^3}{2\gamma}$ (exact rational squares!) — proving **100% theoretical density is algebraically IMPOSSIBLE** under insoluble gas atmosphere (requiring vacuum or soluble-gas sintering!)!
3. **Exact `binary32` High-Exponent ($n=7$) Neck-Ratio Overflow/Underflow Witness & Strict C11 + ASan/UBSan + Scalar / AVX2 / AVX-512F Engine:**
   - Demonstrate an explicit `binary32` precision failure evaluating $(x/a)^7$ and capillary-vs-gas equilibrium at sub-micron powder radii ($a = 10^{-7}\,\mathrm{m}$) where `binary32` underflows $a^4 \sim 10^{-28}$ or loses equilibrium pore sign, while exact scaled-integer / rational arithmetic stays exact!
   - Implement exact scaled-integer Herring time-ratio, mechanism crossover classification, isotropic shrinkage conservation, and trapped-gas equilibrium pore-balance certification kernels in strict C11 with Scalar (`-fno-tree-vectorize`), AVX2, and AVX-512F paths.
   - Prove **0 differing bits** across Scalar, AVX2, and AVX-512F over thousands of powder-sintering schedules, kill `100%` of injected Python and native mutations, and benchmark 7-trial CPU-time medians (`OMP_NUM_THREADS=1`).

## Mandatory Build, Audit & Publishing Hygiene
- `Makefile` with `make check` running: exact Python certificate generator + verifier in all 3 strict modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `SHA256SUMS` byte-exact regeneration check, strict C11 + ASan + UBSan build & bit-exact SIMD + mutation suite, and 7-trial benchmark.
- Clean `README.md` (natural British technical prose, **0 internal IDs**, **0 host paths**, **0 model/vendor/CLI names**, `WEIGHTS=0`, Apache-2.0 `LICENSE`).
- Push clean `main` to `aska-physical/powder-metallurgy-sintering-neck-certs`, verify in a fresh anonymous `/tmp` clone (`make check` with `OMP_NUM_THREADS=1`), remove `/tmp` clone, and pass `aletheia audit-check` cleanly (`0` bare assertions, `0` warnings, `0` `__pycache__`, `0` leaks).
- Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W14H_POWDER_METALLURGY_SINTERING_NECK_CERTS_DEC12.md` with repo URL, remote SHA, exact theorem/counterexample counts, mutation kill counts, SIMD speedups, and `audit-check` verdict.
