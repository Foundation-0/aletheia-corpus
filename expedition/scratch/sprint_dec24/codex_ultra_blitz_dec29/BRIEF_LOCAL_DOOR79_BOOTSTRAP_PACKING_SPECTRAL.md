# Frontier Ultra Blitz — Exact Zero-Float 2D CFT Modular Bootstrap (Δ_1(c)), Cohn–Elkies Sphere Packing LP (d = 4..36), & Hyperbolic Surface Spectral Gap λ_1(X) Bootstrap + Pure-Init Lean 4.37.1

You are an elite mathematical physicist, harmonic analyst, semidefinite/linear programming theorist, and Lean 4 formalization engineer. You have full local compute (`CPU`, `Python`, `C/C++/gcc/g++`, `Lean 4.37.1` at `lean` / `lake` / `$HOME/.local/bin/leanchecker`, network read access to arXiv/published tables).

## Workspace & Hard Resource Guardrails
- Write all code, certificates, logs, verifiers, Lean files, and the final report inside:
  `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door79_bootstrap_packing_spectral/`
- **STRICT HOST RESOURCE SAFETY (DO NOT OOM THE MACHINE):**
  - Keep peak RSS strictly `<= 2.5 GiB` at all times! Limit parallelism to `<= 2` CPU threads (`OMP_NUM_THREADS=2`, `OPENBLAS_NUM_THREADS=2`).
  - Do NOT use the GPU (`CUDA_VISIBLE_DEVICES=""`).

## Mission: Exact Zero-Float Rational Functional Certificates Across Three Unifying Positivity Frontiers
Notice the shared bare operator across three crown-jewel problems of physics and geometry: constructing an explicit **rational linear/SOS positivity functional** whose transformed dual satisfies sign conditions on a half-line / discrete spectrum, turning floating-point numerical bounds into **100% rigorous, zero-float rational theorems**:

1. **2D CFT / $\mathrm{AdS}_3$ Pure Quantum Gravity Modular Bootstrap ($\Delta_1(c)$):**
   - Consider the spinless modular-invariant partition function $Z(\beta) = \sum_{\Delta \ge 0} d_\Delta \, e^{-\beta (\Delta - c/12)} = Z(4\pi^2 / \beta)$ (for Virasoro/reduced Virasoro or $U(1)^c$ current-algebra characters $\tilde{Z}(\beta) = \beta^{c/2} |\eta(i\beta/2\pi)|^{2c} Z(\beta)$).
   - Construct **exact rational differential/Laguerre linear functionals** $\omega = \sum_{k=0}^N \alpha_k ( \beta \partial_\beta )^{2k+1}|_{\beta = 2\pi}$ with $\alpha_k \in \mathbb{Q}$ certifying **rigorous zero-float upper bounds on the lightest non-vacuum primary scaling dimension $\Delta_1(c)$** across central charges $c \in \{1, 2, 4, 8, 12, 16, 24, 32, 48, 100\}$ (both $U(1)^c$ modular bootstrap AND full Virasoro spinless modular bootstrap!).
   - Compare directly against published benchmarks (Hellerman `0902.2790`, Friedan–Keller `1307.6562`, Collier–Lin–Yin `1608.06241`, Afkhami-Jeddi–Hartman–Tajdini `1903.06272`, Hartman–Mazáč–Rastelli `1905.01319`)! Push derivative order high enough in exact rational arithmetic (using exact Sturm / Budan–Fourier / rational SOS positivity verification on $\Delta \ge \Delta^*$, ZERO float root-finding!) to achieve **strict exact rational certification** (and strict `N1` finite-$c$ or finite-derivative improvements wherever reachable, plus sharp **OBSTRUCTION** lower bounds for fixed derivative order $N$!).

2. **Exact Zero-Float Cohn–Elkies Sphere Packing Linear Programming Bounds ($d = 4..36$):**
   - For radial Schwartz magic functions $f(x) = P(\|x\|^2) e^{-\pi \|x\|^2}$ (Laguerre-Gaussian basis with exact rational coefficients!), the radial Fourier transform $\hat{f}(t) = Q(\|t\|^2) e^{-\pi \|t\|^2}$ is an **exact algebraic linear map on Laguerre coefficients**!
   - Construct explicit **exact rational Laguerre-Gaussian magic functions** $f \in \mathbb{Q}[r^2] e^{-\pi r^2}$ certifying rigorous zero-float upper bounds on sphere packing density $\Delta_d$ (and center density $\delta_d$) across $d \in \{4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 24, 32, 36\}$!
   - **Zero-float positivity proof:** Prove $f(r) \le 0$ for all $r \ge r_0$ AND $\hat{f}(t) \ge 0$ for all $t \ge 0$ using **exact rational polynomial SOS / Sturm-sequence / Descartes sign-change root-isolation over $\mathbb{Q}$** (`fractions.Fraction` / `int`)!
   - Specifically:
     - Certify the exact **optimal rational magic functions** at $d=8$ ($E_8$) and $d=24$ (Leech) (or sharp rational approximations converging tightly to Viazovska / Cohn–Kumar–Miller–Radchenko–Viazovska!), AND
     - Target **strict `N1` improvements or tighter exact-rational certified upper bounds** against published Cohn–Elkies tables (`Cohn–Elkies 2003`, `Cohn–Kumar 2009`, `Afkhami-Jeddi–Cohn–Hartman–Tajdini 2020`, `de Laat–Machado–Oliveira–Vallentin`) in dimensions $d \in \{4..7, 9..23, 25..36\}$ (checking whether pushing Laguerre degree higher with exact rational rounding/SOS repair beats previously published fixed-degree or uncertified floating-point Cohn–Elkies numbers!).

3. **Exact Zero-Float Hyperbolic Surface / Orbifold Laplacian Spectral Gap $\lambda_1(X)$ Bounds (Selberg Trace / Kravchuk–Mazáč–Pal Bootstrap):**
   - Apply the exact rational bootstrap framework (Selberg trace formula positivity / Kravchuk–Mazáč–Pal `arXiv:2111.12716` & Bonifacio `arXiv:2111.13215` $\mathrm{PSL}_2(\mathbb{R})$ crossing-equation SDP/LP functionals) to certify **zero-float rational upper bounds on the first nonzero Laplacian eigenvalue $\lambda_1(X)$** for:
     - Compact hyperbolic surfaces of genus $g = 2, 3, 4, 5, 6$ (including the Bolza surface $g=2$, Klein quartic $g=3$, Bring's surface $g=4$);
     - Hyperbolic orbifolds (e.g., $(2,3,7)$ Hurwitz triangle orbifold, modular surface $\mathrm{PSL}_2(\mathbb{Z}) \backslash \mathbb{H}^2$)!
   - Also check **explicit Yang–Baxter / Selberg / Huber / Cheng / Yang–Yau / Karpukhin** universal bounds and verify whether higher-order exact rational functionals tighten any published rigorous zero-float bound (honestly tagging `N1` ONLY if strictly beating the named published bound, `N0` if reproducing/certifying in exact $\mathbb{Q}$, and `OBSTRUCTION` for exact finite-order limits!).

4. **Pure-`Init` Lean 4.37.1 Formalization (`ModularBootstrapSphereCert.lean`):**
   - Write a self-contained pure-`Init` Lean 4.37.1 module `ModularBootstrapSphereCert.lean` (`0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`, compiled with `lean -j1 -M 1500 -DwarningAsError=true`) formally proving:
     - Abstract positivity-functional duality soundness (if $\omega(1) > 0$, $\omega(g_\Delta) \ge 0$ for all $\Delta \ge \Delta^*$, and $\sum d_\Delta \omega(g_\Delta) = 0$ with $d_\Delta \ge 0, d_0 > 0$, then some active state satisfies $0 < \Delta < \Delta^*$);
     - Exact Cohn–Elkies Poisson-summation inequality soundness (from abstract Poisson summation + sign hypotheses $f(0)=\hat{f}(0)>0$, $f(r)\le 0$ for $r\ge r_0$, $\hat{f}(t)\ge 0$ to $\delta \le r_0^d / 2^d$);
     - Exact Laguerre-polynomial Fourier-eigenvalue algebraic recurrence (`(-1)^n` eigenproperty on the Gaussian basis) & exact SOS nonnegativity soundness (`∑ c_i p_i(x)^2 ≥ 0` with `c_i ≥ 0`);
     - Exact Selberg-trace spectral-gap functional duality soundness!

## Verification, Honesty & Zero-Slop Discipline
1. **Independent Zero-Float Exact Python Verifier (`verify_bootstrap_packing_exact.py`) + 3x R4 Parity (`run_r4_all.py`):**
   - 100% stdlib Python (`int`, `fractions.Fraction`, `math.isqrt`, `hashlib`, `json`) — ZERO floats, ZERO bare `assert`s (raise explicit `ValueError`), ZERO external library dependencies!
   - Must independently verify EVERY saved rational polynomial, Laguerre-Fourier transform sign, exact Sturm/SOS positivity proof, modular-bootstrap gap certificate, Cohn–Elkies packing upper bound, and hyperbolic $\lambda_1$ bound directly from saved JSON certificates in `results/`.
   - Include a comprehensive **mutation-rejection suite** (perturbing rational coefficients, breaking SOS pivots, violating sign bounds, corrupting Laguerre eigenvalues, tightening bounds past witness feasibility) confirming `100%` of mutations are rejected!
   - Run full **3x R4 parity** (`-I -B`, `-I -O -B`, `-I -B -W error`) confirming byte-identical stdout SHA-256 across all 3 modes; save `R4.txt` and `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes `RC=0`.
2. **Honest Novelty Accounting (`N0` / `N1` / `N2` / `OBSTRUCTION`):**
   - Tag `N1` ONLY for strict numerical improvements over named live published literature bounds (citing exact paper/arXiv ID, table/eq number, old value, new exact rational certified value). Tag exact zero-float certification of known bounds honestly as `N0` (highlighting the zero-float formal certificate value without inflating novelty!).
   - ZERO internal IDs (`Door *`, `LPI-*`, `SOP-*`, `CS-*`, `Track S*`), host `[REDACTED_SECRET:unix_home_path]` paths, or model/CLI names in the report or code!

## Required Output Deliverable
Write a comprehensive, publication-grade final report to:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door79_bootstrap_packing_spectral/DOOR79_BOOTSTRAP_PACKING_SPECTRAL_REPORT.md`
containing complete comparator tables for (1) 2D CFT modular bootstrap $\Delta_1(c)$, (2) Cohn–Elkies sphere packing LP bounds ($d=4..36$), (3) hyperbolic Laplacian spectral gap $\lambda_1(X)$ bounds, exact `OBSTRUCTION` results, full reproduction commands, `3x R4` SHA-256 + mutation counts, and the `ModularBootstrapSphereCert.lean` theorem index & Lean 4.37.1 compile receipt.
