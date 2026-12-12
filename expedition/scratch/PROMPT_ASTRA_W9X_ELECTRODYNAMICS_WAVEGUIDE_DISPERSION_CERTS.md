# Build & Self-Publish `aska-physical/electrodynamics-waveguide-dispersion-certs` (Exact Rectangular Waveguide Dispersion, $v_p v_g = c^2$ Causality Identity, Evanescent Cutoff & $\mathrm{TM}_{m0}/\mathrm{TM}_{0n}$ Vanishing Obstructions & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`aska-physical/electrodynamics-waveguide-dispersion-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/electrodynamics-waveguide-dispersion-certs`.

## Mathematical & Guided-Wave Electrodynamics Core (Zero-Shared-Code Exact Rational Certificates + Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and modal-propagation obstructions for **metallic rectangular waveguides, dispersive guided waves, and Poynting energy transport**:
1. **Exact Waveguide Dispersion, Pythagorean Rational Propagation Constants & $v_p v_g = c^2$ Causality Certificates:**
   - Normalize spatial wavenumbers by $\pi$ so every rectangular waveguide mode $(m, n) \in \mathbb{Z}_{\ge 0}^2$ in cross-section $(a, b) \in \mathbb{Q}_{>0}^2$ has exact rational squared cutoff wavenumber $k_{c,mn}^2 = (m/a)^2 + (n/b)^2 \in \mathbb{Q}_{>0}$ and exact dispersion
     $$k_z^2 = k_0^2 - k_{c,mn}^2 \qquad (k_0 = \omega / c \in \mathbb{Q}_{>0}).$$
   - Construct exact **Pythagorean propagating-mode triples** $(k_0, k_c, k_z) \in \mathbb{Q}_{>0}^3$ (so $v_p = c k_0 / k_z$ and $v_g = c k_z / k_0$ are **100% exact rationals without a single floating-point square root!**):
     - Certify exact **superluminal phase vs subluminal group velocity causality product**
       $$v_p \cdot v_g = c^2 \quad \text{with } v_p > c > v_g > 0$$
       (`0` rational residual!), proving why $v_p > c$ never transmits superluminal information!
     - Certify exact **TE and TM wave impedances** $Z_{\text{TE}} = \eta_0 \frac{k_0}{k_z} > \eta_0$ and $Z_{\text{TM}} = \eta_0 \frac{k_z}{k_0} < \eta_0$, proving exact **geometric-mean duality invariant** $Z_{\text{TE}} \cdot Z_{\text{TM}} = \eta_0^2$ (`0` residual!) and exact **Poynting power-flow positivity** ($P_z > 0$ for propagating modes)!
2. **Exact Dominant $\mathrm{TE}_{10}$ Single-Mode Bandwidth & Aspect-Ratio Optimization Certificates:**
   - For rectangular waveguides with $a > b > 0$:
     - Certify that $\mathrm{TE}_{10}$ ($m=1, n=0$) is the **unique lowest-cutoff nontrivial mode** ($k_c(\mathrm{TE}_{10}) = 1/a$), and certify the exact **second-mode cutoff** $k_c^{(2)} = \min(2/a, 1/b)$ (exact crossover at standard `2:1` waveguide ratio $a = 2b$ where $\mathrm{TE}_{20}$ and $\mathrm{TE}_{01}$ become exactly degenerate at $k_c = 2/a$, maximizing single-mode bandwidth at exact `2:1` octave ratio $f_{\max}/f_{\min} = 2$!).
     - Certify exact **mode-counting lattice-ellipse enumeration** $N(k_0) = \#\{(m, n) : (m/a)^2 + (n/b)^2 < k_0^2\}$ distinguishing TE-only axis modes ($m=0$ or $n=0$, multiplicity `1`) from interior TE+TM degenerate pairs ($m \ge 1, n \ge 1$, multiplicity `2`)!
3. **Exact Evanescent Cutoff Obstruction, $\mathrm{TM}_{m0}/\mathrm{TM}_{0n}$ Non-Existence, TEM Single-Conductor Impossibility & Binary32 Near-Cutoff Drift:**
   - **Evanescent Cutoff Obstruction:** For every frequency below cutoff ($0 < k_0 < k_{c,mn}$), prove constructively in exact $\mathbb{Q}$ that $k_z^2 = k_0^2 - k_{c,mn}^2 < 0$, forcing pure imaginary propagation constant ($k_z = i \alpha$, $\alpha^2 = k_{c,mn}^2 - k_0^2 > 0$), purely reactive wave impedance ($\operatorname{Re}(Z) = 0$), and **exact zero time-averaged Poynting power transport** ($\operatorname{Re}(S_z) = 0$)!
   - **$\mathrm{TM}_{m0}/\mathrm{TM}_{0n}$ & $\mathrm{TE}_{00}$ Non-Existence Obstruction:** Prove algebraically that setting $m=0$ or $n=0$ in $E_z(x,y) = E_0 \sin(m\pi x/a)\sin(n\pi y/b)$ forces $E_z \equiv 0$ identically everywhere (so ALL $\mathrm{TM}_{m0}$ and $\mathrm{TM}_{0n}$ modes vanish identically!), and prove the exact **hollow-conductor TEM impossibility obstruction** (in a simply connected conducting boundary with constant potential $\Phi|_{\partial\Omega} = V_0$, exact discrete 2D harmonic Dirichlet uniqueness forces $\Phi \equiv V_0 \implies \mathbf{E}_t = -\nabla_t \Phi \equiv 0$ — proving why TEM requires $\ge 2$ disjoint conductors like coax!).
   - Exhibit explicit **binary32 / binary64 near-cutoff cancellation witnesses** ($k_0 = k_c (1 + 2^{-25})$) where floating-point $k_0^2 - k_c^2$ collapses to `0` or negative (misclassifying a propagating mode as evanescent or yielding `NaN` impedance!) while exact $\mathbb{Q}$ preserves exact sign and positivity!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` integer-scaled batched waveguide mode cutoff ($k_0^2 - k_{c,mn}^2$) propagating/cutoff/evanescent classification and TE/TM multiplicity counting (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched $v_p v_g - c^2 = 0$ and $Z_{\text{TE}} Z_{\text{TM}} - \eta_0^2 = 0$ rational cross-product conservation checks (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/electrodynamics-waveguide-dispersion-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `aska-physical/electrodynamics-waveguide-dispersion-certs` (`gh repo create aska-physical/electrodynamics-waveguide-dispersion-certs --public --description "Exact rational rectangular waveguide dispersion, vp*vg=c^2 causality, evanescent cutoff and TEM obstructions, and AVX-512F certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W9X_ELECTRODYNAMICS_WAVEGUIDE_DISPERSION_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
