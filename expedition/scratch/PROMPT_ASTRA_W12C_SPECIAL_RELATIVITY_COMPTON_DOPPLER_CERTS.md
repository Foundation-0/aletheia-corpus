# Build & Self-Publish `aska-physical/special-relativity-compton-doppler-certs` (Exact 4-Momentum Conservation, Compton Wavelength Shift, Relativistic Doppler & Aberration, Threshold Energy Obstructions & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`aska-physical/special-relativity-compton-doppler-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/special-relativity-compton-doppler-certs`.

## Mathematical & Relativistic-Kinematics Core (Zero-Shared-Code Exact Rational/Integer Certificates + Obstructions)
Establish exact `int` / `fractions.Fraction` Minkowski-algebra certificates and kinematic obstructions for **Special-Relativistic 4-Momentum Kinematics, Compton Scattering, Relativistic Doppler/Aberration, and Particle-Creation Thresholds**:
1. **Exact Rational Lorentz Boosts (Pythagorean $\beta, \gamma$), Relativistic Velocity Addition & Exact Rapidity Additivity:**
   - Parametrize exact rational Lorentz boosts via rational rapidity generator $t = \tanh(\phi/2) \in (-1, 1) \cap \mathbb{Q}$ (so $\beta = \frac{2t}{1+t^2}$, $\gamma = \frac{1+t^2}{1-t^2}$, $\gamma\beta = \frac{2t}{1-t^2}$, and exact Doppler factor $D = \sqrt{\frac{1+\beta}{1-\beta}} = \frac{1+t}{1-t} \in \mathbb{Q}_{>0}$ — **ZERO square roots!!**):
     - Certify **exact Minkowski invariance** $\gamma^2 - (\gamma\beta)^2 = 1$ and $E'^2 - \|p'\|^2 c^2 = E^2 - \|p\|^2 c^2 = m^2 c^4$ (`0` rational residual!) across all exact rational 4-vectors!
     - Certify **exact relativistic velocity addition & subluminal closure**: for ANY $\beta_1, \beta_2 \in (-1, 1) \cap \mathbb{Q}$, $\beta_{12} = \frac{\beta_1 + \beta_2}{1 + \beta_1 \beta_2}$ satisfies $1 - \beta_{12}^2 = \frac{(1 - \beta_1^2)(1 - \beta_2^2)}{(1 + \beta_1 \beta_2)^2} > 0 \implies |\beta_{12}| < 1$ strictly, AND exact Doppler multiplicativity $D(\beta_{12}) = D(\beta_1) D(\beta_2)$ (`0` rational residual!).
     - Certify **exact relativistic aberration & headlight beaming** for photons at exact rational Pythagorean angle $(\cos\theta, \sin\theta) = \left(\frac{1-u^2}{1+u^2}, \frac{2u}{1+u^2}\right)$:
       $$\cos\theta' = \frac{\cos\theta - \beta}{1 - \beta\cos\theta}, \qquad \frac{\nu'}{\nu} = \gamma(1 - \beta\cos\theta), \qquad \cos^2\theta' + \sin^2\theta' = 1!$$
       and exact **transverse Doppler redshift** at $\cos\theta' = 0$ ($\nu'/\nu = 1/\gamma < 1$, pure time-dilation shift absent in classical Doppler!).
2. **Exact Compton Scattering Shift $\Delta\lambda = \lambda_C(1 - \cos\theta)$, Mandelstam $s + t + u = 2 m^2$ & Exact Pair-Production Thresholds:**
   - For photon $k = (\omega, \omega, 0, 0)$ scattering off rest electron $p = (m, 0, 0, 0)$ at exact rational angle $\cos\theta = \frac{1-u^2}{1+u^2} \in [-1, 1] \cap \mathbb{Q}$:
     - Certify from exact 4-momentum conservation $(k + p - k')^2 = m^2$ that the scattered photon energy is:
       $$\omega' = \frac{\omega}{1 + \frac{\omega}{m}(1 - \cos\theta)} \quad \Longleftrightarrow \quad \frac{1}{\omega'} - \frac{1}{\omega} = \frac{1 - \cos\theta}{m}$$
       (`0` rational residual for ALL $\omega, m, \cos\theta$, exact recoil kinetic energy $T_e = \omega - \omega'$, exact forward limit $\theta = 0 \implies \omega' = \omega, T_e = 0$, and exact **Compton edge** maximum recoil at $\theta = \pi$ ($\cos\theta = -1$): $T_{e,\max} = \frac{2 \omega^2}{m + 2\omega} < \omega$ — a photon can NEVER transfer 100% of its energy to a free electron!!).
     - Certify exact **Mandelstam sum identity** $s + t + u = 2 m^2$ (`0` rational residual across all exact rational scattering events!).
     - Certify exact **fixed-target vs collider threshold theorems**:
       - Electron–positron pair production by photon on target of mass $M$ ($\gamma + M \to M + e^+ + e^-$): exact lab threshold $\omega_{\mathrm{th}} = 2 m_e \left(1 + \frac{m_e}{M}\right)$ (`4 m_e` for an electron target $M = m_e$, approaching $2 m_e$ as $M \to \infty$!).
       - Antiproton fixed-target creation ($p + p \to p + p + p + \bar{p}$): exact lab total energy $E_{\mathrm{th}} = 7 m_p$ (kinetic energy $6 m_p$, vs only $2 m_p$ total kinetic energy per beam in a symmetric collider — exact $s = 16 m_p^2$ invariant!).
3. **Exact Single-Photon Free-Electron Absorption/Pair-Production Impossibility Obstruction, Tachyonic Causality Violation & Binary32 Ultrarelativistic $E - p$ Cancellation Witness:**
   - **Vacuum Single-Photon Absorption & Pair-Production Impossibility ($\gamma + e \not\to e$, $\gamma \not\to e^+ + e^-$):** Prove constructively via exact Minkowski square $(k + p)^2 = m^2 + 2 k \cdot p = m^2 + 2 \omega m > m^2$ (for any $\omega > 0, m > 0$) and $(p_+ + p_-)^2 \ge 4 m_e^2 > 0 = k^2$ that a free electron CANNOT absorb or emit a single real photon AND a single real photon CANNOT decay into $e^+ e^-$ in vacuum without a recoil nucleus/field!
   - **Classical Galilean Superluminal Failure Obstruction:** Show that classical velocity addition $\beta_1 + \beta_2 = 3/4 + 3/4 = 3/2 > 1$ breaks causality while exact Einstein addition yields $\frac{3/2}{1 + 9/16} = \frac{24}{25} < 1$ (`1 - (24/25)^2 = (7/25)^2 > 0`!).
   - **Binary32 Ultrarelativistic Dispersion Cancellation Witness:** At $\gamma = 10^4$ (`E = \sqrt{p^2 + m^2}`), computing $E - p$ naively in `binary32` collapses to exact `0.0` (`100%` relative error!), whereas the algebraically equivalent rationalized form $\frac{m^2}{E + p}$ and exact rational arithmetic stay accurate!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact integer/cross-multiplied batched Lorentz 4-vector invariance $E'^2 - p'^2 = E^2 - p^2$, Einstein velocity subluminal closure, and Doppler multiplicativity $D(\beta_{12}) = D(\beta_1) D(\beta_2)$ (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched Compton shift $(1/\omega' - 1/\omega) m == 1 - \cos\theta$ and Mandelstam $s + t + u == 2 m^2$ certification (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/special-relativity-compton-doppler-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `aska-physical/special-relativity-compton-doppler-certs` (`gh repo create aska-physical/special-relativity-compton-doppler-certs --public --description "Exact rational Lorentz boosts, Compton shift, Mandelstam invariants, relativistic Doppler and aberration, vacuum absorption and pair-production impossibility obstructions, and AVX-512F engine"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W12C_SPECIAL_RELATIVITY_COMPTON_DOPPLER_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
