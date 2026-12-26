# Brand-New Public Repository Task: `aska-physical/electromagnetics-maxwell-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6j-electromagnetics-maxwell-certs`
(target GitHub repo: `aska-physical/electromagnetics-maxwell-certs`, license: **MIT**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **discrete Yee-FDTD Maxwell conservation laws, exact rational Lorentz-covariant field invariants, discrete Poynting energy balance, and electromagnetic waveguide/scattering bounds**:
1. **Exact-$\mathbb{Q}$ Discrete Yee-FDTD Maxwell Conservation & CFL Stability Certificates:**
   - Certify exact discrete divergence-free identity $\nabla_h \cdot (\nabla_h \times E) = 0$ on staggered Yee lattices, proving exact magnetic flux conservation $\nabla_h \cdot B^{n+1} = \nabla_h \cdot B^n = 0$ across multi-step exact rational leapfrog rollouts (`0` residual in `Fraction`!).
   - Certify exact discrete Poynting / leapfrog energy invariant $\mathcal{E}^{n+1/2} = \frac{1}{2} \|E^n\|_2^2 + \frac{1}{2} \langle H^{n-1/2}, H^{n+1/2} \rangle$ (exact rational conservation for lossless periodic/PEC Yee cavities!) and exact 1D/2D/3D **Yee CFL stability threshold** ($c \Delta t \sqrt{\sum_i \Delta x_i^{-2}} \le 1$, via exact rational Courant amplification polynomial vs explicit unstable blowup witness at $S = 1 + 1/1000$!).
2. **Exact-$\mathbb{Q}$ Rational-Rapidity Lorentz Covariance of $F_{\mu\nu}$ & Dual Field Invariants:**
   - Using exact Pythagorean Lorentz boosts $\beta = \frac{2t}{1+t^2} \in (-1, 1)$, $\gamma = \frac{1+t^2}{1-t^2} \in \mathbb{Q}_{>0}$ ($\gamma^2(1 - \beta^2) = 1$ exactly in $\mathbb{Q}$!), certify exact Lorentz transformation of the antisymmetric field tensor $F' = \Lambda F \Lambda^\top$ and exact invariance of both fundamental electromagnetic invariants:
     1. $I_1 = \|E\|_2^2 - c^2 \|B\|_2^2$ (exact across arbitrary boost sequences & rotations!),
     2. $I_2 = E \cdot B$ (exact pseudoscalar invariance!),
     3. Exact null-wave ($I_1 = I_2 = 0$), electric-like ($I_1 > 0$), and magnetic-like ($I_1 < 0$) frame-classification witnesses (including explicit frame-reduction witnesses boosting to a frame where $B' = 0$ when $I_1 > 0, I_2 = 0$, or $E' = 0$ when $I_1 < 0, I_2 = 0$!).
3. **Exact-$\mathbb{Q}$ Waveguide Cutoff, Multipole & Floating-Point Cancellation Contrasts:**
   - Certify exact rectangular PEC waveguide TE/TM cutoff frequency ordering & dispersion relation $k_z^2 = k^2 - (m\pi/a)^2 - (n\pi/b)^2$ (evanescent vs propagating modes with exact rational squared cutoffs), exact reciprocity/energy conservation in lossless 2-port scatterers ($S^* S = I$ over $\mathbb{Q}(i)$), and **floating-point failure contrasts**:
     - Ultra-relativistic boost ($\gamma \approx 10^6$ via exact rational $t = 1 - 10^{-6}$) where `binary64` completely loses $I_1 = \|E'\|^2 - \|B'\|^2$ to catastrophic cancellation while exact-$\mathbb{Q}$ recovers the exact invariant with `0` residual!
     - Borderline Yee-FDTD divergence/energy drift contrast in `binary32`/`binary64`.
4. **Bit-Exact C11/SIMD 2D TMz Yee-FDTD Stencil Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement an exact fixed-point (`int32`/`int64`) 2D TMz Yee-FDTD ($H_x, H_y, E_z$) staggered curl-update & discrete divergence checker in C11 (`-O3 -std=c11 -Wall -Wextra -Werror`) with runtime/compile-time ISA paths (`Scalar`, `AVX2`, `AVX-512F`).
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across multi-step rollouts and varied grid sizes (including non-SIMD-multiple dimensions), and benchmark speedup vs Python & scalar C11 plus peak RSS.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/SciPy required) + independent C11 verifier/kernel.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (superluminal $|\beta| \ge 1$ invalid Lorentz boost, CFL-violating unstable Yee mode, nonzero magnetic monopole $\nabla_h \cdot B \neq 0$ initial condition, non-unitary passive-violating $S$-matrix forgery).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (MIT 2026), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, Yee/CFL/Lorentz-boost/cancellation highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6J_ELECTROMAGNETICS_MAXWELL_CERTS_DEC11.md`
