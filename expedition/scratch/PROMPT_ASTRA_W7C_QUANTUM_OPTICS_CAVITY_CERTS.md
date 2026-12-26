# Brand-New Public Repository Task: `aska-physical/quantum-optics-cavity-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w7c-quantum-optics-cavity-certs`
(target GitHub repo: `aska-physical/quantum-optics-cavity-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Quantum Optics, Cavity QED, Hong–Ou–Mandel Interference, Resonator Stability & Heisenberg-Minimum Squeezing**:

1. **Exact-$\mathbb{Q}$ Beam-Splitter Unitarity & Hong–Ou–Mandel Two-Photon Interference Certificates:**
   - Certify exact rational $SU(2)/U(2)$ beam-splitter matrices (using exact rational Pythagorean/Cayley reflectivities $r^2 + t^2 = 1$), Mach–Zehnder interferometer phase-shift transfer, and **Hong–Ou–Mandel (HOM) two-photon coalescence**: for a balanced 50:50 splitter ($r = t = 1/\sqrt{2}$, verified via exact squared amplitude over $\mathbb{Q}$ / $\mathbb{Q}[\sqrt{2}]$!), the coincidence amplitude $r^2 - t^2 \equiv 0$ identically, giving exact $P(2,0) = P(0,2) = 1/2, P(1,1) = 0$, paired with exact unbalanced-splitter visibility $V = \frac{2 r^2 t^2}{r^4 + t^4}$ and explicit distinguishability obstruction witness ($P(1,1) = 1/2$ for orthogonal polarizations!).
2. **Exact-$\mathbb{Q}$ Cavity QED Cooperativity, Jaynes–Cummings Splitting & Optical Cavity Stability Certificates:**
   - Certify exact rational **Fabry–Pérot / ABCD Cavity Stability Criterion**: $0 \le g_1 g_2 \le 1$ (equivalently $|A + D| \le 2$ with $\det M = AD - BC = 1$ for round-trip matrix $M$) across concentric, confocal, planar, and hemispherical resonators, paired with explicit unstable-cavity eigenvalue blowup obstruction witnesses ($|A+D| > 2$).
   - Certify exact algebraic **Jaynes–Cummings Vacuum Rabi Splitting** discriminant ($4g^2 (n+1) + \Delta^2$), **Purcell Cooperativity** $C = \frac{g^2}{\kappa \gamma}$ strong-coupling boundary ($4g > |\kappa - \gamma|$), and **Finesse / Airy Transmission** exact rational peak & half-width bounds over $\mathbb{Q}$.
3. **Exact-$\mathbb{Q}$ Bosonic Commutation, Squeezing Uncertainty & Obstruction/Drift Contrasts:**
   - Certify exact canonical commutation $[a, a^\dagger] = I$ on truncated Fock-ladder states (explicitly exposing the **finite-truncation boundary defect** $[a_N, a_N^\dagger]_{NN} = -N \neq +1$ as a certified mathematical obstruction!), exact symplectic Bogoliubov squeezing ($\cosh^2 r - \sinh^2 r = 1$ via rational hyperbolic parameters $s = e^r \in \mathbb{Q}_{>0}$ giving $\Delta X^2 \cdot \Delta P^2 = (s^{-2}/4)(s^2/4) = 1/16$ exact saturation!), and explicit `binary32`/`bf16` high-finesse cavity round-trip $\det M \neq 1$ drift witness where naive floating-point propagation breaks energy conservation / flips resonator stability!
4. **Bit-Exact C11/SIMD Optical Network Symplectic / Unitary Interferometer & Cavity Round-Trip Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact `int64` fixed-point multi-layer Clements/Reck beam-splitter mesh & round-trip cavity ABCD propagator preserving symplectic/unitary quadratic invariants to **0 bits**.
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied mesh depths and mode counts, with throughput/speedup benchmarks.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/PyTorch required) + independent C11 native verifier/kernel compiled with strict flags (`-std=c11 -O3 -Wall -Wextra -Werror`) and sanitizer check.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (distinguishable-photon HOM failure, unstable cavity $|A+D| > 2$, finite-Fock truncation commutator defect, Heisenberg-violating forged covariance matrix, non-symplectic $\det M \neq 1$ forgery).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, HOM/cavity-ABCD/Jaynes-Cummings/squeezing/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W7C_QUANTUM_OPTICS_CAVITY_CERTS_DEC11.md`
