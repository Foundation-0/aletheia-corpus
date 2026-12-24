# Brand-New Public Repository Task: `aska-physical/signal-filter-ztransform-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w7g-signal-filter-ztransform-certs`
(target GitHub repo: `aska-physical/signal-filter-ztransform-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Digital Signal Processing, Exact Z-Transform Jury/Schur–Cohn Stability, Bilinear Tustin Frequency Warping, Parseval/Linear-Phase FIR Symmetry & Fixed-Point IIR Limit-Cycle Obstructions**:

1. **Exact-$\mathbb{Q}$ Schur–Cohn / Jury Stability & Bilinear-Transform Pole-Mapping Certificates:**
   - Certify exact rational **Jury Stability Table & Schur–Cohn Reflection Coefficients** ($|k_m| < 1$ via exact $k_m^2 < 1$ over $\mathbb{Q}$) proving all poles of discrete-time IIR denominators $A(z) = \sum_{k=0}^n a_k z^{-k}$ lie strictly inside the unit circle $|z| < 1$, paired with exact **Schur-Stability Obstruction Witnesses** (boundary pole $|z|=1$ with $k_m^2 = 1$ and unstable pole $|z| > 1$ with $k_m^2 > 1$).
   - Certify exact rational **Bilinear (Tustin) Transformation** $s = \frac{2}{T}\frac{1 - z^{-1}}{1 + z^{-1}}$ mapping left-half-plane Hurwitz analog polynomials (`Routh–Hurwitz` positive pivots) bijectively onto Schur-stable discrete polynomials (`Jury` positive pivots) with zero rational residual, including exact **All-Pass Filter Unit-Magnitude Identity** $|H(e^{j\omega})|^2 \equiv 1$ via algebraic palindromic reciprocity $z^{-n} A(z^{-1}) / A(z)$!
2. **Exact-$\mathbb{Q}$ Linear-Phase FIR Types I–IV, Convolution/Parseval & Direct-Form vs Lattice Certificates:**
   - Certify exact impulse-response symmetry ($h[k] = \pm h[N-1-k]$) for all four generalized linear-phase FIR types (Types I–IV), exact forced zeros at $z = \pm 1$ for Types II/III/IV, and exact **Discrete-Time Parseval Energy Conservation** on exact rational orthogonal/DFT-like transforms (Hadamard / Haar / rational-Chebyshev filter banks).
   - Certify exact algebraic equivalence between Direct-Form I, Direct-Form II Transposed, and **Gray–Markel Normalized Lattice** IIR structures over $\mathbb{Q}$ across multi-step impulse and step responses.
3. **Obstruction & Quantization Failure Contrasts (Coefficient Quantization Pole Escape & Zero-Input Limit Cycles):**
   - Construct explicit adversarial failure witnesses: (a) **High-Order Direct-Form Pole Escape** where quantizing a Schur-stable 4th/6th-order direct-form polynomial to `12-bit`/`binary32` pushes a pole outside $|z|=1$ (blowing up!), whereas cascaded second-order sections (SOS biquads) / lattice reflection coefficients $|k_m| < 1$ remain provably Schur-stable!
   - Construct an explicit **Zero-Input Quantization Limit-Cycle Obstruction**: an exact Schur-stable biquad that decays to $0$ over $\mathbb{Q}$, yet enters a persistent non-decaying periodic oscillation under fixed-point truncation/rounding!
   - Construct an explicit **Alias / Non-Causal Forged Filter Obstruction** violating energy conservation or Jury stability.
4. **Bit-Exact C11/SIMD Fixed-Point Multi-Tap FIR & Cascaded-Biquad (SOS) Filter Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact `int64`-accumulated fixed-point multi-tap FIR convolution and multi-channel cascaded biquad (SOS) filter kernel.
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied tap lengths, channel counts, and signal lengths, with throughput/speedup benchmarks.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/PyTorch required) + independent C11 native verifier/kernel compiled with strict flags (`-std=c11 -O3 -Wall -Wextra -Werror`) and sanitizer check.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses for every failure class above.
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, Jury/Tustin/FIR/pole-escape/limit-cycle highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W7G_SIGNAL_FILTER_ZTRANSFORM_CERTS_DEC11.md`
