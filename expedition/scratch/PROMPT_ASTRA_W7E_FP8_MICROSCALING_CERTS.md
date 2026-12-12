# Brand-New Public Repository Task: `Moissanite-Labs/fp8-microscaling-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w7e-fp8-microscaling-certs`
(target GitHub repo: `Moissanite-Labs/fp8-microscaling-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **OCP Microscaling Formats (`MXFP4`/`MXFP6`/`MXFP8`/`NVFP4`), Exact E4M3/E5M2/E2M1/E8M0 Encoding, Round-to-Nearest-Even Tie-Breaking & Double-Rounding Obstructions**:

1. **Exact-$\mathbb{Q}$ Floating-Point Codebook Enumeration & Round-to-Nearest-Even (RNE) Certificates:**
   - Exhaustively enumerate and certify over exact $\mathbb{Q}$ the complete finite value lattices of:
     - **FP4 E2M1** (`16` exact representable values: $0, \pm 0.5, \pm 1, \pm 1.5, \pm 2, \pm 3, \pm 4, \pm 6$, subnormals & normals),
     - **FP6 E2M3 & E3M2** (`64` values each),
     - **FP8 E4M3** (`256` encodings: no infinities, max finite `448`, exact NaN encoding `0x7F`/`0xFF`),
     - **FP8 E5M2** (`256` encodings: IEEE infinities & NaNs, max finite `57344`),
     - **OCP E8M0** shared block scale ($2^{e - 127}$, exact dyadic powers of two + NaN `0xFF`).
   - Certify exact **Round-to-Nearest-Even (RNE)** midpoint tie-breaking and **Stochastic Rounding (SR)** exact unbiasedness $\mathbb{E}[\operatorname{SR}(x)] = x$ over $\mathbb{Q}$ for arbitrary rational inputs!
2. **Exact-$\mathbb{Q}$ OCP Microscaling Block Quantization & Hadamard Block-Max Variance Certificates:**
   - Certify exact blockwise MXFP4 (`k = 32`, shared E8M0 scale) and NVFP4 (`k = 16`, shared E4M3 scale) encode/decode round-trip and exact worst-case relative/absolute quantization-error bounds on normal vs subnormal ranges.
   - Certify exact rational **Walsh–Hadamard Transform ($H_{32}$) Outlier Smoothing** on MXFP4 blocks: prove with exact rational witnesses that a single $k$-sparse outlier vector $[M, 0, \dots, 0]$ forces $k-1$ non-outlier entries into underflow/zero under raw block-max E8M0 scaling, whereas $H_{32}$ spreads energy uniformly across all `32` entries and cuts squared MXFP4 reconstruction error by an exact certified factor!
3. **Obstruction & Numerical-Hazard Contrasts (Double-Rounding, E8M0 Power-of-2 Headroom Waste, Non-Monotonic Dequant):**
   - Construct explicit adversarial failure witnesses: (a) **Double-Rounding Failure** ($x \in \mathbb{Q}$ where `RNE_E2M1(RNE_E4M3(x)) != RNE_E2M1(x)`!), (b) **E8M0 Shared-Scale Power-of-2 Binning Gap** (just above `6 × 2^e` forcing exponent bump `e+1` and doubling step size for all 32 entries vs E4M3 fine-grained NVFP4 scale), (c) **E4M3 No-Infinity Saturation vs E5M2 Overflow Trap**, and (d) forged non-even tie-breaking / illegal NaN-as-finite encoding.
4. **Bit-Exact C11/SIMD Packed MXFP4 (`E2M1` + `E8M0`) & FP8 (`E4M3`) Block-Scaled Dot-Product Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact integer-mantissa / dyadic-exponent packed **MXFP4 (nibble-packed E2M1 + E8M0 shared scale)** and **FP8 E4M3** block dot-product kernel using exact `int64` shifted accumulation (zero floating-point rounding inside the inner block!).
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied vector lengths and block counts, with throughput/speedup benchmarks.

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
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, E4M3/E2M1/E8M0/Hadamard/double-rounding highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W7E_FP8_MICROSCALING_CERTS_DEC11.md`
