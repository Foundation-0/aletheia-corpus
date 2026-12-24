# Brand-New Public Repository Task: `Moissanite-Labs/embedding-quant-matryoshka-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w7j-embedding-quant-matryoshka-certs`
(target GitHub repo: `Moissanite-Labs/embedding-quant-matryoshka-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-integer/rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Matryoshka Nested-Prefix Embeddings, Exact Cauchy–Schwarz Prefix Top-$k$ Certificates, 1-Bit Hamming–Dot Equivalence & Hadamard Sign-Quantization**:

1. **Exact-$\mathbb{Q}$ Matryoshka Nested-Prefix Energy & Certified Top-$k$ Rank-Preservation Certificates:**
   - Certify exact monotone nested-prefix squared norms ($\|x_{1:d_1}\|^2 \le \|x_{1:d_2}\|^2 \le \dots \le \|x_{1:D}\|^2$) across Matryoshka truncation ladders ($d \in \{16, 32, 64, 128, 256\}$).
   - Certify the exact algebraic **Cauchy–Schwarz Prefix-Margin Sufficiency Theorem**: if $\Delta_d = \langle q_{1:d}, x_{1:d} - y_{1:d} \rangle > 0$ and $\Delta_d^2 > \|q_{d+1:D}\|^2 \cdot \|x_{d+1:D} - y_{d+1:D}\|^2$ over $\mathbb{Q}$, then the truncated $d$-dimensional ranking $x \succ y$ is **provably guaranteed** to hold at full dimension $D$ without reading the remaining $D - d$ coordinates!
   - Pair with an explicit **Prefix Rank-Inversion Witness** where $\Delta_d > 0$ fails the tail-energy margin and the full $D$-dim ranking actually flips ($y \succ x$)!
2. **Exact-$\mathbb{Z}/\mathbb{Q}$ Binary 1-Bit Sign-Sketch, Ternary Quantization & Asymmetric Quantized Retrieval Certificates:**
   - Certify exact algebraic **Binary Hamming–Inner-Product Bijection**: for $u, v \in \{-1, +1\}^D$, $\langle u, v \rangle = D - 2\,d_H(\operatorname{bits}(u), \operatorname{bits}(v))$ with zero residual over $\mathbb{Z}$, plus exact **Ternary $\{-1, 0, +1\}$** inner-product decomposition into two bitplanes (`pos`, `neg`) via `popcnt`!
   - Certify exact **Asymmetric `int8`-Query × `1-bit`-Document** inner-product bounds and exact **Walsh–Hadamard Pre-Rotation Sign-Collapse Cure**: show with exact rational vectors how axis-aligned spikes collapse distinct documents to identical binary codes under raw `sign(x)`, whereas orthogonal Hadamard rotation $H_D x$ separates them with certified Hamming margin!
3. **Obstruction & Floating-Point Failure Contrasts:**
   - Construct explicit adversarial witnesses: (a) **Matryoshka Prefix Rank Inversion** when tail-energy bound is violated, (b) **Unrotated Axis-Aligned Sign-Quantization Collision** mapping orthogonal/distant vectors to identical binary signatures, (c) **`binary32`/`bf16` Near-Tie Cosine Score Drift** flipping top-1 retrieval order on nearly collinear high-dimensional embeddings, and (d) forged margin certificate violating Cauchy–Schwarz.
4. **Bit-Exact C11/SIMD Bit-Packed XNOR-POPCNT Hamming & Asymmetric `int8 × 1-bit` Retrieval Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact bit-packed 1-bit XNOR-POPCNT similarity search and asymmetric `int8`-query × `1-bit`-packed-doc dot-product kernel (`int64` exact accumulation).
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int` oracle across varied dimensions and corpus sizes, with throughput/speedup benchmarks.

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
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, Matryoshka/Cauchy-Schwarz/Hamming/Hadamard/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W7J_EMBEDDING_QUANT_MATRYOSHKA_CERTS_DEC11.md`
