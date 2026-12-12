# Brand-New Public Repository Task: `Moissanite-Labs/gradient-checkpoint-ad-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w7t-gradient-checkpoint-ad-certs`
(target GitHub repo: `Moissanite-Labs/gradient-checkpoint-ad-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-integer/rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Reverse-Mode Automatic Differentiation (AD), Griewank–Walther Binomial Revolve Checkpointing Optimality, Adjoint JVP–VJP Duality, Exact Gradient-Accumulation Invariance & Finite-Difference / Checkpointing Obstructions**:

1. **Exact-$\mathbb{Q}$ Forward-Mode JVP, Reverse-Mode VJP & Adjoint Duality Certificates:**
   - On exact rational computational DAGs (polynomial layers, bilinear products, residual blocks, rational normalization/activations, recurrent chains), certify exact algebraic equality of:
     1. Exact **Dual-Number Forward-Mode JVP** ($J(x) u$) and **Reverse-Mode Backpropagation VJP** ($J(x)^\top v$),
     2. Exact **Adjoint Identity** $\langle v, J(x) u \rangle \equiv \langle J(x)^\top v, u \rangle$ across arbitrary seeds $(u, v)$ with zero residual over $\mathbb{Q}$, and
     3. Exact **Micro-Batch Gradient Accumulation Equivalence**: summing exact VJP gradients over arbitrary micro-batch splits of a batch of size $B$ equals the full-batch gradient with zero residual over $\mathbb{Q}$!
2. **Exact-$\mathbb{Z}$ Griewank–Walther Binomial Checkpointing (`Revolve`) Optimality & Memory-Compute Tradeoff Certificates:**
   - Certify the exact **Griewank–Walther Binomial Bound**: with $s$ checkpoint slots and at most $t$ forward recomputations per step, the maximum chain length is **exactly** $\beta(s, t) = \binom{s + t}{s}$!
   - Certify explicit optimal recursive `Revolve` checkpoint schedules over chains of length $L \in \{1..128\}$ and slot budgets $s \in \{1..8\}$: verify every schedule stays strictly within peak memory $\le s$ checkpoints, produces **bit-exact identical** reverse-mode gradients to full-tape storage, and hits the exact minimal recomputation count $R^*(L, s) = t L - \binom{s + t}{s + 1} + \dots$ (verified against exhaustive DP optimal schedules!).
3. **Obstruction & Floating-Point Failure Contrasts:**
   - Construct explicit adversarial failure witnesses: (a) **Finite-Difference Step-Size Catastrophic Cancellation Obstruction** (comparing `binary32`/`binary64` forward & central finite differences $(f(x+h)-f(x))/h$ across $h = 10^{-1} \dots 10^{-12}$ against exact rational AD, demonstrating $O(1)$ error / total digit wipeout at $h = 10^{-8}$ in `binary32` and $10^{-15}$ in `binary64`!), (b) **Suboptimal Uniform $\sqrt{L}$ vs Optimal Binomial Revolve Checkpointing Gap Witness**, (c) **In-Place Tensor Overwrite / Stale-Activation Tape Corruption Obstruction** (mutating a forward activation before backward replay silently breaks $\langle v, J u \rangle = \langle J^\top v, u \rangle$!), and (d) **Wrong Micro-Batch Reduction Normalization Witness** (averaging unequal-size micro-batches instead of weighted-sum scaling!).
4. **Bit-Exact C11/SIMD Fixed-Point Checkpointed Reverse-Mode Tape Replay & JVP/VJP Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact `int64` fixed-point batched polynomial-residual chain forward/reverse VJP & Revolve-checkpointed replay verifier.
   - Verify **0-bit exact agreement** between full-tape backprop and Revolve-checkpointed replay across every supported ISA path and the independent Python `int`/`Fraction` oracle, with throughput/speedup benchmarks.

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
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, JVP-VJP/Revolve/microbatch/finite-diff-cancellation highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W7T_GRADIENT_CHECKPOINT_AD_CERTS_DEC11.md`
