# Brand-New Public Repository Task: `Moissanite-Labs/tensor-parallel-comm-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6y-tensor-parallel-comm-certs`
(target GitHub repo: `Moissanite-Labs/tensor-parallel-comm-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational/integer (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Tensor-Parallel & Sequence-Parallel Distributed Collectives, Order-Invariant Bit-Exact Reduction & Floating-Point Non-Associativity Obstructions**:

1. **Exact-$\mathbb{Q}$ Megatron Column/Row Tensor-Parallel & Collective Algebra Certificates:**
   - Certify exact rational equivalence between unsharded MLP/Attention projections $Y = (X W_1) W_2$ and $P$-rank Column-Parallel + Row-Parallel sharding $Y = \sum_{r=0}^{P-1} (X W_{1,r}) W_{2,r}$ across rank counts $P \in \{1, 2, 3, 4, 8\}$ and arbitrary non-uniform shard partitions.
   - Certify exact algebraic identity of **Ring All-Reduce** ($2(P-1)/P$ bandwidth optimality), **Rabenseifner Reduce-Scatter + All-Gather**, and **Exact Blockwise Online-Softmax / Sequence-Parallel Ring Attention** (exact rational log-sum-exp proxy / rational rescaled attention numerator-denominator partition merging $\frac{\sum_b N_b}{\sum_b D_b}$ with zero residual over $\mathbb{Q}$!).
2. **Exact-$\mathbb{Q}$ Bit-Exact Reproducible Reduction vs Floating-Point Non-Associativity Obstructions:**
   - Construct explicit adversarial cancellation witnesses where IEEE `binary32` and `bf16` summation across different rank counts $P \in \{1, 2, 4, 8\}$ or reduction tree schedules (flat vs binary-tree vs ring) produces divergent sums and **flips top-1 `argmax` token selection** (batch/rank-size non-determinism!).
   - Certify that exact integer/fixed-point (`int64` / exact Kulisch-style wide accumulator) collective reduction is **strictly associative, commutative, and rank-count invariant** (`0`-bit difference across all rank counts and all tested permutations of reduction order).
3. **Additional Adversarial Obstruction Witnesses:**
   - Certify explicit failure witnesses for: (a) missing Row-Parallel bias broadcast (adding bias $P$ times instead of once!), (b) stale shard permutation mismatch between Column-Parallel output and Row-Parallel input, (c) Ring All-Reduce off-by-one step truncation leaving one chunk unreduced, and (d) forged bandwidth bound violating the $2(P-1)/P$ lower bound.
4. **Bit-Exact C11/SIMD Fixed-Point Sharded GEMM & Ring/Tree All-Reduce Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact `int64` fixed-point sharded Column/Row GEMM + Ring/Tree All-Reduce verifier and reduction kernel.
   - Verify **0-bit exact agreement** across every rank count $P$, every reduction schedule, every supported ISA path, and the independent Python `int`/`Fraction` oracle, with throughput/speedup benchmarks.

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
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, TP/Ring/argmax-flip/reproducibility highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6Y_TENSOR_PARALLEL_COMM_CERTS_DEC11.md`
