# Brand-New Public Repository Task: `Foundation-0/bayesian-graphical-belief-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w7o-bayesian-graphical-belief-certs`
(target GitHub repo: `Foundation-0/bayesian-graphical-belief-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Probabilistic Graphical Models, Exact Variable Elimination & Junction-Tree Marginals, Sum-Product / Max-Product Belief Propagation on Trees, Hammersley–Clifford Factorization & Loopy-BP Overcounting Obstructions**:

1. **Exact-$\mathbb{Q}$ Variable Elimination, Junction-Tree Running-Intersection & Marginal Equivalence Certificates:**
   - On exact rational factor graphs / Bayesian networks / Markov random fields (chains, trees, diamond networks, Asia/Alarm-style multi-parent DAGs, and $2\times 2$ / $3\times 3$ Ising grids), certify exact equality between:
     1. Brute-force joint-distribution enumeration $P(x_Q \mid x_E) = \frac{1}{Z_E}\sum_{x_H} \prod_c \psi_c(x_c)$,
     2. **Variable Elimination (VE)** across multiple distinct elimination orderings (certifying exact **elimination-order invariance** of every posterior marginal and partition function $Z_E$ with zero residual over $\mathbb{Q}$!), and
     3. **Junction-Tree (Shafer–Shenoy / Hugin) Calibration**: certifying exact **Running Intersection Property (RIP)**, clique-separator consistency $\sum_{C_i \setminus S_{ij}} \beta_i = \mu_{ij} = \sum_{C_j \setminus S_{ij}} \beta_j$, and exact global partition equality $Z = \frac{\prod_i Z_{C_i}}{\prod_{(i,j)} Z_{S_{ij}}}$!
2. **Exact-$\mathbb{Q}$ Tree Sum-Product / Max-Product (Viterbi) & Hammersley–Clifford Certificates:**
   - Certify that **Sum-Product Belief Propagation** on any acyclic tree factor graph converges in exact diameter steps to exact marginals AND **Max-Product / Viterbi** recovers the exact MAP assignment achieving $\max_x \prod_c \psi_c(x_c)$ (verified exhaustively over all joint states!).
   - Certify exact **Hammersley–Clifford Positivity Equivalence**: strictly positive factorizations satisfy every graph Markov conditional-independence identity $P(A, B \mid C) = P(A \mid C) P(B \mid C)$ with zero residual over $\mathbb{Q}$, paired with an explicit **Zero-Probability Positivity Obstruction** (classic Moussouris/deterministic parity-cycle distribution satisfying all local pairwise Markov properties yet NOT factorizing over graph cliques!).
3. **Obstruction & Floating-Point Failure Contrasts (Loopy-BP Cycle Overcounting, Non-RIP Clique Tree & Underflow):**
   - Construct explicit adversarial witnesses: (a) **Loopy Belief Propagation Overcounting Obstruction** on a frustrated/ferromagnetic $4$-cycle where loopy BP fixed-point marginals provably disagree with exact Junction-Tree/VE marginals (explicit exact rational discrepancy witness!), (b) **Broken Running-Intersection-Property (RIP) Clique-Tree Obstruction** producing wrong marginals despite locally calibrated separators, (c) **`binary32` Deep-Chain Partition-Function Underflow (`0/0 = NaN`)** on a 60-step unnormalized HMM vs exact rational / rescaled forward-backward survival, and (d) forged non-MAP assignment failing exhaustive comparison.
4. **Bit-Exact C11/SIMD Fixed-Point Factor-Table Sum-Product / Max-Product Message-Passing Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact `int64` fixed-point factor-contraction, tree-BP message-update, and log-domain integer Viterbi max-sum kernel.
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied state-cardinalities and chain/tree lengths, with throughput/speedup benchmarks.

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
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, VE/Junction-Tree/Hammersley-Clifford/Loopy-BP/underflow highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W7O_BAYESIAN_GRAPHICAL_BELIEF_CERTS_DEC11.md`
