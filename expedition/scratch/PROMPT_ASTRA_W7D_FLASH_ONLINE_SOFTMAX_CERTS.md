# Brand-New Public Repository Task: `Moissanite-Labs/flash-online-softmax-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w7d-flash-online-softmax-certs`
(target GitHub repo: `Moissanite-Labs/flash-online-softmax-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Online-Softmax FlashAttention Tile-Merge Associativity, Exact Rescaling Invariance, Causal/Block-Sparse Masking & Low-Precision Overflow/Underflow Obstructions**:

1. **Exact-$\mathbb{Q}$ Online-Softmax & FlashAttention Multi-Tile Merge Associativity Certificates:**
   - Formulate online-softmax tile merging algebraically over $\mathbb{Q}$ via exact rational base-2 / rational-exponential weights $w_j = r^{s_j - m} \in \mathbb{Q}_{>0}$ (with rational shift scaling $r \in \mathbb{Q}_{>1}$, e.g. dyadic $2^{k}$ / Padé rational exponential factors) so that tile summaries $(m_A, \ell_A, o_A)$ and $(m_B, \ell_B, o_B)$ satisfy **exact monoid associativity**:
     - $m_{AB} = \max(m_A, m_B)$,
     - $\ell_{AB} = \ell_A r^{m_A - m_{AB}} + \ell_B r^{m_B - m_{AB}}$,
     - $o_{AB} = o_A r^{m_A - m_{AB}} + o_B r^{m_B - m_{AB}}$,
     and $\frac{o_{AB}}{\ell_{AB}}$ equals the exact un-tiled full-sequence attention output with **zero residual over $\mathbb{Q}$** across arbitrary non-uniform tile partitions ($B_c \in \{1, 2, 3, 5, 8, 16\}$) and arbitrary reduction-tree groupings (left-to-right FlashAttention-2 vs split-K FlashDecoding binary tree)!
2. **Exact-$\mathbb{Q}$ Shift-Invariance, Causal/Sliding-Window/Sink-Masking & Backward-Pass Recomputation Certificates:**
   - Certify exact logit shift-invariance $\operatorname{attn}(s + c\mathbf{1}, V) = \operatorname{attn}(s, V)$ for arbitrary $c \in \mathbb{Q}$, exact **convex-hull output containment** ($\min_j V_{jd} \le O_{id} \le \max_j V_{jd}$), and exact **Causal + Sliding-Window + Attention-Sink Masking** equivalence between masked tiled online merge and un-tiled masked reference.
   - Certify exact rational **FlashAttention Backward-Pass $D_i = \langle dO_i, O_i \rangle$** identity for softmax Jacobian-vector products $dS_{ij} = P_{ij}(dP_{ij} - D_i)$ with exact zero sum $\sum_j dS_{ij} = 0$ over $\mathbb{Q}$!
3. **Obstruction & Floating-Point Failure Contrasts:**
   - Construct explicit adversarial failure witnesses: (a) **unshifted naive softmax `binary32`/`bf16` overflow (`+inf/inf = NaN`)** on logit $s = 100$ vs shift-stabilized exact survival, (b) **all-masked causal row `0/0` NaN obstruction** (empty unmasked prefix without guard!), (c) **non-associative `bf16` tile-size drift** where changing block size $B_c = 4$ vs $B_c = 16$ flips attention output error above threshold, and (d) forged backward-pass $dS$ violating $\sum_j dS_{ij} = 0$.
4. **Bit-Exact C11/SIMD Dyadic-Scale Fixed-Point Online-Softmax Tile-Merge Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact `int64` dyadic-shifted tile-merge (`m_new = max(m_a, m_b)`, exact bit-shift / integer-scaled weight accumulation) online-attention verifier and tile-reduction kernel.
   - Verify **0-bit exact agreement** across every tile size $B_c$, every reduction tree (linear vs split-K), every supported ISA path, and the independent Python `int`/`Fraction` oracle, with throughput/speedup benchmarks.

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
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, tile-associativity/split-K/backward-D/overflow-NaN highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W7D_FLASH_ONLINE_SOFTMAX_CERTS_DEC11.md`
