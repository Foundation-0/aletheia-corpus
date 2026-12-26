# Brand-New Public Repository Task: `Moissanite-Labs/speculative-tree-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6u-speculative-tree-certs`
(target GitHub repo: `Moissanite-Labs/speculative-tree-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Speculative Decoding Multi-Branch Tree Verification, Exact Rejection-Sampling Marginal Invariance & Lossless KV-Rollback**:

1. **Exact-$\mathbb{Q}$ Speculative Rejection-Sampling & Marginal-Preservation Certificates:**
   - Certify exact rational equality $P_{\mathrm{spec}}(x) = \min(p(x), q(x)) + (1 - \beta)\frac{\max(0, p(x) - q(x))}{\sum_y \max(0, p(y) - q(y))} = p(x)$ for arbitrary rational target/draft distributions $p, q \in \Delta_V(\mathbb{Q})$, with exact total-variation acceptance rate $\beta = 1 - \operatorname{TV}(p, q) = \sum_x \min(p(x), q(x))$.
   - Certify exact expected accepted-token length $\mathbb{E}[L] = \frac{1 - \alpha^{K+1}}{1 - \alpha}$ for homogeneous chains and exact dynamic-programming expected yield for general non-stationary multi-branch draft trees (Medusa / EAGLE-style rooted token trees) over $\mathbb{Q}$, including optimal tree-budget allocation bounds.
2. **Exact-$\mathbb{Q}$ Tree-Attention Causal Ancestor-Mask & Lossless KV-Rollback Certificates:**
   - Given a rooted draft tree $T$ with arbitrary branching topology and ancestor bitmask $M_T$, certify exact rational equivalence between batched tree-masked attention along every root-to-leaf path and sequential autoregressive decoding along that path.
   - Certify exact KV-cache prefix-slice rollback invariance: accepting any subtree prefix and discarding rejected sibling slots produces bit-exact rational identity with a fresh sequential prefix decode.
3. **Obstruction & Floating-Point Failure Contrasts:**
   - Construct explicit adversarial failure witnesses: (a) unnormalized residual distribution violating target marginal invariance, (b) stale-KV contamination when rejected siblings are not masked/rolled back, (c) greedy-vs-temperature draft/target mismatch breaking expected-length monotonicity, and (d) `binary32`/`bf16` probability-sum rounding producing negative residual mass or acceptance probability $>1$.
4. **Bit-Exact C11/SIMD Fixed-Point Speculative Rejection & Tree-Prefix Verification Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement an exact integer/fixed-point (`int32`/`int64` / `uint64` rational-scaled probabilities) batched speculative acceptance, residual-mass normalization, and tree-ancestor bitmask verification kernel in pure C11 with runtime ISA dispatch (`scalar`, `AVX2`, `AVX-512F`).
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied vocab sizes, tree sizes, and batch counts, plus throughput/speedup benchmark vs scalar C and Python.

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
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, marginal-invariance/tree-mask/rollback/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6U_SPECULATIVE_TREE_CERTS_DEC11.md`
