# Brand-New Public Repository Task: `Foundation-0/tropical-minplus-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6z-tropical-minplus-certs`
(target GitHub repo: `Foundation-0/tropical-minplus-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Tropical (Min-Plus / Max-Plus) Semiring Algebra, Kleene Star Shortest Paths, Karp's Minimum Cycle Mean & Tropical ReLU Geometry**:

1. **Exact-$\mathbb{Q}$ Tropical Semiring, Kleene Star & Potential-Reweighting Certificates:**
   - Certify exact min-plus/max-plus semiring axioms, associativity, distributivity, and Kleene star fixed-point identity $A^* = I_{\oplus} \oplus (A \otimes A^*)$ for graphs without negative cycles.
   - Certify **Johnson / Bellman–Ford Potential Certificates**: explicit rational vertex potentials $\pi$ verifying $w'(u,v) = w(u,v) + \pi(u) - \pi(v) \ge 0$ for all edges (tight $w'=0$ along shortest-path trees!), paired with explicit **Negative-Cycle Obstruction Witnesses** (closed walk $C$ with $\sum_{e\in C} w(e) < 0$ proving no potential exists).
2. **Exact-$\mathbb{Q}$ Karp's Minimum Cycle Mean & Max-Plus Eigenproblem Certificates:**
   - Certify **Karp's Exact Minimum Cycle Mean Theorem** $\lambda^* = \min_{v} \max_{0 \le k < n} \frac{d_n(v) - d_k(v)}{n - k}$ via explicit dual witness: a realized cycle $C^*$ achieving mean $\lambda^*$ AND a shifted-potential witness proving $w(u,v) - \lambda^* + \pi(u) - \pi(v) \ge 0$ for every edge (zero duality gap!).
   - Certify exact max-plus eigenpairs $A \otimes x = \lambda \otimes x$ and critical-circuit periodicity.
3. **Exact-$\mathbb{Q}$ Tropical Rational Functions & Piecewise-Linear (ReLU) Upper-Envelope Certificates:**
   - Certify exact conversion of piecewise-linear convex functions / 2-layer ReLU networks into tropical polynomials $f(x) = \max_i (a_i^\top x + b_i)$ and tropical rational quotients $f(x) - g(x)$, including exact Newton-polytope / upper-envelope active-region witnesses and floating-point tie-breaking / boundary-flip failure contrasts (`binary32` misclassifying active linear region near a tropical hyperplane!).
4. **Bit-Exact C11/SIMD Integer Min-Plus / Max-Plus Tropical GEMM & Kleene-Star Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact `int32`/`int64` saturating min-plus tropical matrix multiplication ($C_{ij} = \min_k (A_{ik} + B_{kj})$) and repeated-squaring / Floyd–Warshall Kleene-star kernel.
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied matrix dimensions, with throughput/speedup benchmarks.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/PyTorch required) + independent C11 native verifier/kernel compiled with strict flags (`-std=c11 -O3 -Wall -Wextra -Werror`) and sanitizer check.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (negative cycle defeating Johnson potential, non-critical cycle violating Karp duality, forged tropical eigenvector, floating-point tropical hyperplane misclassification).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, Kleene/Karp/ReLU-tropical/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6Z_TROPICAL_MINPLUS_CERTS_DEC11.md`
