# Brand-New Public Repository Task: `Foundation-0/markov-concentration-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6t-markov-concentration-certs`
(target GitHub repo: `Foundation-0/markov-concentration-certs`, license: **MIT**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **finite Markov chains, reversible Cheeger conductance bounds, electrical-network commute times, exact discrete martingales, Lovász Local Lemma certificates, and rational concentration inequalities**:
1. **Exact-$\mathbb{Q}$ Reversible Markov Chains, Detailed Balance, Cheeger Conductance & Commute-Time Certificates:**
   - Certify exact row-stochasticity ($P \mathbf{1} = \mathbf{1}, P_{ij} \ge 0$), exact stationary distribution ($\pi^\top P = \pi^\top$, $\sum \pi_i = 1$), exact detailed balance ($\pi_i P_{ij} = \pi_j P_{ji}$), and exact **Cheeger inequality** $\frac{\Phi^2}{2} \le 1 - \lambda_2 \le 2\Phi$ over $\mathbb{Q}$ (via exact rational Rayleigh/LDL certificates of $1 - \lambda_2$ and exact minimum bottleneck cut $\Phi = \min_{\pi(S) \le 1/2} \frac{Q(S, S^c)}{\pi(S)}$ across path, cycle, barbell, hypercube, Petersen, and expander graphs!).
   - Certify exact **Chandra–Raghavan–Ruzzo–Smolensky–Tiwari electrical-network commute-time identity**: $C(u, v) = H(u, v) + H(v, u) = 2 |E| R_{\mathrm{eff}}(u, v)$ by solving BOTH the exact linear hitting-time system AND the exact graph-Laplacian effective-resistance system in `fractions.Fraction` and proving `0` residual!
   - Include explicit **non-reversible & periodic/reducible obstruction witnesses** (a cycle violating detailed balance via Kolmogorov's cycle criterion $\prod P_{i_k i_{k+1}} \neq \prod P_{i_{k+1} i_k}$, and a bipartite periodic chain with eigenvalue $-1$!).
2. **Exact-$\mathbb{Q}$ Discrete Martingales, Optional Stopping & Gambler's Ruin Certificates:**
   - Certify exact rational **Gambler's Ruin** absorption probabilities & expected hitting times (fair $p = 1/2$: $P_k = k/N, \mathbb{E}[T_k] = k(N-k)$; biased $p \neq 1/2$: exact closed-form rational powers $(q/p)^k$!) and exact **Optional Stopping Theorem violation obstruction** (unbounded doubling/martingale strategy where $\mathbb{E}[X_n] = 0$ for all finite $n$ yet $\lim X_{\tau \wedge n} = 1 \neq 0$!).
   - Certify exact **Lovász Local Lemma (symmetric & asymmetric)** dependency-graph witnesses ($\exists x_i \in (0,1) \cap \mathbb{Q}$ with $p_i \le x_i \prod_{j \in \Gamma(i)} (1 - x_j)$) for $k$-SAT / hypergraph 2-coloring instances, alongside explicit LLL-condition violation witnesses!
3. **Exact-$\mathbb{Q}$ Rational Moment / Cantelli / Paley–Zygmund / Azuma–Hoeffding Certificates & Floating-Point Contrasts:**
   - Certify exact finite-distribution rational expectations, variances, Markov, Chebyshev, one-sided **Cantelli** ($\Pr(X - \mu \ge t) \le \frac{\sigma^2}{\sigma^2 + t^2}$ with exact equality-attaining 2-point tight witness!), **Paley–Zygmund** lower tail bound ($\Pr(Z \ge \theta \mathbb{E}[Z]) \ge (1-\theta)^2 \frac{\mathbb{E}[Z]^2}{\mathbb{E}[Z^2]}$), and rational Taylor/polynomial Hoeffding/Bernstein upper bounds!
   - **Floating-Point Failure Contrasts:** Construct ill-conditioned metastable barbell/nearly-disconnected Markov chains ($p_{\mathrm{bridge}} = 10^{-10}$) and high-bias Gambler's Ruin chains where `binary64` power-iteration / linear solves produce negative stationary entries, lose probability conservation, or invert the spectral gap sign, contrasted against exact-$\mathbb{Q}$ certificates.
4. **Bit-Exact C11/SIMD Fixed-Point Markov Transition Power & Bottleneck Conductance Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement an exact fixed-point (`int32`/`int64` Q-format stochastic matrix-vector power step $v^{(t+1)} = v^{(t)} P$, exact $L_1$ total-variation distance $2 d_{\mathrm{TV}}(v, \pi) = \sum_i |v_i - \pi_i|$, and subset cut-conductance scanner) in C11 (`-O3 -std=c11 -Wall -Wextra -Werror`) with runtime/compile-time ISA paths (`Scalar`, `AVX2`, `AVX-512F`).
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied chain sizes (including non-SIMD-multiple state counts) and multi-step mixing rollouts, and benchmark speedup vs Python & scalar C11 plus peak RSS.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/SciPy required) + independent C11 verifier/kernel.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (non-stochastic row sum, Kolmogorov-cycle non-reversible matrix, periodic bipartite chain with $\lambda = -1$, LLL inequality failure, Cantelli-violating forged distribution).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (MIT 2026), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, Cheeger/commute-time/Gambler-Ruin/LLL/Cantelli/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6T_MARKOV_CONCENTRATION_CERTS_DEC11.md`
