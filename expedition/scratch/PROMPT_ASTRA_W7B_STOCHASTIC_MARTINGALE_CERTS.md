# Brand-New Public Repository Task: `Foundation-0/stochastic-martingale-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w7b-stochastic-martingale-certs`
(target GitHub repo: `Foundation-0/stochastic-martingale-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Discrete Martingales, Optional Stopping, Doob Decomposition, Maximal/Concentration Bounds & Kelly Growth-Rate Optimality**:

1. **Exact-$\mathbb{Q}$ Filtration Martingales, Doob Decomposition & Optional Stopping Certificates:**
   - On exact finite probability trees / discrete filtrations $(\Omega, \{\mathcal{F}_t\}_{t=0}^T, \mathbb{P})$ with rational probabilities, certify exact martingale identity $\mathbb{E}[M_{t+1} \mid \mathcal{F}_t] = M_t$, sub/supermartingale inequalities, and exact unique **Doob Decomposition** $X_t = X_0 + M_t + A_t$ (martingale + $\mathcal{F}_{t-1}$-predictable drift $A_t$ with $A_0 = 0$).
   - Certify exact **Optional Stopping Theorem** ($\mathbb{E}[M_\tau] = M_0$) for bounded stopping times (including exact Gambler's Ruin absorbing-barrier hitting probability $p_{\mathrm{hit}} = a/N$ and exact expected duration $\mathbb{E}[\tau] = a(N-a)$ via the quadratic martingale $S_t^2 - t$!), paired with an explicit **Unbounded/Truncated Doubling-Strategy Obstruction** certifying why bounded-horizon expectation remains $0$ while the unbounded limit violates uniform integrability ($\lim \mathbb{E}[M_{\tau \wedge n}] = 0 \neq 1 = \mathbb{E}[M_\tau]$).
2. **Exact-$\mathbb{Q}$ Doob Maximal, $L^2$-Maximal & Discrete Azuma–Hoeffding / Supermartingale Certificates:**
   - Certify **Doob's Maximal Inequality** ($c\,\mathbb{P}(\max_{0 \le t \le T} X_t \ge c) \le \mathbb{E}[X_T]$ for nonnegative submartingales), **Doob's $L^2$ Maximal Inequality** ($\mathbb{E}[(\max X_t)^2] \le 4\mathbb{E}[X_T^2]$), and **Ville's Inequality** for nonnegative supermartingales ($\mathbb{P}(\max M_t \ge c) \le M_0/c$), including exact sharpness witnesses where equality holds!
   - Certify discrete rational **Kelly / Binomial Log-Growth Concavity** bounds (certifying full-Kelly $f^* = p - q$ strictly dominates over-betting and hits exact zero expected log-growth boundary at $f_{\mathrm{zero}}$ via exact rational polynomial/Padé log inequalities over $\mathbb{Q}$).
3. **Obstruction & Floating-Point Failure Contrasts:**
   - Construct explicit adversarial witnesses: (a) non-adapted lookahead strategy disguised as a stopping time ($\{\tau = t\} \notin \mathcal{F}_t$) creating fake positive expected gain on a fair martingale, (b) `binary32`/`bf16` probability-sum drift breaking $\sum_\omega \mathbb{P}(\omega) = 1$ or flipping conditional-expectation sign on extreme-odds trees, and (c) forged Doob predictable process $A_t$ that depends on $\mathcal{F}_t$ instead of $\mathcal{F}_{t-1}$.
4. **Bit-Exact C11/SIMD Discrete Filtration Expectation, Doob Drift & Running-Max Exceedance Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact `int64` fixed-point discrete-tree martingale path-sum, running-maximum Ville/Doob exceedance counter, and predictable-increment verifier.
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied path counts and horizons, with throughput/speedup benchmarks.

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
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, martingale/Optional-Stopping/Doob/Ville/Kelly/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W7B_STOCHASTIC_MARTINGALE_CERTS_DEC11.md`
