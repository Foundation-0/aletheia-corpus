# Brand-New Public Repository Task: `Foundation-0/quantum-channels-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6q-quantum-channels-certs`
(target GitHub repo: `Foundation-0/quantum-channels-certs`, license: **MIT**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`, exact Gaussian rationals $\mathbb{Q}(i)$) + native C11/SIMD certified verification and kernel suite for **quantum channels (Kraus / Choi–Jamiołkowski / Stinespring), Peres–Horodecki PPT entanglement & $3\times 3$ Horodecki bound-entanglement witnesses, quantum data-processing inequalities, and exact No-Cloning obstructions**:
1. **Exact-$\mathbb{Q}(i)$ CPTP Quantum Channels, Choi–Jamiołkowski PSD & Stinespring Isometry Certificates:**
   - Certify exact complete-positivity & trace-preservation (CPTP) for depolarizing, dephasing, bit/phase-flip, amplitude-damping, Werner–Holevo, and unital Pauli channels over $\mathbb{Q}(i)$:
     1. Exact Kraus trace-preservation $\sum_k K_k^\dagger K_k = I$,
     2. Exact Choi matrix $J(\Phi) = \sum_{i,j} |i\rangle\langle j| \otimes \Phi(|i\rangle\langle j|) \succeq 0$ certified via **exact Hermitian $L D L^\dagger$ decomposition over $\mathbb{Q}(i)$ with $d_i \ge 0$ in `Fraction`** (zero floating point!),
     3. Exact partial-trace identity $\operatorname{Tr}_B(J(\Phi)) = I_A$,
     4. Exact **Stinespring dilation isometry** $V^\dagger V = I$ with $\Phi(\rho) = \operatorname{Tr}_E(V \rho V^\dagger)$ verified entry-by-entry with zero residual!
   - Include explicit **Positive-But-Not-Completely-Positive (PNCP) obstruction**: the transpose map $T(\rho) = \rho^\top$ preserves PSD-ness on all tested density matrices yet its Choi matrix $J(T) = \mathrm{SWAP}$ has an exact negative eigenvalue **$-1$** (explicit eigenvector $|\Psi^-\rangle = (|01\rangle - |10\rangle)$ certifying $\langle \Psi^- | J(T) | \Psi^- \rangle = -2 < 0$!).
2. **Exact-$\mathbb{Q}(i)$ Peres–Horodecki PPT Criterion, Werner States & Entanglement-Witness Certificates:**
   - Certify exact rational **Werner state** separability/entanglement threshold $\rho_W(p) = p |\Psi^-\rangle\langle\Psi^-| + \frac{1-p}{4} I_4$: exact rational partial transpose $\rho_W(p)^{T_B}$ has eigenvalues $\{(1+p)/4, (1+p)/4, (1+p)/4, (1-3p)/4\}$ — certifying **exact PPT separability threshold at $p = 1/3$** (PSD for $p \le 1/3$ via exact $L D L^\dagger$, strictly negative eigenvalue $(1-3p)/4 < 0$ for $p > 1/3$!).
   - Certify an explicit **entanglement witness** $W$ ($\operatorname{Tr}(W \sigma) \ge 0$ on separable states via exact block-PSD/decomposable form, $\operatorname{Tr}(W \rho) < 0$ on entangled target $\rho$!) AND the famous **Horodecki $3\times 3$ PPT entangled state** (at rational parameter $a = 1/2$ or $a \in (0,1)$ with exact rational entries via squared-norm / algebraic parameter): certify $\rho \succeq 0$ AND $\rho^{T_B} \succeq 0$ (exact rational $L D L^\dagger$ with all pivots $\ge 0$!), PLUS an explicit **range-criterion / indecomposable entanglement witness** proving $\rho$ is PPT yet entangled (or certify the exact Størmer/Choi $3\times 3$ indecomposable positive map $\Phi_C$ witnessing entanglement beyond PPT!).
3. **Exact-$\mathbb{Q}(i)$ No-Cloning Algebraic Obstruction & Floating-Point Choi/PPT Failure Contrasts:**
   - Certify the exact **No-Cloning impossibility identity**: if a unitary $U$ clones $|\psi\rangle$ and $|\phi\rangle$, inner-product preservation forces $\langle \psi | \phi \rangle = \langle \psi | \phi \rangle^2 \implies \langle \psi | \phi \rangle \in \{0, 1\}$, yielding an exact nonzero obstruction residual for any non-orthogonal distinct pair (e.g., $|0\rangle$ and $|+\rangle$ where $\langle 0 | + \rangle^2 = 1/2 \neq 1/\sqrt{2}$ in exact squared-modulus form $|\langle \psi | \phi \rangle|^2 \in \{0, 1\}$!).
   - **Floating-Point Failure Contrasts:** Construct near-boundary Werner states ($p = 1/3 + 10^{-11}$) and ill-conditioned near-CPTP Choi matrices (one tiny negative eigenvalue $-10^{-14}$) where `binary64` eigensolver/Cholesky falsely certifies PPT/CPTP while exact-$\mathbb{Q}(i)$ $L D L^\dagger$ detects the exact negative pivot!
4. **Bit-Exact C11/SIMD Fixed-Point Kraus-Channel Superoperator & Partial-Transpose Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement an exact fixed-point (`int32`/`int64` Gaussian integer Q-format) batch density-matrix Kraus-channel application $\rho' = \sum_k K_k \rho K_k^\dagger$, trace check, and bipartite partial-transpose kernel in C11 (`-O3 -std=c11 -Wall -Wextra -Werror`) with runtime/compile-time ISA paths (`Scalar`, `AVX2`, `AVX-512F`).
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across batched $2\times 2, 4\times 4, 8\times 8, 9\times 9$ density matrices (including non-SIMD-multiple batch counts), and benchmark speedup vs Python & scalar C11 plus peak RSS.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction` — zero NumPy/QuTiP/SciPy required) + independent C11 verifier/kernel.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (non-CP transpose map Choi negative eigenpair, trace-violating non-TP Kraus set, entangled Werner state $p > 1/3$ PPT violation, non-Hermitian fake density matrix, No-Cloning contradiction).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (MIT 2026), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, CPTP/Choi/Werner-PPT/Horodecki-3x3/No-Cloning/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6Q_QUANTUM_CHANNELS_CERTS_DEC11.md`
