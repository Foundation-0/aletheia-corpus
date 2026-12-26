# Wave 4T — NEW PARALLEL RESEARCH REPO: `Foundation-0/symplectic-certs` (Exact-Q & C11 `__int128` Sp(2n,Q) Symplectic Geometry, Heisenberg-Robertson-Schrodinger Uncertainty, Gaussian PPT Entanglement & Symplectic Integrator Certifier)

You are an autonomous frontier mathematical-physics, symplectic-geometry & bare-metal C11 researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4t-symplectic-certs` (target new public repo: `Foundation-0/symplectic-certs`, branch `main`).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=1`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`), keep peak RSS `<250 MiB`.
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Build a zero-float, bit-exact, independently verified exact-$\mathbb{Q}$ / $\mathbb{Q}(i)$ + standalone C11 (`__int128`) symplectic-geometry, quantum-uncertainty & Hamiltonian-integrator certification engine:

1. **Exact-$\mathbb{Q}$ Symplectic Group $Sp(2n,\mathbb{Q})$, Gromov-Capacity Linear Shadow & Williamson Symplectic-Spectrum Certifier:**
   - Certify $S^\top J S = J$ for $J = \begin{pmatrix} 0 & I_n \\ -I_n & 0 \end{pmatrix}$ in exact $\mathbb{Q}$, proving exact $\det(S) = +1$ (exact Bareiss determinant!) and exact preservation of the Poisson bracket / symplectic 2-form $\omega(u,v) = u^\top J v$.
   - For positive-definite symmetric covariance matrices $V \in \mathbb{Q}^{2n \times 2n}$ ($V \succ 0$ certified via exact rational $LDL^\top$), compute exact rational **symplectic-eigenvalue characteristic polynomial** $p_V(\lambda) = \det(\lambda I_{2n} - i J V)$ (which is an even polynomial $\prod_{k=1}^n (\lambda^2 - \nu_k^2) \in \mathbb{Q}[\lambda]$!) and certify exact Williamson diagonalizations $S^\top V S = \operatorname{diag}(\nu_1,\dots,\nu_n,\nu_1,\dots,\nu_n)$ over $\mathbb{Q}$ (and exact rational brackets via Sturm sequences when $\nu_k \notin \mathbb{Q}$!).
2. **Exact-$\mathbb{Q}(i)$ Heisenberg–Robertson–Schrödinger Quantum Uncertainty & 2-Mode Gaussian PPT Entanglement (Simon Criterion) Certifier:**
   - Certify the exact **quantum physicality condition** $V + \frac{i}{2}\Omega \succeq 0$ (equivalently every symplectic eigenvalue $\nu_k \ge 1/2$, certified BOTH by exact $\mathbb{Q}(i)$ Hermitian $LDL^\top$ AND by exact Sturm root-counting of $\det(\lambda I - i J V)$ on $(0, 1/2)$ — TWO zero-shared-code oracles!).
   - Certify **2-mode Gaussian entanglement vs separability** via the exact **Peres–Horodecki–Simon partial-transpose criterion** $\tilde{V} = \Lambda V \Lambda$ ($\Lambda = \operatorname{diag}(1,1,1,-1)$):
     - Certify valid physical two-mode squeezed vacuum states (`TMSV`, exact rational squeeze parameters $r$ via rational hyperbolic triples $\cosh 2r = \frac{a^2+b^2}{a^2-b^2}, \sinh 2r = \frac{2ab}{a^2-b^2}$!) where $V + \frac{i}{2}\Omega \succeq 0$ PASSES while $\tilde{V} + \frac{i}{2}\Omega$ has an explicit rational negative-eigenvalue witness vector $w \in \mathbb{Q}(i)^4$ ($w^* (\tilde{V} + \frac{i}{2}\Omega) w < 0$) proving **exact entanglement**,
     - Certify **separable thermal/coherent states** where BOTH $V + \frac{i}{2}\Omega \succeq 0$ and $\tilde{V} + \frac{i}{2}\Omega \succeq 0$ hold,
     - Certify **unphysical sub-Heisenberg covariance matrices** rejected deterministically, PLUS the exact **borderline boundary** ($\nu_{\min} = 1/2$ exactly vs $\nu_{\min} = 1/2 - 10^{-7}$ where floating-point tolerances misclassify physicality/entanglement!).
3. **Exact-$\mathbb{Q}$ Symplectic Integrator (Störmer–Verlet, 4th-Order Yoshida & Implicit Midpoint) vs Explicit-Euler Area-Drift Certifier:**
   - For the harmonic oscillator and coupled rational quadratic Hamiltonians ($H = \frac{1}{2} z^\top M z$), certify in exact rational arithmetic:
     - Explicit Euler has $\det(M_{\text{Euler}}) = 1 + h^2 \omega^2 > 1$ (exact exponential phase-space expansion & energy blowup!),
     - Störmer–Verlet / leapfrog and implicit midpoint satisfy $M_h^\top J M_h = J$ **identically** ($\det M_h = 1$), preserve an **exact rational modified shadow Hamiltonian** $\tilde{H}_h(z) = \frac{1}{2} z^\top \tilde{M}_h z$ with **`0` rational drift over `100,000` steps** (verified exactly!), AND exhibit the exact stability boundary $h \omega = 2$ (where $| \operatorname{tr} M_h | = 2$ transitions from elliptic $|\operatorname{tr}| < 2$ to hyperbolic instability at $h\omega = 2 + 1/1000$!).
4. **Standalone Zero-Dependency C11 (`__int128`) Independent Verifier & Why-Peel (`WHY_ANALYSIS.md`):**
   - Implement `csrc/symplectic_cert.c` (`-O3 -Wall -Wextra -Werror`, `ASan/UBSan` clean, zero shared code with Python) independently verifying EVERY $Sp(2n,\mathbb{Q})$ identity, Williamson characteristic polynomial & Sturm count, $\mathbb{Q}(i)$ Heisenberg uncertainty $LDL^\top$, Simon 2-mode Gaussian PPT entanglement/separability witness, and Störmer–Verlet / implicit-midpoint symplectic & shadow-Hamiltonian preservation vs Euler blowup!
   - `WHY_ANALYSIS.md`: peel WHY classical Liouville volume preservation, quantum Heisenberg uncertainty, Gaussian entanglement, and long-time numerical integrator stability are ALL governed by the SAME antisymmetric bilinear form $J$ ($Sp(2n)$ vs $GL(2n)$), stopping cleanly at physical/geometric bedrock (canonical commutation relations $[q,p]=i\hbar$, Darboux/Gromov non-squeezing, Baker–Campbell–Hausdorff shadow Hamiltonians). Honest `N0`/`N1` accounting.

## Mandatory Verification Gates
- Clean `README.md`, `LICENSE` (MIT), `WHY_ANALYSIS.md`, pure-Python package + CLI passing `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` identically.
- Real mutation testing killing **100%** of `>=120` distinct mutants identically in Python, C11 `-O3`, and C11 `ASan/UBSan`.
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean commit on `main`.

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4T_SYMPLECTIC_CERTS_DEC11.md` with repo path, commit SHA, manifest SHA-256, exact certified Williamson/Heisenberg/Simon-PPT/Verlet-shadow results, C11 parity/speed, mutant kill counts, peak RSS, and honest novelty tags (`N0`/`N1`).
