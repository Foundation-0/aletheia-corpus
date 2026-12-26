# Wave 5E — NEW PARALLEL RESEARCH REPO: `Foundation-0/control-certs` (Exact-Q & C11 `__int128` Routh-Hurwitz, Jury, Kharitonov Robust Interval-Polynomial, PBH Controllability & Exact Riccati/H-Infinity Certifier)

You are an autonomous frontier control-theory, dynamical-systems & bare-metal C11 researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5e-control-certs` (target new public repo: `Foundation-0/control-certs`, branch `main`).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=1`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`), keep peak RSS `<250 MiB`.
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Build a zero-float, bit-exact, independently verified Python (`fractions.Fraction` / `int`) + standalone C11 (`__int128`) linear & robust control-theory certification engine:

1. **Exact-$\mathbb{Q}$ Routh–Hurwitz, Liénard–Chipart & Discrete Jury Stability Certifier (Zero Floating-Point Root Finders!):**
   - For rational continuous-time polynomials $p(s) = \sum_{k=0}^n a_k s^k \in \mathbb{Q}[s]$, certify Hurwitz stability ($\operatorname{Re}(s) < 0$ for all roots) via TWO zero-shared-code exact oracles: exact Routh table first-column positivity AND exact **Liénard–Chipart** positivity of all $a_k > 0$ plus odd (or even) Hurwitz determinants $\Delta_1, \Delta_3, \Delta_5, \dots > 0$ (via exact Bareiss determinants!).
   - Certify discrete-time Schur stability ($|z| < 1$ for all roots) via BOTH exact **Jury–Marden table** AND exact **Bilinear/Cayley Möbius transformation** $z = \frac{1+s}{1-s}$ mapping the unit disk to the left half-plane — verifying `100%` exact equivalence!
   - Include razor-edge **floating-point failure witnesses** (e.g. Wilkinson-style or perturbed degree-6 Hurwitz polynomial whose real-part stability margin is $2^{-40}$ vs $-2^{-40}$, where floating-point companion-matrix eigensolvers flip the verdict while exact rational Hurwitz determinants certify exact sign!).
2. **Exact-$\mathbb{Q}$ Kharitonov Interval-Polynomial Robust Stability Theorem (4 Corner Polynomials!):**
   - Given an interval family $p(s) = \sum_{k=0}^n [l_k, u_k] s^k$ with exact rational intervals $0 < l_k \le u_k$, certify **simultaneous Hurwitz stability of ALL infinitely many polynomials in the box** by certifying the exact **4 Kharitonov corner polynomials** $K_1, K_2, K_3, K_4$ via exact Routh–Hurwitz!
   - Construct an exact rational **unstable interval-box counterexample** where ALL $2^{n+1}$ vertex polynomials EXCEPT ONE Kharitonov corner are stable, OR where a single Kharitonov corner fails at an explicit rational imaginary-axis crossing $s = i\omega_0$ ($\omega_0^2 \in \mathbb{Q}_{>0}$ with exact polynomial identity $K_j(i\omega_0) = 0$!).
   - Construct an exact **non-independent affine-parameter counterexample** (showing why Kharitonov is necessary+sufficient ONLY for independent box intervals, whereas coupled linear combinations can violate vertex stability or remain stable inside an unstable Kharitonov box!).
3. **Exact-$\mathbb{Q}$ Kalman Controllability/Observability (`PBH` Rank), Exact Ackermann Pole Placement & Discrete/Continuous Algebraic Riccati / $H_\infty$ Bounded-Real-Lemma Certifier:**
   - Certify exact controllability $\operatorname{rank}[B, AB, \dots, A^{n-1}B] = n$ AND independent **Popov–Belevitch–Hautus (PBH)** rank test $\operatorname{rank}[\lambda I - A \mid B] = n$ across all rational eigenvalues $\lambda$ (plus exact uncontrollable-mode left-eigenvector witness $v^\top A = \lambda v^\top, v^\top B = 0$ proving impossibility of stabilizing an unstable uncontrollable mode!).
   - Certify exact rational **LQR continuous/discrete algebraic Riccati solutions** $A^\top P + P A - P B R^{-1} B^\top P + Q = 0$ ($P \succ 0$ via exact $LDL^\top$) AND exact **$H_\infty$ Bounded Real Lemma** ($\|G\|_\infty < \gamma$ certified via exact rational Hamiltonian matrix / Riccati inequality $A^\top P + P A + \gamma^{-2} P B B^\top P + C^\top C \prec 0$ with exact rational $LDL^\top$ negative-definiteness proof — ZERO float singular-value sweeps!).
4. **Standalone Zero-Dependency C11 (`__int128`) Independent Verifier & Why-Peel (`WHY_ANALYSIS.md`):**
   - Implement `csrc/control_cert.c` (`-O3 -Wall -Wextra -Werror`, `ASan/UBSan` clean, zero shared code with Python) independently verifying EVERY Routh–Hurwitz, Liénard–Chipart, Jury/Cayley, Kharitonov 4-corner + $i\omega_0$ crossing witness, Kalman/PBH controllability + uncontrollable-mode obstruction, and exact rational LQR Riccati / $H_\infty$ Bounded Real Lemma certificate!
   - `WHY_ANALYSIS.md`: peel WHY root-location inequalities (Hurwitz/Schur) reduce to finite rational Cauchy-index/Hermite quadratic forms (no root finding!), WHY Kharitonov collapses an infinite $n$-dimensional box to exactly 4 corners (axis-aligned Mikhailov value-set rectangle on the imaginary axis!), and WHY Riccati/BRL turns frequency-domain $\sup_\omega \|G(i\omega)\|$ into a finite rational Lyapunov LMI, stopping cleanly at algebraic-stability & convex-duality bedrock. Honest `N0`/`N1` accounting.

## Mandatory Verification Gates
- Clean `README.md`, `LICENSE` (MIT), `WHY_ANALYSIS.md`, pure-Python package passing `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` identically.
- Real mutation testing killing **100%** of `>=120` distinct mutants identically in Python, C11 `-O3`, and C11 `ASan/UBSan`.
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean commit on `main`.

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5E_CONTROL_CERTS_DEC11.md` with repo path, commit SHA, manifest SHA-256, exact certified Routh/Jury/Kharitonov/PBH/Riccati/BRL results, C11 parity/speed, mutant kill counts, peak RSS, and honest novelty tags (`N0`/`N1`).
