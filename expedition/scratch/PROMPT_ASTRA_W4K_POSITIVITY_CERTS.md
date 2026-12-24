# Wave 4K — NEW PARALLEL RESEARCH REPO: `Foundation-0/positivity-certs` (Exact-Q & C11 `__int128` EFT Dispersion, Hankel-Stieltjes Moment & Non-Negative Polynomial SOS/Obstruction Certifier)

You are an autonomous frontier mathematical-physics & algebraic-geometry researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4k-positivity-certs` (target new public repo: `Foundation-0/positivity-certs`, branch `main`).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`).
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Build a zero-float, bit-exact, independently audited rational & C11 `__int128` positivity certification engine uniting three deep positivity cones that share the exact same underlying Hankel/Gram algebraic engine:

1. **Exact-$\mathbb{Q}$ Polynomial Sum-of-Squares (SOS) & Rational Positivstellensatz Certifier:**
   - Given a multivariate polynomial $p \in \mathbb{Q}[x_1,\dots,x_n]$, verify exact rational Gram-matrix certificates $p(x) = v(x)^\top Q v(x)$ with $Q \succeq 0$ proved by exact rational $LDL^\top$ (Bunch-Kaufman / symmetric pivot decomposition over $\mathbb{Q}$, zero floating-point eigenvalues!).
   - **Constructive Classical Obstructions (Exact Non-SOS Witnesses!):** Implement an exact rational linear-functional separator $\ell: \mathbb{Q}[x]_{\le 2d} \to \mathbb{Q}$ certifying $\ell(q^2) \ge 0$ for all squares (exact PSD moment matrix $M(\ell) \succeq 0$ via exact $LDL^\top$) while $\ell(p) < 0$ — giving an airtight **exact rational refutation** that the **Motzkin polynomial** $M(x,y) = x^4 y^2 + x^2 y^4 - 3 x^2 y^2 + 1$, the **Robinson polynomial**, and the **Choi–Lam $Q(x,y,z)$** are NOT sums of squares of polynomials!
   - **Exact Artin / Reznick Rational Denominator Lift (Hilbert's 17th Problem):** Certify exact rational multiplier identities $(x^2 + y^2 + 1)^r p(x,y) = \sum_i c_i q_i(x,y)^2$ ($c_i \in \mathbb{Q}_{>0}$) for Motzkin ($r=1$) and Robinson/Choi–Lam, verified symbolically coefficient-by-coefficient in exact $\mathbb{Q}$!
2. **Exact-$\mathbb{Q}$ Effective Field Theory (EFT) Dispersion-Relation & Hankel–Stieltjes Positivity Bounds:**
   - For forward $2\to 2$ scattering amplitude Taylor coefficients $g_k = \frac{1}{k!} \partial_s^k A(s,0)|_{s=0} = \int_{M^2}^\infty \frac{\rho(\mu)\,d\mu}{\mu^{k+1}}$ ($\rho \ge 0$), implement exact rational **Hankel–Stieltjes total-positivity certification** ($\det H^{(0)}_m \ge 0$ and shifted $\det H^{(1)}_m \ge 0$, plus the exact $s\leftrightarrow u$ crossing-symmetric **EFThedron** cyclic-polytope / moment-cone inequalities and sharp two-sided Wilson-coefficient bounds such as $0 \le g_3 / g_2 \le 1/M^2$ and nonlinear Hankel bounds $g_2 g_4 - g_3^2 \ge 0$).
   - Include exact rational **UV-completion test cases** (tree-level massive scalar exchange, spinning resonance Regge/Veneziano finite-truncation spectra, and deliberate **acausal / superluminal EFT violations** that violate crossing or Hankel positivity and trigger exact rational dual-witness refutation!).
3. **Standalone Zero-Dependency C11 (`__int128` + Bareiss Exact Determinant / Rational $LDL^\top$) Independent Verifier:**
   - Implement a zero-dependency C11 (`-O3 -Wall -Wextra -Werror`) checker (`csrc/positivity_cert.c`) using overflow-checked `__int128` exact Bareiss determinants, exact integer Gram-matrix polynomial expansion checks, and exact Hankel–Stieltjes / EFThedron verifier — with ZERO shared code with Python!
   - Compile and pass under both `-O3` and `-fsanitize=address,undefined`, verifying `100%` exact parity with the Python `fractions.Fraction` oracle on all positive certificates, non-SOS dual witnesses, Reznick denominator lifts, and causal vs acausal EFT Wilson tuples, plus real C11 wall-clock latency (`µs/certificate`).
4. **Recursive "Why?" Peeling (`WHY_ANALYSIS.md`, clean scientific prose):**
   - Peel WHY the exact same Hankel/Gram PSD cone governs both Hilbert's 17th problem (polynomial positivity) and causal quantum field theory (S-matrix dispersion bounds), and WHY non-SOS PSD polynomials exist starting precisely at Hilbert's sharp boundary $(n, 2d) = (3, 6)$ and $(4, 4)$ — stopping cleanly at algebraic/physical bedrock (unitarity/analyticity/causality, moment-cone duality, real Nullstellensatz/Positivstellensatz). Include honest novelty accounting (`N0` classical theorems vs `N1` exact zero-float C11/Python dual-cone verifier + constructive rational witnesses).

## Mandatory Verification Gates
- Clean `README.md`, `LICENSE` (Apache-2.0), `WHY_ANALYSIS.md`, pure-Python package + CLI (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` all green), standalone `Makefile` + C11 verifier (`-O3` + `ASan/UBSan`).
- Real mutation testing killing **100%** of `>=100` distinct mutants across SOS Gram entries, Motzkin/Robinson/Choi-Lam separators, Reznick denominator lifts, Hankel–Stieltjes determinants, EFThedron crossing inequalities, and C11 overflow/sign guards.
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean git history (`git status` clean, zero untracked/build junk).

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4K_POSITIVITY_CERTS_DEC11.md` containing:
- Local repo path, commit SHA, manifest SHA-256
- Exact verified polynomials/certificates (Motzkin, Robinson, Choi–Lam non-SOS exact dual witnesses + Reznick rational lifts + EFT Hankel–Stieltjes / EFThedron causal vs acausal certs)
- C11 `-O3` + `ASan/UBSan` parity & latency (`µs/cert`)
- Mutant kill count, 3x replay parity, peak RSS, and honest novelty tags (`N0`/`N1`).
