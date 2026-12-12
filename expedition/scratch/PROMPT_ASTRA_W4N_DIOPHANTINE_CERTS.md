# Wave 4N — NEW PARALLEL RESEARCH REPO: `Foundation-0/diophantine-certs` (Exact-Z/Q LLL-Certified Diophantine Approximation, Pell-Legendre Sharpness, ABC/Szpiro Quality & Elliptic-Curve Lutz-Nagell Torsion Certifier)

You are an autonomous frontier computational number-theory & formal-verification researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4n-diophantine-certs` (target new public repo: `Foundation-0/diophantine-certs`, branch `main`).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=1`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`), keep peak RSS `<250 MiB`.
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Build a zero-float, bit-exact, independently verified exact-$\mathbb{Z}/\mathbb{Q}$ + standalone C11 (`__int128` / multi-limb exact integer) Diophantine geometry & number-theory certification engine (sibling to `stepanov-certs`) covering four sharp, verifiable Diophantine frontiers:

1. **Exact Continued-Fraction, Pell–Legendre & Hurwitz–Markov Sharpness Certifier:**
   - Certify exact quadratic-irrational periodic continued fractions $\sqrt{D} = [a_0; \overline{a_1,\dots,a_L}]$, fundamental Pell solutions $x^2 - D y^2 = \pm 1$ (including famously hard cases like $D = 61, 109, 181, 313, 421, 661$!), and exact **Hurwitz–Markov spectrum** lower/upper sharpness (golden ratio $1/\sqrt{5}$, silver ratio $1/\sqrt{8}$, Lagrange spectrum gaps below $1/3$, and exact Legendre test $|p/q - \alpha| < 1/(2q^2) \implies p/q$ is a convergent — certified purely by exact quadratic-form integer inequalities with zero floating-point square roots!).
2. **Exact-$\mathbb{Z}$ Rational LLL Basis Reduction & Simultaneous Diophantine Approximation Certifier:**
   - Implement exact rational Gram–Schmidt (`fractions.Fraction` / integer Gram-determinant Bareiss denominators, ZERO float rounding!) verifying the Lovász condition ($\delta = 3/4$ or $99/100$) and size-reduction condition $|\mu_{i,j}| \le 1/2$ directly on integer unimodular transition matrices $U \in GL_n(\mathbb{Z})$ ($\det U = \pm 1$ certified via exact Bareiss determinant!).
   - Certify exact algebraic-relation detection (finding minimal polynomials of algebraic integers like $\sqrt{2}+\sqrt{3}$ and verifying exact zero evaluation over $\mathbb{Z}[x]$) and exact simultaneous Diophantine approximation bounds.
3. **Exact ABC Triple Radical-Quality & Frey–Hellegouarch / Szpiro Ratio Certifier:**
   - Given coprime positive integer triples $(a,b,c)$ with $a + b = c$, verify exact prime factorizations via deterministic **Pratt primality certificates** (recursive Lucas witness trees certified with exact modular exponentiation — ZERO probabilistic Miller–Rabin heuristics!), compute exact $\operatorname{rad}(abc)$, and certify exact rational inequalities on the ABC quality $q(a,b,c) = \frac{\ln c}{\ln \operatorname{rad}(abc)}$ via exact integer power bounds $c^u > \operatorname{rad}(abc)^v$ (zero `log()` floats!!).
   - Certify famous high-quality Reyssat / Nitaj / de Weger / Masser–Oesterlé extremal triples (e.g. $2 + 3^{10}\cdot 109 = 23^5$ with $q > 1.6299$, plus $1 + 2\cdot 3^7 = 5^4\cdot 7$, $1 + 4374 = 4375$, etc.) and their exact Frey elliptic curve $E_{a,b}: y^2 = x(x-a)(x+b)$ minimal discriminant $\Delta_{\min}$ & conductor $N(E_{a,b})$ Szpiro ratio bounds!
4. **Exact-$\mathbb{Q}$ Elliptic-Curve Group Law, Lutz–Nagell Torsion & Nagell–Lutz / Mazur 15-Group Certifier:**
   - Over $E/\mathbb{Q}: y^2 = x^3 + Ax + B$ ($A, B \in \mathbb{Z}$, $\Delta = -16(4A^3+27B^2) \ne 0$), certify exact chord-and-tangent projective/affine group law over $\mathbb{Q}$, exact Lutz–Nagell integrality & $y^2 \mid \Delta$ divisibility, and exact torsion-group isomorphism witnesses across **all 15 torsion structures of Mazur's Theorem** ($\mathbb{Z}/m\mathbb{Z}$ for $m \in \{1..10, 12\}$ and $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2m\mathbb{Z}$ for $m \in \{1..4\}$ — with explicit verified generator curves and exact order-$m$ / identity-closure proofs!).
5. **Standalone Zero-Dependency C11 (`__int128` + Exact BigInt) Independent Verifier & Why-Peel (`WHY_ANALYSIS.md`):**
   - Standalone C11 (`-O3 -Wall -Wextra -Werror`, `ASan/UBSan` clean, zero shared code) verifying EVERY Pell/Legendre, LLL Lovász+unimodularity, Pratt-primality + integer-power ABC/Szpiro, and Mazur 15-torsion elliptic-curve certificate!
   - `WHY_ANALYSIS.md`: peel WHY height-vs-discriminant inequalities (ABC, Szpiro, Roth, Mordell, Mazur) all reduce to balancing local archimedean + $p$-adic valuations against global product-formula obstructions ($\prod_v |x|_v = 1$), stopping cleanly at arithmetic bedrock (product formula, Minkowski geometry of numbers, Galois/modular-curve genus bounds). Honest `N0`/`N1` accounting.

## Mandatory Verification Gates
- Clean `README.md`, `LICENSE` (MIT), `WHY_ANALYSIS.md`, pure-Python package passing `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` identically.
- Real mutation testing killing **100%** of `>=120` distinct mutants identically in Python, C11 `-O3`, and C11 `ASan/UBSan` (bad Pratt witness, broken coprimality, wrong integer-power ABC exponent, non-unimodular LLL matrix, failed Lovász bound, wrong torsion order, bad Pell sign).
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean commit on `main`.

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4N_DIOPHANTINE_CERTS_DEC11.md` with repo path, commit SHA, manifest SHA-256, exact certified Pell/LLL/ABC-Pratt/Mazur-15 results, C11 parity/speed, mutant kill counts, peak RSS, and honest novelty tags (`N0`/`N1`).
