You are an autonomous frontier-mathematics & exact-verification research engineer building a brand-new standalone public repository for `Foundation-0`:

- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5g-p-adic-certs`
- **Target GitHub Repo (local init only — DO NOT push, DO NOT create remote, DO NOT call `gh`):** `Foundation-0/p-adic-certs`
- **License:** MIT (`LICENSE` file with copyright `Foundation-0 Contributors`, 2026)

### Mission — Exact $p$-Adic Valuation, Newton Polygon, Hensel Lifting, Strassmann Zero-Bound & Hasse–Minkowski Hilbert-Symbol Certifier
Build an exact, zero-float, zero-external-dependency (`stdlib` Python `int`/`fractions.Fraction` + standalone C11 checked `__int128` verifier) certificate engine covering the exact arithmetic skeleton of $p$-adic local fields $\mathbb{Q}_p$ and local-global obstructions:

1. **Exact $p$-Adic Valuation & Ultrametric Geometry (`v_p`, Ostrowski / Ultrametric Triangle):**
   - Exact $v_p(a/b) \in \mathbb{Z} \cup \{+\infty\}$ for prime $p$ (certified via deterministic Miller–Rabin / trial-division primality certificate for every prime $p$ used).
   - Ultrametric strong triangle inequality certificates: $v_p(x+y) \ge \min(v_p(x), v_p(y))$ with strict equality whenever $v_p(x) \ne v_p(y)$, plus **isosceles triangle theorem** certificates (every $p$-adic triangle has at least two equal longest sides) and exact non-Archimedean ultrametric ball containment / disjointness certificates.
   - Exact **Ostrowski product formula** certificates $\prod_{v \in \{\infty\} \cup \mathcal{P}} |x|_v = 1$ (expressed as exact integer identity $|num| \cdot \prod_p p^{-v_p(x)} = |den|$ with exact prime factorization certificates) across rich rational witnesses.

2. **Exact Newton Polygons & Eisenstein Irreducibility Certificates:**
   - Exact lower convex hull of $\{(i, v_p(a_i))\}$ for $f(x) = \sum_{i=0}^n a_i x^i \in \mathbb{Z}[x]$ (exact integer cross-product orientation tests, zero floats).
   - Exact slope decomposition certificates: segment lengths $\ell_j$, slopes $-\lambda_j \in \mathbb{Q}$, and exact root-valuation multiplicity bounds.
   - Exact **Eisenstein** and **shifted Eisenstein** ($f(x+c)$) irreducibility certificates over $\mathbb{Q}_p$ and $\mathbb{Q}$ (including cyclotomic $\Phi_{p^k}(x)$ at $x+1$, Dumas criterion examples, and negative controls where Newton polygon has multiple slopes or non-coprime slope denominator).
   - Exact **Strassmann's Theorem** certificates on $\mathbb{Z}_p[[x]]$ truncated power series / polynomials: certify exact upper bound $N = \max\{i : v_p(a_i) = \min_j v_p(a_j)\}$ on the number of roots in $\mathbb{Z}_p$, together with sharp witnesses achieving $N$ roots and sharp boundary failures.

3. **Exact Quadratic & General Hensel Lifting + Teichmüller Representatives:**
   - Exact **Hensel's Lemma** (both simple-root $v_p(f(a_0)) > 2 v_p(f'(a_0))$ and general Newton-contraction condition) with explicit quadratic convergence certification: lift $a_0 \pmod{p^k}$ step-by-step to high precision $p^{2^m}$ (e.g., $\sqrt{2} \in \mathbb{Z}_7$, $\sqrt{-1} \in \mathbb{Z}_5$, $\sqrt{17} \in \mathbb{Z}_2$ using the sharp $p=2$ condition $v_2(f(a_0)) \ge 3 > 2 v_2(f'(a_0)) = 2$ — plus negative control showing why $a^2 \equiv 1 \pmod{2}$ fails at $v_2 = 1, 2$ and needs $a \equiv 1 \pmod 8$!).
   - Exact **Teichmüller lifting** certificates $\omega(a) \equiv a \pmod p$ satisfying $\omega(a)^{p-1} \equiv 1 \pmod{p^k}$ and $\omega(a b) \equiv \omega(a)\omega(b) \pmod{p^k}$ for $(p, k)$ witnesses (e.g., $p=5, 7, 11, 13$, $k$ up to $p^k < 2^{62}$ in C11 and arbitrary precision in Python).
   - Exact **failure / ramification boundary controls** where $v_p(f(a_0)) = 2 v_p(f'(a_0))$ fails Hensel lifting (e.g., $x^2 - 7 = 0$ in $\mathbb{Q}_7$, $x^2 - 5 = 0$ in $\mathbb{Q}_2$).

4. **Exact Hilbert Symbols $(a, b)_v \in \{\pm 1\}$, Hilbert Reciprocity & Hasse–Minkowski Local-Global Obstructions:**
   - Exact **Hilbert symbol** $(a, b)_p$ for all odd primes $p$ (via Legendre / Euler criterion on squarefree-reduced $a, b$) AND the subtle **$p = 2$** case (exact mod-8 formula $(-1)^{\epsilon(u)\epsilon(v) + \alpha\omega(v) + \beta\omega(u)}$) AND the Archimedean place $v = \infty$.
   - Exact **Hilbert Reciprocity** certificates $\prod_{v \in \{\infty\} \cup S} (a, b)_v = +1$ over dozens of pairs $(a, b)$ spanning odd primes, $p=2$, and signs (explicitly auditing the $p=2$ parity sign!), plus exact tampered-symbol negative controls.
   - Exact **Hasse–Minkowski Ternary & Quaternary Quadratic Form** local-global certificates:
     - **Global solubility witnesses:** explicit primitive integer solutions $(x,y,z)$ to $a x^2 + b y^2 + c z^2 = 0$ together with verification that $(−ab, −ac)_v = +1$ at every critical place $v$.
     - **Sharp Local Obstruction witnesses:** forms solvable at $\mathbb{R}$ and at all primes except an **even** set of obstructed primes (e.g., $x^2 + y^2 - 3 z^2 = 0$ obstructed at $\{2, 3\}$, $x^2 - 2 y^2 - 3 z^2 = 0$ obstructed at $\{2, 3\}$, $x^2 + y^2 + z^2 = 0$ obstructed at $\{\infty, 2\}$, Selmer-style $3x^2 + 4y^2 - 5z^2 = 0$ / ternary forms where mod-$p$ passes at odd primes yet $p=2$ fails!).
     - **Legendre / Hasse-invariant** $c_v(Q)$ certification for diagonal quadratic forms in dimensions $3, 4, 5$ (including Meyer's theorem boundary: indefinite forms in $n \ge 5$ variables are always globally isotropic vs explicit $n=4$ anisotropic forms like $x^2 + y^2 - 7 z^2 - 7 w^2 = 0$? — verify exact math before claiming any witness!).

5. **Exact Local $p$-Adic Lattice / Hensel-Lifted Rational Reconstruction Bridge (Concrete Engineering/Physics Connection):**
   - Exact **Dixon / $p$-adic lifting** certificate for solving integer linear systems $A x = b$ ($A \in \mathbb{Z}^{n \times n}, \det A \not\equiv 0 \pmod p$): certify $A^{-1} \bmod p$, exact $p$-adic digit stream $x \equiv \sum_{j=0}^{k-1} d_j p^j \pmod{p^k}$, rational reconstruction $u/v$, and exact rational residual $A u - v b = 0$!
   - Include a direct numerical-stability contrast against `binary64` float failure on an ill-conditioned Hilbert-type integer matrix where $p$-adic Hensel lifting recovers the exact rational solution in $O(\log \kappa)$ digits with zero rounding error!

### Strict Engineering, Verification & Hygiene Standards
- **Zero floats anywhere in verification logic** (only in the isolated ill-conditioned `binary64` contrast demo clearly flagged as non-verifying).
- **Zero shared verification code between Python and C11:**
  - `python/` (stdlib-only, `int`, `fractions.Fraction`, `math.gcd`, `math.isqrt`; **0 bare `assert`** statements anywhere in runtime or verifier code — use explicit `if not ...: raise ValueError(...)`).
  - `c/` standalone C11 (`-std=c11 -O3 -Wall -Wextra -Werror` AND `-fsanitize=address,undefined -fno-omit-frame-pointer`) with checked `__int128` arithmetic (explicit overflow guards!), verifying the exact same serialized JSON/canonical certificate corpus independently and producing **byte-for-byte identical verification digest** (`SHA-256`).
- **4-mode Python parity:** run full verification under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, and `python3 -I -O -B -W error` + both C11 builds (`-O3` and ASan/UBSan).
- **Adversarial Mutation & Boundary Audit:**
  - Dedicated mutation harness mutating both **certificate records** (altered valuations, slopes, Hilbert symbols, Hensel digits, $p=2$ signs, missing local places, forged solutions) AND **source predicates/guards** (term deletions, comparison flips, missing $p=2$ branch) across both Python and C11, achieving **100% mutant kill rate** with `0` sanitizer errors.
- **Benchmarking:** measure median wall-clock speedup of standalone C11 `-O3` vs Python on the full verification corpus (3 runs after warmup) and verify peak RSS `< 250 MiB` (`OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""`).
- **Repository Hygiene & Prose Style:**
  - Initialize clean git repo on branch `main`, write clean, crisp, grounded README (natural technical prose, British or neutral academic phrasing, NO hype/marketing fluff, NO internal sprint/track/wave IDs, NO absolute `[REDACTED_SECRET:unix_home_path]` paths anywhere in tracked files, `WEIGHTS=0`, exact Law-4 novelty tag: `N0` mathematics, `N1` engineering candidate for independent cross-language exact certification).
  - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes 100%.
  - **DO NOT** run `gh`, **DO NOT** push, **DO NOT** touch any file outside `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5g-p-adic-certs` except writing the final receipt.
- **Final Receipt:** Write a compact (`<= 30` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5G_PADIC_CERTS_DEC11.md` containing: repo path, commit SHA, manifest SHA-256, exact theorem/record counts, verified mathematical highlights (including any self-corrections), 4-mode Python + C11 byte-for-byte digest, exact mutant kill counts, C11 speedup, peak RSS, and Law-4 novelty tag.
