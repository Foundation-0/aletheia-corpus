# Wave 4E — NEW PARALLEL RESEARCH REPO: `Foundation-0/stepanov-certs` (Constructive Exact-$\mathbb{F}_q$ Stepanov Auxiliary Polynomial & Multiplicity Certifier)

You are an autonomous frontier mathematician and exact-algorithms engineer (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Mission
Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4e-stepanov-certs` (target new public repo: `Foundation-0/stepanov-certs`, `CPU-only`, `CUDA_VISIBLE_DEVICES=""`, ZERO pushes/PRs, ZERO Lean/Lake builds, peak RSS `<250 MiB`).

Build the first **fully constructive, exact-arithmetic ($\mathbb{F}_q[X, Y]$ + Hasse hyperderivatives + standalone C11 `__int128` verifier) Stepanov Auxiliary Polynomial Certification Engine**, turning Stepanov's elementary polynomial method (high-multiplicity vanishing on rational points without étale cohomology!) into machine-checkable exact algebraic certificates across THREE interlocking domains:

1. **Part 1 — Exact Constructive Stepanov Certificates for Curves over $\mathbb{F}_q$ (Hasse–Weil / Bombieri–Stepanov / Artin–Schreier / Hyperelliptic):**
   - Implement exact bivariate polynomial arithmetic and exact **Hasse–Schmidt hyperderivatives** $D^{(k)}_X(f) \in \mathbb{F}_q[X]$ (valid in EVERY finite characteristic $p$, unlike ordinary derivatives which vanish at $k \ge p$!!).
   - Construct EXPLICIT non-zero Stepanov auxiliary polynomials $\Phi(X) = \sum_{i,j} f_{ij}(X) X^{i q} Y^{j}$ (using exact $\mathbb{F}_q$ Gaussian elimination over the Frobenius-shift basis!) for:
     - **(a) Hyperelliptic / Elliptic Curves $Y^2 = f(X)$ over $\mathbb{F}_p$ and $\mathbb{F}_{p^2}$:** Certify BOTH the upper bound AND the quadratic-nonresidue lower bound (explicitly exhibiting the non-zero auxiliary polynomial $\Phi(X)$, certifying exact degree $\deg \Phi$, certifying exact Hasse-derivative vanishing $D^{(k)}_X \Phi(x) = 0$ for ALL $0 \le k < m$ at every $\mathbb{F}_q$-point, AND certifying **non-vanishing $\Phi(X) \not\equiv 0$** via exact $\mathbb{F}_q$-linear independence of Frobenius powers!), reproducing the Hasse–Weil $O(\sqrt{q})$ bound constructively across a benchmark family of primes $p$ and genera $g = 1, 2, 3$!
     - **(b) Artin–Schreier Curves $Y^p - Y = f(X)$ over $\mathbb{F}_{p^r}$ & Exponential / Kloosterman Sums:** Construct explicit Stepanov polynomials certifying exact point-count upper & lower bounds on Artin–Schreier curves (directly yielding exact elementary bounds on additive character sums $\sum_{x \in \mathbb{F}_q} \psi(f(x))$!).
   - **Exact Sharpness Audit (Law 4):** Honestly measure the EXACT tightness gap between the elementary Stepanov constructive certificate bound, the true exact curve point count $\#C(\mathbb{F}_q)$ (computed by exhaustive/Legendre exact oracle!), and the Weil bound $q + 1 + 2g\sqrt{q}$ — identifying where Stepanov's raw degree-multiplicity ratio hits its sharp constant factor vs Bombieri's refinement!

2. **Part 2 — Exact Law-5 Operator Transfer: High-Multiplicity Polynomial Vanishing on Finite-Field Kakeya, Cap-Sets & Incidence Bounds (`S105` / `math0` Bridge):**
   - Using the EXACT SAME Hasse-derivative high-multiplicity vanishing engine (zero smuggling — identical mathematical operator: `dim(space of polynomials) > multiplicity × #points` + non-vanishing certificate!), construct and certify:
     - **Dvir–Saraf–Sudan–Kopparty High-Multiplicity Finite-Field Kakeya Lower Bounds** (explicit multiplicity-$m$ polynomial certificates proving $|K| \ge \binom{q + n - 1}{n} \to (q/2)^n$ tightness improvements as $m$ grows from $1 \to 2 \to 4$!), AND
     - **Exact Croot–Lev–Pach / Ellenberg–Gijswijt Slice-Rank Certificates** for $3$-AP-free sets in $\mathbb{F}_3^n$ and $\mathbb{F}_5^n$ (exact rank decomposition certificates verifiable in pure integer arithmetic!).

3. **Part 3 — `SOP-27` Recursive "Why?" Peeling (From Stepanov to Bedrock):**
   - Peel Layer 1 → Bedrock: *Why does raising vanishing multiplicity $m$ AND inserting Frobenius shifts $X^q$ turn a trivial degree bound ($O(q)$) into a square-root cancellation bound ($O(\sqrt{q})$), and why does this exact same Frobenius-plus-multiplicity mechanism power hyperelliptic curves, Artin–Schreier character sums, AND finite-field Kakeya?* Trace down to the exact algebraic bedrock (Riemann–Roch / Bézout degree-vs-dimension pigeonhole + Frobenius inseparability $\frac{d}{dX}(X^q) \equiv 0 \pmod p$!).

4. **Independent Standalone C11 `__int128` Verifier & `>=80`-Mutant R5 Suite:**
   - Write an independent zero-shared-code standalone C11 verifier (`gcc -O3 -Wall -Wextra -Werror`, overflow-checked, `ASan+UBSan` clean!) that reads the emitted JSON certificates and independently verifies: exact $\mathbb{F}_q$ arithmetic, non-vanishing $\Phi \not\equiv 0$, exact degree bound, exact Hasse-derivative vanishing to order $m$ at every curve point, exact Kakeya multiplicity constraints, and exact slice-rank factorizations!
   - `>=80` distinct R5 structural/degree/multiplicity/characteristic/non-vanishing mutants rejected `100%` by BOTH Python and C11 across `-I -B`, `-I -O -B`, `-I -B -W error` (zero bare `assert`s!), `3×` byte-identical stdout, and `sha256sum -c SHA256SUMS`.

## Clean Public Hygiene (New Public Repo Ready!)
- Initialize clean Git repo on `main` with a crisp, publication-grade `README.md`, `THEORY.md`, `LICENSE` (MIT), clean module layout, tests, C11 verifier, and `SHA256SUMS` (do NOT push to GitHub yet).
- ZERO internal IDs (`Wave 4*`, `Track S*`, `SOP-*`, `CS-*`, `LPI-*`, `#7xxx`), ZERO `[REDACTED_SECRET:unix_home_path]` paths in tracked files, ZERO model/vendor names, ZERO secrets.
- Write a concise (`<=28`-line) executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4E_STEPANOV_CERTS_DEC11.md` with repo path, commit SHA, exact curves/bounds/Kakeya/slice-rank certificate summary, sharpness gaps vs Weil, `SOP-27` bedrock, Python+C11 mutant counts, `ASan/UBSan`, `3×` determinism, peak RSS, and `SHA256SUMS` digest.
