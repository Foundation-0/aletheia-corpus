# Build & Self-Publish `Foundation-0/spectral-graph-expander-certs` (Exact Ramanujan Bounds, Expander Mixing Lemma, Cheeger–Buser Cuts, Cayley Expanders & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Foundation-0/spectral-graph-expander-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/spectral-graph-expander-certs`.

## Mathematical Core (Zero-Shared-Code Exact Rational/Integer Algebraic Certificates + Obstructions)
Establish exact, denominator-cleared rational and integer algebraic certificates for **spectral graph theory & expander graphs**:
1. **Exact Cleared-Denominator Ramanujan & Alon–Boppana Certificates:**
   - For finite $d$-regular graphs (complete graphs $K_{d+1}$, Petersen graph $d=3$, Paley graphs $P(q)$ for $q \equiv 1 \pmod 4$, Ramanujan Cayley graphs on $\mathbb{Z}/p\mathbb{Z}$ and $\mathrm{PSL}_2(\mathbb{F}_q)$, hypercubes $Q_d$, and $d$-regular random/circulant families), verify exact integer adjacency matrices $A$, exact rational characteristic polynomials / integer Rayleigh-quotient / trace-moment certificates $\operatorname{tr}(A^{2k})$ without floating-point eigen-solvers!
   - Certify the exact **Ramanujan bound** $\lambda^2 \le 4(d - 1)$ for all nontrivial eigenvalues of Paley / Ramanujan graphs (via exact integer Sturm / characteristic-polynomial sign checks and squared spectral-radius certificates!), AND exact **non-Ramanujan obstructions** (e.g., hypercube $Q_d$ for $d \ge 4$, disconnected/weakly-connected $d$-regular dumbbell graphs) where an explicit integer test vector $v \perp \mathbf{1}$ proves $\frac{(v^\top A v)^2}{(v^\top v)^2} > 4(d-1)$ in exact $\mathbb{Q}$!
   - Certify exact **Alon–Boppana asymptotic lower-bound witnesses** via closed-walk count lower bounds $\operatorname{tr}(A^{2k}) \ge n \cdot W_{2k}(T_d)$ (exact Catalan/tree walk counts on the infinite $d$-regular tree $T_d$!).
2. **Exact Expander Mixing Lemma (EML) Certificates:**
   - For every pair of vertex subsets $(S, T)$ across tested graphs, certify exact integer/rational verification of the **Expander Mixing Lemma**:
     $$\left| e(S, T) - \frac{d |S| |T|}{n} \right|^2 \le \lambda^2 \, |S| |T| \left(1 - \frac{|S|}{n}\right) \left(1 - \frac{|T|}{n}\right)$$
     cleared of all square roots and floating-point approximations!
   - Construct exact **tightness witnesses** (bipartite/Paley/strongly regular graphs achieving exact EML equality!) and exact **weak-expander mixing failure witnesses** (graphs with sparse cuts violating Ramanujan EML envelopes).
3. **Exact Cheeger–Buser Isoperimetric & Conductance Certificates:**
   - Certify exact rational edge expansion $h(G) = \min_{0 < |S| \le n/2} \frac{e(S, V \setminus S)}{d |S|}$ (exact exhaustive/cut certificates on small/medium graphs and certified witness cuts on larger graphs!) satisfying the exact cleared-denominator **discrete Cheeger–Buser double inequality**:
     $$\frac{\mu_2}{2d} \le h(G) \le \sqrt{\frac{2\mu_2}{d}} \iff \mu_2 \le 2d\, h(G) \;\land\; d\, h(G)^2 \le 2 \mu_2$$
     where $\mu_2 = d - \lambda_2$ is the exact Fiedler Laplacian spectral gap!
   - Construct explicit **bipartite anti-expansion / eigenvalue $-d$ obstruction witnesses** (proving $\lambda_n = -d$ forces period-2 random-walk non-convergence while lazy walk $\frac{1}{2}(I + \frac{1}{d}A)$ restores contraction!).
4. **Exact Random-Walk Mixing & Binary32 Orthogonality Drift Obstructions:**
   - Certify exact rational lazy-walk $L_2$-distance decay $\|P^t x - \pi\|_2^2 \le \lambda_{\mathrm{lazy}}^{2t} \|x - \pi\|_2^2$ in `fractions.Fraction`, AND exhibit explicit **binary32 / binary64 power-iteration Krylov loss-of-orthogonality** witnesses where $\mathbf{1}$-component drift corrupts $\lambda_2$ estimates on near-disconnected graphs unless exact deflation is enforced!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` dense/CSR adjacency-matrix power & batched Rayleigh / EML cut-matrix evaluation (`e(S, T)` and $v^\top A v$ / $\|A v\|_2^2$ exact integer kernels) with **zero differing bits** across scalar, AVX2, and AVX-512F!
  2. Exact `int64_t` batched lazy-walk integer-scaled state propagation ($2d$-scaled recurrence $x_{t+1} = d x_t + A x_t$) across scalar, AVX2, and AVX-512F (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/spectral-graph-expander-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Foundation-0/spectral-graph-expander-certs` (`gh repo create Foundation-0/spectral-graph-expander-certs --public --description "Exact rational, Sturm/Rayleigh, and AVX-512F certificates for Ramanujan graphs, expander mixing, and Cheeger-Buser bounds"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8D_SPECTRAL_GRAPH_EXPANDER_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
