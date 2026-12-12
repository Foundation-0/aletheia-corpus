# Wave 4F — NEW PARALLEL RESEARCH REPO: `Foundation-0/ramanujan-certs` (Zero-Float Exact-$\mathbb{Q}$ Ramanujan Graph, 2-Lift Interlacing, Ihara-Zeta & Signless-Laplacian Certifier)

You are an autonomous frontier mathematician and exact-algorithms engineer (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Mission
Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4f-ramanujan-certs` (target new public repo: `Foundation-0/ramanujan-certs`, `CPU-only`, `CUDA_VISIBLE_DEVICES=""`, ZERO pushes/PRs, ZERO Lean/Lake builds, peak RSS `<250 MiB`).

Build a **zero-floating-point, exact-$\mathbb{Q}$ + standalone C11 `__int128` spectral graph certification engine** unifying FOUR deep algebraic operators (directly braiding today's `incentre-lattices#118` signless Laplacian $Q(G) = dI + A(G)$, `math0#87` Rayleigh/Dirichlet networks, and `1337isnot1337/conway-99` SRG spectra!):

1. **Part 1 — Exact Zero-Float Ramanujan Certification via Sturm Sequences & Ihara Zeta (`Bass–Hashimoto`):**
   - For any $d$-regular graph $G$, prove and certify **without a single floating-point number** whether $G$ is **strictly Ramanujan** (every nontrivial eigenvalue satisfies $\lambda^2 \le 4(d-1)$!) using:
     - Exact integer Faddeev–LeVerrier characteristic polynomial $p_A(x) \in \mathbb{Z}[x]$ factored cleanly over $\mathbb{Q}$ by dividing out $(x - d)$ (and $(x + d)$ iff $G$ is bipartite!),
     - Exact **Sturm sequence root-counting on the exact algebraic interval $[-2\sqrt{d-1}, +2\sqrt{d-1}]$** using exact squared-polynomial substitution / exact $\mathbb{Q}(\sqrt{d-1})$ Sturm arithmetic (so ZERO numerical rounding error EVEN when an eigenvalue sits arbitrarily close to $2\sqrt{d-1}$!!), AND
     - Exact **Bass determinant formula** for the Ihara zeta function $\zeta_G(u)^{-1} = (1 - u^2)^{|E|-|V|} \det\bigl(I - u A + (d-1) u^2 I\bigr)$, certifying the **Graph Riemann Hypothesis** (all nontrivial poles lie strictly on $|u| = (d-1)^{-1/2}$!) via exact Schur–Cohn / Bistritz / Jury integer stability tests!
   - Certify canonical families (`K_n`, `K_{d,d}`, Petersen, Heawood, Coxeter, Hoffman–Singleton `srg(50,7,0,1)`, Higman–Sims, Paley graphs `P(q)` for $q = 5, 13, 17, 29, 37, 41$, Lubotzky–Phillips–Sarnak `LPS(p, q)` Cayley graphs!) AND explicitly exhibit **near-Ramanujan counterexamples** where naive float64/tolerance checks misclassify a non-Ramanujan graph or a barely-Ramanujan graph!

2. **Part 2 — Constructive Exact-$\mathbb{Q}$ Bilu–Linial / Marcus–Spielman–Srivastava (MSS) 2-Lift & Matching-Polynomial Interlacing Certifier:**
   - Implement exact integer computation of the **matching polynomial** $\mu_G(x) = \sum_k (-1)^k m_k(G) x^{n-2k} \in \mathbb{Z}[x]$ (whose roots are proved by Heilmann–Lieb to satisfy $|\lambda| \le 2\sqrt{d-1}$!) and the **exact signed 2-lift characteristic polynomial** $p_{A_s}(x)$ for edge signings $s \in \{\pm 1\}^{|E|}$!
   - Certify the exact **MSS expected characteristic polynomial identity** $\mathbb{E}_{s \in \{\pm 1\}^E}[p_{A_s}(x)] = \mu_G(x)$ over ALL $2^{|E|}$ signings on small base graphs AND constructively find & certify **exact Ramanujan signed 2-lifts** of $K_4, K_5, K_6, K_{3,3}, K_{4,4}$, Petersen, and Heawood graphs (proving $\lambda_{\max}(A_s) \le 2\sqrt{d-1}$ via exact integer Sturm certificates — ZERO float64!)!
   - Measure the exact empirical fraction of signings that achieve the Bilu–Linial / MSS Ramanujan bound vs non-Ramanujan signings, exposing exact structural obstructions where bipartite vs non-bipartite lifts behave differently!

3. **Part 3 — Exact Signless-Laplacian $Q(G) = dI + A(G)$ & Bipartiteness / Odd-Cycle Frustration Certifier (`incentre-lattices#118` Law-5 Bridge):**
   - Certify exact $\lambda_{\min}(Q(G)) = 0 \iff G$ has a bipartite component via exact integer rank/nullspace of the unsigned incidence matrix $M(G)$ (`Q(G) = M(G)^T M(G)`), AND certify the **exact Ramanujan lower bound on crystal shear rigidity**: for EVERY non-bipartite $d$-regular Ramanujan graph, $\lambda_{\min}(Q(G)) \ge d - 2\sqrt{d-1} = (\sqrt{d-1} - 1)^2$ (exact algebraic proof + exact rational Sturm certificates showing strict positivity for every $d \ge 3$!!)!

4. **Part 4 — `SOP-27` Recursive "Why?" Peeling (Unified Graph-RH / MSS / Crystal-Frustration Bedrock):**
   - Peel Layer 1 → Bedrock: *Why does $2\sqrt{d-1}$ govern BOTH the universal-cover tree spectral radius (Kesten–McKay), the Graph Riemann Hypothesis critical circle $|u| = (d-1)^{-1/2}$, the Heilmann–Lieb matching polynomial root bound, AND the Ramanujan non-bipartite crystal shear gap $(\sqrt{d-1}-1)^2$?* Trace cleanly to the exact $(d-1)$-branching universal cover tree $T_d$ + Chebyshev-of-the-second-kind orthogonality bedrock (zero metaphysics!).

5. **Independent Standalone C11 `__int128` Verifier & `>=80`-Mutant R5 Suite:**
   - Independent zero-shared-code standalone C11 verifier (`gcc -O3 -Wall -Wextra -Werror`, overflow-checked, `ASan+UBSan` clean!) verifying exact characteristic polynomials, Sturm root counts, Bass–Ihara Graph-RH stability, MSS matching-polynomial / 2-lift Ramanujan certificates, and signless-Laplacian spectral gaps!
   - `>=80` distinct R5 structural/signing/Sturm/Ihara/bipartite mutants rejected `100%` by BOTH Python and C11 across `-I -B`, `-I -O -B`, `-I -B -W error` (zero bare `assert`s!), `3×` byte-identical stdout, and `sha256sum -c SHA256SUMS`.

## Clean Public Hygiene (New Public Repo Ready!)
- Initialize clean Git repo on `main` with a crisp, publication-grade `README.md`, `THEORY.md`, `LICENSE` (MIT), clean module layout, tests, C11 verifier, and `SHA256SUMS` (do NOT push to GitHub yet).
- ZERO internal IDs (`Wave 4*`, `Track S*`, `SOP-*`, `CS-*`, `LPI-*`, `#7xxx`), ZERO `[REDACTED_SECRET:unix_home_path]` paths in tracked files, ZERO model/vendor names, ZERO secrets.
- Write a concise (`<=28`-line) executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4F_RAMANUJAN_CERTS_DEC11.md` with repo path, commit SHA, exact certified Ramanujan graphs + 2-lifts + near-Ramanujan counterexamples + signless-Laplacian $(\sqrt{d-1}-1)^2$ bridge, `SOP-27` bedrock, Python+C11 mutant counts, `ASan/UBSan`, `3×` determinism, peak RSS, and `SHA256SUMS` digest.
