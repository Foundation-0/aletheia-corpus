# Task: Pure-Math Unification — Quantized Stratification, Orthogonal L1/L2 Tube Conservation & Puiseux Bit-Loss Laws (`Foundation-0/math0`)

You are executing an autonomous, CPU-only (`< 150 MiB` RAM, zero GPU, zero local Lean `lake build`) exact-operator pure-mathematics strike for **`Foundation-0/math0`**.

## Mandatory Constraints
1. **Pure Mathematical Rigor & Zero Vocabulary Smuggling (Laws 3, 4, 5):** State and prove every theorem cleanly on its own mathematical terms (convex geometry, lattice/Ehrhart geometry, orthogonal group $O(N)$ norm-ratio extremals, real algebraic geometry / Puiseux discriminants, and finite-precision rounding lattices). Tag every result honestly (`N0` classical inequalities/identities vs `N1` exact-$\mathbb{Q}$ certificates, extremal constructions, sharp bit-loss / domain-pullback ratios, and counterexamples).
2. **NO LOCAL `lake build`:** Host RAM is constrained (`MemAvailable ~1 GiB`), so **`LAKE_BUILDS=0`**! Do NOT invoke `lake` or `lean` locally! Check `Foundation-0/math0` repo structure and CI workflows first so your PR fits cleanly into `Foundation-0/math0` (matching pure Python exact-$\mathbb{Q}$ / markdown proof studies or existing non-Lean / Python-verified study paths without breaking any repo CI!).
3. **Strict Hygiene & `apros` Writing Gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing ANY prose (`README.md`, proof report, PR body). Author git commits as `Ahraz Arifuddin <shahid@askaconsult.com>`. Zero internal IDs (`M2ML-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `CS-*`, `K-*`, `AUDIT-*`, `TANGENTIAL-*`, `BAYT-*`, `#45xx`), zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero secrets, zero AI/model/vendor names, zero `Co-Authored-By` trailers.
4. **Resource & Verification Caps:** CPU-only Python (`< 150 MiB` RAM), `GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`, `WEIGHTS=0`. Clone `https://github.com/Foundation-0/math0.git` into `$HOME/.cache/aletheia-work/math0-quantized-caustic-geometry`, inspect `git log -n 10 --stat` and `.github/workflows/` to match `Foundation-0/math0` conventions and CI, create branch `feat/quantized-caustic-geometry` from `main`, push & open PR on `Foundation-0/math0`, verify CI, then `rm -rf` the clone (`CLEANUP_OK=YES`). Zero bare `assert` statements; verify `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) and `$HOME/.local/bin/aletheia audit-check <pr_subdir> --safety-scan` (`PASS`, `0` findings).

## Mathematical Objectives (Exact Proofs, Exact-Q Certificates & Sharp Extremal Constructions)
Unify finite-precision boundary-crossing phenomena across linear/tropical hyperplanes, polynomial/spectral discriminants, and coordinate-change preconditioners into four exact theorems with independent zero-shared-code exact-$\mathbb{Q}$ verification:

1. **Theorem 1 — Exact $\ell_\infty$-Box Slab & Ehrhart Lattice Crossing Law on Hyperplanes and Tropical Fan Walls:**
   - Given a decision hyperplane $\Sigma = \{x \in \mathbb{R}^N : a^\top x = c\}$ ($a \in \mathbb{Q}^N \setminus \{0\}$) and coordinatewise uniform quantizer $\mathcal{Q}_\Delta$ with cell half-width $h = \Delta/2$:
     - Prove exact worst-case sign-flip tube $\mathcal{T}_h(\Sigma) = \{x : |a^\top x - c| \le h \|a\|_1\}$ (exact sharp attainment at $\delta = \pm h \operatorname{sgn}(a)$!).
     - Prove exact $\ell_2$-slab half-width $w_2(a) = h \frac{\|a\|_1}{\|a\|_2}$ and exact lattice-cell crossing counts on finite integer grids $\mathbb{Z}^N \cap [0, M]^N$ (verified by exact enumeration vs rational hyperplane-slice volume formulas!).
     - Extend explicitly to codimension-1 **tropical max-fan walls** $\Sigma_{ij} = \{x : (a_i - a_j)^\top x = c_j - c_i\}$: exact box-stability radius $r(x) = \min_{j \ne i^*} \frac{(a_{i^*} - a_j)^\top x + (c_{i^*} - c_j)}{\|a_{i^*} - a_j\|_1}$, proving exact tightness at codimension-1 walls and tie-breaking ambiguity on codimension-2 ridges!

2. **Theorem 2 — Exact Orthogonal $O(N)$ $\ell_1 / \ell_2$ Conservation & No-Free-Lunch Preconditioning Theorem:**
   - For ANY orthogonal basis change $Q \in O(N)$ (including Walsh–Hadamard $H_N$ for $N = 2^k$, Householder reflections, and PCA rotations) applied before coordinatewise quantization $\mathcal{Q}_h^{(Q)}(x) = Q \mathcal{Q}_h(Q^\top x)$:
     - Prove the exact **$\ell_1 / \ell_2$ Orthogonal Conservation Bounds**:
       $$\|a\|_2 \le \|Q^\top a\|_1 \le \sqrt{N}\,\|a\|_2,$$
       with exact attainment of the lower bound iff $Q^\top a$ is 1-sparse (axis-aligned, e.g., $Q$ aligns a basis vector with $a$) and exact attainment of the upper bound iff $Q^\top a$ is flat ($|(Q^\top a)_i| = \|a\|_2/\sqrt{N}$ for all $i$, e.g., $H_N e_1$!).
     - **Exact Dual Extremal / No-Free-Lunch Corollary:** Prove that Walsh–Hadamard rotation $H_{2^k}$ shrinks the worst-case boundary-crossing slab width by the maximal factor **`\sqrt{N}`** on flat normals $a = (1, \dots, 1)^\top$ **AND simultaneously inflates it by the exact same factor `\sqrt{N}`** on 1-sparse axis-aligned normals $a = e_1$!
     - **Exact Randomized Rademacher-Hadamard Expectation Bound vs Deterministic Adversarial Normals:** Compute exact rational averages over all $2^N$ sign-flips $D \in \{\pm 1\}^N$ for $N = 2, 4, 8$ ($\mathbb{E}_D \|H_N D a\|_1$ via exact enumeration in $\mathbb{Q}$!), proving exact shrinkage on flat/dense vectors and exact inflation on 1-sparse vectors (explaining mathematically why randomized Hadamard helps dense/heavy-tailed vectors while losing to per-row/axis scaling on coordinate-aligned vectors!).

3. **Theorem 3 — Exact Puiseux Multiplicity Bit-Loss Law at Order-$n$ Discriminant Singularities:**
   - For a 1-parameter polynomial or matrix family $P(u; \varepsilon) = u^n - c\,\varepsilon + O(\varepsilon u)$ coalescing at an order-$n$ singular/fold/branch point ($n=1$ transverse, $n=2$ quadratic fold / EP2 / double root, $n=3$ cubic cusp / EP3):
     - Prove exact rational upper and lower Puiseux brackets for root/eigenvalue splitting $|\Delta u| = \Theta(\varepsilon^{1/n})$, showing that $b$-bit parameter precision ($\varepsilon = 2^{-b}$) retains at most **$b / n$** effective root bits — an exact **$(1 - 1/n)b$-bit catastrophic precision tax**!
     - Construct explicit exact-$\mathbb{Q}$ / Sturm-verified witnesses for $n = 1, 2, 3, 4$ (including exact $n\times n$ companion/Jordan block perturbations $J_n + \varepsilon E_{n,1}$ whose characteristic polynomial is $\lambda^n - \varepsilon = 0$!).

4. **Theorem 4 — Exact Diffeomorphism Pullback Ratio & Domain-Selection Boundary ($\Psi: U \to V$):**
   - For any smooth rational diffeomorphism $\Psi: U \to V$ preserving a constraint cone $\mathcal{C}$ (e.g., Cayley map $Y \mapsto S = (I - Y)(I + Y)^{-1}$ mapping $\operatorname{Re} Y \succeq 0$ onto $\|S\|_2 \le 1$, log-map $v \mapsto \log v$ mapping $\mathbb{R}_{>0}$ onto $\mathbb{R}$, and Cholesky/principal-axis factorization $M = R^\top R$ mapping general $R$ onto $M \succeq 0$):
     - Prove exact first-order pullback tube-distortion ratio and exact algebraic crossover locus where domain-$U$ quantization strictly preserves cone feasibility (`0` boundary violations) yet loses to domain-$V$ quantization in metric distortion outside a compact sublevel set (exact-$\mathbb{Q}$ rational witnesses for Cayley $y \mapsto (1-y)/(1+y)$, Cholesky $r \mapsto r^2$, and log $t \mapsto e^t$!).

5. **Mandatory Recursive "Why?" Peeling to Mathematical Bedrock (`ANALYSIS.md`):**
   - Include a dedicated section peeling *"Why?"* down to mathematical bedrock (Banach-Mazur / John ellipsoid distance $\sqrt{N}$ between $\ell_\infty$ and $\ell_2$ balls, Puiseux ramification index $n$ at branch divisors, and non-convexity of coordinate rounding on curved manifolds), explicitly including `BEDROCK_MARKER: YES`.

## Repository Packaging & Shipping (`Foundation-0/math0`)
1. Inspect `Foundation-0/math0` conventions & CI workflows (ensure ZERO Lean build requirement is broken by our PR — check whether `math0` CI builds Lean automatically on PRs or runs Python/general checks cleanly!). Create a clean self-contained study directory on branch `feat/quantized-caustic-geometry`.
2. Include `README.md` (`apros` voice, honest `N0`/`N1` tags), `ANALYSIS.md` (`BEDROCK_MARKER: YES`), standalone exact-$\mathbb{Q}$ certificate & verifier script(s), and compact deterministic JSON certificate (`WEIGHTS=0`).
3. Verify `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) and `$HOME/.local/bin/aletheia audit-check <dir> --safety-scan` (`PASS`, `0` findings).
4. Commit (`Ahraz Arifuddin <shahid@askaconsult.com>`), push, open PR on `Foundation-0/math0` via `gh pr create --body-file - <<'EOF'` (`apros` voice), check CI status, and `rm -rf $HOME/.cache/aletheia-work/math0-quantized-caustic-geometry` (`CLEANUP_OK=YES`).

## Compact Receipt (Mandatory)
Write a concise `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_quantized_caustic_geometry_receipt.txt` containing:
- `PR_URL`, `BRANCH`, `COMMIT_SHA`, `CI_STATUS`
- Exact theorem & witness numbers (Ehrhart/lattice counts, $O(N)$ $\ell_1/\ell_2$ exact Hadamard averages for $N=2,4,8$, Puiseux $n=1,2,3,4$ Jordan/Sturm brackets, Cayley/Cholesky/log pullback crossovers)
- `VERIFY_3X_I=PASS`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS (0 findings)`, `BEDROCK_MARKER=YES`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`
