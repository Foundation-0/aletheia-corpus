# Wave 4M — NEW PARALLEL RESEARCH REPO: `Foundation-0/tropical-certs` (Exact-Q & C11 `__int128` Tropical Linear Algebra, Karp Cycle-Mean, Tropical Determinant / Primal-Dual Assignment & ReLU Tropical-Region Certifier)

You are an autonomous frontier tropical-geometry, combinatorial-optimization & systems researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4m-tropical-certs` (target new public repo: `Foundation-0/tropical-certs`, branch `main`).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=1`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`), keep peak RSS `<250 MiB`.
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Build a zero-float, bit-exact, independently verified Python (`fractions.Fraction` / `int`) + standalone C11 (`__int128`) tropical algebra & piecewise-linear geometry certifier uniting four exact tropical operators:

1. **Exact-$\mathbb{Q}$ Max-Plus / Min-Plus Spectral Theory (Karp's Theorem + Dual Potential Certificates):**
   - Given a weighted directed graph $A \in (\mathbb{Q} \cup \{-\infty\})^{n \times n}$, compute AND certify its exact rational max-plus eigenvalue $\lambda^* = \max_{\text{cycle } C} \frac{w(C)}{|C|}$ via a **zero-float dual certificate**:
     - An explicit critical cycle $C^*$ achieving $w(C^*)/|C^*| = \lambda^*$ (lower bound), AND
     - An explicit rational potential vector $x \in \mathbb{Q}^n$ satisfying $A_{ij} + x_j \le \lambda^* + x_i$ for ALL edges $(i,j)$ (exact Farkas/Howard upper bound — checked in $O(|E|)$ without running Karp!).
   - Certify the exact **critical graph**, cyclicity index, and exact Kleene-star shortest-path matrix $A^* = \bigoplus_{k=0}^{n-1} A^{\otimes k}$ when $\lambda^* \le 0$, plus explicit negative/positive-cycle refutations when $A^*$ diverges.
2. **Exact-$\mathbb{Q}$ Tropical Determinant (Permanent) & Tropical Singularity / Primal-Dual Hungarian Certificates:**
   - Given $M \in \mathbb{Q}^{n \times n}$, certify $\operatorname{tdet}(M) = \max_{\sigma \in S_n} \sum_i M_{i,\sigma(i)}$ via exact primal permutation $\sigma^*$ AND exact dual potentials $(u, v) \in \mathbb{Q}^n \times \mathbb{Q}^n$ satisfying $u_i + v_j \ge M_{ij}$ with equality on $\sigma^*$.
   - Certify exact **tropical singularity** ($\sigma_1 \ne \sigma_2$ both attaining $\operatorname{tdet}(M)$, i.e. the tropical hypersurface locus!) vs **tropical nonsingularity** (strict second-best gap $\Delta = \operatorname{tdet}(M) - \operatorname{tdet}_2(M) > 0$, certified constructively!).
3. **Exact-$\mathbb{Q}$ Newton-Polygon Subdivisions, Viro Dual Graphs & ReLU Neural-Network Linear-Region Counting:**
   - For bivariate/trivariate tropical polynomials $f(x) = \max_{\alpha \in S} (c_\alpha + \langle \alpha, x \rangle)$ with exact rational coefficients, certify the **regular unimodular / mixed Newton subdivision** via exact lifting heights & dual tropical vertices (rational linear-system intersections where $\ge d+1$ affine forms tie for maximum!).
   - Connect directly to **exact ReLU network tropical geometry** (Zhang–Naitzat–Lim): express a small exact-$\mathbb{Q}$ 2-layer ReLU network $N(x) = \sum_k w_k \max(0, a_k^\top x + b_k)$ as a difference of convex tropical polynomials $F(x) - G(x)$, certify exact linear-region count, witness interior points strictly inside EVERY certified region, and exhibit an exact rational counterexample showing how two parameter-identical-norm ReLU networks achieve sharply different region counts depending on arrangement generality!
4. **Standalone Zero-Dependency C11 (`__int128` Overflow-Checked) Independent Verifier:**
   - Implement `csrc/tropical_cert.c` (`-O3 -Wall -Wextra -Werror`, zero shared code with Python) verifying EVERY Karp eigenvalue/potential certificate, Kleene star, tropical determinant primal-dual certificate, tropical singularity/nonsingularity gap, Newton subdivision dual vertices, and ReLU linear-region witness set!
   - Compile & pass `-O3` and `-fsanitize=address,undefined`, verifying `100%` exact parity with Python + `100%` kills across `>=120` distinct source & certificate mutants.
5. **Recursive "Why?" Peeling (`WHY_ANALYSIS.md`, clean scientific prose):**
   - Peel WHY min-plus/max-plus duality reduces graph eigenvalues, linear assignment, Newton subdivisions, and ReLU neural-network expressivity to the SAME Maslov dequantization / Legendre–Fenchel convex-conjugate bedrock, stopping cleanly at formal bedrock (LP strong duality / Farkas lemma, tropical semiring idempotency $a \oplus a = a$, Zaslavsky hyperplane-arrangement bound). State honest novelty (`N0` classical theorems vs `N1` zero-float unified dual-certificate verifier + C11 engine).

## Mandatory Verification Gates
- Clean `README.md`, `LICENSE` (MIT), `WHY_ANALYSIS.md`, pure-Python package + CLI passing `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` identically.
- Real mutation testing killing **100%** of `>=120` distinct mutants identically in Python, C11 `-O3`, and C11 `ASan/UBSan`.
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean git commit on `main`.

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4M_TROPICAL_CERTS_DEC11.md` with repo path, commit SHA, manifest SHA-256, exact certified numbers/counterexamples, C11 parity/speed, mutant kill counts, peak RSS, and honest novelty tags (`N0`/`N1`).
