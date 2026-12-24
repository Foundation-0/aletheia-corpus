# Wave 4C — `Foundation-0/spectral-inertia` Deep Exact-$\mathbb{Q}(i)$ Higher-Moment, Complex-Hermitian & Sturm–Habicht Frontier

You are an autonomous frontier mathematician and exact-algorithms engineer (Aletheia Method Laws 1–5, R1–R5, SOP-9, SOP-25, SOP-27).

## Mission
Clone `https://github.com/Foundation-0/spectral-inertia.git` into `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4c-spectral-inertia` (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, ZERO pushes/PRs, ZERO Lean/Lake builds, peak RSS `<250 MiB`).

1. **Full Excavation (`SOP-9`):**
   - Inspect ALL branches, open issues (`gh issue list -R Foundation-0/spectral-inertia`), open PRs (`gh pr list -R Foundation-0/spectral-inertia`), and all existing exact $\mathbb{Q}(i)$ code/proofs/tests.
2. **Frontier Mathematical Breakthrough on Branch `feat/exact-hermitian-sturm-habicht` off `main` (strictly orthogonal to any open PR!):**
   - Push `Foundation-0/spectral-inertia` to the next level of exact algebraic spectral certification over $\mathbb{Q}(i)$ (ZERO float64 eigenvalues anywhere!):
     - **(a) Exact Complex-Hermitian Characteristic Polynomial & Faddeev–LeVerrier over $\mathbb{Q}(i)$:** Exact rational coefficients $p_A(\lambda) \in \mathbb{Q}[\lambda]$ (since Hermitian matrices have strictly real characteristic polynomials!), proving exact cancellation of all imaginary parts and certifying exact eigenvalue counts in arbitrary rational intervals $(a, b)$ via **exact Sturm–Habicht / Hermite quadratic-form inertia** (zero root-finding floats!).
     - **(b) Higher-Moment Hankel/Curto–Fialkow Spectral Rank & Gap Obstructions:** Sharpen existing spectral rank bounds via exact $k$-th moment Hankel matrix signatures ($\operatorname{In}(H_k)$) and exact Newton-identity / Cauchy–Schwarz / Samuelson–Wolkowicz–Styan sharp eigenvalue spread bounds, isolating exact minimal Hermitian counterexamples where lower-moment bounds fail while higher-moment Hankel inertia succeeds!
     - **(c) Non-Affine Complex-Hermitian Perturbation & Schur-Inertia Box Certifier:** Generalize Sylvester/Schur inertia $\operatorname{In}(M) = \operatorname{In}(A) + \operatorname{In}(D - B^* A^{-1} B)$ to exact parametric/non-affine Hermitian matrix families over rational boxes $[a_1, b_1] \times \cdots \times [a_m, b_m]$ (exact rational Bernstein / subresultant sign certificates guaranteeing constant inertia across the ENTIRE continuous box, plus sharp boundary bifurcation witnesses where an eigenvalue crosses $0$!).
3. **`SOP-27` Recursive "Why?" Peeling:**
   - Peel Layer 1 → Bedrock on why Hermitian spectra reduce to real Sturm–Habicht / Hankel signature forms (Hermite's theorem, real-rootedness via $A^* = A \implies \langle Ax, x \rangle \in \mathbb{R}$, exact discriminant-variety wall where simple eigenvalues collide or cross $0$).
4. **Independent Standalone C11 `__int128` Exact Verifier & `>=80`-Mutant R5 Suite:**
   - Independent zero-shared-code standalone C11 verifier (`gcc -O3 -Wall -Wextra -Werror`, overflow-checked, `ASan+UBSan` clean!) verifying characteristic polynomials, Sturm–Habicht inertia counts, Hankel moment rank bounds, and non-affine box certificates in exact integer arithmetic!
   - Both Python and C11 accept all valid certificates and reject `>=80` (`100%`) distinct mutants across `-I -B`, `-I -O -B`, `-I -B -W error` (zero bare `assert`s!), `3×` byte-identical stdout, and `sha256sum -c SHA256SUMS`.

## Clean Public Hygiene
- Commit cleanly on `feat/exact-hermitian-sturm-habicht` off `main` (NO pushes or remote PRs).
- ZERO internal IDs (`Wave 4*`, `Track S*`, `SOP-*`, `CS-*`, `LPI-*`, `#7xxx`), ZERO `[REDACTED_SECRET:unix_home_path]` paths in tracked files, ZERO model/vendor names, ZERO secrets.
- Write a concise (`<=28`-line) executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4C_SPECTRAL_INERTIA_DEC11.md` with checkout path, branch, commit SHA, exact theorems/obstructions/counterexamples, Python+C11 mutant counts, `ASan/UBSan`, `3×` determinism, peak RSS, and `SHA256SUMS` digest.
