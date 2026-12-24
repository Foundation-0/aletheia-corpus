Build, verify, and ship a Pure-`Init` Lean 4 (`v4.36.0`, `[]`-axiom, `leanchecker --fresh RC=0`, `0` warnings) + exact-$\mathbb{Z}/\mathbb{Q}$ study in `Foundation-0/incentre-lattices` closing the unformalized Section 5 directional stability gap noted in `mgpai22/math` (`odd-polygon-hulls/REVIEW.md:32`):

Study path: `studies/odd-polygon-spectral-stability`
Target repo: `Foundation-0/incentre-lattices`
Branch name: `feat/odd-polygon-spectral-stability-lean`
Worktree CWD: `$HOME/.cache/aletheia-work/incentre_odd_polygon_s5`

Primary certified reference inputs (read these first, do NOT copy internal paths or IDs into the repo):
1. `$HOME/Projects/expedition/scratch/mgpai22_odd_polygon_s5/verify_odd_polygon_s5.py` (`1,152/1,152` exact algebraic checks, `CERT_SHA256=a1e2cc13985102d2fc4a6d6f27cf7b80fb7b452562f67b7422e41ceb1d2d00c6`).
2. `$HOME/.cache/aletheia-work/mgpai22_math_portal/odd-polygon-hulls/results/odd-polygon-hulls/REVIEW.md` and the Section 5 theorems in its LaTeX/source files.
3. Existing study layout in `Foundation-0/incentre-lattices` (`studies/` sibling directories, `README.md`, CI workflows).

Mathematical & Formalization Requirements (ALL Pure-`Init`, ZERO `Mathlib`, ZERO `sorry`, ZERO `axiom`, ZERO `propext`, ZERO `Classical.choice`, ZERO `Quot.sound` — EVERY theorem `#print axioms` MUST report `[]`!):
1. **Exact $\mathbb{Q}(\sqrt{5})$ & Radical-Tower Algebraic Engine for $k = 5$:**
   - Implement exact $\mathbb{Z}/\mathbb{Q}$ algebraic arithmetic in $\mathbb{Q}(\sqrt{5})$ (exact pairs `(a, b)` representing `a + b*sqrt(5)`) and exact quadratic extensions over $\mathbb{Q}(\sqrt{5})$ for $\eta_5 = \frac{1}{2}\tan(\pi/5) = \frac{1}{2}\sqrt{5-2\sqrt{5}}$ and $\cot(\pi/10) = \sqrt{5+2\sqrt{5}}$.
   - Formally prove in Lean (`[]` axioms):
     - Exact pentagon area coefficient $\alpha_5 = \frac{15 + 7\sqrt{5}}{200}$ and its exact quadratic minimal polynomial.
     - Exact quartic minimal polynomial of $\eta_5$: $16x^4 - 40x^2 + 5 = 0$, positivity / interval separation, and $\eta_5^2 = \frac{5 - 2\sqrt{5}}{4}$.
     - Exact quartic minimal polynomial of the spectral gap $\gamma_5 = \cot(\pi/10) + \eta_5 = \frac{\sqrt{5}}{2}\sqrt{5+2\sqrt{5}}$: $16x^4 - 200x^2 + 125 = 0$.
     - Exact $5\times 5$ circulant sine kernel $S_{ij} = \sin(|i-j|\pi/5)$ spectrum over $\mathbb{Q}(\sqrt{5}, \sqrt{5-2\sqrt{5}}, \sqrt{5+2\sqrt{5}})$: $\lambda_0 = \cot(\pi/10)$, $\lambda_1 = \lambda_4$, $\lambda_2 = \lambda_3 = -\eta_5$, exact spectral ordering $\lambda_1 = \lambda_4 < \lambda_2 = \lambda_3 = -\eta_5 < 0 < \lambda_0$.
     - Exact $k=5$ Parseval identity and **Sharp Directional Stability Theorem**: for all $w \in \mathbb{Q}^5$ (and exact ordered-ring vectors) with $L = \sum_{i=0}^4 w_i$,
       $$\eta_5 \left\|w - \frac{L}{5}\mathbf{1}\right\|_2^2 \le \frac{L^2}{5}\cot\!\left(\frac{\pi}{10}\right) - w^\top S w,$$
       with **exact equality** on the balanced run vector $w = \frac{L}{5}\mathbf{1}$ AND on the extremal $r = 2$ Fourier mode (zero-sum eigenvector), plus an explicit **sharpness witness / counterexample** proving that replacing $\eta_5$ by $\eta_5 + \varepsilon$ for any $\varepsilon > 0$ fails on the extremal mode!
2. **Universal Odd-$k$ ($k \ge 3$ odd) Algebraic Circulant & Telescoping Spectral Stability Framework (Pure-`Init`!):**
   - Formulate a clean, non-vacuous algebraic interface (`OddCirculantKernel` / `TrigTable` over an ordered commutative ring / `Rat` / `Int`) encoding the exact finite trigonometric identities ($2\sin(m\theta)\cos(\phi) = \sin(m\theta+\phi) + \sin(m\theta-\phi)$, symmetry, discrete orthogonality of Fourier modes, and cosine monotonicity on $1 \le r \le (k-1)/2$).
   - Prove universally for ALL odd $k \ge 3$:
     - Exact telescoping eigenvalue identity $\lambda_r \cdot (\cos(2\pi r/k) - \cos(\pi/k)) = \sin(\pi/k)$ for $r = 0, 1, \dots, k-1$,
     - $\lambda_0 = \cot(\pi/(2k)) > 0$,
     - Strict sign separation $\lambda_r < 0$ for all $1 \le r \le k-1$,
     - Exact spectral minimum $\min_{1\le r \le k-1}(-\lambda_r) = -\lambda_{(k-1)/2} = \frac{1}{2}\tan(\pi/k) = \eta_k$,
     - Universal Parseval quadratic-form stability theorem:
       $$\eta_k \left\|w - \frac{L}{k}\mathbf{1}\right\|_2^2 \le \frac{L^2}{k}\lambda_0 - w^\top S w,$$
     - Exact equality characterization (iff all non-extremal zero-sum modes vanish) AND universal sharpness obstruction (no constant $> \eta_k$ holds across all $w$).
   - Instantiate the algebraic interface concretely (with zero vacuity!) for $k = 5$ (and exact rational/algebraic instances for $k = 3$ and $k = 7, 9, 11$ via verified Chebyshev/cyclotomic algebraic polynomials or exact rational interval bounds).
3. **Standalone Exact Python Verifier (`verify_odd_polygon_spectral_stability.py`):**
   - Zero bare `assert`s (raise `ValueError` / explicit counters).
   - Passes `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).
   - Exact algebraic verification for $k = 5$ in $\mathbb{Q}(\sqrt{5})$ + cyclotomic / Sturm / exact interval certification for $k = 5, 7, 9, 11$, matched-null perturbed-mode sharpness tests, and deterministic JSON certificate (`ODD_POLYGON_SPECTRAL_STABILITY_CERT.json`) + `SHA256SUMS`.
4. **Verification, Hygiene & Shipping:**
   - Build Lean under `flock /tmp/lean_build.lock lake build` (`v4.36.0`, NO `-j 1`, zero warnings).
   - Run `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh <RootModule>` -> MUST exit `0`.
   - Verify EVERY theorem's axioms are `[]` (`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`).
   - Run `$HOME/.local/bin/aletheia audit-check studies/odd-polygon-spectral-stability` -> MUST `PASS`.
   - Prose in `README.md` and PR description MUST follow Raz's voice (clear, direct, British/technical clarity, author **Ahraz Arifuddin**, zero stock intros, zero internal IDs like `HWI-*`/`LPI-*`/`SOP-*`/`Track S*`/`EXP-*`, zero host paths, zero AI/vendor/CLI mentions, zero `Co-Authored-By` trailers). Cite `mgpai22/math` (`odd-polygon-hulls`) cleanly as the open problem / Section 5 formalization motivation.
   - Commit on branch `feat/odd-polygon-spectral-stability-lean`, push (`git push -q -u origin feat/odd-polygon-spectral-stability-lean`), and open the PR on `Foundation-0/incentre-lattices` using `gh pr create --body-file - <<'EOF'`.
5. **Write Receipt:**
   Write a concise `<=15` line receipt to `$HOME/Projects/expedition/scratch/incentre_odd_polygon_s5_pr_receipt.txt` containing:
   - `PR_URL=...`
   - `COMMIT_SHA=...`
   - `LEAN_THMS=...` (all `[]`)
   - `LEANCHECKER_FRESH=RC0`
   - `PY_CHECKS=...`
   - `PY_3X_PARITY=PASS`
   - `CERT_SHA256=...`
   - `SHA256SUMS=PASS`
   - `AUDIT_CHECK=PASS`
   - `KEY_THEOREMS=...`
