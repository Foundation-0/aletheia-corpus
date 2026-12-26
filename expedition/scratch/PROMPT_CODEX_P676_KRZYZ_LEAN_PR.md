You are a frontier pure-mathematics Lean 4 formalizer working under the Aletheia Method (`V0` deterministic ship for our branch-protected org repo `Foundation-0/math0`).

### Mission
Formalize the **exact-$\mathbb{Q}$ Carathéodory–Schur & transcendental-free Laguerre–Taylor envelope for the Krzyż conjecture ($n = 2\dots 6$)** from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p676_krzyz_schur_laguerre/` in **Pure-`Init` Lean `v4.36.0`** (`[]` axioms, `0` `sorry`, `0` `native_decide`, `leanchecker --fresh RC=0`) and ship a clean PR to `Foundation-0/math0` (`projects/krzyz-schur-laguerre/`, branch `feat/krzyz-schur-laguerre-envelope`).

### Primary Inputs (Read First!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p676_krzyz_schur_laguerre/verify_p676_krzyz_schur_laguerre.py`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p676_krzyz_schur_laguerre/P676_KRZYZ_SCHUR_LAGUERRE_CERT.json`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p676_krzyz_schur_laguerre/FINDINGS.md`

Match the exact sign conventions, $e_{\mathrm{hi}}$, $A_n(t)$ definitions, and minimal Taylor degrees $M_2=4, M_3=6, M_4=8, M_5=9, M_6=11$ from `verify_p676_krzyz_schur_laguerre.py` (audit every algebraic identity carefully — if anything in the Python script has a minor quirk or uses unseeded `random.seed`/`random.randint`, fix the repo copy to use deterministic rationals or `random.Random(7)` so `audit-check` reports `0` unseeded RNG warnings AND bit-identical `3x -I` JSON!).

### Target Theorems in `KrzyzSchurLaguerreEnvelope.lean` (Pure `Init` ONLY, Lean `v4.36.0`, NO Mathlib)
Build a self-contained exact-integer / cleared-denominator rational library in Pure `Init` (no `Classical`, no `propext`, no `Quot.sound`, no `Lean.ofReduceBool`, no `sorry`, no `native_decide`) and prove **universal** algebraic theorems (not just finite point checks!):

1. **Carathéodory–Schur Real Toeplitz Verblunsky–Szegő Factorization (Universal over $\mathbb{Z}$ / cleared $\mathbb{Q}$):**
   - Exact $2\times 2$, $3\times 3$, and $4\times 4$ real symmetric Toeplitz determinants under the Schur parameterization ($c_1 = \alpha_1$, $c_2 = \alpha_1^2 + (1-\alpha_1^2)\alpha_2$, and $c_3$ via the exact Schur recursion):
     - $\det T_2 = 1 - \alpha_1^2$ (nonnegative for $|\alpha_1| \le 1$).
     - $\det T_3 = (1 - \alpha_1^2)^2 (1 - \alpha_2^2)$ (explicitly independent of $\alpha_3$; nonnegative for $|\alpha_1|, |\alpha_2| \le 1$; vanishes iff $|\alpha_1| = 1$ or $|\alpha_2| = 1$).
     - $\det T_4 = (1 - \alpha_1^2)^3 (1 - \alpha_2^2)^2 (1 - \alpha_3^2)$ (nonnegative for $|\alpha_1|, |\alpha_2|, |\alpha_3| \le 1$; sharp boundary characterization).
2. **Exact Real $n=2$ Carathéodory–Schur Krzyż Envelope (Universal $\forall t > 0, |\alpha_1| \le 1, |\alpha_2| \le 1$):**
   - Using the exact rational formula for $A_2(t, \alpha_1, \alpha_2)$ from `verify_p676_krzyz_schur_laguerre.py`:
     - Regime I ($0 < t \le 2$): $|A_2(t, \alpha_1, \alpha_2)| \le 2 t$, with exact attainment at $\alpha_1 = 0, \alpha_2 = \pm 1$ (2-fold symmetric extremizer).
     - Regime II ($t \ge 2$): $|A_2(t, \alpha_1, \alpha_2)| \le 2 t (t - 1)$, with exact attainment at $\alpha_1 = \pm 1$ (1-atom extremizer).
     - Exact crossover at $t = 2$: $2t = 2t(t-1)$ and strict dominance on each side.
3. **1-Atom Laguerre-Associated Polynomials $A_n(t)$ & Recurrence (Universal polynomial identities):**
   - Exact cleared-denominator integer polynomials matching $A_1(t), \dots, A_8(t)$ in `verify_p676_krzyz_schur_laguerre.py`.
   - Universal Laguerre 3-term recurrence $n A_n(t) = (2n - 2 - 2t) A_{n-1}(t) - (n - 2) A_{n-2}(t)$ proved identically for all $t$ for $n = 2\dots 8$.
   - Exact $n=2$ 1-atom critical polynomial $t^2 - 3t + 1 = 0$ with exact rational bracket $t_* = \phi^2 \in (\frac{2618}{1000}, \frac{2619}{1000})$ (sign change proved exactly over $\mathbb{Z}$).
   - Exact $n=3$ 3-fold symmetric extremizer: at $\alpha_1 = \alpha_2 = 0, \alpha_3 = \pm 1$, $A_3(t, 0, 0, \pm 1) = \mp 2 t$ (matching the exact Krzyż bound $2/e$ at $t=1$).
4. **Universal Transcendental-Free Polynomial Positivity Certificates for ALL $t > 0$ ($n = 2, 3, 4, 5, 6$, ZERO `Real.exp`!):**
   - Define the integer-cleared polynomial $P_{n,M}^\pm(t)$ representing $2 T_M(t) \pm e_{\mathrm{hi}} A_n^{\text{1-atom}}(t)$ (matching the exact $e_{\mathrm{hi}}$ from `verify_p676_krzyz_schur_laguerre.py`).
   - Prove **UNIVERSALLY for ALL rationals $t = p/q > 0$ ($p, q \in \mathbb{N}, p > 0, q > 0$)** that BOTH $P_{n, M_n}^+(p/q) > 0$ AND $P_{n, M_n}^-(p/q) > 0$ for each $(n, M_n) \in \{(2, 4), (3, 6), (4, 8), (5, 9), (6, 11)\}$!
   - **Clean proof technique (100% Pure `Init`, `[]` axioms, fast kernel check!):**
     For any univariate polynomial $Q(t)$ strictly positive on $(0, \infty)$, partition $(0, \infty)$ into a small list of rational intervals $(0, a_1], [a_1, a_2], \dots, [a_{k-1}, a_k], [a_k, \infty)$ (typically just 1 to 4 intervals!):
     - On $[a_k, \infty)$: expand $Q(a_k + u) = \sum c_j u^j$ with all $c_j \ge 0$ and $c_0 > 0$ (or $c_d > 0$).
     - On $[a, b]$: write the Bernstein / homogenized form $Q(t) \cdot (b-a)^d = \sum_{j=0}^d B_j (t - a)^j (b - t)^{d-j}$ with all $B_j > 0$ (or $\ge 0$ with at least one strict term for $t \in (a,b]$)!
     - Prove ONE general reusable Pure-`Init` lemma `bernstein_pos` / `shifted_tail_pos` over `Int` (cleared denominators: $q^d Q(p/q)$ with $p, q > 0$), then instantiate it cleanly for all 10 polynomials $P_{n, M_n}^\pm$ ($n = 2\dots 6$)!
   - **Sharpness of Minimal Taylor Degree $M_n$:** For EVERY $n \in \{2, 3, 4, 5, 6\}$, ALSO prove an explicit rational witness $t_0 = p_0/q_0 > 0$ where either $P_{n, M_n - 1}^+(t_0) \le 0$ or $P_{n, M_n - 1}^-(t_0) \le 0$! That certifies $M_2=4, M_3=6, M_4=8, M_5=9, M_6=11$ are **EXACTLY MINIMAL** (both universal sufficiency at $M_n$ and sharp failure at $M_n - 1$!).
   - **Certified Peak Ratios $\rho_n < 1$:** Using the same universal positivity method (with tighter scale factors $\rho_n^{\text{hi}}$ matching `FINDINGS.md`: e.g. $84/100, 76/100, 69/100, 65/100, 62/100$ or tighter exact rationals), prove universally $\forall t > 0$, $|A_n^{\text{1-atom}}(t)| < \rho_n^{\text{hi}} \cdot \frac{2}{e_{\mathrm{hi}}} T_{M_n}(t)$ for $n = 2\dots 6$ (certifying strictly decreasing certified envelopes $< 2/e$)!

### Repository & Shipping Steps
1. Clone/work in a fresh temp clone `/tmp/math0_p676_krzyz`:
   - `git clone https://github.com/Foundation-0/math0.git /tmp/math0_p676_krzyz`
   - Create branch `feat/krzyz-schur-laguerre-envelope` off `origin/main`.
2. Create folder `projects/krzyz-schur-laguerre/` containing:
   - `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`)
   - `lean/lakefile.lean` (Pure `Init`, library `KrzyzSchurLaguerreEnvelope`)
   - `lean/lake-manifest.json` (`{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "lakeDir": ".lake"}`)
   - `lean/.gitignore` (`.lake/`)
   - `lean/KrzyzSchurLaguerreEnvelope.lean`
   - `verify_krzyz_schur_laguerre.py` (clean standalone exact-$\mathbb{Q}$ verifier upgraded from `verify_p676_krzyz_schur_laguerre.py` with `0` unseeded RNG warnings, `0` bare `assert`s, `0` hardcoded paths, generating `KRZYZ_SCHUR_LAGUERRE_CERT.json` bit-identically under `python3 -I -B`, `-I -O -B`, `-I -B -W error`, AND verifying all Bernstein/shifted-tail certificates used in Lean!)
   - `KRZYZ_SCHUR_LAGUERRE_CERT.json`
   - `README.md` (clean, concise prose in Ahraz Arifuddin's voice — no stock hype, no internal IDs like `P676`/`Track`/`SOP`/`LPI`/`EXP`, no AI/vendor/model/CLI names, no `/home/` paths, honest `Law-4` scope stating exact rational/algebraic scope vs real-analytic Krzyż problem).
3. **Mandatory Verification Gates (ALL MUST PASS!):**
   - Acquire Lean lock cleanly: `flock /tmp/lean_build.lock bash -lc 'cd /tmp/math0_p676_krzyz/projects/krzyz-schur-laguerre/lean && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh KrzyzSchurLaguerreEnvelope'` (DO NOT pass `-j 1` to `leanchecker` on `v4.36.0`!).
   - Verify EVERY top-level `theorem` in `KrzyzSchurLaguerreEnvelope.lean` has `#print axioms <thm>` -> `'...' does not depend on any axioms` (`[]` axioms, `0` `sorry`, `0` `native_decide`).
   - Run 3x `-I` Python parity on `verify_krzyz_schur_laguerre.py` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and verify bit-identical SHA-256 of `KRZYZ_SCHUR_LAGUERRE_CERT.json` and `all_checks_passed: true`.
   - Run `"$HOME/.local/bin/aletheia" audit-check --safety-scan /tmp/math0_p676_krzyz/projects/krzyz-schur-laguerre/` and verify `status=PASS`, `leak_count: 0`, `bare_assert_count: 0`, `unseeded_rng_warning_count: 0`, `pycache_count: 0`.
   - Confirm `0` internal IDs (`P676`, `SOP-`, `LPI-`, `EXP-`, `Track S`, `AUDIT-`, model/CLI names) and `0` `/home/` paths across all files in `projects/krzyz-schur-laguerre/`.
4. Commit cleanly, push branch `feat/krzyz-schur-laguerre-envelope` to `origin` (`git push -q -u origin feat/krzyz-schur-laguerre-envelope`), and open PR on `Foundation-0/math0` using `gh pr create` (clean `apros` prose, no internal IDs/model names).
5. Write a compact receipt (`<=25` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p676_krzyz_math0_lean_pr_receipt.txt` with PR URL, branch, commit SHA, exact theorem count, `#print axioms []` count, `leanchecker --fresh` RC, 3x `-I` SHA-256, and `audit-check` status.
