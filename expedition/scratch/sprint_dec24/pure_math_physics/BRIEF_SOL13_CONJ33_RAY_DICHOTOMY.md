# SOL-13 · Package Exact Positive-Ray Dichotomy for Hagihara Conjecture 3.3 Failure Side & Errata Fixes (All 5 Hardened R4 Rules)

## Primary Sources (Read In Full Before Writing Anything)
1. Exact proof, errata, & theorem statement (Section 10, lines 158-206, plus verification record):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/ASTRA94_BATCH4_FULL_REPORT.md`
2. Exact reference verification script (Section 10 checks):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/verify_batch4_secondlook.py`
3. Background merged study (`Foundation-0/math0#512` if helpful for consistent notation/citations):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0/studies/` (check any `hagihara` directories for exact terminology/references only; keep this bundle 100% self-contained!)
4. External writing discipline (MANDATORY for ALL `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Target Directory
Create a completely self-contained, PR-ready R4 verification bundle inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hagihara_conj33_ray_dichotomy/`

## Mathematical Scope (Self-Contained, Rigorous, Zero Gaps!)
Package and independently verify the complete **Exact Positive-Ray Dichotomy on the Failure Side of Hagihara Conjecture 3.3** plus all three errata fixes:
1. **Main Theorem (Exact Positive-Ray Dichotomy on the Failure Side):**
   Under the third-order linear recurrence `f_{n+3} = f_{n+2} + P(n) f_{n+1} + Q(n) f_n` with `Q(n) != 0` and standard asymptotic hypotheses when condition (II) fails strictly:
   - **An ultimately positive solution exists if and only if `Q(n)` is eventually positive.**
   - **When `Q(n)` is eventually positive, the set of initial data `(f_0, f_1, f_2)` yielding an ultimately positive solution is precisely ONE OPEN RAY on a one-dimensional line!**
   - **When `Q(n)` is eventually negative, NO nonzero solution is eventually of either weak sign** (every nonzero solution changes strict sign infinitely often).
2. **Every Algebraic Reduction & Proof Component Verified Live in Exact Arithmetic (`int`, `fractions.Fraction`, `math.isqrt` ONLY):**
   - **Unbounded negative `Q -> -infty` comparison:** Exact 3-step substitution identity bounding `f_6 <= -(L-3)f_2 - (L-2)f_1 - 2L f_0 < 0` for `P <= 1`, `Q <= -L` (`L > 3`), nonzero nonnegative `(f_0, f_1, f_2)`.
   - **`e = 0` regime:** Exact polynomial identity `27(r_0 + p_0^3) = (1+s)^2 s^3 (s-2)` (`s = sqrt(1+3 p_0)`, `a = (1+s)/3`, `r_0 = a^3 - a^2 - p_0 a`), implying `chi(-p_0) > 0`, `z < -p_0`, `u = (1-z)/2 > 0`, `|u+iv|^2 - z^2 = -p_0 - z > 0`, including `z = 0`.
   - **Triple-root regimes (`e = -1, -2, -3`):** Exact matrix transformations via `g = 3^n f`, `Delta^3 g = A g + B Delta g` (`A = 9P+27Q+2`, `B = 9P+3`), exact `1/n` coefficient matrix at `e = -3` (`(0,1,0),(0,1,1),(9p_3+27q_3, 9p_2, 2)`), shift `gamma = 1+tau` yielding `tau^3 - s tau - C` with `s = 1+9p_2`, `C = 9p_2+9p_3+27q_3`, and exact discriminant `-4s^3 - 27C^2` / two-sided bound `-2t^3 <= C <= 2t^3`!
   - **Double-root regimes (`e = -1, -2`):** Exact symbolic/exact-rational verification of the refined block-matrix rows `N_0, N_1, N_2` in `(Y_0, Y_1, Y_2)` with `mu = -beta/k^3 + alpha/k^4`, `nu = alpha/k`, `B_p = -beta/k + alpha/k^2`, `B_v = beta - alpha/k`, observable `g = (1+nu/k^2)Y_0 - Y_1/k + (mu/k + 1/k^2)n^{-m}r`, slow-block correction discriminant `4s(q_2+b)/(a^4 k^2) < 0` (`e=-2`), conjugation equalizing diagonal `(0, c x)` at `c x / 2` (`e=-1`), gap coefficients `-p_1/4` and `-p_1/4 - alpha_1/8` at `a = 1`, AND the exact forcing cancellation `b_n + (1-k)b_n/k - b_n/k = 0` establishing `o(n^{-m})` ratio decay!
   - **Orientation & cleared 2D determinant identity:** Exact verification of the block upper triangular orientation and `det(companion) = Q` giving eventual successive sign ratio `sign Q` on the unique avoiding line.
   - **Concrete Exact Numerical/Symbolic Witnesses Across Regimes:** Explicit witness families covering `Q > 0` (exact positive-ray trajectory + non-ray sign-changing trajectory), `Q < 0` (universal sign changes), `z = 0` zero-limit boundary, triple-root boundary `y = n+1, P = -1/3 - 1/(9y^2), Q = (1 + y^{-2} + y^{-3})/27` (`p_2=-1/9, p_3=2/9, q_3=-1/27, s=C=0`), `s=2, C=4` (`disc = -400`), W8 coupling-product witness (`k=3/2, beta_1=9/4, alpha_1=-9/8`, leading coefficients `-mu_1=8/9`, `beta_1 - 2 alpha_1/k = 15/4`, giving exact order `n^{-5/2}`, NOT `O(n^{-3})`), AND explicit strict integer-type guard rejecting `False == 0` (`isinstance(x, int) and not isinstance(x, bool)`)!

## Deliverables & ALL 5 Hardened R4 Rules (Bake In From Step 1!)
1. **`verify_conj33_dichotomy.py`**:
   - Exact integer/rational arithmetic (`int`, `fractions.Fraction`, `math.isqrt` ONLY; zero floats, zero bare `assert`s, zero external dependencies).
   - Strictly READ-ONLY in default / `--check` mode (NEVER writes/touches certificates unless `--write` is passed; rejects `{}`/`null`/tampered/symlinked certificates!).
   - Recomputes every algebraic identity, block-matrix entry, discriminant, determinant, and finite-recurrence witness LIVE from first principles (ZERO typed-in lookup results!).
2. **`independent_oracle.py`**:
   - Genuinely independent zero-shared-code exact verifier (ZERO shared imports, ZERO copied helper functions, genuinely distinct mathematical algorithms — e.g., independent exact multivariate rational polynomial arithmetic / direct matrix multiplication / distinct recurrence evaluations — independently recomputing EVERY certificate value and algebraic identity from scratch!).
3. **`mutate_conj33_dichotomy.py`**:
   - `>= 28` genuine semantic mathematical/logic mutations (NEVER editing assertions! Mutate recurrence coefficients, polynomial identity signs/constants, block-matrix formulas `mu/nu/B_p/B_v`, forcing cancellation `1-k`, two-sided cubic bound `-2t^3 <= C <= 2t^3`, W8 order coefficients, `bool` vs `int` guard, and certificate entries).
   - Verify kills on **BOTH** `verify_conj33_dichotomy.py` AND `independent_oracle.py` (cannot pass with zero oracle kills!), reporting source-logic semantic kills separately from certificate-tamper checks.
   - Structured crash accounting: unexpected exceptions (`ValueError`, `TypeError`, `KeyError`, `RuntimeError`, `ZeroDivisionError`, etc.) MUST NEVER count as semantic kills! Dynamically compute `crash_as_kill == 0` AND include explicit injected-exception crash-classifier controls.
4. **`run_r4.py`** supporting `--write`, `--check`, and `--root` (working cleanly with BOTH relative and absolute `--root`!):
   - **`--check` MUST be 100% unconditionally READ-ONLY** (zero mtime/SHA changes; passes cleanly on a real `chmod -R a-w` `0444/0555` copy!).
   - **`--write` tamper refusal:** verify any existing receipt/manifest first and refuse to overwrite an inconsistent seal (with clean documented semantics).
   - Enforces byte-identical stdout and empty stderr across `-I -B`, `-I -O -B`, and `-I -B -W error` on primary verifier, independent oracle, and mutation suite.
   - Enforces COMPLETE file inventory in `SHA256SUMS.txt` (every regular file except `SHA256SUMS.txt` itself, AND rejects unlisted extra files, unlisted subdirectories, and dangling symlinks!) + canonical non-null `R4_RECEIPT.json`.
   - Includes a real host-path (`/home/`, `/Users/`, `/tmp/`, drive/UNC paths) and internal-ID (`LPI-`, `ASTRA-`, `OPUS-`, `VIBE-`, `SOL-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `Track S`) hygiene scanner + dynamic probe count + refusal probes (making temp copies `chmod u+w` first if invoked from a `0444` RO tree!).
5. **`README.md` & `MANUSCRIPT.md`**:
   - Complete, self-contained, publication-grade mathematical manuscript with every definition, theorem, lemma, regime reduction, cone contraction, avoiding-line uniqueness, `o(n^{-m})` forcing cancellation, and orientation argument fully explicit and self-contained (zero handwaving, zero gaps, accurate literature attribution to Hagihara and prior `math0` studies without internal tracking tokens!).
   - Strictly follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (Raz's voice, zero em/en dashes or spaced `--`, zero internal IDs, zero `/home/` paths, zero `@`-mentions).
   - Verify:
     `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md`
     exits 0 with **`0` failure(s), `0` warning(s)**!
6. **Seal & Verify (Under `PYTHONDONTWRITEBYTECODE=1`):**
   - `python3 -I -B run_r4.py --write` -> exit 0.
   - `run_r4.py --check` under `-I -B`, `-I -O -B`, and `-I -B -W error` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA changes!
   - Test `--check` on a real `chmod -R a-w` (`0444/0555`) read-only temp copy (then `chmod -R u+w && rm -rf` temp copy!) AND test relative `--root`.
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK.
   - Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
   - NEVER run `leanchecker --help`.
   - Do NOT push branches or open a PR yet (blinded cross-family audit comes next).
7. Write a concise `<= 22`-line executive receipt (file inventory count, 3-mode R4 stdout SHA256, primary+oracle mutant kill counts, `crash_as_kill=0`, `apros 0/0`, `0444` RO check, `PYCACHE=0`) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/CONJ33_RAY_DICHOTOMY_PKG_RECEIPT.md`
