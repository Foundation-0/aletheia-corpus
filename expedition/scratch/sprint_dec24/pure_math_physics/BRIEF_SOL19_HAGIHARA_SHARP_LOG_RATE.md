# SOL-19 · Package Sharp Logarithmic Rate & Positive-Octant Existence for Third-Order Linear Recurrences (`q_0 = 1/27` Regime)

## Primary Sources (Read In Full Before Writing Anything)
1. Exact theorem, proof sketch, & verification notes (Section 9, lines 142-157, plus lines 322-end):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/ASTRA94_BATCH4_FULL_REPORT.md`
2. Exact reference verification script (Section 9 checks):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/verify_batch4_secondlook.py`
3. Earlier Wave-2 theorem & notation reference (read-only background to make sure every definition of `B(n-1)`, `V`, `Q`, `a(n)`, `q_0 = 1/27` matches the original theorem accurately; keep this bundle 100% self-contained and free of internal IDs!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus52_conjectures_wave2/`
4. External writing discipline (MANDATORY for ALL `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Target Directory
Create a completely self-contained, PR-ready verification bundle inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hagihara_sharp_log_rate/`

## Mathematical Scope (Self-Contained, Rigorous, Zero Gaps!)
Package, prove in full analytic + algebraic detail, and independently verify in exact arithmetic (`int`, `fractions.Fraction`, `math.isqrt` ONLY):
1. **Complete Telescoping & Forward/Inverse 3-Variable Positive-Cone System:**
   - Exact definition of `g_n = 3^n f_n`, `x_n = g_n`, `y_n = -\Delta g_n`, `z_n = V_n`, `b_n = B(n-1)`, `a_n = 1 - 27 Q(n) - b_n` (verify exact index conventions from the primary sources and state every hypothesis explicitly!).
   - Exact forward transition `(X, Y, Z) = (x - y, y - z - b x, z - a x)` and exact equivalence to the third-order linear recurrence `f_{n+3} = f_{n+2} + P(n) f_{n+1} + Q(n) f_n`.
   - Exact inverse step: `x = (X + Y + Z)/(27 Q)`, `y = Y + Z + (a + b) x`, `z = Z + a x` (verify exact matrix product `M_{inv} M_{fwd} = I` identically over exact multivariate polynomials/rationals!).
   - Exact **Closed Positive-Octant Preservation** on a sufficiently late tail when `Q(n) > 0` (`a_n >= 0`, `a_n + b_n >= 0`, `27 Q(n) > 0`), and rigorous nested-cone pullback proof of **existence** of a nontrivial ultimately positive solution whenever `Q` is eventually positive under the theorem's hypotheses (proving the pulled-back closed cones in projective `S^2_+` are nonempty, compact, nested -> intersection nonempty -> nonzero nonnegative trajectory with `x_n > 0` eventually!).
2. **Exact Negative-`V` Exclusion & Strict Tail Monotonicity:**
   - Prove rigorously why on any ultimately positive tail, `z_n = V_n` is decreasing (`z_{n+1} = z_n - a_n x_n <= z_n`) and cannot become strictly negative (otherwise `y_n` and `x_n` force a sign change), and why `B(n-1)` is essential in the telescoping functional.
3. **Exact Sharp Logarithmic Rate (`a(n) ~ \kappa / n^j`, `\kappa > 0`, `j \in \{1, 2\}`):**
   - With `h_n = a_n^{1/3}` and Lyapunov functional `L_n = x_n + y_n / h_n + z_n / h_n^2`:
     - Prove the exact algebraic identity at fixed `h`:
       `X + Y/h + Z/h^2 = (1 - h) L - (b / h) x`
       (verified symbolically from first principles — ZERO self-comparison!).
     - Prove the exact `h`-update error bound when replacing `h_n` by `h_{n+1}` (`h_n / h_{n+1} = 1 + O(1/n)`), show why `b = O(a)` makes `-(b/h) x = O(h^2) L` (and why the `j = 1` vs `j = 2` orders `h_n ~ \kappa^{1/3} n^{-j/3}` dominate `1/n` because `j/3 <= 2/3 < 1`!), AND prove BOTH upper and lower comparison inequalities showing `x_n` stays comparable to `L_n` (or prove the exact two-sided asymptotic squeeze via `L_n` and the nonnegative coordinates `(x_n, y_n, z_n)` — make sure the step from `\log L_n` to `\log x_n = \log(3^n f_n)` is 100% airtight with ZERO gap!!).
     - Conclude the exact sharp logarithmic rate:
       $$\log(3^n f_n) \sim -\frac{\kappa^{1/3}}{1 - j/3}\, n^{1 - j/3}$$
       for EVERY ultimately positive solution in the `q_0 = 1/27` regime with `a(n) ~ \kappa / n^j` (`\kappa > 0`, `j \in \{1, 2\}`).
4. **Concrete Exact Arithmetic Witnesses Across Both Regimes (`j = 1` and `j = 2`, plus boundary/failure checks):**
   - Exact rational families for `j = 1` and `j = 2` where the forward/inverse cone preservation, `L_{n+1}/L_n` exact rational inequalities (using integer cube-root brackets `math.isqrt` / binary search for rational `h_lo <= a_n^{1/3} <= h_hi` — ZERO floating point!), backward cone pullback producing a strictly positive tail solution, and finite-`n` convergence of `\log(3^n f_n) / (-(\kappa^{1/3}/(1-j/3)) n^{1-j/3})` (bounded in exact rational arithmetic via `exp`/`log` rational brackets or exact geometric comparison bounds!) are verified live!
   - Also include a concrete sharpness/counterexample check showing why `B(n-1)` is essential (what fails if `B(n)` is used instead) and what happens when `Q(n) < 0` eventually.

## Clean Public Architecture & All 5 Hardened Verification Rules (Applying Every Recent Audit Lesson!)
1. **Clean Public Filenames (zero internal tracking tokens in filenames, code, or prose!):**
   - `README.md`, `MANUSCRIPT.md`
   - `verify_sharp_log_rate.py` (primary verifier: exact `int`/`Fraction`/`math.isqrt` ONLY, zero self-comparisons, `--check` default read-only, `--write` refreshes certificate)
   - `independent_oracle.py` (genuinely independent algorithms & independent exact polynomial/cone/recurrence arithmetic — zero shared helper imports!)
   - `mutate_sharp_log_rate.py` (strictly separates `semantic_mutants` [source-logic mutations, >= 28 meaningful mutations killed by BOTH primary & oracle] from `certificate_mutants` [>= 8 certificate-tamper refusals], PLUS >= 6 exception crash controls INCLUDING `ValueError`, `TypeError`, `KeyError`, `RuntimeError`, `ZeroDivisionError`, `OSError` all verifying `crash_as_kill == 0`!)
   - `verify_bundle.py` (master runner: `--check` default strictly read-only, `--write` seals; binary `read_bytes` manifest check rejecting CRLF tampering; symlinked `--root` rejection via `os.lstat` BEFORE `.resolve()`; `TMPDIR`-inside-root guard; rejects unlisted files/dirs/dangling symlinks; AST exactness scan across ALL `.py` files catching floats, `float()`, `int ** negative`, `math.sqrt`/`math.log`, etc.; 3-mode parity check `-I -B`, `-I -O -B`, `-I -B -W error`; ZERO internal tracking prefix lists embedded in `verify_bundle.py`!)
   - `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`
2. **Mandatory Verification Before Writing Receipt (Under `PYTHONDONTWRITEBYTECODE=1`):**
   - `apros` gate on ALL `.md` files:
     `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> MUST pass **`0` failure(s), `0` warning(s)**!
   - `python3 -I -B verify_bundle.py --write` -> exit 0.
   - `verify_bundle.py --check` under `-I -B`, `-I -O -B`, and `-I -B -W error` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA changes!
   - Test `--check` on a real `chmod -R a-w` (`0444/0555`) read-only temp copy (then `chmod -R u+w && rm -rf`), relative `--root`, AND symlinked `--root` refusal!
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK covering EVERY file except `SHA256SUMS.txt` itself.
   - Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
   - Do NOT push branches or open a PR yet (blinded frontier audit runs next!).
3. Write a concise `<= 22`-line receipt with exact file inventory, primary/oracle check counts, separate `semantic_mutants` vs `certificate_mutants` & `crash_as_kill=0` counts, 3-mode stdout SHA256, `0444` RO + relative + symlink-root check results, `apros 0/0`, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHARP_LOG_RATE_PKG_RECEIPT.md`
