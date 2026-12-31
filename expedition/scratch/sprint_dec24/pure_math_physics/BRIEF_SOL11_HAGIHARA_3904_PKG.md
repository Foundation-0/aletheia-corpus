# SOL-11 · Package Exact Full-Real Positivity Theorem for Hagihara's Sequence ($t \ge \alpha$) & Errata Fixes (All 5 Hardened R4 Rules)

## Primary Sources (Read In Full Before Writing Anything)
1. Exact proof & theorem statement (Section 8, lines 101-141, plus relevant lines of the verification record):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/ASTRA94_BATCH4_FULL_REPORT.md`
2. Exact reference verification script (Section 8 checks):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/verify_batch4_secondlook.py`
3. Earlier merged study for accurate errata/upgrade cross-reference (`Foundation-0/math0#511`, read `README.md` & `PROOF_REPORT.md` only as needed):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0/studies/hagihara-example-3-7-sign-changes/`
4. External writing discipline (MANDATORY for ALL `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Target Directory
Create a completely self-contained, PR-ready R4 verification bundle inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hagihara_3904_exact_positivity/`

## Mathematical Scope (Self-Contained, Rigorous, Zero Gaps!)
Package and independently verify the complete theorem and both errata fixes for the Hagihara sequence
`f_n(t) = sum_{k=0}^{floor(n/2)} t^k * binom(2n-k, n+k) * binom(n, k)` (`n >= 0`, real `t`):
1. **Main Theorem (Exact Positivity Characterization for ALL Real `t`):**
   `f_n(t) > 0 for every n >= 0  <==>  t >= alpha`, where `alpha` is the unique real root of `p(t) = (1+t)^3 - 27 t^2` (`alpha in (-1/2, 0)` — certify exact tight rational bracket and uniqueness on `R` via Sturm/derivative sign!).
   - **Sufficiency (`alpha <= t < 0`):** Exact constant-term identity `f_n(t) = CT_w (1/w + 2 + (1+t)w + t w^2)^n`, real-valued contour `w = r(c) e^{i theta}` where `(1+t)r^2 + 2 t c r^3 = 1` (`c = cos theta`), exact sum-of-squares algebraic proof of `L'(c) = 2[(1 + t c r^3)^2 + t^2 r^6 (1 - c^2)] / (r^3 B_0) > 0` modulo the radial equation, strict positivity of the lower endpoint `L(-1) > 0`, exact cancellation of `d log r`, integral moment representation `f_n(t) = (1/(2 pi)) int_0^{2 pi} L(cos theta)^n d theta` (showing `f_n(t)` are moments of a positive measure on a compact positive interval), and rigorous dominated-convergence limit as `t -> alpha^+`.
   - **Necessity (`t < alpha`):** Prove BOTH strict signs recur infinitely often WITHOUT any false modulus-dominance assumption! Verify the exact polynomial identity `p(t) - 27 t^2 g(w) = (1+t+3tw)^2 (1+t-6tw)` where `phi(w) = w lambda(w)` and `g(w) = w phi'(w) - phi(w)`, verify `g(w) < 0` on `w >= 0` for `-1 < t < alpha` and directly for `t <= -1`, and complete the Lagrange inversion + growth contradiction (if `F` were entire, `w` bounded by cubic root bound contradicts `w'(0)=1`) + Pringsheim argument cleanly with zero gaps.
   - **Finite Exact Witnesses:** Verify exact `f_n(t) = CT lambda^n` as polynomials in `Z[t]` up to `n = 24`, verify exact rational Hankel positivity (`det H_m > 0` for `m <= 8`) at rational sample points in `(alpha, 0)` (and `t = 0`), and verify explicit sign-change witnesses (`f_n(t) < 0` and recurring sign flips) at exact rational sample points `t < alpha` (including `t` just below `alpha` and `t = -1/2`).
2. **Both Errata Fixes to Earlier Archive (`math0#511`):**
   - **Erratum 1 (Ramified Branch at `t = -1/2`):** Exact algebraic verification at `t = -1/2`, `v = 1/w`, `z = v^2 / D` (`D = v^3 + 2v^2 + v/2 - 1/2`), `F = D / (v^3 - v/2 + 1)`: `z` has order 2 while `F` has linear coefficient `1/4`, confirming the ramified branch at zero (restricting L5 strictly to the Taylor germ!).
   - **Erratum 2 (Exact Unique Modulus-Dominance Crossover for `t < alpha`):** Write `s = -t`, `B = s^2 + 22s + 1`, `C = 22s^2 + 22s + 4`, `d^3 = s(4s+1)/4`; verify the exact polynomial identity `B^3 s(4s+1) - 4 C^3 = 4s^8 + 265s^7 - 36706s^6 - 83201s^5 - 134408s^4 - 87337s^3 - 27386s^2 - 4223s - 256`, prove strictly increasing monotonicity after dividing by `s^6` on `s > 0`, and certify exact tight rational bracketing of the unique crossover `s_0` (proving discriminant alone does NOT imply real-root modulus dominance for `s < s_0`!).

## Deliverables & ALL 5 Hardened R4 Rules (Bake In From Step 1!)
1. **`verify_hagihara_positivity.py`**:
   - Exact integer/rational arithmetic (`int`, `fractions.Fraction`, `math.isqrt` ONLY; zero floats, zero bare `assert`s, zero external dependencies).
   - Strictly READ-ONLY in default / `--check` mode (NEVER writes/touches certificates unless `--write` is passed; rejects `{}`/`null`/tampered certificates!).
   - Recomputes every algebraic identity, polynomial coefficient, Hankel determinant, root bracket, and witness LIVE from first principles (ZERO typed-in lookup results!).
2. **`independent_oracle.py`**:
   - Genuinely independent zero-shared-code exact verifier (ZERO shared imports, ZERO copied helpers, genuinely distinct mathematical algorithms — e.g., multivariate rational polynomial evaluation / Bareiss fraction-free determinant / different recurrences or direct binomial vs Laurent multiplication / distinct Sturm or rational-interval checks — independently recomputing EVERY certificate value and identity from scratch!).
3. **`mutate_hagihara_positivity.py`**:
   - `>= 28` genuine semantic mathematical/logic mutations (NEVER editing assertions! Mutate polynomial coefficients, binomial indices, radial equation terms, sum-of-squares coefficients, factorization `p - 27t^2 g`, crossover polynomial coefficients, `t=-1/2` branch coefficients, Hankel checks, and certificate entries).
   - Verify kills on **BOTH** `verify_hagihara_positivity.py` AND `independent_oracle.py` (cannot pass with zero oracle kills!).
   - Structured crash accounting: unexpected exceptions (`ValueError`, `TypeError`, `KeyError`, `RuntimeError`, `ZeroDivisionError`, etc.) MUST NEVER count as semantic kills! Dynamically compute `crash_as_kill == 0` AND include explicit injected-exception crash-classifier controls.
4. **`run_r4.py`** supporting `--write`, `--check`, and `--root` (working cleanly with BOTH relative and absolute `--root`!):
   - **`--check` MUST be 100% unconditionally READ-ONLY** (zero mtime/SHA changes; passes cleanly on a real `chmod -R a-w` `0444/0555` copy!).
   - **`--write` tamper refusal:** verify any existing receipt/manifest first and refuse to overwrite an inconsistent seal (with clean documented semantics).
   - Enforces byte-identical stdout and empty stderr across `-I -B`, `-I -O -B`, and `-I -B -W error` on primary verifier, independent oracle, and mutation suite.
   - Enforces COMPLETE file inventory in `SHA256SUMS.txt` (every regular file except `SHA256SUMS.txt` itself, AND rejects unlisted extra files, unlisted subdirectories, and dangling symlinks!) + canonical non-null `R4_RECEIPT.json`.
   - Includes a real host-path (`/home/`, `/Users/`, `/tmp/`, drive/UNC paths) and internal-ID (`LPI-`, `ASTRA-`, `OPUS-`, `VIBE-`, `SOL-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `Track S`) hygiene scanner + `--check` refusal probes (making temp copies `chmod u+w` first if invoked from a `0444` RO tree!).
5. **`README.md` & `MANUSCRIPT.md`**:
   - Complete, self-contained, publication-grade mathematical manuscript with every step of the proof explicit (zero handwaving, zero gaps, clean notation, accurate references to Hagihara and to the earlier `studies/hagihara-example-3-7-sign-changes/` study without internal tracking tokens!).
   - Strictly follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (Raz's voice, zero em/en dashes or spaced `--`, zero internal IDs, zero `/home/` paths, zero `@`-mentions).
   - Verify:
     `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md`
     exits 0 with **`0` failure(s), `0` warning(s)**!
6. **Seal & Verify (Under `PYTHONDONTWRITEBYTECODE=1`):**
   - `python3 -I -B run_r4.py --write` -> exit 0.
   - `run_r4.py --check` under `-I -B`, `-I -O -B`, `-I -B -W error` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA changes!
   - Test `--check` on a real `chmod -R a-w` (`0444/0555`) read-only temp copy (then `chmod -R u+w && rm -rf` temp copy!) AND test relative `--root`.
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK.
   - Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
   - NEVER run `leanchecker --help`.
   - Do NOT push branches or open a PR yet (blinded cross-family audit comes next).
7. Write a concise `<= 22`-line executive receipt (file inventory count, 3-mode R4 stdout SHA256, primary+oracle mutant kill counts, `crash_as_kill=0`, `apros 0/0`, `0444` RO check, `PYCACHE=0`) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/HAGIHARA_3904_PKG_RECEIPT.md`
