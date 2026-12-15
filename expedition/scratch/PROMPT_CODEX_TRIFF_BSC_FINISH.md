Resume, complete, and ship the Pure-Init Lean 4.36.0 formalization and `Foundation-0/gfq-codes` PR already in progress in `/tmp/gfq_triff_bsc/studies/trifference-bsc-coding/`.

Context:
- A previous run already cloned `Foundation-0/gfq-codes` to `/tmp/gfq_triff_bsc` on branch `feat/trifference-bsc-coding-bounds` and built a 15 KB `studies/trifference-bsc-coding/lean/TrifferenceBscCoding.lean` (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `.lake`).
- The verified exact-Z/Q Python oracle (`1,975/1,975` checks PASS, `3x -I` SHA-256 `323f356481735c3f7bbb7c238846bcd6df2a0a7627a1313217658884cbdbe51b`, `audit-check PASS` `0` leaks) is in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/trifference_bsc_coding/`:
  * `verify_trifference_bsc_coding.py`
  * `TRIFF_BSC_CODING_CERT.json`

Your exact job (finish cleanly and ship the PR within budget):
1. Inspect `git branch` / `git status` in `/tmp/gfq_triff_bsc` (confirm branch `feat/trifference-bsc-coding-bounds` off `origin/main` with only `studies/trifference-bsc-coding/` added) and inspect `studies/trifference-bsc-coding/lean/TrifferenceBscCoding.lean`.
2. Ensure `TrifferenceBscCoding.lean` is Pure-`Init` Lean `v4.36.0` ONLY (`0` Mathlib, `0` `sorry`, `0` `native_decide`, `0` `axiom`, EVERY theorem `[]` axioms — ZERO `propext`, `Quot.sound`, `Classical.choice`, `Lean.ofReduceBool`!) and covers ALL THREE pillars:
   - **(1) Trifference `F_2^2`-Subspace Quadruple Kernel & Universal Tetracode 4th-Moment Bound:**
     * Quadruple pairing theorem for all `81/81` quadruples `(a,b,c,d) in {0,1,2}^4`: `a ^^^ b ^^^ c ^^^ d = 0` iff paired (never when 3 distinct symbols appear).
     * Ternary tetracode `[4,2,3]_3` (`M = 9`): trifferent across all `84` triples, MDS weight distribution `A_0 = 1, A_3 = 8`, exact `F_tetra(t) = 6561 + 972 t + 54 t^2 + 28332 t^3 + 21681 t^4`, `F_tetra(1/3) = 8208 <= 36864` (`ratio = 57/256`).
     * **UNIVERSAL `Nat` theorem (for ALL `p q : Nat` with `p <= q`, representing ANY rational `t = p/q in [0, 1]`):**
       `6561*q^4 + 972*p*q^3 + 54*p^2*q^2 + 28332*p^3*q + 21681*p^4 <= 729 * (2*q + 2*p)^4`
       using the exact positive decomposition `729*(2*q+2*p)^4 = F_tetra(p,q) + (5103*q^4 + 45684*p*q^3 + 69930*p^2*q^2 + 8307*p^3*q + 10017*p^3*(q - p))`.
     * Non-trifferent sharpness / falsifier theorem on `{0,1,2}^4` at `t = 1/3`: `82^4 * 81 > 9 * 8^4 * 81^2` (`45212176 > 2985984`) and `n = 1` bound `82 <= 216`.
   - **(2) Universal Pythagorean-Rational BSC Pair-Energy & Subcritical Threshold Theorems:**
     * Universal `R_3` exact Bhattacharyya bound for ALL `u v : Nat` with `u <= v`: `3*u^4*v^2 + u^6 <= 8*u^3*v^3` (strict `<` for `0 < u <= v`).
     * Universal `R_3` subcritical `1/sqrt(3)` bound for ALL `u v : Nat` with `u <= v`: `3 * (3*u^4*v^2 + u^6)^2 <= (8*u^3*v^3)^2`.
     * `R_5` subcritical vs critical sharpness separation: passes `5 * P_e(R_5)^2 <= (Z^5)^2` at `(u,v)=(1,2)` (`163805 <= 1048576`) and FAILS at critical `u = v = 1` (`1280 > 1024`).
     * Concrete exact ML-error vs Bhattacharyya pair-energy witnesses for `R_3, R_5, R_7`, Hamming `[7,4,3]`, Simplex `[7,3,4]`, Extended Hamming `[8,4,4]` at Pythagorean pairs `(u,v) in {(1,2),(1,3),(1,4),(2,3),(1,5)}`.
   - **(3) Universal Exact MacWilliams Self-Dual & Dual Polynomial Identities (for ALL `x y : Int`):**
     * Ternary tetracode `[4,2,3]_3`: `(x + 2*y)^4 + 8*(x + 2*y)*(x - y)^3 = 9 * (x^4 + 8*x*y^3)`.
     * Binary extended Hamming `[8,4,4]_2`: `(x + y)^8 + 14*(x + y)^4*(x - y)^4 + (x - y)^8 = 16 * (x^8 + 14*x^4*y^4 + y^8)`.
     * Binary Hamming `[7,4,3]_2` <-> Simplex `[7,3,4]_2`: `(x + y)^7 + 7*(x + y)^4*(x - y)^3 + 7*(x + y)^3*(x - y)^4 + (x - y)^7 = 16 * (x^7 + 7*x^3*y^4)`.
     * Corollary instantiating `x = u^2 + v^2`, `y = 2*u*v` linking Bhattacharyya pair energy `1 + B(C, p)` to dual weight enumerator.
3. Copy `verify_trifference_bsc_coding.py` and `TRIFF_BSC_CODING_CERT.json` into `studies/trifference-bsc-coding/`, verify `3x -I` (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) gives `1,975/1,975` checks (`failures=0`) and identical cert SHA-256 across all 3 runs, and remove any `__pycache__`.
4. Serialize all Lean verification with `flock /tmp/lean_build.lock`:
   - `flock /tmp/lean_build.lock lake build` (0 warnings/errors)
   - `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh TrifferenceBscCoding` (`RC=0`)
   - Verify EVERY `theorem` in `TrifferenceBscCoding.lean` prints `does not depend on any axioms` (`N/N []`) using a temp file `/tmp/check_triff_all_axioms.lean` (then delete it!).
5. Add `studies/trifference-bsc-coding/lean/.gitignore` (ignoring `.lake` and `*.olean`), write `studies/trifference-bsc-coding/README.md` (author: Ahraz Arifuddin — crisp, direct technical prose, no stock AI intros, no internal IDs, no model/CLI/vendor names, no `[REDACTED_SECRET:unix_home_path]` paths), and generate `studies/trifference-bsc-coding/SHA256SUMS` (`sha256sum -c SHA256SUMS` PASS).
6. Run `$HOME/.local/bin/aletheia audit-check /tmp/gfq_triff_bsc/studies/trifference-bsc-coding --safety-scan` -> `PASS`, `leak_count=0`, `bare_assert_count=0`, `unseeded_rng_warning_count=0`. Confirm `grep -rnE "/home/|codex|claude|gemini|mistral|qwen|EXP-|SOP-|LPI-|P664|TRACK" studies/trifference-bsc-coding` returns 0 matches.
7. Commit cleanly on `feat/trifference-bsc-coding-bounds` (no `.lake`, no `.olean`, no `__pycache__`, no temp files), `git push -q -u origin feat/trifference-bsc-coding-bounds`, open PR on `Foundation-0/gfq-codes` (`gh pr create` with clean technical prose), and write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/triff_bsc_gfq_lean_pr_receipt.txt` (PR URL, branch, commit SHA, Lean theorem count `N/N []`, `leanchecker --fresh RC=0`, Python `3x -I` checks + cert SHA-256, `SHA256SUMS PASS`, `audit-check PASS`, committed file list).
