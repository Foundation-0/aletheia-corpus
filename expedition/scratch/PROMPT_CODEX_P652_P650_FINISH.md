Resume and finish the Pure-Init Lean 4.36.0 formalization and `Foundation-0/math0` PR already in progress in `/tmp/math0_p652_p650/projects/prime-detecting-quasimodular-sos/`.

Context:
- A previous run already cloned `Foundation-0/math0` to `/tmp/math0_p652_p650` and built a verified Pure-`Init` polynomial normalizer `lean/PrimeDetectingQuasimodularSOS.lean` (8.8 KB, `[]` axioms in `VerifyAxioms.lean`) inside `projects/prime-detecting-quasimodular-sos/lean/`.
- The verified exact-Z/Q Python suite (`4,417/4,417` checks PASS, `3x -I` SHA-256 `1f4ab38ae3c648acf78be33fbbb4f9b50f38c6a8997aa2be5d3ce38a2b70236e`) is already in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p652_p650_quasimod_sos/` (`verify_p652_p650_quasimod_sos.py` + `P652_P650_QUASIMOD_SOS_CERT.json`).

Your exact job (finish cleanly and ship the PR within budget):
1. Check `git branch` in `/tmp/math0_p652_p650`; ensure we are on a clean branch `feat/prime-detecting-quasimodular-sos` off `origin/main` with only `projects/prime-detecting-quasimodular-sos/` added.
2. Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p652_p650_quasimod_sos/verify_p652_p650_quasimod_sos.py` and `P652_P650_QUASIMOD_SOS_CERT.json` into `projects/prime-detecting-quasimodular-sos/` (clean up any internal IDs like `P652`/`P650` in comments/filenames if needed, or rename script cleanly to `verify_quasimodular_sos.py` and cert to `QUASIMODULAR_SOS_CERT.json` — make sure `grep -rnE "/home/|codex|claude|gemini|mistral|qwen|EXP-|SOP-|LPI-|P652|P650|TRACK" projects/prime-detecting-quasimodular-sos` returns 0 matches!).
3. Inspect `lean/PrimeDetectingQuasimodularSOS.lean` and extend it (Pure-`Init` Lean `v4.36.0` ONLY, `0` Mathlib, `0` `sorry`, `0` `native_decide`, EVERY theorem `[]` axioms — ZERO `propext`, `Quot.sound`, `Classical.choice`, `Lean.ofReduceBool`!) to prove ALL THREE core theorems + concrete witnesses:
   - **(A) Universal Quasimodular Prime-Detection Law (all `n >= 2` and all even weights `k >= 6`):**
     - Define exact divisor sums `sigma r n` over `1..n` and exact integer scaled forms `b6Scaled n` (`= 6 b_6(n)`) and `bkScaled m n` (`= 24 b_{2m+8}(n)` for `m : Nat`, i.e., `k = 2m + 8 >= 8`).
     - Prove the exact divisor-sum identities:
       * `b6Scaled n = sum_{d | n} d * (n^2 - n + 1 - d^2)` (or equivalent non-negative `Nat` / `Int` form where `d=1` and `d=n` cancel identically and every proper divisor `1 < d < n` contributes strictly `> 0`)
       * `bkScaled m n = sum_{d | n} d^(2m+1) * (d^2 - 1) * (n^2 - d^2)` (every term is `0` at `d=1` and `d=n`, and strictly `> 0` for every proper divisor `1 < d < n`!)
     - Prove the **UNIVERSAL** characterization for ALL `n >= 2` and ALL `m : Nat`:
       * `b6Scaled n = 0 <-> IsPrimeNat n`
       * `bkScaled m n = 0 <-> IsPrimeNat n` (for all even `k = 2m + 8 >= 8` simultaneously!)
   - **(B) Exact Counterexamples to Printed `Cor 1.4` & Universal Repaired Mersenne Congruence:**
     - Prove by kernel-checked arithmetic the exact counterexamples to `b_k((p+1)^p n + (p+1)^(p-1)) == 0 (mod p)`:
       * `p = 3`: `b6(144) % 3 = 1 != 0` (`n = 5`, `4^3*5 + 4^2`? Check exact `n` from `verify_p652_p650_quasimod_sos.py`!)
       * `p = 31` (`b8, b10, b12` fail mod 31 while `b6` is masked `= 0 mod 31`) and `p = 127` (`b10, b12` fail mod 127 while `b6, b8` are masked) — check exact witness values in `verify_p652_p650_quasimod_sos.py`!
     - Prove the **UNIVERSAL REPAIRED CONGRUENCE** via multiplicativity `sigma_r (2^e * (2n + 1)) = sigma_r (2^e) * sigma_r (2n + 1)` (proved for ALL `e, n, r : Nat`!) and `p | sigma_r(2^(dp-1))` (for Mersenne prime `p = 2^d - 1 >= 3`, covering `p = 3, 7, 31, 127` and general odd `r` / even `k >= 6`!):
       * For all `n : Nat`, `p | b_k(2^(d*p)*n + 2^(d*p - 1))` (prove universal `p = 3` and `p = 7` instances for all `n : Nat` and general `p = 2^d - 1` prime divisibility lemma for all `n : Nat`!).
   - **(C) Universal Exact Rational SOS Partition Identity (for ALL `r : Nat` and ALL `s : Int` / `Rat`):**
     - Prove universally for all `r : Nat` and `s : Int` (and rational scaled version):
       `(\sum_{i=0}^r s^i) + (1 - s) * (\sum_{i=0}^{r-1} (r - i) * s^i) = r + 1`
     - Plus concrete Positivstellensatz / ball-and-box partition certificates (including the exact denominator-cleared rational SOS identities checked in `verify_p652_p650_quasimod_sos.py`).
4. Delete `lean/VerifyAxioms.lean` before committing (do axiom checks via a temp file `/tmp/check_pdq_axioms.lean` and delete it afterwards). Serialize all Lean builds with `flock /tmp/lean_build.lock`:
   - `flock /tmp/lean_build.lock lake build` (0 warnings/errors)
   - `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh PrimeDetectingQuasimodularSOS` (`RC=0`)
   - Verify EVERY `theorem` in `PrimeDetectingQuasimodularSOS.lean` prints `does not depend on any axioms` (`N/N []`).
5. Re-run `verify_quasimodular_sos.py` under all 3 isolated Python modes (`python3 -I -B`, `-I -O -B`, `-I -B -W error`), confirming `4,417/4,417` checks (`failures=0`) and identical cert SHA-256 across all 3 runs. Remove any `__pycache__`.
6. Write `README.md` (author: Ahraz Arifuddin — crisp, direct technical prose, no stock AI intros, no internal IDs, no model/CLI/vendor names, no `[REDACTED_SECRET:unix_home_path]` paths) and `SHA256SUMS` (`sha256sum -c SHA256SUMS` PASS).
7. Run `$HOME/.local/bin/aletheia audit-check /tmp/math0_p652_p650/projects/prime-detecting-quasimodular-sos --safety-scan` -> `PASS`, `leak_count=0`, `bare_assert_count=0`, `unseeded_rng_warning_count=0`. Confirm `grep -rnE "/home/|codex|claude|gemini|mistral|qwen|EXP-|SOP-|LPI-|P652|P650|TRACK" projects/prime-detecting-quasimodular-sos` returns 0 matches.
8. Commit cleanly on `feat/prime-detecting-quasimodular-sos` (no `.lake`, no `.olean`, no `__pycache__`, no temp files), `git push -q -u origin feat/prime-detecting-quasimodular-sos`, open a PR on `Foundation-0/math0` via `gh pr create` with clean technical prose, and write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p652_p650_math0_lean_pr_receipt.txt` (PR URL, branch, commit SHA, Lean theorem count `N/N []`, `leanchecker --fresh RC=0`, Python `3x -I` checks + cert SHA-256, `SHA256SUMS PASS`, `audit-check PASS`, committed file list).
