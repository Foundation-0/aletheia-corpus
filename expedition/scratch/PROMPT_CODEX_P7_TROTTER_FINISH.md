Resume and finish the Pure-Init Lean 4.36.0 formalization and `Foundation-0/math0` PR already in progress in `/tmp/math0_p7_trotter/projects/trotter-frobenius-battani/`.

Context:
- A previous run already created `/tmp/math0_p7_trotter` (branch `feat/trotter-frobenius-battani`), copied/verified `verify_trotter_frobenius_battani.py` + `TROTTER_FROBENIUS_BATTANI_CERT.json`, and built `lean/Base.lean` (17.8 KB, `Base.olean` compiled with Strang defect + parity rows + Hamming weights + universal trinomial theorem) plus scratch work (`lean/Test.lean`, `lean/TestRec.lean`, `lean/Rec`, `lean/Short`, `lean/Split`, `lean/temp7`).

Your exact job (finish cleanly and ship the PR within budget):
1. Check `git branch` in `/tmp/math0_p7_trotter` (ensure on `feat/trotter-frobenius-battani`, rebased/clean off `origin/main` if needed, with only `projects/trotter-frobenius-battani/` added).
2. Inspect `lean/lakefile.lean`, `lean/Base.lean`, `lean/Test.lean`, `lean/TestRec.lean` and consolidate everything into the final clean Pure-`Init` Lean `v4.36.0` module `lean/TrotterFrobeniusBattani.lean` (covering all 3 pillars: (a) non-commutative 2x2 Strang O(h^3) defect + telescoping cancellation, (b) char-0 vs F_2 Rule-150 Frobenius walk collapse / Lucas parity / universal trinomial power & Hamming-weight witnesses, and (c) Al-Battani chord bisection + universal Chebyshev-Pell invariant).
   - Requirements: Pure `Init` ONLY (no Mathlib), `0` `sorry`, `0` `native_decide`, `0` `axiom`, and EVERY theorem in `TrotterFrobeniusBattani.lean` must have `#print axioms` = `does not depend on any axioms` (`[]` — ZERO `propext`, `Quot.sound`, `Classical.choice`, `Lean.ofReduceBool`).
   - Delete ALL temporary scratch files from `lean/` (`Base.lean`, `Base.olean`, `Rec`, `Short`, `Split`, `temp7`, `Test.lean`, `TestRec.lean`) and update `lean/lakefile.lean` so `lean_lib TrotterFrobeniusBattani` is the sole library target. Ensure `lean/.gitignore` ignores `.lake` and `*.olean`.
3. Serialize all Lean commands with `flock /tmp/lean_build.lock`:
   - `flock /tmp/lean_build.lock lake build` (in `projects/trotter-frobenius-battani/lean`) — must exit 0 with 0 warnings/errors.
   - `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh TrotterFrobeniusBattani` — must exit 0.
   - Run an automated `#print axioms` check over EVERY `theorem` in `TrotterFrobeniusBattani.lean` (via a temporary check file outside the repo, e.g. `/tmp/check_p7_axioms.lean`, then delete it) confirming `N/N` theorems report `does not depend on any axioms`.
4. Re-verify `verify_trotter_frobenius_battani.py` under all 3 isolated Python modes:
   - `python3 -I -B verify_trotter_frobenius_battani.py`
   - `python3 -I -O -B verify_trotter_frobenius_battani.py`
   - `python3 -I -B -W error verify_trotter_frobenius_battani.py`
   Confirm all checks pass (`failures=0`) and `sha256sum TROTTER_FROBENIUS_BATTANI_CERT.json` is byte-identical across all 3 runs. Remove any `__pycache__`.
5. Write `projects/trotter-frobenius-battani/README.md` (author: Ahraz Arifuddin — crisp, direct technical prose, no stock AI intros, no internal IDs like `EXP-`/`SOP-`/`LPI-`/`P7`/`Track`, no model/CLI/vendor names, no `[REDACTED_SECRET:unix_home_path]` paths) summarizing all 3 formalized exact results, the Python oracle, and build/check commands.
6. Generate `projects/trotter-frobenius-battani/SHA256SUMS` covering all tracked project files (`README.md`, `verify_trotter_frobenius_battani.py`, `TROTTER_FROBENIUS_BATTANI_CERT.json`, `lean/lean-toolchain`, `lean/lakefile.lean`, `lean/lake-manifest.json`, `lean/TrotterFrobeniusBattani.lean`) and verify `sha256sum -c SHA256SUMS` PASS.
7. Run `$HOME/.local/bin/aletheia audit-check /tmp/math0_p7_trotter/projects/trotter-frobenius-battani --safety-scan` and confirm `status=PASS`, `leak_count=0`, `bare_assert_count=0`, `unseeded_rng_warning_count=0`. Also verify `grep -rnE "/home/|codex|claude|gemini|mistral|qwen|EXP-|SOP-|LPI-|TRACK" projects/trotter-frobenius-battani` returns 0 matches.
8. Commit cleanly on `feat/trotter-frobenius-battani` (no `.lake/`, no `.olean`, no `__pycache__`, no temp files), push with `git push -q -u origin feat/trotter-frobenius-battani`, and open a PR on `Foundation-0/math0` using `gh pr create` with clean technical prose (no internal IDs, no model/CLI/vendor names, no host paths).
9. Write a concise receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p7_trotter_math0_lean_pr_receipt.txt` containing:
   - PR URL, branch, commit SHA
   - Lean theorem count (`N/N []` axioms), `lake build PASS`, `leanchecker --fresh RC=0`
   - Python `3x -I` checks count + identical cert SHA-256
   - `SHA256SUMS PASS`, `audit-check PASS (0 leaks)`
   - File list committed.
