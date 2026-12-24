Package the independently verified zero-import Lean 4 & exact-Python Delsarte LP kissing-number certificate (`LPI-272G_astra`) into `Foundation-0/math0` on the git worktree `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_delsarte_wt` (branch `feat/delsarte-kissing-lp-zero-import`).

## Source Artifacts (Independently Verified)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/delsarte/DelsarteKissingBounds.lean` (`36,190 B`, `0` imports, `0` sorry, `72` guards: `17 []`, `55 [propext]`; certifies Delsarte LP upper bounds for `d = 3..10, 24` (`13, 25, 46, 82, 140, 240, 380, 595, 196560`, exact sharp at `d=8` and `d=24`), exact dual distributions, `E_8` 240-row slackness, antipodal bounds `d=5<=42, d=6<=72, d=7<=126`, forced-pair bounds for `d=5`).
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/delsarte/verify_delsarte_kissing.py` (exact `int`/`Fraction` verifier, 3-mode R4 parity).
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/delsarte/REPORT_LPI272G_DELSARTE.md` (reference only; do NOT copy internal IDs or scratch paths into public repo!).

## Your Exact Tasks
1. Create `studies/delsarte-kissing-lp-zero-import/` inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_delsarte_wt` containing:
   - `DelsarteKissingBounds.lean` (exact copy from source; verify zero host paths and zero em/en dashes)
   - `verify_delsarte_kissing.py` (exact copy from source; verify zero host paths, zero bare asserts, zero floats, zero em/en dashes)
   - `README.md` (clear, concrete public technical README; NO internal IDs like `LPI-*`, `SOP-*`, `Track S*`, `CS-*`, `AUDIT-*`, NO host paths like `[REDACTED_SECRET:unix_home_path]`, NO em dashes `U+2014` or en dashes `U+2013`, separate bullet items with blank lines so paragraphs stay under 420 chars; direct technical prose matching `apros`).
2. Inspect one recent zero-import workflow in `.github/workflows/` (via `ls .github/workflows | tail -n 10`) and create `.github/workflows/delsarte-kissing-lp-ci.yml` matching repo conventions (install Lean `4.37.1` or whatever toolchain verifies `DelsarteKissingBounds.lean`, compile `DelsarteKissingBounds.lean`, check zero `sorry`/zero `axiom`, and run 3-mode R4 parity on `verify_delsarte_kissing.py`).
3. Verify locally inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_delsarte_wt`:
   - `~/.elan/bin/lean studies/delsarte-kissing-lp-zero-import/DelsarteKissingBounds.lean` exits `0`.
   - Also check `~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean` if installed.
   - Run `verify_delsarte_kissing.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, confirming `rc=0` and byte-identical stdout.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes studies/delsarte-kissing-lp-zero-import/README.md` and fix until `0F/0W`!
4. Write `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_delsarte_pr_body.md` (concise PR body covering theorem inventory, exact bounds `d=3..10, 24` plus antipodal and forced-pair extensions, `72` guarded theorems (`17 []`, `55 [propext]`), R4 parity receipt, honest novelty tag `N1` for zero-import standalone certification of classical/refined Delsarte LP bounds, zero internal IDs, zero em/en dashes, zero AI attribution).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_delsarte_pr_body.md` and fix until `0F/0W`!
5. Stage and commit cleanly on `feat/delsarte-kissing-lp-zero-import` using:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com" git commit -m "..."`
   DO NOT run `git push` or `gh pr create` — leave the local commit and PR body ready for the coordinator.
6. Print a compact <=15 line summary with commit SHA, Lean RC, R4 hash, and `verify_apros_gate.py` results.
