REVIEW, TEST & SHIP PASS inside CWD `$HOME/.cache/aletheia-work/dcherrera_pantheon_pr1` (`dcherrera/Pantheon` Signed-CLA + DCO PR #1, NON-CLAUDE H4-safe).

A prior pass already drafted edits on branch `fix/admission-saturating-bounds`:
- `.cla/signatures.md`
- `Makefile`
- `src/core/mem/pn_admission.c`
- `src/core/mem/pn_host_admission.c`
- `tests/test_admission_bounds.c`

Complete these exact verification and shipping steps:
1. Run `git diff` and read `tests/test_admission_bounds.c` carefully to verify:
   - Every change in `pn_admission.c` / `pn_host_admission.c` is minimal, idiomatic, bug-free, and genuinely fixes unchecked `uint64` saturating admission sums / bounds without breaking any existing callers.
   - `tests/test_admission_bounds.c` has the exact SPDX / license header required by `.github/workflows/contributions.yml` (check any header-check script in `scripts/`!).
   - `.cla/signatures.md` matches the exact format expected by `./scripts/check-cla.sh` for `Ahraz Arifuddin <shahid@askaconsult.com>` (`forge-username: ahrazzle`).
   - ZERO internal IDs, ZERO host paths, ZERO AI/vendor/CLI mentions, ZERO `Co-Authored-By` trailers!
2. Build and run the new unit test (`tests/test_admission_bounds.c`) AND any existing admission/unit tests cleanly (`make` / `cc`). Fix any compiler warning or test issue cleanly.
3. Stage all files, set `git config user.name "Ahraz Arifuddin"` and `git config user.email "shahid@askaconsult.com"`, commit with `git commit -s` (`Signed-off-by: Ahraz Arifuddin <shahid@askaconsult.com>`).
4. Run `./scripts/check-dco.sh "origin/main..HEAD"`, `./scripts/check-cla.sh "origin/main..HEAD"`, and any file-header check in `.github/workflows/contributions.yml` -> ALL MUST PASS (`RC=0`)!
5. Ensure fork exists: `gh repo fork dcherrera/Pantheon --clone=false || true`, then push `git push -q -u fork fix/admission-saturating-bounds`.
6. Open PR against `dcherrera/Pantheon` `main` using `gh pr create --repo dcherrera/Pantheon --head ahrazzle:fix/admission-saturating-bounds --base main --title "mem: use saturating uint64 bounds in admission checks" --body-file - <<'EOF'` in Raz's direct, concise technical voice.
7. Write receipt (`<= 12` lines, ZERO host paths) to `$HOME/Projects/expedition/scratch/dcherrera_pantheon_pr1_receipt.txt`:
   `PR_URL=...`, `COMMIT_SHA=...`, `BUILD_TESTS_PASS=PASS`, `DCO_CHECK=PASS`, `CLA_CHECK=PASS`, `HEADER_CHECK=PASS`, `SUMMARY=...`, `VERDICT=PASS`.
