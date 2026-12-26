Prepare and ship our FIRST signed-CLA + DCO contributor PR to `dcherrera/Pantheon` (100% NON-CLAUDE `H4`-compliant!).

STRICT RULES & LEGAL/CLA COMPLIANCE:
1. PI explicitly authorized signing the `dcherrera/Pantheon` Individual CLA (`.cla/signatures.md`) and DCO (`git commit -s`) under **Ahraz Arifuddin** (`git-email: shahid@askaconsult.com`, `forge-username: ahrazzle`).
2. NEVER copy ANY AGPL code from `dcherrera/Pantheon` outside this worktree! All edits stay strictly inside `$HOME/.cache/aletheia-work/dcherrera_pantheon_pr1` and are pushed to our fork `https://github.com/ahrazzle/Pantheon.git` (run `gh repo fork dcherrera/Pantheon --clone=false || true` first if the fork doesn't exist yet!).
3. Read `CONTRIBUTING.md`, `CLA.md`, `.cla/signatures.md`, `.github/workflows/contributions.yml`, `scripts/check-dco.sh`, `scripts/check-cla.sh`, and any file-header check script FIRST so EVERY CI check in `contributions.yml` passes 100% locally BEFORE pushing!
4. Inspect our prior clean-room audit summary at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/dcherrera_pantheon_audit/PANTHEON_AUDIT_SUMMARY.md` AND inspect the real source files in `dcherrera/Pantheon` (`main` at `d3b3eedd`):
   - Focus on a crisp, surgical, high-value correctness fix (do NOT refactor unrelated code!):
     (a) Saturating `uint64` arithmetic on memory admission sums (`fit_units`, load `need` / reservation checks) so integer wraparound cannot silently bypass the memory room check!
     (b) Fix the `die_win` CAP calculation seam if cleanly localized (accounting for `LUT/4` in die cost so a capped window cannot exceed `die_free`), AND/OR harden `QWEN35_FUSE` env-var parsing (`strtol` endptr validation so garbage strings don't silently become `0` without warning) — verify EVERY single detail directly against the actual code on `main` BEFORE changing a line, and keep the diff minimal, clean, idiomatic, and matching the repo's exact C/C++/Rust/Python style & build system!
     (c) Add focused regression unit tests proving the exact wraparound/CAP boundary bugs fail before and pass after, matching the repo's test harness!
5. Append Ahraz Arifuddin's CLA signature entry to `.cla/signatures.md` following the EXACT format in that file (matching `scripts/check-cla.sh` with exit code 0!):
   - `name: Ahraz Arifuddin`
   - `git-email: shahid@askaconsult.com`
   - `forge-username: ahrazzle`
   - `commit-name: Ahraz Arifuddin` (only if the file's schema includes/allows it — check `scripts/check-cla.sh`!)
   - `date: 2026-12-16`
   - `agreement: ICLA v1.0`
   - exact `statement:` line matching the file's wording for Pantheon!
6. Run the repo's build + unit tests AND `./scripts/check-dco.sh` AND `./scripts/check-cla.sh` (and any file-header check)!
   - Commit with `git config user.name "Ahraz Arifuddin"`, `git config user.email "shahid@askaconsult.com"`, and `git commit -s` (`Signed-off-by: Ahraz Arifuddin <shahid@askaconsult.com>`).
   - ZERO internal IDs, ZERO host paths, ZERO AI/model/vendor mentions, ZERO `Co-Authored-By` trailers!
7. Push branch `fix/admission-saturating-bounds` to `fork` (`git push -q -u fork fix/admission-saturating-bounds`) and open PR against `dcherrera/Pantheon` `main` using `gh pr create --repo dcherrera/Pantheon --head ahrazzle:fix/admission-saturating-bounds --base main --title "..." --body-file - <<'EOF'` in Raz's direct, concise technical voice (`apros`).
8. Write a compact receipt (`<= 15` lines, ZERO host paths) to `$HOME/Projects/expedition/scratch/dcherrera_pantheon_pr1_receipt.txt`:
   - `PR_URL=...`
   - `COMMIT_SHA=...`
   - `BUILD_TESTS_PASS=...`
   - `DCO_CHECK=PASS`
   - `CLA_CHECK=PASS`
   - `SUMMARY=...`
   - `VERDICT=PASS`
