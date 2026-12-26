FINISH & SHIP PASS inside CWD `$HOME/.cache/aletheia-work/dcherrera_tensorswarm_pr1` (`dcherrera/tensorswarm` Signed-CLA + DCO PR #1, NON-CLAUDE H4-safe).

Commit `0815b4b` (`bencode: enforce the nesting limit when opening a container`) is ALREADY created on branch `fix/bencode-nesting-depth-symmetry`, and all unit + integration tests already passed!
Complete ONLY the final verification & push steps:
1. Run `git log -n 1 --stat` and verify:
   - Author is `Ahraz Arifuddin <shahid@askaconsult.com>` with `Signed-off-by: Ahraz Arifuddin <shahid@askaconsult.com>` (amend cleanly with `git commit --amend -s` if author/DCO trailer is missing or differs!).
   - `.cla/signatures.md` contains Ahraz Arifuddin's `git-email: shahid@askaconsult.com` entry matching the repo's exact format.
   - ZERO internal IDs, ZERO host paths, ZERO AI/vendor/CLI names, ZERO `Co-Authored-By` trailers.
2. Run `./scripts/check-dco.sh "origin/main..HEAD"` AND `./scripts/check-cla.sh "origin/main..HEAD"` (and any file-header check script in `.github/workflows/contributions.yml`!). If any check fails, fix minimally and amend commit cleanly.
3. Ensure our fork exists: `gh repo fork dcherrera/tensorswarm --clone=false || true`, then push: `git push -q -u fork fix/bencode-nesting-depth-symmetry`.
4. Open PR against `dcherrera/tensorswarm` `main` via `gh pr create --repo dcherrera/tensorswarm --head ahrazzle:fix/bencode-nesting-depth-symmetry --base main --title "bencode: enforce nesting depth limit on container open" --body-file - <<'EOF'` in Raz's concise, direct technical voice (explain the empty-depth 33 vs scalar-depth 32 asymmetry, the fix, and the passing tests/checks).
5. Write receipt (`<= 12` lines, ZERO host paths) to `$HOME/Projects/expedition/scratch/dcherrera_tensorswarm_pr1_receipt.txt`:
   `PR_URL=...`, `COMMIT_SHA=...`, `TESTS_PASS=PASS`, `DCO_CHECK=PASS`, `CLA_CHECK=PASS`, `HEADER_CHECK=PASS`, `SUMMARY=...`, `VERDICT=PASS`.
