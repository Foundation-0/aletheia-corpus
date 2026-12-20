# Continuation Task: Final Verification & Summary Docs for `atlas-lean` PR `#59229`

Your previous turn ALREADY completed the Lean edits, compiled into `/tmp/atlas_59229_olean`, and committed `1dcd0bef22` on branch `feat/erdos-936-977-364-from-abc` in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59229` before hitting `turn_limit` right before writing `PR_59229_BODY.md` and `FIX_59229_SUMMARY.md`.

## Remaining Steps (Be Fast & Concise — Target <= 12 Turns!)
1. Verify the repo-local CI checks on `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59229` (in ONE bash command):
   - Check `sha256sum` of `library/MathlibExt/NumberTheory/AbcConjecture.lean` equals `5a8fbc3030f6103f76d338b10090e04e83d338380fa1f564598be7b62cf2db63` (`SHARED_ABC_BRIDGE.lean`).
   - Run `v4.36.0` `leanchecker -v` on `MathlibExt.NumberTheory.AbcConjecture` and `MathlibExt.NumberTheory.ErdosPowerfulFromAbc` (using `LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"` and `LEAN_PATH="/tmp/atlas_59229_olean:$BASE/.lake/build/lib/lean:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"`).
   - Run `#print axioms` on every public theorem in `ErdosPowerfulFromAbc` (confirm ONLY `propext`, `Classical.choice`, `Quot.sound` and ZERO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`).
   - Run `atlas-lean` repo scripts (check `scripts/` in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59229`: `import_policy.py`, `check_copyright.py --all`, `check_quoted_passages.py`, `check_health.sh`, `check_public_references.py` if present) AND check `git log -1` has ZERO AI co-author trailer or model/CLI/vendor names!
   - Verify `library/tests/MathlibExtTest/NumberTheory/AbcConjecture.lean` is NOT added in `#59229` (per `SHARED_CONTRACT.md` Rule 3).
   - If ANY check fails (e.g., copyright header, quoted passages, commit trailer, missing test file if required by `REPO_RULES.md`), fix it cleanly and amend/commit locally (**DO NOT PUSH**).
2. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/PR_59229_CONTEXT.md` + `SHARED_CONTRACT.md` (especially Rule 5 `Place:` line!).
3. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/PR_59229_BODY.md`: `apros`-compliant updated PR description (with `Graph:` and BOTH `Place:` lines required by `SHARED_CONTRACT.md` Rule 5 and `REPO_RULES.md`) + concise point-by-point reply to `zibo-yang` (zero internal IDs, zero model/CLI/vendor names).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/FIX_59229_SUMMARY.md`: `<= 35` lines summary with commit SHA, exact files changed, shared bridge `sha256sum`, `leanchecker -v` & `#print axioms` & repo-check receipts, and every `zibo-yang` comment mapped to its fix.
4. Confirm `git -C [REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59229 status` is 100% clean. **DO NOT run `git push` or `gh`.**
