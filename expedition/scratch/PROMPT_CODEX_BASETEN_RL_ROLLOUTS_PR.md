Task: Prepare and submit a clean, minimal, well-tested upstream bug-fix PR (per SOP-23, PI sign-off APPROVED `LPI-102`) to third-party public repo `basetenlabs/rl-rollouts` for the two concrete bugs found during our static audit of `publish_checkpoint.py#L365-L384` (documented in `$HOME/Projects/expedition/scratch/portal690_baseten_nibbling/PORTAL690_EXCAVATION.md`).

## Hard Constraints & Hygiene (Third-Party Repo SOP-23 — STRICT!)
1. Read `$HOME/.agents/skills/apros/SKILL.md` for our concise, direct technical prose style.
2. Read `$HOME/Projects/expedition/scratch/portal690_baseten_nibbling/PORTAL690_EXCAVATION.md` around the `basetenlabs/rl-rollouts` `publish_checkpoint.py` finding so you know the exact bug details.
3. Fork/clone `https://github.com/basetenlabs/rl-rollouts.git` into `$HOME/.cache/aletheia-work/baseten_rl_rollouts_pr` (NEVER `/tmp`, NEVER SSH!).
4. **MANDATORY Pre-PR Checks:**
   - Read `LICENSE`, `CONTRIBUTING.md` (if present), `README.md`, and recent merged PRs (`gh pr list --repo basetenlabs/rl-rollouts --state all --limit 15`) + open issues/PRs (`gh issue list --repo basetenlabs/rl-rollouts --state all --limit 15`) to confirm:
     (a) NO duplicate issue/PR already fixes `publish_checkpoint.py`,
     (b) repo license is permissive (MIT/Apache/BSD; NEVER copy third-party code back into `expedition/`!),
     (c) commit/branch/CLA/DCO/lint/test conventions are followed 100%!
   - Read `publish_checkpoint.py` (especially around lines 340–420 and `encode_delta` / `verify` helpers) AND any existing unit tests in the repo to confirm the bugs are 100% REAL on current `main`:
     1. Key-set-only comparison silently passes swapped/mismatched tensor shapes/dtypes/contents (e.g., `{a: S1, b: S2}` vs `{a: S2, b: S1}`) into `encode_delta` instead of checking exact key->(shape, dtype) compatibility (or whatever exact check the code's surrounding contract expects — inspect carefully and verify!).
     2. Delta verification call omits `new_dir=args.new` (or whatever exact parameter mismatch exists on current `main` — inspect exact function signature and caller!).
   - If EITHER bug was already fixed on latest `main` or turns out to be a false positive upon full-file inspection, STOP cleanly and report `STATUS=ALREADY_FIXED_OR_FALSE_POSITIVE` without opening a bad PR!
5. **Implementation & Regression Tests:**
   - Make the smallest, cleanest, most idiomatic fix matching the repo's exact Python style and typing.
   - Add clean deterministic unit test(s) reproducing BOTH bugs (failing BEFORE the fix and passing AFTER the fix!). Run the repo's test suite (using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or `pytest` if installed) and confirm ALL existing + new tests PASS with `0` regressions!
6. **Zero-Leak Hygiene:**
   - Configure repo-local git author: `git config user.name "Ahraz Arifuddin"` and `git config user.email "shahid@askaconsult.com"`.
   - ZERO `Co-Authored-By`, ZERO internal IDs (`Portal 690`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `Track S*`), ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO AI/model/vendor mentions anywhere in code, tests, commits, or PR body!
7. **Fork, Push & Open PR:**
   - Fork via `gh repo fork basetenlabs/rl-rollouts --clone=false --remote=true --remote-name=fork` (or reuse `ahrazzle/rl-rollouts`), create branch `fix/publish-checkpoint-delta-validation`, commit cleanly, push to `fork`, and open a crisp, polite, concrete PR against `basetenlabs/rl-rollouts` via `gh pr create --repo basetenlabs/rl-rollouts --head ahrazzle:fix/publish-checkpoint-delta-validation --base main --title "..." --body-file - <<'EOF'` (including exact reproduction, minimal diff explanation, and test results).
   - Immediately remove `$HOME/.cache/aletheia-work/baseten_rl_rollouts_pr` (`rm -rf`) post-PR!
8. Write a compact receipt (`<= 16` lines, ZERO host paths) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/baseten_rl_rollouts_pr_receipt.txt`:
   `STATUS=PR_OPENED | ALREADY_FIXED_OR_FALSE_POSITIVE`, `REPO=basetenlabs/rl-rollouts`, `LICENSE=...`, `PR_URL=...`, `COMMIT_SHA=...`, `BUG1_VERIFIED=...`, `BUG2_VERIFIED=...`, `TESTS_BEFORE_FIX=FAIL`, `TESTS_AFTER_FIX=PASS`, `WORKTREE_CLEANED=YES`, `VERDICT=PASS`.
