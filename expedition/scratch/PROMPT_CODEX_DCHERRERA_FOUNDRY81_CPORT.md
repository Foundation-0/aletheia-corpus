Task: Address maintainer `dcherrera`'s review request on open PR `dcherrera/Foundry#81` (branch `test/ingot-v7-exact-conformance`): port `verify_ingot_exact.py` to standalone C using exact integer / `__int128` arithmetic, hook it into `ingot/Makefile` as a normal `make test` target, remove `verify_ingot_exact.py` and `Makefile.exact`, keep `FORMAT.md` and `.cla/signatures.md` untouched, verify all tests pass, push to the PR branch, and reply concisely on `dcherrera/Foundry#81`.

## Maintainer's Exact Request (`dcherrera`, 2026-12-16)
> "Thanks, Ahraz. This is a careful catch, and the boundary cases are exactly the kind of thing FORMAT.md should spell out.
> One request before we merge: Ingot's tests are C-only, so could you port `verify_ingot_exact.py` to C? Exact rationals can be done with integer math (`__int128` or a small bignum for the scale ratios). Hook it in as a normal `make test` target in `ingot/Makefile`, instead of a separate `Makefile.exact` that needs python3. The FORMAT.md text and your CLA entry are good as they are.
> Happy to help with the port if any part of the exact arithmetic is awkward in C."

## Hard Constraints & Hygiene
1. Clone `https://github.com/ahrazzle/Foundry.git` into `$HOME/.cache/aletheia-work/foundry_pr81_cport` (NEVER `/tmp`, NEVER SSH). Check out `test/ingot-v7-exact-conformance`. Also inspect `gh pr view 81 --repo dcherrera/Foundry --json files,headRepository,headRepositoryOwner` to verify the exact fork/branch and files touched by PR #81.
2. Read `$HOME/.agents/skills/apros/SKILL.md` for our concise, direct technical prose style for commit message & PR comment.
3. Inspect existing C tests and `ingot/Makefile` in the repo so your new C test file (e.g., `ingot/test_exact_conformance.c` or matching the repo's exact test naming convention!) matches the codebase style, compiler flags, and `make test` target cleanly.
4. Read `verify_ingot_exact.py` and `Makefile.exact` thoroughly BEFORE replacing them:
   - Port **every single test case, boundary condition, tie-break rule, scale-ratio check, overflow/underflow/rounding check, and exact rational identity** from `verify_ingot_exact.py` into pure C (C11/C99 matching `ingot/Makefile`) using exact integer arithmetic (`int64_t`, `uint64_t`, `__int128`, `unsigned __int128`, or a tiny exact big-int helper if any product can exceed `2^127 - 1` — explicitly prove/check there is ZERO signed overflow or UB!).
   - Cross-check every single test result of the C binary against the original `verify_ingot_exact.py` BEFORE deleting `verify_ingot_exact.py` and `Makefile.exact` so you are 100% certain coverage is identical or stronger (zero silently dropped checks!).
   - Remove `verify_ingot_exact.py` and `Makefile.exact` (and any python3 test glue) once the C port is verified.
   - Do NOT modify `FORMAT.md` or `.cla/signatures.md` unless a concrete doc reference to `verify_ingot_exact.py` / `Makefile.exact` needs updating — check with `rg` first! (dcherrera specifically noted: "The FORMAT.md text and your CLA entry are good as they are.")
5. Verification:
   - Build and run `make test` in `ingot/` cleanly with ZERO warnings (also test a temporary `-Wall -Wextra -Werror -fsanitize=address,undefined` build to prove zero UB / memory bugs, then clean build artifacts and re-run normal `make test`).
   - Confirm `git status` has zero untracked files or build binaries.
   - Verify ZERO AGPL code is copied anywhere outside `$HOME/.cache/aletheia-work/foundry_pr81_cport` (do NOT copy repo files into `expedition/`!).
6. Commit, Push & Reply:
   - Configure repo-local git author: `git config user.name "Ahraz Arifuddin"` and `git config user.email "shahid@askaconsult.com"`.
   - Commit with DCO sign-off (`git commit -s`, so `Signed-off-by: Ahraz Arifuddin <shahid@askaconsult.com>` is present; ZERO `Co-Authored-By`, ZERO AI/model mentions, ZERO internal IDs or host paths).
   - Push to `origin test/ingot-v7-exact-conformance`.
   - Post a concise, natural `apros` reply comment on `dcherrera/Foundry#81` via `gh pr comment 81 --repo dcherrera/Foundry --body-file - <<'EOF'` explaining what was ported (pure C using exact `__int128`/integer math, wired into `ingot/Makefile` `make test`, `verify_ingot_exact.py` and `Makefile.exact` removed, `FORMAT.md` and `.cla/signatures.md` kept untouched, test counts + clean ASan/UBSan pass).
7. Immediately remove `$HOME/.cache/aletheia-work/foundry_pr81_cport` post-push (`rm -rf`).
8. Write a compact receipt (`<= 15` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/dcherrera_foundry81_cport_receipt.txt`:
   `PR_URL=https://github.com/dcherrera/Foundry/pull/81`, `BRANCH=test/ingot-v7-exact-conformance`, `COMMIT_SHA=...`, `C_TEST_FILE=...`, `C_CHECKS=...`, `MAKE_TEST=PASS`, `ASAN_UBSAN=PASS`, `PYTHON_REMOVED=YES`, `COMMENT_POSTED=YES`, `WORKTREE_CLEANED=YES`, `VERDICT=PASS`.
