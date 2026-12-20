# Continuation Task: Finish Verification, Contract Freeze, & Local Commit for `atlas-lean` PR `#59233`

You ALREADY wrote and compiled all 4 Lean/test files in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59233`:
- `library/MathlibExt/NumberTheory/AbcConjecture.lean` (258 lines)
- `library/MathlibExt/NumberTheory/FermatCatalanBealFromAbc.lean` (174 lines)
- `library/tests/MathlibExtTest/NumberTheory/AbcConjecture.lean` (44 lines)
- `library/tests/MathlibExtTest/NumberTheory/FermatCatalanBealFromAbc.lean` (46 lines)
And your compiled `.olean`s are ALREADY in `/tmp/atlas_59233_olean`.

The previous turn timed out ONLY at the final `leanchecker` step because `$HOME/.local/bin/leanchecker` defaults to elan's `v4.37.1` sysroot unless `LEAN_SYSROOT/lib/lean` is appended to `LEAN_PATH`.

## Exact `v4.36.0` `leanchecker -v` Recipe (Works Immediately!)
```bash
BASE="$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo"
PKG_PATHS=$(printf "%s:" "$BASE"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
export LEAN_PATH="/tmp/atlas_59233_olean:$BASE/.lake/build/lib/lean:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"
"$LEAN_SYSROOT/bin/leanchecker" -v MathlibExt.NumberTheory.AbcConjecture
"$LEAN_SYSROOT/bin/leanchecker" -v MathlibExt.NumberTheory.FermatCatalanBealFromAbc
"$LEAN_SYSROOT/bin/leanchecker" -v MathlibExtTest.NumberTheory.AbcConjecture
"$LEAN_SYSROOT/bin/leanchecker" -v MathlibExtTest.NumberTheory.FermatCatalanBealFromAbc
```

## Remaining Steps (Finish Fast, Do NOT Redo Already-Passing Compilation Unless Needed)
1. Re-read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/PR_59233_CONTEXT.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/REPO_RULES.md` quickly if you need to double-check every single `zibo-yang` comment (including module header / copyright / `Graph:` / `Place:` / `Source:` / Formal Conjectures SHA / `library/MathlibExt.lean` or barrel imports if `atlas-lean` requires them — CHECK `REPO_RULES.md`!).
2. Run the exact `v4.36.0` `leanchecker -v` commands above AND `#print axioms` on every public theorem in `MathlibExt.NumberTheory.AbcConjecture` and `MathlibExt.NumberTheory.FermatCatalanBealFromAbc` using `$LEAN_SYSROOT/bin/lean`. Confirm ZERO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` and ONLY standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
3. Run any repo-local lint/header checks documented in `REPO_RULES.md`, plus a strict leak scan (zero `[REDACTED_SECRET:unix_home_path]`, zero internal tracking IDs, zero AI model/CLI/vendor names).
4. **Freeze the Canonical Shared `abc` Bridge for PRs `#59231` and `#59229`:**
   - Copy `library/MathlibExt/NumberTheory/AbcConjecture.lean` verbatim to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/SHARED_ABC_BRIDGE.lean`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/SHARED_CONTRACT.md` (`<= 35` lines: exact repo file path `library/MathlibExt/NumberTheory/AbcConjecture.lean`, `sha256sum`, exact exported `public` declarations + signatures + imports, and whether `library/tests/MathlibExtTest/NumberTheory/AbcConjecture.lean` should also be copied or kept only in `#59233` — note: to avoid merge conflicts if `#59231`/`#59229` also include it, decide clearly and document the exact rule!).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/SHARED_CONTRACT_FULL.md` with full theorem signatures and short usage examples for `#59231` and `#59229`.
5. **Commit Locally in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59233` (DO NOT PUSH!):**
   - Ensure zero untracked `.lake/`, `.olean`, or temp files in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59233`.
   - Commit cleanly on `feat/fermat-catalan-beal-from-abc`. **DO NOT run `git push` or `gh`.**
6. **Write `apros`-compliant PR Text & Summary:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/PR_59233_BODY.md` (updated PR description + concise point-by-point reply to `zibo-yang`, zero internal IDs, zero model/CLI names).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/FIX_59233_SUMMARY.md` (`<= 35` lines: commit SHA, exact files changed, `SHARED_ABC_BRIDGE.lean` `sha256sum`, `leanchecker -v` & `#print axioms` receipts, and every `zibo-yang` comment mapped to its fix).
