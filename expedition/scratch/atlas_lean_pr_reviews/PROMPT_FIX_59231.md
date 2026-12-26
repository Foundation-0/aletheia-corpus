# Task: Fix All Review Comments on `facebookresearch/atlas-lean` PR `#59231`

You are the main fixer for PR `#59231` (`feat/erdos-367-935-393-from-abc`, `ErdosPowerfulBlocksFromAbc.lean`) in worktree `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59231`.

## Required Reading (Read ALL Before Editing)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/PR_59231_CONTEXT.md` (every single review comment from `zibo-yang` and original diff context).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/REPO_RULES.md` (atlas-lean CI rules, module headers, `Graph:`/`Place:`/`Source:`, copyright/license, linter rules).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/SHARED_CONTRACT.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/SHARED_CONTRACT_FULL.md` (canonical shared `abc` bridge contract frozen by PR `#59233`).
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/SHARED_ABC_BRIDGE.lean` (exact byte-identical shared bridge file to place at the path specified in `SHARED_CONTRACT.md`).
5. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `source-examples.md` in that folder) — mandatory for PR description & reviewer response prose.

## Fast Local Compilation Environment (Zero Mathlib Recompilation!)
`atlas-lean` uses `leanprover/lean4:v4.36.0` and Mathlib rev `fc4f59e577fe`, which is **byte-identical** to the prebuilt cache at:
- `BASE="$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo"`
- `PKG_PATHS=$(printf "%s:" "$BASE"/.lake/packages/*/.lake/build/lib/lean)`
- `LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"`
- `LEAN="$LEAN_SYSROOT/bin/lean"`
- `LC="$LEAN_SYSROOT/bin/leanchecker"`
Build only the needed `atlas-lean` library dependencies (e.g., `MathlibExt.NumberTheory.KFull`, `WantedExt.NumberTheory.AbcConjectureWanted`, your shared bridge, and your target file) into a temporary olean dir `/tmp/atlas_59231_olean` using `$LEAN -o ...` with `LEAN_SYSROOT="$LEAN_SYSROOT"` and `LEAN_PATH="/tmp/atlas_59231_olean:$BASE/.lake/build/lib/lean:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"` (NOTE: `$LEAN_SYSROOT/lib/lean` is REQUIRED in `LEAN_PATH` so `v4.36.0/bin/leanchecker` loads v4.36.0 `Init.olean` instead of the default v4.37.1 toolchain!).
**NEVER** run `lake update`, **NEVER** download Mathlib, and **NEVER** leave `.lake/` or `.olean` files untracked in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59231`!

## Requirements
1. **Address 100% of `zibo-yang`'s Review Comments** in `PR_59231_CONTEXT.md` (including reusing upstream `Nat.powerfulPart` & `Nat.powerfulPart_factorization` from `MathlibExt.NumberTheory.KFull`, `Nat.ascFactorial`, explicit quantifiers/boundaries/zero-width sentinel, `Graph:`/`Place:`/`Source:` metadata, Formal Conjectures commit SHA, clean docstrings, and shared `abc` bridge deduplication).
2. **Byte-Identical Shared Bridge:** Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/SHARED_ABC_BRIDGE.lean` to the exact repo path required by `SHARED_CONTRACT.md` without modifying a single byte (so all 3 PRs merge cleanly without conflicts).
3. **Full Verification:**
   - Compile the shared bridge + your modified/added Lean files cleanly with `v4.36.0` `$LEAN` (zero errors, zero warnings if achievable — check atlas-lean linter/warning rules in `REPO_RULES.md`!).
   - Run `"$LC" -v <ModuleName>` on every modified/added module and verify exit code `0`.
   - Run `#print axioms` on every public theorem and verify ONLY standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`.
   - Run any repo-local lint/format/header scripts mentioned in `REPO_RULES.md`.
   - Verify ZERO leaks: no `[REDACTED_SECRET:unix_home_path]`, no internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`), no AI model/CLI/vendor names (`Astra`, `Mistral`, `Claude`, `Gemini`, `Codex`, `Vibe`, etc.).
4. **Git Hygiene (DO NOT PUSH!):**
   - Commit cleanly on branch `feat/erdos-367-935-393-from-abc` inside `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59231`.
   - **DO NOT run `git push` or `gh pr edit` / `gh pr comment`.** Cross-model peer reviews must pass first.
   - Clean up `/tmp/atlas_59231_olean`? Keep `/tmp/atlas_59231_olean` on disk so the two peer reviewers can verify `.olean`s immediately, and ensure `git status` in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59231` is 100% clean.
5. **Deliverables:**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/PR_59231_BODY.md`: Ready-to-post `apros`-compliant PR description update + concise point-by-point reply to `zibo-yang` (zero internal IDs, zero model names, exact commit/theorem references).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/FIX_59231_SUMMARY.md`: `<= 35` lines summary with commit SHA, exact files changed, shared bridge `sha256sum`, every `zibo-yang` item mapped to its exact file:line fix, `leanchecker -v` & `#print axioms` receipts, and any CI/lint checks run.
