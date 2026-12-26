# Rebase `1337isnot1337/solved-conjectures#2669` Cleanly Onto Live `main`

Our open PR `https://github.com/1337isnot1337/solved-conjectures/pull/2669` (branch `ahrazzle:feat/sharpen-steinke-zakynthinou-cmi-constant`, closing Claim Issue `#2664`) became `mergeable=FALSE, dirty` because `1337isnot1337/solved-conjectures` `main` advanced.

## Exact Steps
1. Create a clean clone in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/rebase_sc_2669/repo`:
   - `git clone --depth=50 https://github.com/1337isnot1337/solved-conjectures.git [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/rebase_sc_2669/repo`
   - Add remote `fork https://github.com/ahrazzle/solved-conjectures.git` and fetch `feat/sharpen-steinke-zakynthinou-cmi-constant`.
   - Checkout `feat/sharpen-steinke-zakynthinou-cmi-constant` from `fork/feat/sharpen-steinke-zakynthinou-cmi-constant`.
2. Inspect `git log --oneline -n 5` and `git diff --stat origin/main...HEAD`.
3. Rebase cleanly onto `origin/main` (`git rebase origin/main`):
   - **CRITICAL:** Preserve ALL 12 Steinke–Zakynthinou Lean/proof/result edits byte-for-byte intact!
   - If the ONLY conflicts are in shared catalog/index files (`CONTENTS.md`, `HISTORY.md`, `README.md`, `docs/formalization.md`, `docs/lean-status.md`, `lean/ProofAudit.lean`), resolve them cleanly by keeping ALL new entries from `origin/main` AND cleanly integrating our Steinke–Zakynthinou update.
   - If ANY Lean proof file under `lean/Conjectures/` or `lean/` had a conflict with `origin/main`, STOP and report it clearly in the receipt (do NOT silently edit Lean proofs without verifying!).
4. Verify:
   - `git status` clean, `git diff --check` RC=0, `git diff --stat origin/main..HEAD` shows ONLY our intended Steinke–Zakynthinou files + minimal catalog rows.
   - Verify author is `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` and commit message has ZERO `Co-Authored-By`, ZERO internal IDs, ZERO `/home/` paths.
   - **Do NOT push!** The coordinator will run standalone `git push --force-with-lease` after checking the receipt.

Write a `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_REBASE_SC_2669.md` with old SHA, new rebased SHA, live `origin/main` SHA, exact conflicted files resolved, `git diff --stat origin/main..HEAD`, and whether ANY Lean proof files were touched by `origin/main`.
