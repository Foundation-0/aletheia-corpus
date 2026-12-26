# Brief: P0 Pre-Merge Review Patch for `Moissanite-Labs/weft#528`

## Objective
Address every item requested in `ahrazzle`'s pre-merge review comment (`#issuecomment-8037791377`) on `Moissanite-Labs/weft#528`.

## Steps
1. Read `gh pr view 528 --repo Moissanite-Labs/weft --comments` (specifically comment `8037791377`) and locate the local checkout / branch for `weft#528` (check `scratch/sprint_dec24/SUMMARY_WEFT_MEMORY_PILLARS_PR.md` or `$HOME/Projects/expedition/scratch/weft*` / clone fresh if needed).
2. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and apply `apros` external writing discipline (`0` em dashes, `0` internal IDs like `LPI-*`/`SOP-*`/`EXP-*`/`Track S*`, `0` `/home/` paths, `0` model/CLI/vendor names, British spelling & clear factual voice).
3. Fix every precision/label issue raised in comment `8037791377` across `memory/fast_weights/` README/docs, `memory/py_gauge/` README/docs, top-level docs touched in PR `#528`, and the PR `#528` description itself:
   - Explicitly state `memory/fast_weights/receipts.json` passes **1/4 formal gates** (`2/4` documented outcomes, NOT `2/4` formal gates).
   - Explicitly state **both pillars overall FAIL** their original promotion criteria.
   - Explicitly state the discounted memory baseline misses full-document ceilings by **English `+0.04149` BPB** and **code `+0.00446` BPB**.
   - Explicitly state the **unrelated-cache swap still beats empty cache** (and explain what that implies honestly).
   - Explicitly label the green CPU CI as **implementation, oracle, and receipt checks** (not a full GPU benchmark promotion).
4. Re-run all 3-mode R4 verification scripts in `memory/fast_weights/` and `memory/py_gauge/` (`CUDA_VISIBLE_DEVICES="" python3 -I -B`, `-I -O -B`, `-I -B -W error`), confirming `0` bare asserts, `0` failures, `WEIGHTS=0`, and byte-identical stdout.
5. Commit cleanly to the `weft#528` branch, push (`git push`), update the PR `#528` description if needed (`gh pr edit 528`), post a concise `apros`-clean reply comment on `Moissanite-Labs/weft#528` confirming each item addressed with exact file/commit SHA, and check GitHub Actions CI run status (`gh pr checks 528 --repo Moissanite-Labs/weft`).
6. Write a `<= 15L` receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/SUMMARY_WEFT528_REVIEW_FIX.md`.
