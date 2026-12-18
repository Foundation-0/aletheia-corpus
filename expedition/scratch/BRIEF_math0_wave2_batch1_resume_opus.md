ALETHEIA-SCOPE: pure-math

# Task: Resume & Finish Wave 2 Batch 1 PR (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_w2_b1` -> `Foundation-0/math0`)

**IMPORTANT:** Work as a SINGLE agent — do **NOT** spawn background subagents!

## Context
A prior run (`task-61213`) already staged all five problem folders inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_w2_b1/studies/erdos-open-progress/` (`erdos-1142`, `erdos-850`, `erdos-276`, `erdos-647`, `erdos-1073`) on branch `feat/erdos-wave2-batch1` (including `erdos-276/README.md`, `PROOFS.md`, `lean/`, `verify/`), and exited right before final verification, commit, push, and PR creation.

## Exact Steps (Fast Finish — Do Not Redo Already-Verified Folders!)
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BRIEF_math0_wave2_batch1_opus.md` for all rules.
2. Inspect `erdos-276` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_w2_b1/studies/erdos-open-progress/erdos-276/` (and spot-check `erdos-1142`, `erdos-850`, `erdos-647`, `erdos-1073`) to confirm every folder is complete and has no stray `.lake/` dirs, `__pycache__`, or compiled ELF binaries.
   - Keep strictly inside `studies/erdos-open-progress/erdos-{1142,850,276,647,1073}/` (do NOT touch `studies/erdos-open-progress/README.md` and do NOT edit `#173` — zero merge conflicts!).
3. Run fast `3/3` R4 parity check on the fast certificate verifiers in `erdos-276` (and verify the other 4 folders already have clean logs/parity), `0` floats in exact cores, `0` bare `assert`s.
4. Run a repo-wide hygiene scan across all staged files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_w2_b1`:
   - `0` internal IDs (`SOP-*`, `LPI-*`, `EXP-*`, `Track S*`, `CS-*`, `AUDIT-*`, `KG-*`, `Wave 1/2`), `0` host paths (`[REDACTED_SECRET:unix_home_path]`, `shahid`), `0` vendor/model/CLI names (`claude`, `codex`, `astra`, `gemini`, `devin`, `qwen`, `openai`, `anthropic`, `fusion`, `opus`), `0` `Co-Authored-By`, `0` `__pycache__`, `0` `.lake/` dirs, `0` compiled ELF binaries, `0` individual files > 5 MB, `0` `sorry`! Fix any hit immediately before committing!
5. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` before writing the PR description!
6. Commit cleanly (`Author: Ahraz Arifuddin <shahid@askaconsult.com>`), push non-force (`git push -u origin feat/erdos-wave2-batch1`), and open the PR on `Foundation-0/math0` (`gh pr create`).
7. Write a compact <=20-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_wave2_batch1_receipt.txt` with `PR_URL`, `COMMIT_SHA`, `BRANCH`, `PROBLEMS_PACKAGED`, `LEAN_FILES_INCLUDED`, `R4_VERIFIED_SCRIPTS`, `HYGIENE_LEAKS=0`, `PYCACHE=0`, `CLEANUP_OK=YES`.
