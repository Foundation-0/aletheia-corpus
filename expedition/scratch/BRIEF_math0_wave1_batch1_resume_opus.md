ALETHEIA-SCOPE: pure-math

# Task: Resume & Complete Wave 1 Batch 1 PR (`#273`, `#699`, `#677`, `#44`, `#352`) from `[REDACTED_SECRET:unix_home_path]/Projects/math0-erdos-batch1` + Update `Foundation-0/math0#173`

## Objective
A prior run (`BRIEF_math0_wave1_batch1_opus.md`) already started staging the 5 finalized Wave 1 Erdős problems (`#273`, `#699`, `#677`, `#44`, `#352`) inside `[REDACTED_SECRET:unix_home_path]/Projects/math0-erdos-batch1`, but hit its 1500s timeout before finishing, pushing, and opening the PR.

Your job is to **resume directly from `[REDACTED_SECRET:unix_home_path]/Projects/math0-erdos-batch1`**, finish any remaining problem folders/READMEs/fast-verifier R4 checks, push cleanly to `Foundation-0/math0`, open the PR, and update clean two-section tracker issue `Foundation-0/math0#173`.

## Exact Rules (Do Not Redo Work Already Verified!)
1. Inspect `git -C [REDACTED_SECRET:unix_home_path]/Projects/math0-erdos-batch1 status` and `git log -n 3` first to see what is already staged/committed.
2. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BRIEF_math0_wave1_batch1_opus.md` for all 5 problem requirements (`#273`, `#699`, `#677`, `#44`, `#352` — remember `#352` MUST explicitly credit prior Lean 4 proof in `https://github.com/humanfia/math` as independent verification!).
3. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` (`SOP-24` mandatory for `README.md`, PR body, and `#173`!).
4. Keep verification **FAST** (`<= 30s` per fast certificate-checker script; DO NOT run multi-minute brute-force searches!):
   - Verify `3/3` R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on each fast verifier script.
   - Verify `0 sorry` and standard axioms only on any included `.lean` files (do not commit `.lake/` caches or >5 MB blobs).
   - Run a strict hygiene grep on the full `git diff origin/main` for: `/home/`, `shahid`, `SOP-`, `LPI-`, `EXP-`, `Track S`, `CS-`, `AUDIT-`, `KG-`, `claude`, `codex`, `astra`, `gemini`, `devin`, `qwen`, `openai`, `anthropic`, `Co-Authored-By`, `sorry`, `__pycache__`, `.lake/` -> **ALL MUST BE 0 HITS!**
5. Commit cleanly on branch `feat/erdos-open-progress-batch1` with `Author: Ahraz Arifuddin <shahid@askaconsult.com>`, push non-force to `Foundation-0/math0`, and open the PR via `gh pr create --repo Foundation-0/math0`.
6. Update `Foundation-0/math0#173` keeping ONLY the user's two clean sections (**New Solves & Record Improvements** and **Meaningful Progress on Open Problems**, ZERO repo-ops noise, ZERO internal IDs).
7. Write compact receipt (<= 25 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_wave1_batch1_receipt.txt` with `PR_URL`, `COMMIT_SHA`, `PROBLEMS_PACKAGED`, `LEAN_FILES_INCLUDED`, `R4_VERIFIED_SCRIPTS`, `ISSUE_173_UPDATED=YES`, `HYGIENE_LEAKS=0`, `PYCACHE=0`, `CLEANUP_OK=YES`.
