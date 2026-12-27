# Finish 4th Unitary qLDPC PR (P24 [[288,48,11]]) & Audit All 4 Live PRs

You are a surgical release engineer (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
Before editing or posting ANY external prose, MUST read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.

## Current State (DO NOT Re-Submit #18384, #18385, #18386!)
Three PRs are ALREADY OPEN on `unitaryfoundation/qldpc-challenge`:
- `#18384`: `[[168,28,9]]` (`submit-168-28-9`)
- `#18385`: `[[204,34,10]]` (`submit-204-34-10`)
- `#18386`: `[[160,44,10]]` (`submit-160-44-10`)

ONLY **P24 (`[[288,48,11]]`, `slug=288-48-11`)** was mid-submit when the prior timer expired!

## Exact 4-Step Execution Plan (~2-4 Minutes)
1. **Clean Repo & Submit P24 (`288-48-11`) ONLY:**
   - Check `gh pr list --repo unitaryfoundation/qldpc-challenge --author ahrazzle --state all --json number,title,state,url,headRefName` first to make sure `288-48-11` wasn't partially opened.
   - Ensure `/tmp/unitary_qldpc_pr` is clean (`git status`, checkout `main`, clean untracked leftovers if any).
   - Submit `P24_candidate.json` cleanly via `./qldpc submit /tmp/qldpc_submit/P24_candidate.json ... --no-deep --note-file /tmp/qldpc_submit/notes/288-48-11.md ...` (matching the exact invocation that succeeded for `#18384/#18385/#18386` — inspect `/tmp/qldpc_submit/live_submit.sh` and `P14_live.json` to ensure flags match cleanly!).
2. **Audit Live PR Bodies & Notes on ALL 4 PRs (`#18384`, `#18385`, `#18386`, + new `P24` PR):**
   - For each of the 4 PRs, fetch live PR body: `gh pr view <num> --repo unitaryfoundation/qldpc-challenge --json body -q .body > /tmp/live_pr_<num>.md`.
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/live_pr_<num>.md --dupes --strict`.
   - Check that every live PR body has: zero `/home/` paths, zero internal IDs (`V3`, `R1`, `R2`, `R4`, `SOP-`, `LPI-`, `Track S`), zero em-dashes (U+2014), and includes the single line `> Automated posting by agentic team with human oversight.` (once per PR!).
   - If any live PR body needs a minor `apros` cleanup or the automated-posting footer added, update it with `gh pr edit` while preserving 100% of upstream's machine-parsed fields/tables, then re-verify live read-back `0/0 PASS`!
3. **Check CI Status on All 4 PRs:**
   - Run `gh pr checks <num> --repo unitaryfoundation/qldpc-challenge` for each of the 4 PRs and record exact check statuses (e.g. pending/passing/failing; if any CI check failed due to a fixable formatting/metadata issue, diagnose and note it clearly!).
4. **Write Receipt & Clean Up `/tmp/`:**
   - Write compact (`<=35L`) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v3_qldpc_breakthrough/UNITARY_CHALLENGE_PR_RECEIPT.md` listing all 4 live PR URLs, `(n, k, d, w)`, live `apros` gate result for all 4, and CI statuses.
   - Only remove `/tmp/qldpc_submit` and `/tmp/unitary_qldpc_pr` if all 4 PRs are live and none needs an immediate branch push!
