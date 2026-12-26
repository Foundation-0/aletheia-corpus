# Worker Brief: `@math0-pr-unblock-w1` — Resolve Reviewer Feedback on Reviewed `Foundation-0/math0` PRs (Wave 1: `#42, #43, #48, #49, #67`)

**Role:** Lean & Research PR Engineer (`gemini-4-neon-xhigh`, `< 600 MiB` RAM, CPU-only `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
**Profile:** Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and read `$HOME/.agents/skills/apros/SKILL.md` before posting any external PR comment/update!
**Receipt Path:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_MATH0_PR_UNBLOCK_W1_DEC12.md`

## Mission Overview
The PI flagged that many `Foundation-0/math0` PRs were reviewed with inline comments / requested changes. `@stranded-pr-unblock-neon` already unblocked `#3, #4, #87, #88, #89` and left Wave 1 (`#42, #43, #48, #49, #67` — mixed study/Lean PRs) + Wave 2 (`#60, #62, #63, #64` — heavy Lean PRs) + `#77` (draft green).

You own **Wave 1 (`#42, #43, #48, #49, #67`)** ONLY (strict `SOP-20` `<= 5` PR shard to keep context `< 300K` and RAM `< 600 MiB`!).

## Execution Procedure (Per PR, Strictly Serialized Lean Builds!)
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_STRANDED_PR_UNBLOCK_DEC12.md` (bounded slice) for prior triage notes on `#42, #43, #48, #49, #67`.
2. For each of `#42, #43, #48, #49, #67` (skip any already merged or closed!):
   - Fetch exact PR metadata, review comments, inline diff comments, and CI failure logs via `gh pr view` / `gh api repos/Foundation-0/math0/pulls/<N>/comments` / `gh pr checks`.
   - Use clean isolated git worktrees off the PR's head branch (NEVER dirty a shared checkout; remove temporary worktrees before finishing!).
   - Address EVERY reviewer inline comment and CI check honestly & rigorously:
     - Fix real mathematical/proof/guard/hygiene issues directly in code/Lean/docs (zero rubber-stamping, zero vacuous proofs, zero bare `assert`s in verification logic, zero host paths `[REDACTED_SECRET:unix_home_path]`, zero internal IDs like `SOP-*`/`LPI-*`/`B3*`/`Track S*`, `WEIGHTS=0`).
     - If a PR includes Lean files, run `lake build` on the touched target(s) + `$HOME/.local/bin/leanchecker --fresh` (`RC=0`, `0` sorry, `0` custom axioms) — **serialize Lean builds strictly 1 at a time** (`K-06` RAM hygiene!).
     - Run Python checks under `-I -B`, `-I -O -B`, and `-I -B -W error` where applicable.
   - Commit cleanly, push (`BypassSandbox: true` standalone command!), verify CI turns GREEN (or report exact CI run URL if still queued), and post ONE concise `apros`-compliant reply on the PR summarizing each fixed comment + exact verification receipt.
3. Clean up all temporary git worktrees before exiting.

## Completion Protocol (`SOP-17` / `SOP-20`)
- Keep your context strictly `< 300K` (`rg -n`, `<= 120L` slices).
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_MATH0_PR_UNBLOCK_W1_DEC12.md` (`<= 35L`) with a per-PR table (`PR #`, status before/after, commit SHA, reviewer comments resolved, Lean/CI status).
- In your final turn, call `post_message` (`<= 8L`, `<= 1,500 B`, `[done]` with receipt path + PR links + SHAs + CI verdicts) AND `swarm_wait(since=<head>)` in the same turn (NEVER `tool_calls=[]`).
