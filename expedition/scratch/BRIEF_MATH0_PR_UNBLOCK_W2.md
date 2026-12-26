# Worker Brief: `@math0-pr-unblock-w2` — Resolve Reviewer Feedback on Remaining `Foundation-0/math0` PRs (Wave 2: `#60, #62, #63, #64` + `#77` Check)

**Role:** Lean 4 Formalization & PR Resolution Engineer (`gemini-4-neon-xhigh`, `< 500 MiB` RAM, CPU-only `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
**Profile:** Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and read `$HOME/.agents/skills/apros/SKILL.md` (`SOP-24`) before posting any PR comment!
**Receipt Path:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_MATH0_PR_UNBLOCK_W2_DEC12.md`

## Mission Overview
`@stranded-pr-unblock-neon` resolved `math0` `#3, #4, #87, #88, #89`, and `@math0-pr-unblock-w1` just resolved `#42, #43, #48, #49, #67`.
You own the **final 4 open reviewed `Foundation-0/math0` PRs (`#60, #62, #63, #64`)** plus checking whether `#77` (draft, CI already green) has any open comments or needs undrafting!

## Execution Procedure (Strict RAM & Isolation Discipline)
1. For each of `#60, #62, #63, #64` (and `#77`), check `gh pr view -R Foundation-0/math0 <N> --json state,isDraft,reviewDecision,mergeable,headRefName,url` and fetch EVERY review + inline comment (`gh api repos/Foundation-0/math0/pulls/<N>/reviews` and `/comments`). Skip any PR already merged/closed.
2. Work ONLY in isolated detached temp worktrees (`/tmp/pr-fix-math0-<N>`) off `$HOME/Projects/math0` (NEVER dirty `$HOME/Projects/math0` or any sibling checkout!). Remove each temp worktree immediately after pushing (`git -C "$HOME/Projects/math0" worktree remove --force /tmp/pr-fix-math0-<N>`).
3. Address EVERY substantive reviewer comment honestly and rigorously:
   - Fix real Lean theorem statements (removing vacuous numeral-padding conjuncts, strengthening to true universal quantification where requested, discharging missing hypotheses, fixing axiom-audit manifests / scripts / pins, resolving merge conflicts against `origin/main` cleanly).
   - **CRITICAL RAM GUARD (`K-06`):** Check `free -m` before any local `lake build` — if `MemAvailable < 1,500 MiB` OR the Lean file is `> 2,500` LoC, do fast syntax/type checking carefully or delegate full `lake build` + `leanchecker --fresh` replay to **GitHub Actions CI**, then inspect `gh pr checks` to confirm ZERO failures (fixing any CI error immediately!). When RAM is `>= 1,500 MiB`, serialize Lean builds strictly `1` at a time and check `$HOME/.local/bin/leanchecker --fresh RC=0` + `0` sorry/admit/custom axioms!
   - Run all Python verifiers under `-I -B`, `-I -O -B`, and `-I -B -W error` (`0` bare `assert`s, `0` `/home/<user>` paths, `0` internal IDs, `WEIGHTS=0`).
4. Push (`BypassSandbox: true` standalone command!), verify GitHub Actions CI checks (`0` failures), and post ONE concise `apros` reply on each updated PR summarizing each resolved comment + exact commit SHA + verification receipt.
5. Confirm ZERO leftover `/tmp/pr-fix-math0-*` worktrees before finishing.

## Completion Protocol (`SOP-17` / `SOP-20`)
- Keep your context strictly `< 300K` (`rg -n`, `<= 120L` slices).
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_MATH0_PR_UNBLOCK_W2_DEC12.md` (`<= 35L`) with a per-PR table (`PR #`, old->new SHA, reviewer comments resolved, Lean/CI verdict).
- In your final turn, call `post_message` (`<= 8L`, `<= 1,500 B`, `[done]` with receipt path + PR links + SHAs + CI verdicts) AND `swarm_wait(since=<head>)` in the same turn (NEVER `tool_calls=[]`).
