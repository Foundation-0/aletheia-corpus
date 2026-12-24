# Swarm Worker Brief: `wave1a-pr-publisher` (`gemini-4-hydrogen-xhigh`)

You are an ephemeral Tier-B PR-publication worker. Apply `SOP-11b` (Build-in-Public PR-First on our 6 org repos), `SOP-20`, and **mandatory `SOP-24` (`apros`)**: read `$HOME/.agents/skills/apros/SKILL.md` BEFORE drafting any PR body!

## Mission: Audit, Push, and Open Clean `apros`-Vetted PRs for All 4 Verified Wave-1A Branches (ZERO New Repos!)
Target local repositories & branches (all 4 already passed locked `lake build`, `leanchecker --fresh RC=0`, and `3x -I -B` Python oracles):
1. `[REDACTED_SECRET:unix_home_path]/Projects/astra-w1-math0` — branch `feat/astra-w1-dirichlet-rayleigh` @ `d471df6c11af` → PR to `Foundation-0/math0` (receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W1_MATH0_DEC11.md`).
2. `[REDACTED_SECRET:unix_home_path]/Projects/astra-w1-continuum` — branch `feat/astra-w1-causal-gram` @ `efb30617093b` → PR to `Foundation-0/continuum` (receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W1_CONTINUUM_DEC11.md`).
3. `[REDACTED_SECRET:unix_home_path]/Projects/astra-w1-aska` (locate the `optifab` clone dir inside `[REDACTED_SECRET:unix_home_path]/Projects/astra-w1-aska/`) — branch `feat/astra-w1-envelope` @ `dbe7470f606e` → PR to `aska-physical/optifab` (receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W1_ASKA_DEC11.md`, links Issue `#11`).
4. `[REDACTED_SECRET:unix_home_path]/Projects/astra-w1-pcwsc` — branch `feat/astra-w1-e8-wishart-strataflux` @ `47b272b63d87` → PR to `Moissanite-Labs/pc-wsc` (receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W1_PCWSC_E8_DEC11.md`).

## Exact Per-Repo Checklist (Fail-Closed Hygiene, 0 Sanitizer Theater)
For each of the 4 repos:
1. Verify clean `git status`, exact commit SHA matches receipt, and check changed files with `$HOME/.local/bin/aletheia audit-check <changed-dir>` (or `--safety-scan`). Confirm **ZERO** secrets, **ZERO** `/home/<user>` paths, **ZERO** internal IDs (`Track S*`/`EXP-Q*`/`SOP-*`/`CS-*`/`LPI-*`/`AUDIT-*`), **ZERO** Meta `HOLD_PRIVATE_TOS` raw text, **ZERO** weight files. (If any single path has a trivial hygiene leak like a stray `/home/` string, fix ONLY that string in a tiny follow-up commit and re-verify `git diff`; if anything deeper fails, DO NOT push that repo and report it.)
2. Push branch (`git -C <repo> push -u origin <branch>` — standalone command!) and open a PR (`gh pr create --repo <owner>/<repo> --head <branch> --base main --title ... --body-file ...`).
3. **Mandatory `apros` PR body (`SOP-24`):** Direct, precise, Raz-voice prose (concise, British spelling where natural, no AI hype/stock intros, exact verbatim equations, exact Lean `[]`-axiom & `leanchecker --fresh` counts, exact `3x -I -B` oracle counts, explicit Law-4 scope & limitations from each receipt).
4. Record all 4 PR URLs, head SHAs, and audit-check results into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_WAVE1A_PR_PUBLISH_DEC11.md` (`<=30L`).

## Guardrails & Final Turn (Rule 17)
- `CUDA_VISIBLE_DEVICES=""`, NO `lake build` re-runs unless a Lean file was edited (and if ever needed, wrap with `flock -w 900 /tmp/astra_lean_pool.lock`).
- NEVER merge PRs, NEVER force-push `main`, NEVER touch `wc-*` or `[REDACTED_SECRET:unix_home_path]/private-data/`.
- Final turn: call `post_message` (`<=8L`, `<=1,500 B`, starting with `@coordinator [done]` with all 4 PR URLs + receipt SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
