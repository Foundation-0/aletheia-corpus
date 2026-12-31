# Continuation Shipping Brief (Part 2) — Finish Cayley-432 Pure-Math PR (`Foundation-0/math0`) + 4 Issue Comments + Cleanup

## Current Staging State (Resume From Disk — DO NOT Redo Deliverable 1!)
The previous pass already completed and opened Deliverable 1:
- **Live PR #1:** `https://github.com/siliconcordat/loom/pull/16` (branch `study/cayley-fabric-eval` @ `5521f45`).
- **Already-staged Deliverable 2 directory:** `$HOME/.cache/pr_stage/cayley_fabric_ship/math0/studies/cayley-432-congestion-certs/` (contains `topologies.py`, `math_certs.py`, `verify_cayley_432_certs.py`, `mutate_cayley_432_certs.py`, `run_r4.py`, `README.md`, `data/`).
- Source read-only reference (do NOT edit): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi437_brainstorm5/cayley_fabric_work/`.

## Mandatory Pre-Write Gate (`apros`, SOP-24)
Before finalizing any README, PR body, or issue comment:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`.
2. Zero em/en dashes, zero `@`-mentions, zero internal IDs (`LPI-*`/`SOP-*`/`M7`/`@lead`/`cayley-fabric-swarm`), zero model/vendor/CLI names, zero `/home/<user>` paths, zero bare `assert`s.
3. End every GitHub PR description and issue comment with the exact line:
   `Posted via an automated research workflow on behalf of ahrazzle.`
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` on EVERY staged AND live-fetched PR body, README, and issue comment (`0/0` required!).

## Exact Remaining Steps (Execute Cleanly and Fast)
1. **Verify Live PR #1 (`siliconcordat/loom/pull/16`):**
   - Check `gh pr checks 16 --repo siliconcordat/loom` (confirm green or note if repo has no CI workflows).
   - Verify live PR body (`gh pr view 16 --repo siliconcordat/loom --json body -q .body`) passes `verify_apros_gate.py --dupes --strict` (`0/0`) and zero leaks.
   - Verify fresh shallow clone of `siliconcordat/loom` (`--depth 1 -b study/cayley-fabric-eval` in `$HOME/.cache/pr_stage/cayley_fabric_ship/fresh_loom`): `sha256sum -c SHA256SUMS.txt` + `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B cayley_fabric/run_r4.py --check` (`OK`, `0` `__pycache__`, `0` leaks).
2. **Finish, Verify & Ship Deliverable 2 (`Foundation-0/math0`, ref `Foundation-0/math0#522`):**
   - In `$HOME/.cache/pr_stage/cayley_fabric_ship/math0/studies/cayley-432-congestion-certs/`:
     - Check permissions (`chmod 644 *.py *.md` etc. if any file is `0600`) and ensure zero `__pycache__`, zero bare `assert`s, zero `/home/` or internal-ID leaks.
     - Verify `README.md` passes `verify_apros_gate.py --dupes --strict` (`0/0`) and explicitly cross-links `https://github.com/siliconcordat/loom/pull/16` while stating honestly that the exact peak-congestion advantage (`-32.65%`, exact `-16/49`, `1551/2` vs `2303/2`) does NOT convert to a matched-budget E2E/energy win under wire length and ID-local TP/CP `p99` tail.
     - Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --write` AND `python3 -I -B run_r4.py --check` AND `sha256sum -c SHA256SUMS.txt` (fix any failure immediately until 100% PASS, 100% mutant kill, `0` survivors, `0` misattributed, `0` `__pycache__`).
   - Commit on branch `study/cayley-432-congestion-certs`, push, and open PR to `Foundation-0/math0` (`Refs #522`, cross-linking `https://github.com/siliconcordat/loom/pull/16`).
   - Wait for `gh pr checks` on the new `Foundation-0/math0` PR to pass GREEN!
   - Re-verify in a fresh shallow clone (`fresh_math0`): `sha256sum -c SHA256SUMS.txt` + `python3 -I -B run_r4.py --check` (`OK`, `0` `__pycache__`, `0` leaks), plus live PR body `verify_apros_gate.py --dupes --strict` (`0/0`).
3. **Post Coordinated `apros 0/0` Issue Comments (check each issue has no duplicate comment first!):**
   - `siliconcordat/loom#15`
   - `Foundation-0/math0#522`
   - `Moissanite-Labs/kernels#113` (CDG acyclic `22/22`, 1-arc-fault `10/10`, exact MoE AllToAll peak arc reductions uniform `-38.4%` / Zipf `-16.0%` / hot `-15.4%`, plus structural `p99` & wire-length bottleneck on ID-local TP/CP)
   - `Moissanite-Labs/train#8` (matched-budget workload/placement findings, `compute_bound_control` `|dE2E| = 0.0%` pass, `permuted_control` swing `9.1 us .. 771 us` with Cayley `381 us`, why consecutive-ID TP/CP co-location drives `+3481%` chiplet / `+1152%` rack `p99` tail)
   - `Foundation-0/math0#54` (brief tracker entry linking the new `Foundation-0/math0` PR and `siliconcordat/loom#16`)
   - Fetch EVERY posted comment live and confirm `verify_apros_gate.py --dupes --strict` returns `0/0` and leak check returns `0`!
4. **Cleanup & Receipt:**
   - Delete `$HOME/.cache/pr_stage/cayley_fabric_ship/` completely (`rm -rf`) and confirm absent (`STAGING_CAYLEY_DELETED_OK`).
   - Write final receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi437_brainstorm5/SHIP_CAYLEY_FABRIC_RECEIPT.md` with exact PR URLs, commit SHAs, CI results, fresh-clone R4 verification output, all 5 comment URLs, `apros 0/0` staged+live verification, leak check `0`, and `STAGING_CAYLEY_DELETED_OK`.
