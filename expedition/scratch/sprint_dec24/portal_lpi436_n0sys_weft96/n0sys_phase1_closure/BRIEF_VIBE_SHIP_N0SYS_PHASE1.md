# VIBE-SHIP-N0SYS-PHASE1 — Ship `Foundation-0/n0sys` Phase 1 Controls & `adjudication_state_hash` PR

## Mission
Ship the verified Phase 1 Deterministic Structural Controls, Impossibility Witnesses (`F5`–`F8`), and `adjudication_state_hash` cache-invalidation fix from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/n0sys_phase1_closure/` cleanly as a PR to **`Foundation-0/n0sys`** (stacked onto `feat/phase0-deterministic-controls`, the branch of open PR `#2`), and post a concise verified update on **`Foundation-0/n0sys#1`**!

**FIRST:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing ANY external prose (PR title/body, README/report prose, issue comments)!
**DO NOT** edit any files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/` or `verification/AUDIT_LOG.md` (another worker owns ledger updates right now; you only write inside your staging dir + final receipt!).

---

## Primary `T^0` Source (Read-Only)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/n0sys_phase1_closure/`
  - Inspect `SHA256SUMS.txt` (`35` files), `R4_RECEIPT.json`, `N0SYS_PHASE1_CLOSURE_REPORT.md`, `BENCHMARK_PHASE1.json`, `n0sys/`, `fixtures/`, `fixtures_phase1/`, `benchmark_phase1.py`, `verify_phase1.py`, `mutate_phase1.py`, `run_r4.py`.

## Strict Public-PR Staging & Hygiene Rules
1. Clone `https://github.com/Foundation-0/n0sys.git` into `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/n0sys_phase1_pr`.
2. Check out the base branch of open PR `#2` (`feat/phase0-deterministic-controls`) and create a clean stacked branch: `git checkout -b feat/phase1-singleton-closure-controls origin/feat/phase0-deterministic-controls`.
3. Inspect what files are already on `feat/phase0-deterministic-controls` vs what files are in `n0sys_phase1_closure/` (`35` manifest files).
4. Copy ONLY clean public deliverables into the repo (excluding any internal briefing docs, `BRIEF_*.md`, `*.log`, `docs/SOP27_CONSTRAINTS.md`, `docs/ISSUE1_EXCERPT.md`, `docs/VERGE_SCHUR_SPEC.md` if any exist — keep the Phase 0 public layout clean and consistent with PR `#2`!).
5. **CRITICAL PUBLIC HYGIENE & LEAK SCAN across EVERY file in the staged PR:**
   - **0** `/home/` or username paths
   - **0** internal IDs (`ASTRA-`, `OPUS-`, `LPI-`, `EXP-`, `SOP-`, `KG-`, `AUDIT-`, `CS-`, `R-7`, `R-13`, `Savant`)
   - **0** model/vendor/CLI/tier names (`codex`, `claude`, `gemini`, `mistral`, `vibe`, `qwen`, `openai`, `anthropic`, `astra`, `opus`, `aletheia`)
   - **0** em dashes (`—`) or en dashes (`–`) in prose/markdown/PR body/comments (use `:`, `;`, commas, or ` - ` cleanly!)
   - **0** `@`-mentions in prose/PR body/comments
   - **0** bare `assert`s, **0** `__pycache__`
   - Note: if `N0SYS_PHASE1_CLOSURE_REPORT.md` or any `.md` file contains `KG-1`, `—`, `–`, `R-7`, `R-13`, `ASTRA-76`, `ASTRA-77`, etc., create a clean public `PHASE1_REPORT.md` (passing `verify_apros_gate.py --dupes --strict` `0/0`!) and regenerate `R4_RECEIPT.json` + `SHA256SUMS.txt` cleanly inside the staging repo so `run_r4.py --check` AND `sha256sum -c SHA256SUMS.txt` pass `100%` on the exact public payload!
   - Preserve the honest Law-4 scope framing clearly in public prose: explicitly state these are **constructed deterministic structural controls & impossibility witnesses** (not an empirical LLM discovery or retrieval benchmark; Phase 2 empirical testing remains open).
6. **Pre-Push Verification Gate (inside staged repo):**
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B n0sys/verify_phase0.py` (`65/65` PASS)
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B n0sys/mutate_phase0.py` (`79/79` killed)
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_phase1.py` (`2,539/2,539` PASS)
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B mutate_phase1.py` (`91/91` killed)
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check` (`ok: true`, 3x byte-identical)
   - `sha256sum -c SHA256SUMS.txt` (`100% OK`)
   - Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on PR title+body, `PHASE1_REPORT.md`, and the `Foundation-0/n0sys#1` comment -> ALL MUST BE **`0/0`**!
7. **Push, Open PR, Comment & Fresh-Clone Verify:**
   - Push `feat/phase1-singleton-closure-controls` to `origin`.
   - Open PR via `gh pr create --repo Foundation-0/n0sys --base feat/phase0-deterministic-controls --head feat/phase1-singleton-closure-controls ...` (clearly noting in the PR body that it is stacked on `#2` and adds Phase 1 deterministic controls `F5`–`F8` + `adjudication_state_hash`, ending with `Posted via an automated research workflow on behalf of ahrazzle.`).
   - Post a crisp update comment on `Foundation-0/n0sys#1` linking the new PR, summarizing the exact 4-arm scorecard (`95/134`, `118/134`, `122/134` with `12` stale approvals, `134/134`) and honest scope tag, ending with `Posted via an automated research workflow on behalf of ahrazzle.`.
   - Re-verify the LIVE PR body and LIVE issue comment via `gh api` + `verify_apros_gate.py --dupes --strict` (`0/0` live!).
   - Clone `feat/phase1-singleton-closure-controls` fresh into `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/n0sys_phase1_fresh`, run `sha256sum -c SHA256SUMS.txt` + `python3 -I -B run_r4.py --check` (`RC=0`), then **DELETE BOTH `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/n0sys_phase1_pr` AND `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/n0sys_phase1_fresh`** (`STAGING_DELETED_OK`)!

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/n0sys_phase1_closure/SHIP_N0SYS_PHASE1_RECEIPT.md` containing:
- Exact PR URL, head branch, base branch, commit SHA, `Foundation-0/n0sys#1` comment URL
- Exact fresh-clone SHA count (`N/N OK`), Phase 0 (`65/65`, `79/79`) & Phase 1 (`2,539/2,539`, `91/91`) counts, 3x R4 receipt hash
- Exact `apros` gate `0/0` staged + live verification, `0` leaks, `0` em/en dashes, `0` `@`-mentions, `STAGING_DELETED_OK`.
