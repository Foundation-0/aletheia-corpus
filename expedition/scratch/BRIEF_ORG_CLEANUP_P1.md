# Worker Brief: Org Cleanup Phase 1 (`C2-1` mod `<=10/day`, `C2-2`, `C2-3`, `C2-4`, `C2-5` safe, `C2-8`)

## PI-Approved Directives & Hard Invariants
The PI approved all Class-2 actions from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ORG_CLUTTER_TRIAGE_DEC12.md` with **TWO MANDATORY INVARIANTS**:
1. **Modified `C2-1` (`<= 10 repos/day`, NOT owner-only lock):** Keep `members_can_create_repositories=true` on all 3 orgs (`Foundation-0`, `Moissanite-Labs`, `aska-physical`). Instead, enforce a hard limit of **at most 10 new repositories created per UTC day** across our 3 orgs.
2. **100% Provenance Preservation:** NEVER squash, rebase, or rewrite commit dates (`AuthorDate` / `CommitDate`). Preserve exact original commit SHAs and original timestamps on every piece of work; ARCHIVE (never delete) any repo holding real work.

## Exact Tasks to Execute (In Order)
1. **Verify `members_can_create_repositories=true` + Implement Hard `<= 10 repos/UTC-day` Guard (`C2-1` mod):**
   - Confirm via `gh api orgs/{Foundation-0,Moissanite-Labs,aska-physical} --jq .members_can_create_repositories` that member repo creation remains enabled (`true`) on all 3 orgs.
   - Create `$HOME/.gemini/config/plugins/aletheia-research/scripts/repo_rate_limit_guard.py` (pure Python 3 stdlib, 0 bare `assert`s, runnable under `-I -B`, `-I -O -B`, `-I -B -W error`):
     - Queries GitHub API (`gh repo list <org> --limit 100 --json name,createdAt` across `Foundation-0`, `Moissanite-Labs`, `aska-physical`, plus `--dry-run` / `--mock-json` for deterministic unit tests!).
     - Counts repos created on the current UTC date (`YYYY-MM-DD`, configurable `--limit 10`).
     - Exits `0` with remaining budget JSON if `created_today < limit`, or fails closed with exit code `2` if `created_today >= limit`!
     - Add unit tests under `$HOME/.gemini/config/plugins/aletheia-research/tests/test_repo_rate_limit_guard.py` and run in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Update `$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` (currently `23,709 B / 24,000 B` -> strictly keep final size `< 24,000 B`!! Verify `wc -c` AND run `agy plugin validate --strict` + `aletheia diagnose`!) adding the compact rule:
     `Repo Sprawl Guard: folder-first PRs in canonical repos; <=10 new repos/UTC-day across orgs (verify via scripts/repo_rate_limit_guard.py); preserve unsquashed commit dates/SHAs on any migration.`
   - Also update `Foundation-0/f0#80` (branch of PR #80) to document the `<= 10 repos/UTC-day` policy + provenance preservation cleanly!
2. **Execute `C2-2` & `C2-3` (ONLY Verified Zero-Discovery Empties / Untouched Fork):**
   - Re-verify immediately before each delete:
     - `Foundation-0/alch` (private, `1` commit `21 B` empty README, `0` PRs/issues) -> `gh repo delete Foundation-0/alch --yes`
     - `Foundation-0/demo-repository` (archived GitHub sample) -> `gh repo delete Foundation-0/demo-repository --yes`
     - `Moissanite-Labs/excalibur` (`0` ahead / `0` behind `viemccoy/excalibur`, `0` PRs/issues) -> `gh repo delete Moissanite-Labs/excalibur --yes`
   - If ANY check fails (e.g., unexpected commit or missing delete permission), ABORT that delete and report exact error in receipt.
3. **Execute `C2-4` WITH 100% PROVENANCE PRESERVATION (`Moissanite-Labs/fractal-neural-synthesis`):**
   - Inspect `Moissanite-Labs/silistack#10` for the canonical destination for `contrib/su2_procedural_transport/` (default `Moissanite-Labs/siliconcordat` under `archived-experiments/fractal-neural-synthesis-su2-transport/` if `silistack#10` does not specify another).
   - Fetch `Moissanite-Labs/fractal-neural-synthesis` branch `feat/su2-procedural-transport-and-s73-audit` (commit `bdbd568afa`) **UNSQUASHED**:
     - Use `git fetch` + `git merge -s ours --no-commit --allow-unrelated-histories <sha>` + `git read-tree --prefix=<dest_subdir>/ -u <sha>` + `git commit` (preserving `bdbd568afa` as an exact unmodified parent commit with its byte-for-byte original `AuthorDate` & `CommitDate`!).
     - Verify `git log -1 --format="%H %aI %cI" bdbd568afa` matches the source repo identically!
     - Push branch & open a clean PR (with bold note: **MERGE VIA STANDARD MERGE COMMIT — DO NOT SQUASH** to preserve original dates/SHAs) AND push tag `preserve/fractal-neural-synthesis-bdbd568afa` directly to `bdbd568afa` on the destination repo!
     - Only AFTER verifying the tag & PR are pushed on GitHub, **ARCHIVE** (`gh repo archive Moissanite-Labs/fractal-neural-synthesis --yes`, NEVER delete!) and update its description to point to the preserved home.
4. **Execute `C2-5` Safe Transfer NOW (DEFER `wc-*` Post-HALO):**
   - Double-check `0` `ground0` pins on `Foundation-0/hbri-platos-key`, then transfer `Foundation-0/hbri-platos-key` -> `Moissanite-Labs` via `gh api -X POST repos/Foundation-0/hbri-platos-key/transfer -f new_owner=Moissanite-Labs` (GitHub transfer preserves 100% commit dates/SHAs/PRs/redirects).
   - **DO NOT** transfer `wc-opti`, `wc-spec`, or `wc-showcase` yet (HALO judging runs through `2026-12-13 23:59 PT` / `2026-12-14T08:05Z`!); record them cleanly as `DEFERRED_POST_HALO_JUDGING`.
5. **Execute `C2-8` Metadata & Licence Fixes (Non-Destructive):**
   - Fix missing repo descriptions (`aska-physical/funi-floors`, `aska-physical/[REDACTED_SECRET:private_org_ref]`, and any others listed in `f0#79`/`silistack#10`/`dock#11` via `gh repo edit --description ...`).
   - Check the `37` unlicensed public unarchived repos (`15` F0, `11` ML, `11` AP) against `f0#79`, `silistack#10`, `dock#11` licence recommendations (MIT/Apache-2.0/CC-BY-4.0 as specified by the org hub). Open clean `add-license` PRs (exclude any `*-certs` repos being archived by sibling workers so there is zero wasted work!).
6. **External Prose, Cleanup & Receipt:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before posting ANY PR or issue comment (0 internal IDs, 0 host paths, 0 secrets, 0 private repo names in public issues!).
   - Post concise `apros` progress comments on `Foundation-0/f0#79`, `Moissanite-Labs/silistack#10`, and `aska-physical/dock#11` noting the `<= 10 repos/day` policy, provenance-preserving unsquashed migration rule, and completed Phase-1 actions.
   - Clean up all temporary clones/worktrees under `/tmp` before exiting.
   - Write receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ORG_CLEANUP_P1_DEC12.md` (`<= 60` lines), post compact `[done]` (`<= 8L`, `<= 1,500 B`) on the swarm board, and call `swarm_wait` in the same turn.
