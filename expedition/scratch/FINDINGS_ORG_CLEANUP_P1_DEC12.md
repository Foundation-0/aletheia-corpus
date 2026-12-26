# Org Cleanup Phase-1 Execution Receipt (2026-12-12)

## 1. Modified `C2-1` (`<= 10 repos/UTC-day` Guard + `AGENTS.md` + `f0#80`)
- **Org member creation preserved (`true`):** Confirmed via `gh api orgs/<org> --jq .members_can_create_repositories` -> `Foundation-0: true`, `Moissanite-Labs: true`, `aska-physical: true`.
- **Rate-limit guard (`scripts/repo_rate_limit_guard.py` + `tests/test_repo_rate_limit_guard.py`):** Pure Python 3 stdlib, `0` bare `assert`s, `--dry-run`, `--mock-json`, configurable `--limit 10` / `--date` / `--requested`, fail-closed `rc=2` on budget exhaustion or API/input error.
  - R4 parity PASS in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`): `8/8` unit tests + `3/3` `--self-test` PASS.
  - Live check (`2026-12-12` UTC): `260` created today (`F0: 135`, `ML: 83`, `AP: 42`) -> `allowed=false`, `remaining_budget=0`, `rc=2`.
- **`AGENTS.md` & Plugin Verification:** Added compact `Repo Sprawl Guard` under Rule 14 (`$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md`: **`23,909 B / 24,000 B`**); `agy plugin validate --strict` PASS; `aletheia diagnose` `HEALTHY` (`100.0`, `0` alerts/warnings); plugin unit tests `96/96` PASS (`test_context_hygiene` 69, `test_deterministic_guards` 8, `test_repo_rate_limit_guard` 8, `test_sop26_oversight_guard` 7, `test_sop12_guard` 4).
- **`Foundation-0/f0#80` updated:** https://github.com/Foundation-0/f0/pull/80 (`abbbca5 -> 45ae39d`, `AGENTS.md` + `JOIN.md` document `<=10 repos/UTC-day` cap + unsquashed provenance invariant; `10/10` site/gate/org checks PASS).

## 2. `C2-2` & `C2-3` Deletes (Verified Safe — Aborted on Missing `delete_repo` Scope)
- Pre-flight verified `0` real work / `0` PRs / `0` issues on all 3 targets: `Foundation-0/alch` (priv, 1 commit `a7d3817ce8`, `21 B` `README.md`), `Foundation-0/demo-repository` (priv archived GitHub sample), `Moissanite-Labs/excalibur` (`0` ahead / `0` behind `viemccoy/excalibur`).
- All 3 `gh repo delete --yes` calls aborted cleanly (`RC=1`): `HTTP 403: Must have admin rights to Repository... needs the "delete_repo" scope`. Active keyring token scopes: `'gist', 'read:org', 'repo', 'workflow'`.
- **PI 1-liner when ready:** `gh auth refresh -h github.com -s delete_repo && gh repo delete Foundation-0/alch --yes && gh repo delete Foundation-0/demo-repository --yes && gh repo delete Moissanite-Labs/excalibur --yes`

## 3. `C2-4` Unsquashed Provenance-Preserving Archive (`Moissanite-Labs/fractal-neural-synthesis`)
- Imported clean-room `contrib/su2_procedural_transport/` (`5` files, `4,045` LOC; `0` upstream BSL-1.1 files checked into tree) into `Moissanite-Labs/siliconcordat` under `archived-experiments/fractal-neural-synthesis-su2-transport/` via `git merge -s ours --no-commit --allow-unrelated-histories` + `git read-tree --prefix=... -u bdbd568afa:contrib/su2_procedural_transport`.
- **PR (DO NOT SQUASH notice):** https://github.com/Moissanite-Labs/siliconcordat/pull/22 (`413e472`, parents `28d3238` + `bdbd568afa`).
- **Preservation tag verified on GitHub:** `preserve/fractal-neural-synthesis-bdbd568afa` -> `bdbd568afaab596f828554ff05aa5cc053171319`.
- **Zero-drift provenance check:** `AuthorDate=2026-11-26T04:07:57-06:00`, `CommitDate=2026-11-26T04:35:45-06:00` identical; `5/5` file SHA-256 identical.
- **Archived (never deleted):** Updated `Moissanite-Labs/fractal-neural-synthesis` description pointing to `siliconcordat` + tag and ran `gh repo archive` (`archived: true`).

## 4. `C2-5` Safe Transfer & HALO Deferral
- **Transferred:** Verified `0` `ground0` pins (`grep` on `Foundation-0/ground0` = `0`); transferred `Foundation-0/hbri-platos-key` -> https://github.com/Moissanite-Labs/hbri-platos-key (`HEAD` & dates identical: `77c519cbbd4f63683a4cae6817010c911e3d33ca`, `2026-12-05T21:37:55Z`).
- **Deferred (`DEFERRED_POST_HALO_JUDGING`):** `Foundation-0/wc-opti`, `Foundation-0/wc-spec`, `Foundation-0/wc-showcase` verified untouched (`private=true, archived=false`); hold through `2026-12-13 23:59 PT` / `2026-12-14T08:05Z`.

## 5. `C2-8` Metadata & Licence PRs (Non-Destructive, `0` `*-certs` Touched)
- **Descriptions updated (`7/7` verified):** `aska-physical/{funi-floors,[REDACTED_SECRET:private_org_ref],dock}`, `Moissanite-Labs/{.github,warp-drive}`, `Foundation-0/{nhanes-bioimpedance,[REDACTED_SECRET:private_org_ref]}`.
- **Licence PRs opened (`34/34`, `0` errors; `37/37` unlicensed public non-certs accounted for):**
  - **Foundation-0 (`13` opened + `2` pre-existing `#3` PRs on `finite-state-proofs`, `spectral-inertia`):** `.github#9` (Apache-2.0), `0ld-ways#4` (Apache-2.0), `astr0#10` (Apache-2.0), `continuum#50` (Apache-2.0), `cosmic-denoising#2` (Apache-2.0), `discussi0n#7` (CC-BY-4.0), `edumon#4` (MIT), `gravity#36` (Apache-2.0 + `LICENSE-DOCS` CC-BY-4.0), `hawking#2` (Apache-2.0), `hist0ria#8` (Apache-2.0), `quantum#2` (Apache-2.0), `quotient-lp-bounds#16` (Apache-2.0), `silic0n#6` (Apache-2.0).
  - **Moissanite-Labs (`10` opened; `excalibur` excluded as untouched 3rd-party fork staged for deletion):** `.github#13` (MIT), `exo-os#142` (MIT), `exo-tui#4` (MIT), `exofab#21` (MIT), `exoframe#8` (MIT), `exorien#2` (MIT), `siliconcordat#23` (CC-BY-4.0), `spliceware#11` (CC-BY-4.0), `synbios#68` (MIT), `synmerit#19` (Apache-2.0).
  - **aska-physical (`11` opened):** `.github#4` (CC-BY-4.0), `cfrp-masts#8` (Apache-2.0), `cfrp-truss#11` (Apache-2.0), `dock#13` (MIT), `fibral-rigidity#13` (Apache-2.0), `funi-floors#13` (Apache-2.0), `funi-frame#7` (Apache-2.0), `graph-fab#2` (Apache-2.0), `impedence-analyzers#9` (Apache-2.0), `shahid-site#3` (MIT), `venturi-collars#9` (Apache-2.0).

## 6. External `apros` Updates & Workspace Hygiene
- **`f0#79`:** https://github.com/Foundation-0/f0/issues/79#issuecomment-7662391228 (`0` leaks, kept OPEN)
- **`silistack#10`:** https://github.com/Moissanite-Labs/silistack/issues/10#issuecomment-7662391514 (`0` leaks, kept OPEN)
- **`dock#11`:** https://github.com/aska-physical/dock/issues/11#issuecomment-7662391771 (`0` leaks, kept OPEN)
- **Hygiene:** Automated leak scan `0` hits across all 3 comments; all `/tmp/p1_*` clones/scripts deleted (`TMP_CLEAN=true`).
