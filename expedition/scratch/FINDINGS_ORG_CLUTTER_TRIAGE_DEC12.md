# Org Repo-Clutter Remediation & Class-2 Sign-Off Receipt (2026-12-12)

## 1. Ground-Truth Inventory & Provenance Verification
- **`Foundation-0` (`f0#79`):** `200` repos (`190` pub, `10` priv; `134` `*-certs`, `1` archived `demo-repository`, `15` pub unarchived no-license). `ground0` pins `69` entries across `28` repos (`0/134` `*-certs`).
- **`Moissanite-Labs` (`silistack#10`):** `137` repos (`129` pub, `8` priv; `82` `*-certs`, `3` archived `n001`/`n30`/`mettle`, `11` pub unarchived no-license). `ground0` pins `20` entries across `18` repos (`0/82` `*-certs`).
- **`aska-physical` (`dock#11`):** `56` repos (`54` pub, `2` priv; `41` `*-certs`, `0` archived, `11` pub unarchived no-license, `funi-floors` + `[REDACTED_SECRET:private_org_ref]` empty desc). `ground0` pins `5` entries across `4` repos (`0/41` `*-certs`).
- **Critical Data-Loss Catch (`Moissanite-Labs/fractal-neural-synthesis`):** `master` is `0` ahead / `52` behind `pCwOrM/fractal-neural-synthesis`, **BUT** non-default branch `feat/su2-procedural-transport-and-s73-audit` holds **1 unmerged org commit** (`bdbd568afa`, 5 files / 4,045 LOC under `contrib/su2_procedural_transport/`; no other public copy exists). **DO NOT DELETE** before archiving or preserving `bdbd568afa`!
- **Fork Verification:** `Moissanite-Labs/excalibur` = `0` ahead / `0` behind `viemccoy/excalibur` (`main` only, `0` PRs/issues); `Moissanite-Labs/warp-drive` = `60` ahead / `11` behind `siliconcordat/warp` + `ground0` pin `128ca4af7e`. `Foundation-0/alch` = private, 1 commit `a7d3817ce8` (`21 B` `README.md`), `0` PRs/issues.

## 2. Class-1 Non-Destructive Remediations Executed (0 Deletions / 0 Archives / 0 Closures)
| Org | Target | PR / Comment URL | HEAD SHA | Verification & Hygiene |
| --- | --- | --- | --- | --- |
| `Foundation-0` | `silic0n` | https://github.com/Foundation-0/silic0n/pull/4 | `7f664e0` | Valid JSON `catalog.json`, confirmed scope + ML/AI boundary, `0` leaks |
| `Foundation-0` | `f0` | https://github.com/Foundation-0/f0/pull/80 | `abbbca5` | `AGENTS.md`+`JOIN.md` (`silic0n`/`bi0`/`hist0ria`+folder-first), `10/10` checks PASS |
| `Moissanite-Labs` | `siliconcordat` | https://github.com/Moissanite-Labs/siliconcordat/pull/21 | `c394c3d` | `ecosystem-map/2026-12-12-map.md` (129 pub repos, fork/pin audit), `0` leaks |
| `aska-physical` | `cfrp-strengthening` | https://github.com/aska-physical/cfrp-strengthening/pull/22 | `58bfe47` | `.zenodo.json` -> `aska-physical` URL, `make verify` + SHA256SUMS PASS |
| `aska-physical` | `dock` | https://github.com/aska-physical/dock/pull/12 | `684fa16` | `optifab v0.3.3` sync + paginated org sync (`per_page=100`, `*-certs` filter), JS/mock PASS |
| `Foundation-0` | `f0#79` comment | https://github.com/Foundation-0/f0/issues/79#issuecomment-7662034300 | — | `apros`, `0` private repo names/IDs/paths; issue kept OPEN |
| `Moissanite-Labs` | `silistack#10` comment | https://github.com/Moissanite-Labs/silistack/issues/10#issuecomment-7662034546 | — | `apros`, flags `fractal-neural-synthesis` `bdbd568afa` catch; issue kept OPEN |
| `aska-physical` | `dock#11` comment | https://github.com/aska-physical/dock/issues/11#issuecomment-7662034764 | — | `apros`, links `#22` & `#12` + PR `#10` coordination; issue kept OPEN |

- **Avoided Open-PR Collisions:** Untouched `silistack` `README.md`/`stack_manifest.json` (`#2`, `#5`), `siliconcordat` `README.md`/`SILICONCORDAT.md` (`#8`, `#12`), `warp-drive` `README.md` (`#11,#36,#38,#41,#42,#43`), `aletheia/AGENTS.md` (`#149`).

## 3. Aletheia Repo-Creation Guardrail Proposal (`AGENTS.md` Near 24 KB Ceiling)
- Local `$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` is **`23,709 B / 24,000 B`** (`291 B` headroom; left untouched to avoid ceiling overrun or racing Cycle 43).
- **Proposed compact addition (`148 B`, for `@kaizen-core` / PI when trimming headroom):**
  `Repo Sprawl Guard: NEVER run gh repo create without explicit PI sign-off; land new studies/certs as folder PRs in the canonical subject/home repo.`

## 4. Class-2 Destructive / Admin Actions Staged for Explicit PI Sign-Off
| ID | Org & Scope | Action & Exact Staged Command(s) | Zero-Data-Loss Pre-Flight Gate |
| --- | --- | --- | --- |
| **C2-1** | All 3 orgs (admin) | Lock repo creation to org owners: `gh api -X PATCH orgs/{Foundation-0,Moissanite-Labs,aska-physical} -f members_can_create_repositories=false` | Confirm no CI bot relies on member-level repo creation |
| **C2-2** | `Foundation-0` (`alch`, `demo-repository`) | Delete empty/sample private repos (`f0#79` D6): `gh repo delete Foundation-0/alch --yes && gh repo delete Foundation-0/demo-repository --yes` | Verified: `alch` = 1 commit (`a7d3817ce8`, `21 B` README, 0 PR/issue); `demo-repository` = archived GitHub sample |
| **C2-3** | `Moissanite-Labs` (`excalibur`) | Delete untouched 3rd-party fork (`silistack#10` D10): `gh repo delete Moissanite-Labs/excalibur --yes` | Verified: `0` ahead / `0` behind `viemccoy/excalibur`, `main` only, `0` PR/issue |
| **C2-4** | `Moissanite-Labs` (`fractal-neural-synthesis`) | **HOLD DELETE** — archive or extract `feat/su2-procedural-transport-and-s73-audit` (`bdbd568afa`) first, then `gh repo archive Moissanite-Labs/fractal-neural-synthesis --yes` (or delete post-preservation) | **BLOCKED until `bdbd568afa` (`contrib/su2_procedural_transport/`) is merged/preserved in a canonical repo or archived** |
| **C2-5** | `Foundation-0` -> `Moissanite-Labs` (4 repos) | Transfer `hbri-platos-key` (pub) + `wc-opti`, `wc-spec`, `wc-showcase` (priv, post-judging) via `gh api -X POST repos/Foundation-0/<r>/transfer -f new_owner=Moissanite-Labs` | Verify `0` `ground0` pins (`hbri-platos-key`: confirmed `0`), confirm HALO judging links no longer need old URLs |
| **C2-6** | All 3 orgs (`257` `*-certs` repos) | Create `aska-physical/works` (if D1 approved); unsquashed `git subtree add` for `134` F0 + `82` ML + `41` AP cert suites + transfer 40 AP tracker issues; then `gh repo archive <org>/<r> --yes` + `MOVED →` desc/README | Verified `0/257` `ground0` pins & `0` open PRs; verify target CI + `SHA256SUMS` PASS in destination before archiving each source |
| **C2-7** | All 3 orgs (`74` project/layer/idea repos) | Drain open PR queues (`f0`: 161, `ml`: 410, `ap`: 24), unsquashed subtree import + copy `preserve/ground0/*` tags + add `ground0` `current_home`, then `gh repo archive <org>/<r> --yes` (NEVER delete pinned repos) | Verify every open PR merged/closed/reopened, every `ground0` SHA (`69` F0 / `20` ML / `5` AP) + tag resolves, HF/Pages/Zenodo links updated |
| **C2-8** | All 3 orgs (metadata & licences) | Settle Phase-0 decisions (`f0#79` D1-11, `silistack#10` D1-14, `dock#11` D1-12), assign licences to `37` unlicensed pub repos (`15` F0, `11` ML, `11` AP), update descriptions/topics (`dock`, `funi-floors`, `[REDACTED_SECRET:private_org_ref]`, `.github`, `warp-drive`) | Explicit owner decision per licence/repo; `project-asma`, `asma-data`, and private repos (`[REDACTED_SECRET:private_org_ref]`, `pc-wsc`, etc.) stay separate |

## 5. Hygiene & Workspace Cleanup
- All `/tmp/triage-*` clones removed; `0` modified/untracked files left in local git repos; automated leak check `PASS` (`0` private repo names, `0` host paths, `0` internal IDs/secrets in all 5 PRs and 3 issue comments).
