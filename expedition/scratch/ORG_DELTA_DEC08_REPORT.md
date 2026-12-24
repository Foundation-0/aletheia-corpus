# Org Delta Excavation Report: Foundation-0 & Moissanite-Labs (Since 2026-12-07T00:00Z)

## Executive Summary
- **Window & Scope:** `2026-12-07T00:00:00Z` through `2026-12-08T14:55Z` across `115` repositories (`62` in `Foundation-0`, `53` in `Moissanite-Labs`).
- **Updated Repositories (`9` total):** `8` in `Foundation-0` (`gravity`, `continuum`, `0ld-ways`, `math0`, `ground0`, `proven-commons`, `aletheia-corpus` `[PRIVATE]`, `aletheia`) and `1` in `Moissanite-Labs` (`siliquant`). No new GitHub Discussions or Releases occurred in either org.
- **Activity Totals (Updated Repos):** `23` new `main` commits (`ground0`: 20, `aletheia-corpus`: 2, `0ld-ways`: 1); `32` non-`main` branches committed/updated (`21` unmerged/ahead of `main`, `11` merged into `main`); `61` currently open PRs (`29` PRs created/updated/merged since cutoff: `5` new, `11` merged, `13` rebased/updated); `3` new issue comments (`aletheia-corpus` `#1`, `#4`; `siliquant` `#58`); `0` new PR review comments; `0` new PR reviews submitted.
- **Unlinked New Branches (`SOP-9` Catches):** `claude/matter-gravity-spacetime-gvvypj` pushed to **both** `Foundation-0/gravity` (`+12/-0`, `2026-12-08T10:49:43Z`) and `Foundation-0/continuum` (`+2/-0`, `2026-12-08T10:32:18Z`) without an open pull request; `Moissanite-Labs/siliquant` has `exp/gemma-ball-results-ccf045d` (`+1/-261`, `2026-12-07T23:39:48Z`, login-freeze incident note).
- **New Repo & Major Landings:** `Foundation-0/0ld-ways` launched (`2026-12-08T05:29:57Z`) with Issue `#1` + PR `#2` (`13` threads, `99` seed cases, `24` hypotheses). `Foundation-0/ground0` merged `10` PRs (`#3, #12, #14-#18, #25-#27`) and opened `#28` (`13,355` decls headline). `Foundation-0/math0` rebased `13` open PR branches onto `main` (`df559baf31`, `85/85` CI pass; `#4, #61, #66` now `clean`). `Foundation-0/aletheia#153` added license + Pure-Init Lean non-vacuity filter (`+2,153/-0`, `clean`, all CI green). `Foundation-0/aletheia-corpus#1` merged (`16,932` files, Pass `#122`).
- **Dedicated Worker Scope (`siliquant#143` / `exp/gemma-27b-1e`):** High-level status only — `10` commits ahead of `main` (`04f6a1e85d4a`, `2026-12-08T14:22:55Z`, `24/26` rows, `PR#143` `clean`, after 2 Metal OOMs); comment posted on `siliquant#58`.
- **CI Failures & Non-OK Runs:** `3/168` workflow runs on updated repos did not succeed (`ground0` CodeQL `startup_failure` on `PR#28` & `queued` on `main`; `proven-commons` `CI` `action_required` on `sync/upstream` `#10`). Across `106` non-pushed repos, `13` ran scheduled CI (`12` passed, `1` failed: `Moissanite-Labs/exo` `ci` run `47889028869` due to `test (macos-latest, py3.13)` cancellation). Pre-cutoff open PR check failures persist on `math0#80`, `continuum#23`, `proven-commons#8`; dirty merge conflicts on `aletheia#130`, `siliquant#126`, `siliquant#135`.
- **Security Alerts & Reviewers:** `0` new security/secret alerts opened since cutoff; pre-cutoff open alerts persist on updated repos `siliquant` (`8` active `google_api_key` alerts `#1-#8`), `math0#1` (high CodeQL), `continuum#1` (high CodeQL). `0` active `requested_reviewers` / `requested_teams`. Private repos `wc-opti` (`2026-12-06`) and `wc-spec` (`2026-12-05`) had `0` post-cutoff updates; external collaborators (`rohanarun`, `1337isnot1337`, user `WC-spec`) had `0` org activity since cutoff (`github-actions[bot]` `NONE` updated `proven-commons#10`).

---

## 1. Repository Delta Inventory (`Since 2026-12-07T00:00:00Z`)

| Repository | Org | Vis | Default | Latest Push (UTC) | `main` Commits | Updated Non-`main` Branches (Unmerged / Total) | Open PRs (Recent Activity) | New Comments (IC / RC / Rev) | CI Non-OK / Total |
| :--- | :--- | :--- | :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| `Foundation-0/gravity` | F0 | Public | `main` | `2026-12-08T10:49:45Z` | 0 | 1 (`1` unmerged / `25` total) | 1 (`0` recent) | 0 / 0 / 0 | 0 / 0 |
| `Foundation-0/continuum` | F0 | Public | `main` | `2026-12-08T10:32:21Z` | 0 | 1 (`1` unmerged / `30` total) | 12 (`0` recent) | 0 / 0 / 0 | 0 / 1 |
| `Foundation-0/0ld-ways` | F0 | Public | `main` | `2026-12-08T06:02:33Z` | 1 | 1 (`1` unmerged / `2` total) | 1 (`1` new open) | 0 / 0 / 0 | 0 / 1 |
| `Foundation-0/math0` | F0 | Public | `main` | `2026-12-08T00:14:37Z` | 0 | 13 (`13` unmerged / `23` total) | 19 (`13` updated) | 0 / 0 / 0 | 0 / 85 |
| `Foundation-0/ground0` | F0 | Public | `main` | `2026-12-07T19:19:31Z` | 20 | 11 (`1` unmerged, `10` merged / `21` total) | 1 (`1` new open, `10` merged) | 0 / 0 / 0 | 2 / 44 |
| `Foundation-0/proven-commons` | F0 | Public | `main` | `2026-12-07T17:33:34Z` | 0 | 1 (`1` unmerged / `5` total) | 3 (`1` updated) | 0 / 0 / 0 | 1 / 4 |
| `Foundation-0/aletheia-corpus` | F0 | **Private** | `main` | `2026-12-07T17:08:20Z` | 2 | 1 (`0` ahead, merged / `4` total) | 1 (`1` merged) | 2 / 0 / 0 | 0 / 0 |
| `Foundation-0/aletheia` | F0 | Public | `main` | `2026-12-07T06:16:00Z` | 0 | 1 (`1` unmerged / `55` total) | 14 (`1` new open) | 0 / 0 / 0 | 0 / 3 |
| `Moissanite-Labs/siliquant` | ML | Public | `main` | `2026-12-08T14:22:59Z` | 0 | 2 (`2` unmerged / `99` total) | 9 (`1` new open) | 1 / 0 / 0 | 0 / 30 |

*(Note: `54` other `Foundation-0` repos and `52` other `Moissanite-Labs` repos had no git pushes, PRs, issues, discussions, or releases since `2026-12-07T00:00:00Z`. Scheduled CI on `13` of those `106` repos produced `1` failure on `Moissanite-Labs/exo`.)*

---

## 2. Detailed Per-Repository Updates (`SOP-9`)

### 2.1 `Foundation-0/0ld-ways` (New Public Repo)
- **Commits on `main` (1):** `2dd182d27d` (`2026-12-08T05:29:57Z`, `orda-aska`): `Initial commit`.
- **Non-`main` Branches (1/2):** `bayan/exciting-einstein-fhbsz4` (`3e4ff04026fa`, `2026-12-08T06:02:31Z`, author `claude`, `+1/-0` ahead of `main`): `Scaffold the registry: 13 threads, 99 seed cases, 24 hypotheses`.
- **Issues & PRs:**
  - Issue `#1` (open, `2026-12-08T05:35:56Z`, `orda-aska`): `Original query` — seeds the two foundational questions on lost historical knowledge/insights and missed cross-field patterns.
  - PR `#2` (open, `2026-12-08T06:26:37Z`, `orda-aska`, `mergeable=clean`, `+7897/-1` across `154` files): `Scaffold the registry: 13 threads, 99 seed cases, 24 hypotheses` (`threads/` L1-L6, P1-P6, V1; `cases/` 99 recalled records; `hypotheses/` 24 untested N0 records; `ORIGIN.md`, `METHOD.md`, `INDEX.md`, `HYPOTHESES.md`).
- **Comments/CI/Alerts:** `0` comments/reviews. `Check registry` workflow + 3 matrix checks (`Python 3.11`, `3.12`, `3.13`) all `completed/success`.

### 2.2 `Foundation-0/gravity`
- **Commits on `main`:** `0` since cutoff.
- **Non-`main` Branches Updated (1/25):** `claude/matter-gravity-spacetime-gvvypj` (`143c1c5ffc21`, `2026-12-08T10:49:43Z`, author `claude`, **`+12/-0` ahead of `main`**, **NO open PR**):
  - `12` commits (`05:22:16Z` to `10:49:43Z` UTC on `2026-12-08`), modifying `README.md` (`+4/-0`), `SHA256SUMS`, and adding `research/matter-gravity-spacetime-20261208/` (`README.md`, `ANOMALIES.md`, `COUNTERPARTS.md`, `EQUILIBRIUM.md`, `MATTER_TIME.md`, `MIRROR_ENTANGLEMENT.md`, `probe.py`, `results.json`, `test_probe.py`; total `11` files).
  - Key commit headlines: `df8d33b258` refraction map probe -> `bfbe439020` force-free spectrum -> `063250dd94`/`a2908abf1e` anomaly scorecard & Hubble-tied scale test -> `37c06e0c1c`/`9598b2bee5` matter-time note -> `a5ac5136df`/`b2f2751075` counterparts note & neutral radius -> `dc96ca7bf3` double-slit link -> `e5b83ce23e`/`5a0305e814`/`143c1c5ffc` mirror-entanglement & equilibrium notes.
- **Open PRs (1 total, `0` recent activity):**
  - PR `#28` (pre-cutoff `2026-11-24T23:11:49Z`, `zero-aska`, `symbiosis/2026-11-review`, `+9742/-135` / `118` files, `mergeable=unknown`, prior comment by `ahrazzle`): `Data tests of the 185 km/s claims, and check modes that fail`.
- **Comments/CI/Alerts:** `0` post-cutoff comments, `0` CI runs, `0` dependabot alerts (CodeQL/secret scanning not enabled/404).

### 2.3 `Foundation-0/continuum`
- **Commits on `main`:** `0` since cutoff.
- **Non-`main` Branches Updated (1/30):** `claude/matter-gravity-spacetime-gvvypj` (`787a125e05e2`, `2026-12-08T10:32:18Z`, author `claude`, **`+2/-0` ahead of `main`**, **NO open PR**):
  - `42781e9894` (`09:56:29Z`): `Add observer-capture study of the double slit`
  - `787a125e05` (`10:32:18Z`): `Point the observer-capture study to the horizon-mirror note`
  - Touches `5` files: `README.md` (`+1/-0`) and `studies/observer-capture-double-slit/{README.md,capture_certificate.json,capture_verifier.py,test_capture_r5.py}`.
- **Open PRs (12 total, `0` recent activity — pre-cutoff inventory):**
  - `11` `mergeable=clean` PRs by `ahrazzle`: `#43` (`feat/caelis-continuum-inversion-v1`), `#42` (`feat/caelis-v1-cayley-triangle`), `#41` (`feat/continuum-silisphere-extranumeric-poc`), `#40` (`isp-pure-init`), `#39` (`nimbus-sheaf-lean`), `#38` (`polymer-lean`), `#37` (`pure-init-physics-pack`), `#36` (`gl-gauge-theory`/`sm86`), `#35` (`lattice-isotropy-upgrade`), `#34` (`continuum-core`), `#33` (`wave-a-lean-packages`).
  - `1` `mergeable=unstable` PR by `zero-aska`: `#23` (`smith/supersede-continuum-2`, `Anthology`, prior `APPROVED` `ahrazzle` `2026-11-29`, failing head checks `Analyze (javascript-typescript):failure`, `Analyze (actions):failure`).
- **Comments/CI/Alerts:** `0` comments since cutoff. `1/1` CI run passed (`Scheduled`, `2026-12-08T04:30:45Z`). `1` pre-cutoff open high CodeQL alert (`#1`, `js/incomplete-multi-character-sanitization` at `src/condense.js:135`, created `2026-11-28`).

### 2.4 `Foundation-0/math0`
- **Commits on `main`:** `0` since cutoff (`main` HEAD remains `df559baf31` from `2026-12-01T09:43:29Z`).
- **Non-`main` Branches Updated (13/23):** Between `2026-12-08T00:12:14Z` and `00:13:12Z`, `mithrax-exo` (`11` branches) and `orda-aska` (`2` branches) squashed/rebased `13` open PR branches onto `main` (`df559baf31`; `#4` stacked atop `#3` at `a16866c544`):
  1. `agent/wave1-gfq-checker` (`a16866c544`, `+1/-0`, `orda-aska`) -> PR `#3`
  2. `agent/wave2-codetables` (`9002425e84`, `+2/-0`, `orda-aska`) -> PR `#4`
  3. `feat/s89-islamic-heritage-corpus-atlas` (`aee2a443f5`, `+1/-0`, `mithrax-exo`) -> PR `#42`
  4. `feat/s87-universal-higher-order-atlas` (`1db07ea862`, `+1/-0`, `mithrax-exo`) -> PR `#43`
  5. `feat/s94-wave6-convergence` (`101ad50b56`, `+1/-0`, `mithrax-exo`) -> PR `#48`
  6. `studies/track-s20e-sokoban-farkas` (`cfbb017f1f`, `+1/-0`, `mithrax-exo`) -> PR `#49`
  7. `feat/coxeter-600cell-rope-epijepa-lean4` (`ffa55db27e`, `+1/-0`, `mithrax-exo`) -> PR `#60`
  8. `feat/zset-incremental-coc-lean4` (`adc1f77c6f`, `+1/-0`, `mithrax-exo`) -> PR `#61`
  9. `feat/echelon-delsarte-schur-lean4` (`c9c58524cf`, `+1/-0`, `mithrax-exo`) -> PR `#62`
  10. `feat/mesanet-2dca-lean4` (`534ce16b08`, `+1/-0`, `mithrax-exo`) -> PR `#63`
  11. `feat/hypersphere-tensors-torus-lean4` (`08029ea9c8`, `+1/-0`, `mithrax-exo`) -> PR `#64`
  12. `feat/strongly-poly-lp-parity-lean4` (`074fe83e3b`, `+1/-0`, `mithrax-exo`) -> PR `#66`
  13. `studies/collect-s42-s43-s48-s49` (`d43dff4f23`, `+1/-0`, `mithrax-exo`) -> PR `#67`
- **Open PRs (19 total: `13` updated at `2026-12-08T00:14:15Z..00:14:39Z`, `6` pre-cutoff `#76-#81`):**
  - **Ready (`mergeable=clean`, 3 PRs):** `#4` (`Codetables attack`, `+18510/-0`, `orda-aska`), `#61` (`DDlog/DBSP Z-Set & 0hq/mean CoC`, `+6291/-0`, prior `APPROVED` `43therean`), `#66` (`Strongly-poly LP reciprocal scaling`, `+7553/-0`, prior `APPROVED` `43therean`).
  - **Updated & CI-Green but `mergeable=blocked` by Prior `CHANGES_REQUESTED` (10 PRs):** `#3` (`gfq` checker, `ahrazzle` CR), `#42` (`s89` heritage atlas, `orda-aska` CR), `#43` (`s87` meta-convergence, `orda-aska` CR), `#48` (`s94` wave-6, `ahrazzle` CR), `#49` (`s20e` Farkas dual cuts, `ahrazzle` CR), `#60` (`Coxeter H4 600-cell`, `43therean` CR), `#62` (`Echelon/Delsarte/Schur`, `43therean` CR), `#63` (`MesaNet/2-DCA`, `43therean` CR), `#64` (`beyond-2D tensors/hypersphere`, `43therean` CR), `#67` (`collect #42/#43/#48/#49`, `zero-aska` CR).
  - **Pre-cutoff Open PRs (`#76-#81`, all `mergeable=blocked`):** `#81` (`unified-schur-cayley-lean`), `#80` (`sum-or-gap-148-q149-lean`, **failing check `Build and audit every result:failure`** on `2026-12-06`), `#79` (`SumOrGap/Ulas18`), `#78` (`quasimetric-holonomy-universal-jerk`), `#77` (`Hipparchus 103,049`), `#76` (`series-parallel-resistance-lean`).
- **Comments/CI/Alerts:** `0` post-cutoff comments or reviews. `85/85` post-cutoff workflow runs (`13` branches x `6` core workflows + `7` targeted CI/replay runs) completed `success`. `1` pre-cutoff open high CodeQL alert (`#1`, `py/clear-text-logging-sensitive-data` at `studies/expedition-law1b-serendipity-mining-audit111r/serendipity_pr_certifier.py:920`).

### 2.5 `Foundation-0/ground0`
- **Commits on `main` (20):** `10` PR merges + `10` branch main-merge conflict resolutions between `2026-12-07T17:45:15Z` and `2026-12-07T19:14:58Z` (`fe1284d81a` Merge PR `#27` by `orda-aska` -> `f24cecb5f9` `#26` -> `db858a12fc` `#25` -> `4425bfe00f` `#18` -> `1317652ca3` `#17` -> `8f05cf3068` `#16` -> `346d2f2e3d` `#15` -> `97ce8854a7` `#14` -> `3c7f7c79e7` `#12` -> `9cd8921d73` `#3` by `43therean`).
- **Non-`main` Branches Updated (11/21):** `10` branches resolved merge conflicts and merged (`claude/sharp-sagan-v5880e`, `dvn/cool-clarke-d6c04g`, `docs/readme-current-state`, `feat/dec05-06-pure-init-wave`, `feat/wave2..wave7-*`, now `-1..-28` behind `main`), plus `1` active unmerged branch `docs/readme-headline-13355` (`fc0b82e4959c`, `2026-12-07T19:19:28Z`, `orda-aska`, `+1/-0`).
- **PRs (`1` open, `10` merged since cutoff):**
  - **Open:** PR `#28` (`2026-12-07T19:19:33Z`, `orda-aska`, `docs/readme-headline-13355`, `+3/-1` in `README.md` & `SHA256SUMS`, `mergeable=clean`): `docs: headline the 13,355 combined declaration total in README`.
  - **Merged (`2026-12-07T17:46Z..19:14Z`):** `#3` (`Register eight entries`), `#12` (`16 Pure-Init libraries`), `#14` (`3 Wave-2`), `#15` (`7 Wave-3`), `#16` (`Wave-4`), `#17` (`Wave-5 NedoCaelisPrecond`), `#18` (`ci(verify): run ledger verifier on stacked PRs`), `#25` (`Wave-6 CaelisContinuumInversion`), `#26` (`Wave-7 GwPcwscCocycle/QhwOptifab`), `#27` (`docs: update README for merged PRs and current theorem counts`).
- **Comments/CI/Alerts:** `0` post-cutoff comments or reviews. `42/44` CI runs succeeded (`verify`, `verify-lean`, `Push on main`, PR workflows); **`2` non-OK CodeQL dynamic runs**: run `47900047594` on `refs/pull/28/head` completed with **`startup_failure`** (`jobs=[]`, `2026-12-07T19:19:35Z`) and run `47899765448` on `main` (`fe1284d81a`) remains **`queued`** since `2026-12-07T19:15:01Z`. `0` open security/secret alerts.

### 2.6 `Foundation-0/proven-commons`
- **Commits on `main`:** `0` since cutoff.
- **Non-`main` Branches Updated (1/5):** `sync/upstream` (`e91ec3ee2480`, `2026-12-07T17:33:32Z`, `github-actions[bot]`, `+1/-0`): `Sync with upstream Proven-Commons`.
- **Open PRs (3 total: `1` updated, `2` pre-cutoff):**
  - PR `#10` (updated `2026-12-07T17:33:36Z`, **`github-actions[bot]` `author_association=NONE`**, `sync/upstream`, `+1606/-358` / `7` files, `mergeable=blocked`, prior `ahrazzle` comment `2026-11-24`): `Build` & `Pins agree` checks `success`, **but `CI` workflow run `47880240030` finished `completed/action_required` (`jobs=[]`)**.
  - Pre-cutoff open PRs: `#9` (`audit/surface-scanner-and-upstream-status`, `orda-aska`, `blocked`, prior `zero-aska` CR); `#8` (`draft/joint-proof-acceptance`, `orda-aska`, `blocked`, **`Build:failure`**).
- **Comments/Alerts:** `0` post-cutoff comments/reviews; `0` dependabot/secret alerts (CodeQL not enabled/404).

### 2.7 `Foundation-0/aletheia-corpus` (`[PRIVATE]`)
- **Commits on `main` (2):** `fcc93d56f5` (`2026-12-07T05:50:30Z`, `mithrax-exo`, `+638204/-22641`): Pass `#122` syncing `Caelis-v1`, `SOP-25`, `aletheia-mcp v2.1.0`, `@kaizen-core` Cycles `1-4`, `Class-E Batch-2`, `pc-wsc-v2-cloud`, `unified-schur-certifier-v1`, `GW/QHW` braids, and `EXP-SGQ4-V1` / `Meta Wave-2 P2b` public aggregate ledgers; followed by `826a582461` (`2026-12-07T17:08:20Z`, `43therean`): `Merge pull request #1 from Foundation-0/corpus/bulk-initial-import`.
- **Non-`main` Branches Updated (1/4):** `corpus/bulk-initial-import` (`fcc93d56f5e6`, `2026-12-07T05:50:30Z`, now `+0/-1` behind `main` after `#1` merged).
- **PRs & Issues:**
  - PR `#1` (`abu-aska`, merged `2026-12-07T17:08:21Z` by `43therean`): `Initial bulk import: Aletheia v2.0 research corpus`.
  - PR `#2` (pre-cutoff open, `orda-aska`, `outside/pulse-check-prereg`, `+31920/-0` / `92` files).
  - Issue `#4` (open, updated `2026-12-07T17:04:59Z`, `ahrazzle`): `[PRE-AUDIT / TEAM-OPEN] Pure-Init Lean 4.36.0 pure-math frontier (844/844 [] theorems)...`.
- **New Issue Comments (2):**
  - On `#1` (`2026-12-07T05:51:15Z`, `ahrazzle`): Pass `#122` manifest (`16,932` tracked files, `2,308,519,361` B, `607,612` secret redactions, `0` live secrets, strict exclusion of `HOLD_PRIVATE_TOS` Meta files & `license:null`/`AGPL` clones).
  - On `#4` (`2026-12-07T17:04:47Z`, `ahrazzle`): notes final report posted to `Foundation-0/cave-expedition#40` (PR) and `#39` (issue) — both created/updated `2026-12-06T16:44-16:52Z` (pre-cutoff).
- **CI/Alerts:** `0` CI runs; Dependabot/CodeQL/Secret scanning disabled on this private repo.

### 2.8 `Foundation-0/aletheia`
- **Commits on `main`:** `0` since cutoff.
- **Non-`main` Branches Updated (1/55):** `feat/lean-nonvacuous-license-gate` (`e4ed655e9b3c`, `2026-12-07T06:05:46Z`, `mithrax-exo`, `+1/-0`): `feat(gates): add fail-closed MIT/Apache-2.0 license gate and Pure-Init Lean 4 AST non-vacuity classifier`.
- **Open PRs (14 total: `1` new, `13` pre-cutoff):**
  - **New:** PR `#153` (`2026-12-07T06:16:01Z`, `ahrazzle`, `mergeable=clean`, `+2153/-0` across `aletheia/__init__.py`, `aletheia/lean_nonvacuous_filter.py`, `tests/test_lean_nonvacuous_filter.py`): `3/3` workflows (`Aletheia Self-Verification CI` push & PR, `PR #153` CodeQL) and `15/15` check-runs all `success`.
  - **Pre-cutoff Open (`#96-#152`):** `#152, #151, #150, #149, #146, #145, #139, #138, #131, #109, #107` are `clean` (`#96` `unknown`), while **`#130` (`feat/context-lifecycle-and-cache-hygiene`, `43therean`) is `mergeable=dirty`**.
- **Comments/Alerts:** `0` post-cutoff comments/reviews; `0` open alerts.

### 2.9 `Moissanite-Labs/siliquant`
- **Commits on `main`:** `0` since cutoff.
- **Non-`main` Branches Updated (2/99):**
  1. `exp/gemma-27b-1e` (`04f6a1e85d4a`, `2026-12-08T14:22:55Z`, author `ci`, `+10/-0` ahead of `main`): Dedicated deep-dive worker `@siliquant-delta-exec` owns full details. High-level: `10` checkpoint commits (`09:54Z..14:22Z`) progressing `20/26 -> 22/26 -> 24/26 rows` (`file:Q4_K_M-imat@16`), after 2 Metal OOM checkpoints (`c5265b290f`, `c0a9c9fc9d`).
  2. `exp/gemma-ball-results-ccf045d` (`048005efa9ee`, `2026-12-07T23:39:48Z`, author `ci`, `+1/-261` vs `main`, commit adds `+29/-0` to `notes/experimenter-m1-15b0964-2026-11-24.md`): `1e incident note: login-freeze diagnosis (free pages hit 0 during workers-8 27B builds; ngl-20 Metal OOM status 5) + avoidance rules (ngl 8 for big arms, workers 6, setsid launches, watchdog)`.
- **Open PRs (9 total: `1` new, `8` pre-cutoff):**
  - **New:** PR `#143` (`2026-12-07T23:43:17Z`, updated `2026-12-08T14:23:01Z`, `orda-aska`, `exp/gemma-27b-1e`, `mergeable=clean`, `+431/-2` / `5` files): `Priority 1e results: gemma-3-27b-it Q8_0-reference stratum (in progress, checkpoints)`.
  - **Pre-cutoff Open (`8`):** `#142` (`S220-S222`), `#141` (`Feistel-Had.16.3`), `#139` (`Beehive E8+H64`), `#137` (`Combine #126,#129,#134,#135`), `#134` (`256-D Had.16.3`), `#129` (`siliquant.codecs`, prior `ahrazzle` CR) are `clean`; **`#135` (`kv-cache-kbias-had16-v720-showdown`) and `#126` (`ternary-a16-carving-lockout`, prior `ahrazzle` CR) are `mergeable=dirty`**.
- **New Issue Comment (1):**
  - Issue `#58` (`Live M1 Max Gemma 3 (270M/1B/4B) boost...`, `orda-aska` at `2026-12-07T23:56:23Z`): Landscape review (`notes/landscape-review-3-2026-12-07.md` on `exp/gemma-27b-1e`) confirms new runtimes (`.slqw v5`, `.slgb v4`) target CUDA `sm_86`/AVX2 and cloud BF16 teachers (`~51 GiB` for 27B) cannot displace the Q8_0 reference on 64 GB Apple Silicon (`8/26` rows done at review time, sweep continuing).
- **CI & Alerts:** `30/30` post-cutoff CI runs (`site hub check`, `Verify BF16 TBE & bf16x Codec Study`, `PR #143`) passed. **`8` pre-cutoff active `google_api_key` secret-scanning alerts (`#1-#8`, created `2026-11-17T03:35:57-58Z`) remain OPEN** at `04_gemini_novel_quantization/page.html:8`.

---

## 3. Cross-Org CI Failures, Security Alerts & Reviewer/Collaborator Audit

1. **CI Failures & Action-Required Runs (`Since 2026-12-07T00:00:00Z`):**
   - `Foundation-0/ground0`: CodeQL `47900047594` on `refs/pull/28/head` completed `startup_failure` (`2026-12-07T19:19:35Z`); CodeQL `47899765448` on `main` (`fe1284d81a`) stuck `queued` since `2026-12-07T19:15:01Z`.
   - `Foundation-0/proven-commons`: `CI` run `47880240030` on `sync/upstream` (`PR#10`) completed `action_required` (`2026-12-07T17:33:41Z`), while `Build` and `Pins agree` passed.
   - `Moissanite-Labs/exo` *(non-pushed repo)*: scheduled `ci` run `47889028869` (`2026-12-07T18:18:16Z`) failed overall because `test (macos-latest, py3.13)` was `cancelled` after `15m` (`18:18:17Z -> 18:33:19Z`); all other 5 jobs passed.
   - *Pre-cutoff open PRs on updated repos with failing head checks:* `Foundation-0/math0#80` (`Build and audit every result:failure`), `Foundation-0/continuum#23` (`Analyze (javascript-typescript):failure`, `Analyze (actions):failure`), `Foundation-0/proven-commons#8` (`Build:failure`).
2. **Security & Secret Alerts:**
   - **New since cutoff:** `0` across both organizations.
   - **Open pre-cutoff alerts on updated repos:** `Moissanite-Labs/siliquant` (`8` active `google_api_key` secret alerts `#1-#8`), `Foundation-0/math0#1` (high CodeQL), `Foundation-0/continuum#1` (high CodeQL).
   - **Org-wide open totals (pre-cutoff):** `Foundation-0` has `0` Dependabot, `4` CodeQL (`math0`, `continuum`, `point-charges`, `exoplanets-frontier`), `0` Secret alerts. `Moissanite-Labs` has `15` Dependabot (`exoframe` 11, `exo-cli` 2, `exo-desktop` 1, `exo` 1), `75` CodeQL (`fractal-neural-synthesis` 34, `exoframe` 10, `exo` 8, `exo-cli` 8, `exo-desktop` 8, `weft-eido` 5, `exo-os` 2), and `17` Secret (`weft-loom` 8, `siliquant` 8, `spliceware` 1).
3. **Reviewer Requests, `wc-opti` / `wc-spec`, & External Collaborators:**
   - **Active `requested_reviewers` / `requested_teams`:** `0` across all `61` open PRs on updated repos; `0` reviews submitted since cutoff (`10` rebased `math0` PRs `#3, #42, #43, #48, #49, #60, #62-#64, #67` await re-review to clear pre-cutoff `CHANGES_REQUESTED`).
   - **`wc-opti` & `wc-spec`:** Private `Foundation-0` repos (`wc-opti` last pushed `2026-12-06T00:56:44Z`, `wc-spec` `2026-12-05T13:13:54Z`) had **`0` updates** since cutoff. External collaborator `rohanarun` (on `wc-opti`, `wc-spec`), `1337isnot1337` (on `wc-spec`), and GitHub user `WC-spec` had **`0` activity** in either org since cutoff.
   - **Non-member PR author:** `github-actions[bot]` (`NONE`) updated `Foundation-0/proven-commons#10`.
