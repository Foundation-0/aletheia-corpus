# Phase-2 Project Consolidation (`C2-7` Wave 1 — Zero-Open-PR Safe Wave) Receipt

- **Date (UTC):** 2026-12-13 (`0` new repos created; daily budget `1/10` used by `aska-physical/works`, `remaining_budget=9`)
- **Provenance Ledger:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PROVENANCE_LEDGER_C2_7_WAVE1_DEC12.json`
- **Ledger SHA-256:** `3d7eb4bfb0a79700f3a3b5828b237f7ccca6f3c3753ad6d813704179c617fe63`

## 1. Exact Partition Across All 76 `C2-7` Targets (`0` Orphaned PRs, `0` Deletions, `0` Drift)
| Org | Issue | Targets | `READY_ZERO_PR` Migrated & Archived | `HELD_UNMERGED_BRANCHES` | `HELD_OPEN_PRS` (Open PRs) | Commits / Files | Tags Verified |
| --- | --- | ---: | ---: | ---: | --- | ---: | ---: |
| `Foundation-0` | `f0#79` | 38 | 9 | 1 (`gaia-dr4`) | 28 (`106` PRs) | `138` / `182` | `15` dest + `1` src |
| `Moissanite-Labs` | `silistack#10` | 30 | 5 | 2 (`siligemma`, `silqing`) | 23 (`126` PRs) | `35` / `330` | `9` dest |
| `aska-physical` | `dock#11` | 8 | 0 | 0 | 8 (`22` PRs) | `0` / `0` | `0` |
| **Total** | — | **76** | **14** | **3** | **59 (`254` PRs)** | **`173` / `512`** | **`24` dest + `1` src** |

## 2. Pull Requests Opened (`allow_merge_commit=true`, Bold Merge-Commit Banner, `0` Existing Files Touched)
| Destination | PR (Branch `projects/consolidate-wave1-zero-pr`) | Consolidated Repos -> Paths | Commits | Files | Tags | Status / CI |
| --- | --- | --- | ---: | ---: | ---: | --- |
| `Foundation-0/math0` | https://github.com/Foundation-0/math0/pull/95 | `covering-min-modulus`, `permutation-sums`, `ramanujan` -> `projects/*/` | 29 | 67 | 7 | `OPEN`/`MERGEABLE` |
| `Foundation-0/physics0` | https://github.com/Foundation-0/physics0/pull/22 | `wwssn-microseisms` -> `projects/`; `thermal-capture`, `ductricity` -> `notes/` | 49 | 40 | 3 | `OPEN`/`MERGEABLE` |
| `Foundation-0/astr0` | https://github.com/Foundation-0/astr0/pull/11 | `plate-novae`, `lost-eclipses` -> `projects/*/` | 56 | 56 | 4 | `OPEN`/`MERGEABLE` |
| `Foundation-0/silic0n` | https://github.com/Foundation-0/silic0n/pull/7 | `aletheia-frontier-specs` -> `projects/frontier-specs/` | 4 | 19 | 1 | `OPEN`/`MERGEABLE` |
| `Moissanite-Labs/silistack` | https://github.com/Moissanite-Labs/silistack/pull/14 | `silitok` -> `layers/`; `sub2bit-mix`, `hbri-platos-key` -> `research/` | 11 | 180 | 5 | `OPEN`/`MERGEABLE` (`6/6` CI+CodeQL PASS) |
| `Moissanite-Labs/sili-vertical` | https://github.com/Moissanite-Labs/sili-vertical/pull/3 | `siliqwen` -> `runtimes/siliqwen/` | 16 | 55 | 3 | `OPEN`/`MERGEABLE` |
| `Moissanite-Labs/weft-loom` | https://github.com/Moissanite-Labs/weft-loom/pull/52 | `weft-corpus` -> `corpus/` (verbatim CC-BY-4.0) | 8 | 95 | 1 | `OPEN`/`MERGEABLE` (`8/8` CI+CodeQL PASS) |
| `Foundation-0/ground0` | https://github.com/Foundation-0/ground0/pull/43 | `ledger/current-home-wave1`: optional `current_home` for all 5 pinned entries | — | — | — | `OPEN`/`MERGEABLE` (`verify_ground0` 3-mode + `SHA256SUMS` PASS) |

## 3. Provenance Verification & Post-Archive Gates (`-I -B`, `0` Bare `assert`s)
- **Unsquashed Graph & Zero Drift (`LOCAL_PROVENANCE_VERIFY_PASS=1`):** `173/173` commits across `14/14` repos verified ancestors of PR HEAD (`git merge-base --is-ancestor`), verbatim `H|AuthorDate|CommitDate` match (`date_sha_drift=0`), `512/512` files byte-for-byte identical in mode, git blob SHA-1, blob SHA-256, and disk SHA-256 (`0` symlinks, `0` submodules).
- **Immutable Annotated Tags (`REMOTE_PUSH_TAG_AND_PR_PASS=1`):** `14/14` `preserve/projects/<repo>` + `5/5` canonical `preserve/ground0/<slug>` + `5/5` `preserve/ground0/<repo>-<shortsha>` (`24/24` destination tags) verified on `origin` via `git ls-remote`; also backfilled missing `preserve/ground0/plate-novae-known-eruption-pilot` on `Foundation-0/plate-novae` (`7ec7280963`) before archiving.
- **`ground0#43` Zero Mutation:** Verified `100/100` entries retain every `origin_*` field, SHA, permalink, and timestamp verbatim (`10,150` checks, `0` findings across `-I -B`, `-I -O -B`, `-I -B -W error`; `410/410` `SHA256SUMS` OK).
- **Pre/Post-Archive Gates (`PRE_ARCHIVE_GATE_PASS=1`, `POST_ARCHIVE_VERIFY_PASS=1`):** Verified `8/8` PRs OPEN and `14/14` live sources unchanged with `0` open PRs before archiving; post-archive verified `14/14` `isArchived=true`, `0` deleted, exact `ARCHIVED — Consolidated with full commit provenance into ...` description, topic `moved`, unchanged HEAD SHA, and `5/5` `ground0` source tags intact.

## 4. Clean Hold Queues (`62` Repos Untouched — `3` Unmerged Branches + `59` Open PRs)
- **`HELD_UNMERGED_BRANCHES` (`3`, `0` open PRs but commits ahead of `main`):**
  - `Foundation-0/gaia-dr4` -> `astr0/projects/gaia-dr4` (`prep/gaia-dr4-tasks`: `+2` ahead @ `5a53b3aefc`)
  - `Moissanite-Labs/siligemma` -> `sili-vertical/runtimes/siligemma` (`siligemma-v2`: `+1` @ `b89810291c`; `stage2-33kernel-v1.0`: `+8` @ `d71a5cbffe`)
  - `Moissanite-Labs/silqing` -> `sili-vertical/runtimes/silqing` (`silqing-v2`: `+5` @ `e2afdae57a`)
- **`HELD_OPEN_PRS` — `Foundation-0` (`28` repos, `106` open PRs):** `point-charges`(13->`physics0/projects/`), `fractals`(12->`physics0/projects/`), `bayt-al-hikma`(8->`hist0ria/programmes/`), `gfq-codes`(8->`math0/projects/`), `gravity`(6->`physics0/projects/`), `overdue-data`(5->`bi0/projects/`), `aletheion`(4->`aletheia/exoskeleton`), `exoplanets-frontier`(4->`astr0/projects/`), `certified-orbits`(3->`physics0/projects/`), `formal-claims-audit`(3->`math0/projects/`), `plate-eclipses`(3->`astr0/projects/`), `proven-commons`(3->`ground0/anthology/`), `quotient-lp-bounds`(3->`math0/projects/`), `rigid-realizations`(3->`math0/projects/`), `rism-anon`(3->`hist0ria/programmes/`), `spectral-inertia`(3->`math0/projects/`), `verge`(3->`math0/projects/`), `0ld-ways`(2->`hist0ria/programmes/`), `braid`(2->`ground0/packages/`), `cosmic-denoising`(2->`physics0/notes/`), `finite-state-proofs`(2->`math0/projects/`), `hawking`(2->`physics0/notes/`), `quantum`(2->`physics0/notes/`), `relative-equilibria`(2->`physics0/projects/`), `vitruvian3d`(2->`math0/projects/`), `core-init`(1->`ground0/packages/`), `discussi0n`(1->`f0`), `nhanes-bioimpedance`(1->`bi0/projects/`).
- **`HELD_OPEN_PRS` — `Moissanite-Labs` (`23` repos, `126` open PRs):** `exo-desktop`(37->`exo`), `exo-cli`(16->`exo`), `hone`(11->`silistack/research/`), `warp-drive`(11->`silistack/layers/warp`), `weft-eido`(10->`weft/eido`), `siliquant`(8->`silistack/layers/`), `silikernels`(5->`silistack/layers/`), `tokenpage`(4->`nullmodem/tracks/`), `holosphere`(3->`silistack/layers/`), `silitrain`(3->`silistack/layers/`), `transverse-interp`(3->`silistack/research/`), `exo-tui`(2->ideas), `holoemit`(2->`silistack/layers/`), `silisense`(2->`silistack/layers/`), `MDE`(1->`nullmodem/tracks/mde`), `exo-site`(1->`exo/site`), `exoframe`(1->`exofab/exoframe`), `exorien`(1->`nullmodem/tracks/`), `heedle`(1->`weft/heedle`), `ml-os`(1->`silistack/layers/`), `scry`(1->`nullmodem/tracks/`), `sililoop`(1->`silistack/layers/`), `spliceware`(1->`nullmodem/tracks/`).
- **`HELD_OPEN_PRS` — `aska-physical` (`8` repos, `22` open PRs):** `fibral-rigidity`(5), `cfrp-truss`(3), `funi-frame`(3), `venturi-collars`(3), `cfrp-masts`(2), `funi-floors`(2), `graph-fab`(2), `impedence-analyzers`(2) -> all `works/projects/*/` (`impedance-analyzers`).
- **Protected Repos Untouched:** `project-asma`, `asma-data`, `[REDACTED_SECRET:private_org_ref]`, `pc-wsc`, `wc-*`, and all standalone/flagship/private repos verified `100%` untouched.

## 5. `apros` Issue Updates (All 3 Kept OPEN) & Cleanup
- **`f0#79`:** https://github.com/Foundation-0/f0/issues/79#issuecomment-7662699261 | **`silistack#10`:** https://github.com/Moissanite-Labs/silistack/issues/10#issuecomment-7662699610 | **`dock#11`:** https://github.com/aska-physical/dock/issues/11#issuecomment-7662699933
- **Hygiene & `/tmp` Cleanup:** Automated leak scan `0` hits across all 8 PRs + 3 comments; all `/tmp/c27*` clones and scratch files removed (`TMP_CLEANUP_LEFTOVER=[]`).
