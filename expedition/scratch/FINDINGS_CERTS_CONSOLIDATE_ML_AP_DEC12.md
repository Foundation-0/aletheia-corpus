# `Moissanite-Labs` (`82`) & `aska-physical` (`41`) `*-certs` Provenance-Preserving Consolidation Receipt

## 1. Summary Counts (Zero Deletions, Zero Date/SHA Drift)
| Org | Canonical Destination | Candidates | Imported | Verified (Byte-for-Byte + Dates/SHAs + Remote Tags) | Archived | Skipped | Deleted | New Repos Created |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Moissanite-Labs` | `Moissanite-Labs/silistack` (`certs/<area>/<suite>/`, 12 areas per `silistack#10`) | 82 | 82 | 82 (`1,826` files, `82` tags) | 82 | 0 | 0 | 0 |
| `aska-physical` | `aska-physical/works` (`certs/<area>/<suite>/`, 7 areas per `dock#11` D1/D2) | 41 | 41 | 41 (`1,037` files, `41` tags) | 41 | 0 | 0 | 1 (`works`) |
| **Total** | — | **123** | **123** | **123** (`2,863` files, `125` commits, `123` tags) | **123** | **0** | **0** | **1** |

- **Daily Repo Creation Cap (`<=10/UTC-day`):** Waited for UTC midnight rollover (`2026-12-13 UTC`) so creating `aska-physical/works` strictly passed `repo_rate_limit_guard.py` (`rc=0`, `created_today=0 -> 1/10`, `remaining_budget=9`, `allowed=true`).
- **Pre-Flight Gates (`123/123` PASS):** `0` open PRs, `1` branch/repo (`0` unmerged non-default branches), `0` `ground0` provenance pins (checked local catalog + live `Foundation-0/ground0/PROVENANCE_MANIFEST.json`), `0` private cert repos.

## 2. Pull Requests & Preservation Tags (`allow_merge_commit=true`, Bold Merge-Commit Banner)
- **Batch 1 (`Moissanite-Labs/silistack`, 24 repos — `tokens-data`, `arithmetic`, `quantisation`, `515` files):**
  https://github.com/Moissanite-Labs/silistack/pull/11 (`consolidate/certs-batch-1-foundation` @ `3deb84b6177e`, `OPEN`/`MERGEABLE`, `6/6` CI+CodeQL PASS)
- **Batch 2 (`Moissanite-Labs/silistack`, 25 repos — `attention`, `kv-cache`, `architecture`, `584` files):**
  https://github.com/Moissanite-Labs/silistack/pull/12 (`consolidate/certs-batch-2-architecture` @ `c77bc2e2151a`, `OPEN`/`MERGEABLE`, `6/6` CI+CodeQL PASS)
- **Batch 3 (`Moissanite-Labs/silistack`, 33 repos — `optimisers`, `training`, `parallelism`, `decoding`, `representation`, `diffusion`, `727` files):**
  https://github.com/Moissanite-Labs/silistack/pull/13 (`consolidate/certs-batch-3-training-serving` @ `cba5f5dff4cb`, `OPEN`/`MERGEABLE`, `6/6` CI+CodeQL PASS)
  - Zero existing files in `silistack` modified (`0` overlap with open PRs `#2` and `#5`; unit tests `6/6` + `site_parity.mjs` `27/27` PASS).
- **All 41 (`aska-physical/works`, 41 repos — 7 areas + `catalog.json` + `MAP.md`, `1,037` files; `37` Apache-2.0, `4` MIT):**
  https://github.com/aska-physical/works/pull/1 (`consolidate/certs-all-41` @ `a331f845b982`, `OPEN`/`MERGEABLE`; root `main` @ `d316642c36b8`)
- **Immutable Preservation Tags (`123/123` verified on `origin` via `git ls-remote`):**
  - `Moissanite-Labs/silistack`: `82/82` `refs/tags/preserve/certs/<repo>` resolve to exact source HEAD SHAs.
  - `aska-physical/works`: `41/41` `refs/tags/preserve/certs/<repo>` resolve to exact source HEAD SHAs.

## 3. Provenance Verification & `aska-physical` Tracker Issue Transfers
- **Unsquashed History & Zero Drift (`-I -B`, 0 bare `assert`s):**
  - `123/123` source HEAD SHAs and earliest commit SHAs (`125` total commits) verified ancestors of their PR branch HEADs (`git merge-base --is-ancestor`).
  - `123/123` HEAD and earliest `H|AuthorDate|CommitDate` triples match source repos verbatim (`date_sha_drift=0`).
  - `2,863/2,863` files match source SHA-256 manifests byte-for-byte (`100.0%` parity, exact file-set equality).
- **Tracker Issue Transfers (`dock#11` D10):** `40/40` open tracker issues from `aska-physical/*-certs` (`wire-drawing-extrusion-die-angle-certs` had `0` open issues) transferred to `aska-physical/works` via `gh issue transfer` BEFORE archiving, labeled `certs` (`40/40`), and verified `createdAt_exact_match=True`.
- **Post-Archive Audit:** `82/82` `Moissanite-Labs/*-certs` and `41/41` `aska-physical/*-certs` confirmed `isArchived=true` (`0` unarchived, `0` deleted) with `ARCHIVED — Consolidated with full commit provenance into <org>/<dest>/certs/<area>/<suite>` descriptions.

## 4. Provenance Ledger, Hygiene & Cleanup
- **Ledger:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PROVENANCE_LEDGER_ML_AP_CERTS_DEC12.json`
- **Ledger SHA-256:** `39a9156e6a9b1319f0218ff8afeb121ae071a690a71c9db80afd28ea5f688c4e`
- **Hygiene & Leak Audit:** `apros` prose across all 4 PRs and `aska-physical/works` root docs; automated scan confirms `0` host paths, `0` secrets, `0` internal IDs, `0` private repo names, `0` symlinks, `0` CRLF, `0` bare `assert`s.
- **Disk Cleanup:** All temporary clones/manifests under `/tmp` (`/tmp/mlap-certs`, `/tmp/{ml,ap,f0}_repos.json`, `/tmp/certs_graphql_audit.json`) removed (`leftover=[]`).
