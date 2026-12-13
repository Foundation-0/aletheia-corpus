# Findings: `Foundation-0` `*-certs` Provenance-Preserving Consolidation (`C2-6` Part A)

- **Date (UTC):** 2026-12-12
- **Specification:** `Foundation-0/f0#79` (Rev. 2 exact layout: `certs/<area>/<slug>/` across 4 existing subject repos; **0 new repos created**)
- **Provenance Ledger:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PROVENANCE_LEDGER_F0_CERTS_DEC12.json`
- **Ledger SHA-256:** `948323023f7498976baa33dd56ed55fba8c040d2b5b02a0a1ac576fc8f92ea8c`

## Exact Counts

| Metric | Count | Notes |
|---|---:|---|
| Candidate `*-certs` repos enumerated | 134 | 134/134 exact bijection with `f0#79` table (`0` private, `0` open PRs, `0` `ground0` pins, `134/134` single branch `main`) |
| Unsquashed subtree imports | 134 | `91` `math0`, `34` `physics0`, `2` `astr0`, `7` `silic0n` (`136` total original commits; `3,541` files; `63,829,080` bytes) |
| Provenance verified (4/4 gates) | 134 | `134/134` repos, `136/136` commits, `3,541/3,541` files byte-for-byte identical, `134/134` remote `preserve/certs/*` tags verified |
| Source repos archived (never deleted) | 134 | `134/134` description updated + topic `moved` + `gh repo archive --yes`; `0` deleted; `0` unarchived `*-certs` remaining |
| Skipped / failed | 0 | Zero failures across import, verification, push, PR creation, and archiving |

## Destination Pull Requests & Merge Settings

All 4 destination repositories verified `allow_merge_commit: true`. Every PR includes the mandatory bold **PROVENANCE NOTICE** banner instructing standard Merge Commit (no squash-merge) and was verified clean with `git diff --name-status origin/main..<branch>` (additions only under `certs/`, zero edits to existing files; pairwise `git merge-tree --write-tree` verified clean across the 3 `math0` PRs).

| Destination | PR | Branch | Suites | Commits | Files | Head SHA |
|---|---|---|---:|---:|---:|---|
| `Foundation-0/astr0` | https://github.com/Foundation-0/astr0/pull/9 | `certs/import-astronomy-cert-suites` | 2 | 2 | 46 | `ba3c759c64cf` |
| `Foundation-0/silic0n` | https://github.com/Foundation-0/silic0n/pull/5 | `certs/import-computing-cert-suites` | 7 | 7 | 196 | `976cc2f947fa` |
| `Foundation-0/physics0` | https://github.com/Foundation-0/physics0/pull/21 | `certs/import-physics-cert-suites` | 34 | 34 | 764 | `25d045ce712a` |
| `Foundation-0/math0` | https://github.com/Foundation-0/math0/pull/92 | `certs/import-number-theory-algebra` | 33 | 34 | 959 | `9773aae747c4` |
| `Foundation-0/math0` | https://github.com/Foundation-0/math0/pull/93 | `certs/import-combinatorics-graph-geometry` | 33 | 33 | 903 | `ae332d69b40b` |
| `Foundation-0/math0` | https://github.com/Foundation-0/math0/pull/94 | `certs/import-analysis-prob-opt-codes` | 25 | 26 | 673 | `6c286cc053b8` |

## Zero Date / SHA Drift & Provenance Gate Evidence

1. **Reachability & Unsquashed Graph:** For all `134/134` repos (`136/136` commits, including multi-commit `control-certs` and `modular-certs`), `git merge-base --is-ancestor <commit_sha> <branch>` returned `0` (`LOCAL_PROVENANCE_VERIFY_PASS=1`).
2. **Exact SHA, `AuthorDate`, `CommitDate`:** `git log -1 --format="%H|%aI|%cI"` matched the pre-import ledger verbatim on every HEAD commit, every earliest commit, and every intermediate commit (`0` SHA drift, `0` timestamp drift).
3. **100% Byte-for-Byte File Parity:** Every file (`3,541/3,541`; `0` symlinks, `0` submodules) matched source git mode, git blob SHA-1, blob SHA-256, and checked-out disk SHA-256 under `certs/<area>/<slug>/`.
4. **Remote Preservation Tags & Pre/Post-Archive Audits:**
   - `REMOTE_PUSH_AND_TAG_VERIFY_PASS=1`: `6/6` branches and `134/134` `refs/tags/preserve/certs/<repo>` tags verified on `origin` via `git ls-remote` to resolve to exact `<src_sha>`.
   - `PRE_ARCHIVE_GATE_PASS=1`: verified `6/6` PRs OPEN, `134/134` live source HEADs unchanged, and `0` open PRs on sources before archiving any repo.
   - `POST_ARCHIVE_VERIFY_PASS=1`: verified `134/134` source repos exist (`0` deleted), `isArchived=true`, exact `ARCHIVED — Consolidated with full commit provenance into Foundation-0/<dest>/<dest_path>` description, and unchanged `defaultBranchRef` HEAD SHA.
5. **Cleanup:** All temporary clones and scratch files under `/tmp/certs-consolidate-f0` and `/tmp/f0_*` removed; PR bodies audited against `apros` hygiene rules (`0` internal IDs, `0` host paths, `0` secrets, `0` private details).
