# Brief: `corpus-p100` — Rule-8 Secret-Scrubbed Archival Sync (`Pass #100` -> `Foundation-0/aletheia-corpus#1`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/corpus-compiler.md` first.
Work strictly CPU-only (zero PyTorch/GPU loads, zero Claude, zero modifications to active in-flight tracks `S230`/`S231`).

## Scope (Incremental Sync Atop Pass 99 `@ 31256777e9282f07596ea7ff02f31638325cf61b`)
Sync ALL newly verified Wave-27 & Pass `#100` artifacts to `Foundation-0/aletheia-corpus` (`isPrivate == true`, INTERNAL, PR `#1` branch `corpus/bulk-initial-import`):
- Wave-27 reports/DAGs (`WAVE27_*`, `SILISTACK_ISSUE1_REPLY_DRAFT.md`), `frontier_portals.md` (`Portals 301..315`), `EXPERIMENTATION_QUEUE.md` (`EXP-Q109..Q113`), `KAIZEN_CHANGELOG.md` (Scans `#52–53`), `AUDIT_LOG.md`, `AUDIT-S224..S229` R1/R2 reports.
- Newly R2-cleared (`0H/0M`) tracks: `track-s224-silistack-600cell-lean/`, `track-s225-kv-600cell-paley-had16/`, `track-s226-ddlog-zset-mean-lean/`, `track-s227-labelfree-k2-zobolt/`, `track-s228-hexagon-echelon-lean/`, `track-s229-anna-epijepa-gpu/`.
- Pass `#100` ledgers: `VALUE_CAPTURE_LEDGER.json` (`v1.2.94`), `UNIFIED_OPERATOR_ATLAS.md` (`§6.103..108`), `UNLOCK_FRONTIER.md` (`§16`), `EPISTEMIC_WEB_INDEX.*`.
- Strictly EXCLUDE: active in-flight `track-s230-*`, `track-s231-*`, `track-s175f-*`, `track-s207-*`, `scratch/pr_*`, `.sqlite`/`.db`, `.lake`, `__pycache__`, ELF binaries, weights, symlinks, files `>= 95 MiB`.

## Mandatory Compiler & Safety Gates
1. Run the secret-scrubbed corpus compiler cleanly (`sync-w27-s224-s229-pass100`), verify `3x -I --self-test` & `3x -I --verify-only` bit-identical, `sha256sum -c SHA256SUMS` `100%` OK, `SECRET_SCRUB_RECEIPT.json` `0` live secrets, `WEIGHTS=0`, `ELF=0`, `SQLITE=0`, `LAKE=0`, `PYC=0`, `SYMLINKS=0`, `OVER_95MIB=0`, `DELETED_IN_GIT=0`.
2. Run `audit-check` on changed markdown/JSON reports & `AUDIT_LOG` tail (`PASS`).
3. Verify zero merge conflicts (`git merge-tree origin/main` & PR `#2` `RC=0`).
4. Commit signed-off (`git commit -s`), strict fast-forward atop `31256777e9282f07596ea7ff02f31638325cf61b`, and run **standalone** `git -C <corpus_dir> push origin corpus/bulk-initial-import` (NEVER chain `&&`/`;` on `BypassSandbox: true` commands!).
5. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with commit SHA, tracked file count, `SHA256SUMS`, `3x -I` hash, `SECRET_SCRUB_RECEIPT`, `merge-tree RC=0`) + `swarm_wait` in the SAME final turn.
