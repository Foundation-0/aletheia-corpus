# Corpus Pass 108 Push Receipt (`Foundation-0/aletheia-corpus`)

- **Timestamp (UTC):** `2026-12-03T14:17Z`
- **Repository:** `Foundation-0/aletheia-corpus` (`isPrivate: true`, `visibility: PRIVATE`, default branch `main`; confirmed with coordinator in board `#5946`)
- **Branch / PR:** `corpus/bulk-initial-import` -> `origin/corpus/bulk-initial-import` (PR `#1`, `OPEN`)
- **Commit SHA:** `ccbd5298b7ddab12618b774bda9c7e7ad5f32dc2`
- **Parent SHA:** `6d6feac1ef34db2b526b6605675cae4644278a15` (strict fast-forward, zero history rewrite, no `--force`)
- **Remote HEAD Parity:** `MATCH` (`git ls-remote origin refs/heads/corpus/bulk-initial-import` == `ccbd5298b7ddab12618b774bda9c7e7ad5f32dc2`; `gh pr view 1` `headRefOid == ccbd5298b7ddab12618b774bda9c7e7ad5f32dc2`; post-push `git status -sb` clean `## corpus/bulk-initial-import...origin/corpus/bulk-initial-import`)
- **Merge Conflict Check:** `git merge-tree --write-tree` vs `origin/main` (`e63ac7cf01d8f6543daa8136838fc7b0a76a4730`) `rc=0` (`7efc6771591363424a009c5a26fbb903e0467921`) and vs `origin/outside/pulse-check-prereg` (`425ab56f49b903f0aad92a00d0d248928f64a115`) `rc=0` (`b259093122534c4bcd23075923dfb570eb4a7d95`)

## Pass 108 Scope & Verification Summary

- **Stage Label:** `sync-portals-375-392-studies-ti-pass108` (`swarm_cutoff_seq: 5946`, `swarm_message_count: 5942`, `25` archived agents, `torus-knot-analysis/` `track-s19a..d` integrated)
- **Newly Settled & Included Scope:**
  - Un-excluded settled `expedition/track-s261-transverse-interpretability/arm3e_simplex_polymer/` (`14` files, `R2 PASS` & shipped to public `main`) and updated `expedition/standalone-projects/transverse-interp/` (`feat/exp-ti-scale-01@e8dc896e54bd`, incl. `simplex-polymer/` & `scale-14b-31b/` `EXP-TI-SCALE-01 R2 PASS`).
  - Public verified studies (`28` files): `expedition/studies/p387_bw16_had16/`, `expedition/studies/p387_h4_had16_lift/`, `expedition/studies/p388_jacobi_dft_lean/`, `expedition/studies/p391_weakval_app_a/`.
  - Public audits & portals: `AUDIT_EXP_TI_SCALE_01_R1..R2.md`, `AUDIT_P387*`, `AUDIT_P388*`, `AUDIT_S261_Q129_ARM3E_R1..R2.md`, `Portals 375–392` reports/DAGs, `Kaizen` Cycles `#59–#61`, updated `cartography/` ledgers & `verification/AUDIT_LOG.md`, plus secret-scrubbed `swarm/` and `transcripts/`.
- **Strict Privacy & Hygiene Exclusions:** Excluded non-exportable peer research doc & `portal_*_raw/`, excluded recon reports/specs (retaining public `pure_init_physics_theorems/`), `EXT_CORPUS_PASS107_OPENCODE.log`, `PROMPT_EXT_CORPUS_PASS107.md`, `chabi/` (all keys/secrets), raw checkouts of `wc-opti`, `wc-spec`, `wc-showcase`, `halo-private`, active/superseded WIP (`track-s175f-*`, `track-s207-*`, `track-s261-transverse-interp`), `.lake/`, `__pycache__/`, `.sqlite`/`.db`, ELF binaries, and weights.
- **Corpus File & Diff Stats:** `12,519` tracked files (`2,009,671,021 B` uncompressed); `282` files changed in Pass 108 commit (`+180,460` / `-265` lines; `159` added, `28` modified, `1` deleted transient `expedition/scratch/audit_log_tail.md`)
- **Size Cap Check (`< 95 MiB` / `99,614,720 B`):** `PASS` (`0` files above cap; max single file `80,914,118 B` = `77.17 MiB` at `transcripts/coordinator/transcript_full.jsonl`)
- **Secret Scrub Verification (`SECRET_SCRUB_RECEIPT.json`):** `PASS` (`passed=true`, `files_verified=12,515`, `bytes_verified=2,004,333,234`, `live_secrets_remaining=0`, `597,108` total redactions across `1,008` files: `unix_home_path: 581,072`, `private_org_ref: 15,846`, `bearer_token: 91`, `macos_users_path: 28`, `sk_api_key: 22`, `github_ghp: 16`, `private_key_block: 12`, `jwt_token: 9`, `env_secret: 6`, `authorization_header: 3`, `aws_access_key: 3`)
- **Hash Integrity (`sha256sum -c SHA256SUMS --quiet`):** `PASS` (`rc=0`, `0` failures)
- **`3x -I` Compiler Self-Test & Verifier Parity (`tools/compile_aletheia_corpus.py`):**
  - `3x -I --self-test` (`-I -B`, `-I -O -B`, `-I -B -W error`): `PASS` (`3/3` bit-identical)
  - `3x -I --corpus-root . --verify-only` (`-I -B`, `-I -O -B`, `-I -B -W error`): `PASS` (`3/3` bit-identical `stdout_sha256=7930d137a33d254801fe6b2555e54509731e7090f88ceeb10c2bb29b625c1ecf`, `valid=true`, `12,519` files, `2,009,671,021 B`, `live_secrets_remaining=0`)
- **Safety & Leak Audits (`aletheia audit-check` & `12,519`-File Sweep):**
  - Full `12,519`-file Python disk sweep: `0` hits (`WEIGHTS=0`, `ELF=0`, `SQLITE=0`, `LAKE=0`, `PYC=0`, `SYMLINKS=0`, `OVER_95MIB=0`, `0` personal paths, `0` excluded peer/recon leaks).
  - `aletheia audit-check <target> --safety-scan --include-host-hygiene --safety-max-file-bytes 33554432`: `PASS` (`0` findings) on `tools/compile_aletheia_corpus.py`, `README.md`, `SECRET_SCRUB_RECEIPT.json`, `CORPUS_MANIFEST.json`, `SHA256SUMS`, all `4` `expedition/studies/*`, `arm3e_simplex_polymer`, `standalone-projects/transverse-interp`, `AUDIT_EXP_TI_SCALE_01_R1..R2.md`, `AUDIT_P387*`, `AUDIT_P388*`, `AUDIT_S261_Q129_ARM3E_R1..R2.md`, `EXPERIMENTATION_QUEUE.md`, `UNLOCK_FRONTIER.md`, `KAIZEN_CHANGELOG.md`, `kaizen_watermark.json`, `PORTAL_375_377*..PORTAL_390_392*`, `SYNC_PORTALS_382_392_RECEIPT.md`, `torus-knot-analysis/`, plus Pass 108 added slices of `AUDIT_LOG.md` (`37` lines) & `frontier_portals.md` (`91` lines). (Historical `swarm/board.jsonl` & `AUDIT_LOG.md` full-file scans carry only pre-existing legacy safety-surface counts [`229` / `30`] and `board.jsonl:3944` slash-separated prose substring `CLI / home / energy` [`0` real personal home paths].)

## Manifest & Root Artifact SHA-256 Digests

| File | Size | SHA-256 |
| --- | ---: | --- |
| `SHA256SUMS` | `1,722,292 B` | `eabbe35f202011909638e0f7bbe8310ea5963ddc9a750ff83ad03f1b5afb2e31` |
| `SECRET_SCRUB_RECEIPT.json` | `195,561 B` | `81acbc90898cca90f9593535c984b26895a2693d7034de1cecbc6143bbf331f8` |
| `CORPUS_MANIFEST.json` | `3,389,122 B` | `dd15df5fdd249c077a31ef09d7ead98d788c1313e0207a0436b7d91af03f5721` |
| `README.md` | `30,812 B` | `d5f13678a0b10efd0262100699823d1d98356c3a2eaa8d20af00505ffdb1ba06` |
| `tools/compile_aletheia_corpus.py` | `239,638 B` | `26c0174f2854487ea9c42ee82cdef2d272ff3d633c90ace7c471b82d02aff2de` |
