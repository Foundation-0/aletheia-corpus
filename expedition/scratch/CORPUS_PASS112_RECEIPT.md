# Portals `P415`–`P417` Synthesis, Ledger Capture & Corpus Pass #112 Archival Receipt

- **Swarm Assignment:** `#6262` (`@portal-synthesizer`)
- **Date (UTC):** `2026-12-04`
- **Protocols:** `SOP-7` (Append-Only Ledger Sync), `SOP-8` (`Foundation-0/aletheia-corpus` FF Archival Sync), `SOP-12` (Preregistration Queue), `SOP-16`, `SOP-19` (`CS-28`), `SOP-22`, `SOP-23`; zero GPU touch (`K-06`), zero external repo writes.

---

## 1. Cross-Portal Synthesis & Append-Only Ledger Capture (`SOP-7` / `SOP-12`)

- **Cross-Portal Synthesis (`$HOME/Projects/expedition/scratch/PORTALS_DEC04_SYNTHESIS.md`):**
  - `sha256sum`: `cd030a777dc27e6dc8b45f0cc44516a901890686d443ca8e3d6817cb1b0cec37`.
  - `aletheia audit-check --safety-scan --include-host-hygiene`: `PASS` (`0` leaks, `0` findings, `0` CRLF).
  - Inputs synthesized: `P415` `PORTAL_GRAPHIC_EXCAVATION.md` (`4b6efd266cb0...`) / `INTERPOSE_GRAPHIC.json` (`5159c535e93a...`, `5/7` pillars); `P416` `PORTAL_2612_03144_EXCAVATION.md` (`fac21e6fd13a...`) / `INTERPOSE_2612_03144.json` (`32f5cb3d97b5...`, `3/7` pillars); `P417` `PORTAL_ERDOS561_EXCAVATION.md` (`636422de1092...`) / `INTERPOSE_ERDOS561.json` (`4d75f78ffd2f...`, `4/7` pillars).

- **`$HOME/Projects/expedition/cartography/frontier_portals.md`:**
  - Appended Wave-47 `P415` (`terrorproforma/GraPHIC`), `P416` (`arXiv:2612.03144v1`, extending `P134`/`P213`/`P386`), `P417` (`rleshner/erdos-561`), and `6` `SOP-10` sibling pointers (`license: null` zero-copy quarantines enforced).
  - Append-only prefix check: pre-edit `1339016` B SHA-256 `589015c97d82d585cd4624e0eba295a96c86b7ba855a73c93818671f6fdc4b84` == post-append `[:1339016]` (`APPEND_OK`).
  - Post-edit length: `1349712` B (`+10696` B); `sha256sum`: `5fbdba5dbc5dc453bc5325ecaba5cd89b4d098d607ce5fa07da6194d0d3e3a54`.
  - Isolated tail `aletheia audit-check --safety-scan --include-host-hygiene`: `PASS` (`0` findings).

- **`$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`:**
  - Appended `6` ranked falsifiable experiment cards (`EXP-GAUGESHADOW-WM-DNU`, `EXP-G1`, `EXP-ERDOS561-PUREINIT`, `EXP-P386-A/B/C`, `EXP-G3`/`EXP-G4`, `EXP-G2`) with explicit controls, preregistered kill gates, and `Meta Dec-9` `NO_FORCED_BRIDGE` protection.
  - Append-only prefix check: pre-edit `481564` B SHA-256 `fc4953c26d46ac89ef621428673827a42ca08794f5420ac902b67894196adb64` == post-append `[:481564]` (`APPEND_OK`).
  - Post-edit length: `490212` B (`+8648` B); `sha256sum`: `7c14862c0153efb77d8e0d2b8cb54359ce66d559ca62f467b32da6964daa2ef2`.
  - Isolated tail `aletheia audit-check --safety-scan --include-host-hygiene`: `PASS` (`0` findings).

- **`$HOME/Projects/expedition/verification/AUDIT_LOG.md`:**
  - Appended `4` timestamped `Law-4: N0` receipts (`PORTAL-P415-GRAPHIC-AUDIT`, `PORTAL-P416-2612-03144-AUDIT`, `PORTAL-P417-ERDOS561-AUDIT`, `PORTALS-P415-P417-SYNTHESIS-SOP7`).
  - Append-only prefix check: pre-edit `3412872` B SHA-256 `3256ee30267e326d95d831a19c1f897f74eb101f374913f6564a99222aac220c` == post-append `[:3412872]` (`APPEND_OK`).
  - Post-edit length: `3418724` B (`+5852` B); `sha256sum`: `b1e01fd0f99418d2585d9f4d364327d92865fe718a62e6576182f5019fcee983`.
  - Isolated tail `aletheia audit-check --safety-scan --include-host-hygiene`: `PASS` (`0` findings).

---

## 2. Archival Corpus Pass #112 (`SOP-8`, `Foundation-0/aletheia-corpus`)

- **Branch & Remote Parity (`isPrivate: true` verified via `gh repo view`):**
  - Branch: `corpus/bulk-initial-import` (strict FF push `6bbef5af..312c702c`, zero `--force`).
  - Local `HEAD` & `origin/corpus/bulk-initial-import`: **`312c702ca02159a678a723499083e1412fd86b80`** (`rev-list --left-right --count`: `0 0`).
  - PR `#1`: updated to `312c702ca02159a678a723499083e1412fd86b80` (`OPEN`, `MERGEABLE`).
  - PR `#2` (`outside/pulse-check-prereg`): untouched at `425ab56f49b903f0aad92a00d0d248928f64a115` (`OPEN`, `MERGEABLE`).
  - `git merge-tree --write-tree HEAD origin/main`: `CLEAN` (`02993051c3a646328da994899d68bf5a972df785`).
  - `git merge-tree --write-tree HEAD origin/outside/pulse-check-prereg`: `CLEAN` (`bff85c470c41ffe68f19f4dd134e22077f0cf996`).
  - Historical path preservation: `DIFF_DELETED=0`, `PYCACHE=0` (`24` files changed: `12` modified, `12` added).

- **Pass #112 Corpus Statistics (`sync-portals-415-417-pass112`):**
  - `total_tracked_files`: `13511` (`+12` over Pass #111's `13499`).
  - `total_uncompressed_bytes`: `2145718190`.
  - `max_single_file_bytes`: `82901661` (`transcripts/coordinator/transcript_full.jsonl`, strictly `< 95 MiB`).
  - `swarm_cutoff_seq`: `6262` (`swarm_message_count`: `6258`).
  - `redacted_file_count`: `1091`; `total_redactions`: `599085`; **`live_secrets_remaining`: `0`**.

- **Artifact Checksums & Verification Gates:**
  - `SHA256SUMS`: `7159eafd5929e9c0f1cecd58af9974334977bb23b0579accf23270425eb7bf6c` (`sha256sum -c SHA256SUMS --quiet` -> `CORPUS_SHA256SUMS_OK`).
  - `SECRET_SCRUB_RECEIPT.json`: `32e6e3738fe591c24d61efb241499b5dcd9018d6e4710c23f7a4541fb9cdace8` (`post_scrub_verification.passed=True`, `files_verified=13507`, `bytes_verified=2139976327`, `live_secrets_remaining=0`).
  - `CORPUS_MANIFEST.json`: `e9bfd97e3de648bb1301e7acdc0e4b242e26c50f4496e34ad8f54eee4326466e`.
  - `compile_aletheia_corpus.py --self-test` (`3x -I`): bit-identical SHA-256 `91cf20bbbedba64f68fa169b3496112a17ccdc78db5ef30a02f0475abeb611cc`.
  - `compile_aletheia_corpus.py --verify-only` (`-I -B`, `-I -O -B`, `-I -B -W error`): bit-identical stdout SHA-256 `5a31c5259c154760799650343fb6084f10f227851057ead652de642f7cded200` (`valid=true`, `total_files_verified=13511`, `live_secrets_remaining=0`).
  - `aletheia audit-check --safety-scan --include-host-hygiene --safety-max-file-bytes 10485760` on all `5` root/tooling files (`README.md`, `CORPUS_MANIFEST.json`, `SECRET_SCRUB_RECEIPT.json`, `SHA256SUMS`, `tools/compile_aletheia_corpus.py`): `PASS` (`0` leaks, `0` findings, `0` pycache).

---

## 3. Expedition Health Sanity Check (`aletheia diagnose`)

- Command: `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia diagnose $HOME/Projects/expedition`
- Result: **`health_score: 95.0`** (`>= 95.0` target met; `alert_count: 1` = preserved legacy `CS-10`; `warning_count: 0`; `CS-01..CS-09` & `CS-11..CS-12` all `CLEAR`).
