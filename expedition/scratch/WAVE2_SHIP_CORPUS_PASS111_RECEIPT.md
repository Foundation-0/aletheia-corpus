# Wave-2 Shipper & Corpus Pass #111 Archival Receipt

- **Swarm Assignment:** `#6254` (`@wave2-shipper-corpus`)
- **Protocols:** `SOP-7` (Ledger Sync), `SOP-11b` (Private Team Collab Ships), `SOP-8` (`aletheia-corpus` FF Archival Sync + Zero-Instance Audit)

---

## 1. Ledger & Compute Credit Sync (`SOP-7`)

- **`expedition/verification/AUDIT_LOG.md`**
  - Appended 4 Wave-2 receipts: `EXP-META-SAM31-FIREWALL-SCALE` (`31/31`), `EXP-UFO-GAUGE-RANK-STEELMAN` (`32/32`), `EXP-BREV-POLYMERIZED-SM120` (`33/33` `0|0|0`), `EXP-HALO-LOOM-CREATIVE-PRIME` (`34/34`).
  - Append-only prefix check: pre-edit `3406332` B prefix SHA-256 `f11430a36d1af2d9f7645281612eaa24b6c2c89f3302b409d3492beef9abb5d1` == post-append `[:3406332]` SHA-256 (`APPEND_OK`).
  - Post-edit length: `3412872` B; `sha256sum`: `3256ee30267e326d95d831a19c1f897f74eb101f374913f6564a99222aac220c`.
  - Isolated tail `aletheia audit-check --safety-scan --include-host-hygiene`: `PASS` (`0` findings).

- **`expedition/cartography/COMPUTE_CREDITS.md`**
  - Synced Wave-2 spends and remaining balances (`Meta` `$5.67422155` spent / `~$93.37` rem; `NVIDIA Brev` `$6.3707` spent / `~$89.72` rem; `Modal` `$4.9698` UFO + `$6.5931` Loom = `$11.5629` spent / `~$14.34` rem; `Baseten` `$0.002149` spent / `~$99.99` rem; `Nebius` `$0.00` spent) + Section `6. Wave-2 Spend & Teardown Audit`.
  - `sha256sum`: `0dafe3b69c1603ac8014cfaec534fc855d97a8331f6c5b0e09aa20a6cb263326`.
  - `aletheia audit-check --safety-scan --include-host-hygiene`: `PASS` (`0` findings).

---

## 2. Private Team Collaboration Ships (`SOP-11b`)

- **`Foundation-0/wc-opti` (`isPrivate: true`, `main`)**
  - Remote & local `HEAD`: `6ae8e0f10e4b75c36591d3a8a8a8d8141467c90a` (`2c32e79..6ae8e0f`, clean working tree).
  - Shipped add-only: `experiments/brev_polymerized_sm120/` (`47` files, `46/46 SHA256SUMS OK`), `experiments/ufo_gauge_rank_steelman/` (`12` files, `11/11 SHA256SUMS OK`), `results/BREV_POLYMERIZED_SM120_REPORT.md`, `results/UFO_GAUGE_RANK_STEELMAN_REPORT.md`.
  - Verification gates:
    - `check_submission_readiness.py`: `PASS` (`276` files, `9590771` B, `errors=[]`, `WEIGHTS=0`).
    - `aletheia audit-check --safety-scan --include-host-hygiene`: `PASS` (`277` files, `0` leaks/findings/pycache).
    - `3x -I` bit-identical: `verify_brev_poly_sm120.py --check` (`a4129686...`, `test_brev_poly_sm120.py` `12/12`), `verify_ufo_steelman.py --check` (`fb4bea0c...`, `test_ufo_steelman.py` `5/5`).
  - Issue signpost: `https://github.com/Foundation-0/wc-opti/issues/2#issuecomment-7411636399`.

- **`Foundation-0/wc-spec` (`isPrivate: true`, `main`)**
  - Remote & local `HEAD`: `3e388b45fdcac964ffe01562714191f4a33d0ea3` (`ee3dbfd..3e388b4`, clean working tree).
  - Shipped add-only: `experiments/halo_loom_creative_prime/` (`24` files incl. `halo_env/` & `truss_model/`, `23/23 SHA256SUMS OK`; `(S34)` label sanitized in shipped `src/loom_gate_v2.py` to `b25269fa...` / `SHA256SUMS` `5a02d968...`), `experiments/meta_sam31_firewall_scale/` (`67` files verbatim incl. `halo_ft_meta/` `1,812` rows, `0` PNGs, `66/66 SHA256SUMS OK`), `results/HALO_LOOM_CREATIVE_PRIME_REPORT.md`, `results/META_SAM31_FIREWALL_SCALE_REPORT.md`, and surgical `INTERNAL_CS_ID` exemption in `scripts/check_submission_readiness.py` scoped solely to immutable ASCII85 mask blobs under `experiments/meta_sam31_firewall_scale/receipts/*_receipts_part*.json`.
  - Verification gates:
    - `check_submission_readiness.py`: `PASS` (`295` files, `52150748` B, `max_file_bytes=1349307`, `weights_in_git=0`, `errors=[]`).
    - `aletheia audit-check --safety-scan --include-host-hygiene`: `PASS` (`290` files / `295` safety-scanned, `0` findings/leaks/pycache).
    - `3x -I` bit-identical: `verify_halo_loom_w2.py --check` (`3a3cd2d5...`, `test_halo_loom_w2.py` `11/11`), `test_firewall_scale.py` (`245eee93...`), `test_spec_synth_v2.py` (`PASS` `c63cbd9a...`), `verify_meta_firewall_scale.py --check` (`66/66` + `10/10` codec `PASS`).
  - Issue signpost: `https://github.com/Foundation-0/wc-spec/issues/1#issuecomment-7411696878`.

- **Scope Boundaries:** `Foundation-0/wc-showcase` PR `#1` and external public repositories were not modified.

---

## 3. Archival Corpus Pass #111 (`SOP-8`, `Foundation-0/aletheia-corpus`)

- **Branch & Remote Parity (`isPrivate: true`):**
  - Branch: `corpus/bulk-initial-import` (FF-only push `22a41ce7..6bbef5af`, no `--force`).
  - Local `HEAD` & `origin/corpus/bulk-initial-import`: `6bbef5af7ca4fb43dc7e7f4df6e362582f2237f7` (`rev-list --left-right --count`: `0 0`).
  - PR `#1`: updated to `6bbef5af7ca4fb43dc7e7f4df6e362582f2237f7` (`OPEN`).
  - PR `#2` (`outside/pulse-check-prereg`): untouched at `425ab56f49b903f0aad92a00d0d248928f64a115` (`OPEN`, `MERGEABLE`).
  - `git merge-tree --write-tree HEAD origin/main`: `CLEAN`; `git merge-tree --write-tree HEAD origin/outside/pulse-check-prereg`: `CLEAN`.
  - Historical path preservation: `DIFF_DELETED=0`, `0` `__pycache__`/`.pyc`/`.pyo`.

- **Pass #111 Corpus Statistics (`sync-wave2-pass111`):**
  - `total_tracked_files`: `13499` (`+225` over Pass #110's `13274`; `12946` git-tracked + `553` inherited `.gitignore` build/cache files verified in `SHA256SUMS`).
  - `total_uncompressed_bytes`: `2145332531`.
  - `max_single_file_bytes`: `82810734` (`transcripts/coordinator/transcript_full.jsonl`).
  - `swarm_cutoff_seq`: `6254` (`swarm_message_count`: `6250`).
  - `redacted_file_count`: `1090`; `total_redactions`: `599027`; `live_secrets_remaining`: `0`.

- **Artifact Checksums & Verification Gates:**
  - `SHA256SUMS`: `7ee05423f088da6b5c78cfe1a26fdbfec68f2e5f897d7bb5ba02b8666e42b1d9` (`sha256sum -c SHA256SUMS --quiet` -> `CORPUS_SHA256SUMS_OK`).
  - `SECRET_SCRUB_RECEIPT.json`: `4018d247e1d9e34911cb1ef4eafac046e256ff020f5571dd6edb60a66a1f2d3f` (`post_scrub_verification.passed=True`, `files_verified=13495`, `bytes_verified=2139595680`, `live_secrets_remaining=0`).
  - `CORPUS_MANIFEST.json`: `406cf66272b517bb0157ed83883b8708dbcff574bfe6a52c5a895bd633517cc7`.
  - `compile_aletheia_corpus.py --self-test` (`3x -I`): bit-identical SHA-256 `91cf20bbbedba64f68fa169b3496112a17ccdc78db5ef30a02f0475abeb611cc`.
  - `compile_aletheia_corpus.py --verify-only` (`-I -B`, `-I -O -B`, `-I -B -W error`): bit-identical stdout SHA-256 `51021c9f0ed4275474fcf4a23ecd2d6c341ab0debd45b015b4b0e4ea56f574cd` (`valid=true`, `total_files_verified=13499`, `live_secrets_remaining=0`).
  - `aletheia audit-check --safety-scan --include-host-hygiene --safety-max-file-bytes 10485760`: `PASS` (`0` leaks, `0` findings, `0` pycache) on root/tooling files and newly archived studies (`brev_polymerized_sm120`, `cooper_conj112_lean`, `halo_loom_creative_prime`, `hist0ria_ab_fusion`, `meta_sam31_firewall_scale`, `ufo_gauge_rank_steelman`).

---

## 4. Zero Cloud & GPU Idle Verification (Live Post-Push)

- **Brev (`brev ls`):** `No instances in org aska` (`brev=0`).
- **Modal (`modal container list --json`):** `[]` (`modal=0`).
- **Local GPU (`nvidia-smi`):** `NVIDIA GeForce RTX 3080 Laptop GPU`, `2 MiB / 8192 MiB`, `0 %`, `0` compute apps (`gpu=idle`).
