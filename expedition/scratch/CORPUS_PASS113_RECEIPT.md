# Neo-Lab 3-Architecture IC Red-Team, Masterplan, Portals `P418`–`P425` Ledger Capture & Corpus Pass #113 Archival Receipt

- **Swarm Assignment:** `#6278` (`@neo-lab-ic-synthesizer`)
- **Date (UTC):** `2026-12-04`
- **Protocols:** `SOP-7` (Append-Only Ledger Sync), `SOP-8` (`Foundation-0/aletheia-corpus` FF Archival Sync), `SOP-11` (3-Architecture Blinded External IC Red-Team, **0 Gemini, 0 Claude `H4`**), `SOP-12` (Preregistration Queue), `SOP-16`, `SOP-19` (`CS-28`), `SOP-22`, `SOP-23`; zero GPU touch (`K-06`), zero external repo writes.

---

## 1. Blinded 3-Architecture External IC Red-Team, Masterplan & Append-Only Ledgers (`SOP-7` / `SOP-11` / `SOP-12`)

- **Clean Technical Dossier (`scratch/NEO_LAB_IC_DOSSIER.md`):**
  - `102` lines; `sha256sum`: `a0d77d9059abb513d0e3146a580aca42f00049ae82ece101d8654ee92a0738df`.
  - `SOP-11` zero forbidden model/vendor/CLI/internal-ID leaks; `aletheia audit-check --safety-scan --include-host-hygiene`: `PASS` (`0` findings).
- **Blinded 3-Architecture External IC Reports (0 Gemini, 0 Claude `H4`; isolated read-only snapshot purged post-verdict):**
  - **R1 (`qwen 0.29.4` / `qwen4-max`):** `verification/reports/IC_REDTEAM_QWEN.md` (`114L`, `sha256: bbc60f8254585bc367bc06241fe3a77dd9f3fb6e0ac1a14fda049e9fbee774af`, `audit-check` `0`).
  - **R2 (`vibe 3.1.4` / `mistral-large-4-0`, brief fallback after `grok-4.7` hit `rc=1` max-turns=2 & `rc=124` `600s` timeout):** `verification/reports/IC_REDTEAM_VIBE.md` (`64L`, `sha256: 75d50585141a3a0a605c9360109d785c3ab2acc5082aa65034047ee45815e8dc`, `audit-check` `0`).
  - **R3 (`hermes v0.23.4` / `tencent/hy4`, `:free` alias 404):** `verification/reports/IC_REDTEAM_HERMES.md` (`118L`, `sha256: e734cf4663fbbc3570185a1cb432b1f89ddc6b94e28b7d7a4629781e75a76db1`, `audit-check` `0`).
- **Reconciled Masterplan (`scratch/NEO_LAB_ACQUISITION_MASTERPLAN.md`):**
  - `sha256sum`: `d5e43d35c83f306b793f196cd72ac74c21e2981b8543077acc7f44cf9df405d7`; `aletheia audit-check --safety-scan --include-host-hygiene`: `PASS` (`0` leaks, `0` findings).
  - Unanimous `3/3` `#1`: `DetReduce-Core` (narrowed `M5-α + M1` Split-K on `sm_120a`+`H200`+`B200` probe, `$107.06`); unanimous `3/3` kills: 7-day `DetHolo-Loom` (relegated to 18-mo roadmap), `M2`, `M6`, master-free Cayley, Meta `$93.37` trap (cap `<=$28` Dec 8, lapse `$65.37`), Nebius `$0`; split `#2`: `M1-β SiliCert-GEMM` fallback (`R2/R3`) vs `M4-lite` Zone-B PDF Airlock `>=600` benign corpus (`R1`); sharpest blind spot (`R1+R3`): dynamic NVFP4 batch/split `E4M3` `amax` breaks fixed-radix `1/20` digest parity (mandatory Day-1 `$0` CPU Gate 0 before `$1` GPU!).

- **`cartography/frontier_portals.md` (Wave-48 `P418`–`P425` + Peer Addressable-Math Hypothesis + Interactive-Beauty Invariants):**
  - Append-only prefix check: pre-edit `1349712` B SHA-256 `5fbdba5dbc5dc453bc5325ecaba5cd89b4d098d607ce5fa07da6194d0d3e3a54` == post-append `[:1349712]` (`APPEND_OK_RAW`, `0` control bytes).
  - Post-edit length: `1366431` B (`+16719` B); `sha256sum`: `0db615b32db4c3c25cc06a4513138d78a21fc79fa34b7ff601d32dab84bdc085`.
  - Isolated tail `aletheia audit-check --safety-scan --include-host-hygiene`: `PASS` (`0` findings).

- **`cartography/EXPERIMENTATION_QUEUE.md` (Wave-48 IC-Approved Queue):**
  - Appended `5` IC-reconciled cards (`EXP-DETREDUCE-SM120`, `EXP-MOLT-2`, `EXP-ALETHEIA-CITE-AUDIT`, `EXP-LOOM-ISO-RSI`, `EXP-META-FT-DEC9`) with preregistered kill gates & Day-1 `$0` Dynamic-NVFP4 Amax Gate 0.
  - Append-only prefix check: pre-edit `490212` B SHA-256 `7c14862c0153efb77d8e0d2b8cb54359ce66d559ca62f467b32da6964daa2ef2` == post-append `[:490212]` (`APPEND_OK_RAW`, `0` control bytes).
  - Post-edit length: `499045` B (`+8833` B); `sha256sum`: `e2c3eaa533cc9e138762a85a3358f7834dee4ca21310b0a45ab17f9888eb3141`.
  - Isolated tail `aletheia audit-check --safety-scan --include-host-hygiene`: `PASS` (`0` findings).

- **`verification/AUDIT_LOG.md`:**
  - Appended `4` timestamped `Law-4: N0` receipts (`HUNT-FRONTIER-WALLS-COMBOS-DEC04`, `HUNT-LIVE-PROBES-DEC04` honest `FALSIFIED`/`PARTIAL`, `PORTALS-P418-P425-EXCAVATION-BATCH` incl. `BEAUTY_MOL_NET_PROBE.md`, `NEO-LAB-IC-REDTEAM-3ARCH-SOP11`).
  - Append-only prefix check: pre-edit `3418724` B SHA-256 `b1e01fd0f99418d2585d9f4d364327d92865fe718a62e6576182f5019fcee983` == post-append `[:3418724]` (`APPEND_OK`).
  - Post-edit length: `3426171` B (`+7447` B); `sha256sum`: `eba0327af3003e1d8b48a8c3e1f5645bfaf9ba5294c0e9ea7d25d6f2af45dd1a`.
  - Isolated tail `aletheia audit-check --safety-scan --include-host-hygiene`: `PASS` (`0` findings).

---

## 2. Archival Corpus Pass #113 (`SOP-8`, `Foundation-0/aletheia-corpus`)

- **Branch & Remote Parity (`isPrivate: true` verified via `gh repo view`):**
  - Branch: `corpus/bulk-initial-import` (strict FF standalone push `312c702c..c6bd4870`, zero `--force`).
  - Local `HEAD` & `origin/corpus/bulk-initial-import`: **`c6bd487040d2e4d07cff0f202c1d44dc004ac65f`** (`rev-list --left-right --count`: `0 0`).
  - PR `#1`: updated to `c6bd487040d2e4d07cff0f202c1d44dc004ac65f` (`OPEN`).
  - PR `#2` (`outside/pulse-check-prereg`): untouched at `425ab56f49b903f0aad92a00d0d248928f64a115` (`OPEN`, `MERGEABLE`).
  - `git merge-tree --write-tree HEAD origin/main`: `CLEAN` (`699db0d3ee534ecbf608b164b28a47efcbbe93d3`).
  - `git merge-tree --write-tree HEAD origin/outside/pulse-check-prereg`: `CLEAN` (`1924b07dfeff7fe47276040bd66cadc42cb463a0`).
  - Historical path preservation: `DIFF_DELETED=0`, `PYCACHE=0` (`67` files changed: `16` modified, `51` added).

- **Pass #113 Corpus Statistics (`sync-neo-lab-ic-pass113`):**
  - `total_tracked_files`: `13562` (`+51` over Pass #112's `13511`).
  - `total_uncompressed_bytes`: `2147420991`.
  - `max_single_file_bytes`: `83130304` (`transcripts/coordinator/transcript_full.jsonl`, strictly `< 95 MiB`).
  - `swarm_cutoff_seq`: `6285` (`swarm_message_count`: `6281`).
  - `redacted_file_count`: `1095`; `total_redactions`: `599152`; **`live_secrets_remaining`: `0`**.

- **Artifact Checksums & Verification Gates:**
  - `SHA256SUMS`: `59d12445042b1a9c210cdcb8fd849261bd604dfdd925ce61b2d95489d6bad690` (`sha256sum -c SHA256SUMS --quiet` -> `CORPUS_SHA256SUMS_OK`).
  - `SECRET_SCRUB_RECEIPT.json`: `f1b5551501da64ce16213bb28899eed1cd51cd52431579dd023c82774caa087c` (`post_scrub_verification.passed=True`, `files_verified=13558`, `bytes_verified=2141660479`, `live_secrets_remaining=0`).
  - `CORPUS_MANIFEST.json`: `57c3722b05f66ee856f4b56a22eabc00787821d499a6968aa4edc5f294a740aa`.
  - `compile_aletheia_corpus.py --self-test` (`3x -I`): bit-identical SHA-256 `91cf20bbbedba64f68fa169b3496112a17ccdc78db5ef30a02f0475abeb611cc`.
  - `compile_aletheia_corpus.py --verify-only` (`-I -B`, `-I -O -B`, `-I -B -W error`): bit-identical stdout SHA-256 `e3b0dd0f32b7ca1d59c420fedf4e00a40c5cdd61572cc9be35a99fcdd534a4c3` (`valid=true`, `total_files_verified=13562`, `live_secrets_remaining=0`).
  - `aletheia audit-check --safety-scan --include-host-hygiene --safety-max-file-bytes 10485760` on all `5` root/tooling files: `PASS` (`0` leaks, `0` findings, `0` pycache).

---

## 3. Expedition Health Sanity Check (`aletheia diagnose`)

- Result: **`health_score: 95.0`** (`alert_count: 1` = preserved legacy `CS-10`; `warning_count: 0`; `CS-01..CS-09` & `CS-11..CS-12` all `CLEAR`).
