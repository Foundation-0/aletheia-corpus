# Corpus Pass `#115` Archival Sync Receipt (`SOP-8`, `Foundation-0/aletheia-corpus`)

- **Swarm Assignment:** `#6399` (`@corpus-pass-115`)
- **Date (UTC):** `2026-12-05`
- **Protocols:** `SOP-8` (`Foundation-0/aletheia-corpus` FF archival sync), `SOP-20` (standalone `git push`), `CS-33`/`CS-34`/`CS-35` clean; strict CPU-only (`WEIGHTS=0`, `PYCACHE=0`, `chabi/*=0`, raw `tokenizer.json`/`vocab.json=0`, `live_secrets_remaining=0`).

---

## 1. Branch, Merge-Tree & Remote Parity (`isPrivate: true` Live Verified)

- **Repository:** `Foundation-0/aletheia-corpus` (`gh repo view ... --json isPrivate` -> **`true`**; default branch `main`).
- **Branch & Push:** `corpus/bulk-initial-import` strict standalone FF push (`a4b9c186..ebd75cd1`, zero `--force`).
- **Local `HEAD` & `origin/corpus/bulk-initial-import`:** **`ebd75cd1aef780b784ff4eaee06c4f936acb0363`** (`git rev-list --left-right --count`: `0 0`).
- **PR `#1` (`corpus/bulk-initial-import`):** updated to **`ebd75cd1aef780b784ff4eaee06c4f936acb0363`** (`MERGEABLE`).
- **PR `#2` (`outside/pulse-check-prereg`):** strictly untouched at **`425ab56f49b903f0aad92a00d0d248928f64a115`** (`MERGEABLE`).
- **`git merge-tree --write-tree HEAD origin/main`:** **`CLEAN`** (`0079b6aa0fccd5d714a6549562405a8a7c17a6e2`).
- **`git merge-tree --write-tree HEAD origin/outside/pulse-check-prereg`:** **`CLEAN`** (`442a754e903e52258f34d6c1daa5f6d90c72b28d`).
- **Diff Summary:** `428` files changed (`382` added, `46` modified, **`0` deleted**; `PYCACHE=0`, `WEIGHTS=0`).

---

## 2. Pass `#115` Scope & Compiler Exclusions (`sync-dec04-wave2-pass115`)

- **Captured Dec-04 Wave 2 Artifacts:**
  - `D3` Principle (`CS-35` candidate) + `expedition/studies/aletheia_d3_principle/ThirdOrderPrinciple.lean` (`13/13 []`), `expedition/studies/quasimetric_holonomy_lean/`, `expedition/studies/universal_jerk_conservation_lean/`.
  - Super-Convergence Map (`T1`–`T3`) `SUPER_CONVERGENCE_MAP_DEC04_V2.md`, `D3_PRINCIPLE_EXPEDITION.md`, and `probe_*.py`/results JSONs.
  - `SiliQwen-4` 8GB BANKAI stack (`standalone-projects/siliqwen` `feat/siliqwen4-bankai-8gb @ 71b4ad73fcae`, `SILIQWEN4_8GB_FLAGSHIP_BLUEPRINT.md`, `SILIQWEN4_FORGE_SELFTEST_RECEIPT.md`, `QWEN4_PLE_OPTIMIZATION_EXPEDITION.md`, `QWEN4_LINGUISTIC_TOKENPAGE_PLE.md`, `QWEN4_QSA_INDEXER_SYNTHESIS.md`, `QWEN4_SILILOOP_VALUE_PROBE.md`).
  - Portals `P431`–`P435` (`PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md`, `PORTAL_LYRA_ARCH_EXCAVATION.md`, `PORTAL_LLUISERIKSSON_DELTA_EXCAVATION.md`, `PORTAL_SKILD_STEEL_EXCAVATION.md`, `PORTAL_FV_CODEGEN_CLUSTER_EXCAVATION.md` + verifiers/interpose JSONs).
  - Wave A/B/C blinded audit reports (`AUDIT_WAVE_A*_DEC04.md`, `AUDIT_WAVE_B_ALETHEIA*_DEC04.md`, `AUDIT_WAVE_B_CORE*_DEC04.md`), ship receipts, `HALO_500_SETUP_RECEIPT.md` + `$HOME/Projects/expedition/tools/halo_client.py` (`0` secrets), `PRE_COMPACT_CHECKPOINT_DEC04_WAVE2.md`, `SOP-7` 5-ledger updates, `publish-branches-index` (`aletheia-wave-b-cs33-cs34-cite-audit` patch/meta), and `swarm`/`coordinator` logs through cutoff seq `#6405`.
- **Compiler Hardening (`tools/compile_aletheia_corpus.py`):**
  - Added `"fv_codegen_raw"` to `EXCLUDED_NESTED_DIRS["expedition/scratch"]` (active WIP + `formosa-crypto/libjade` `license:null` raw scrape).
  - Excluded raw `tokenizer.json`/`vocab.json` (`tokenizer.json`, `tokenizer-compat__tokenizer.json`, `tokenizer-compat__vocab.json`, and `expedition/scratch/qwen4_meta/*tokenizer.json`/`*vocab.json`).
  - Added `.slqw`/`.slhs`/`.slgb`/`.slqi` to `EXCLUDED_FILE_SUFFIXES` (`WEIGHTS=0`).
  - Added `"standalone-projects/siliquant"` to `CARRY_FORWARD_MISSING_FILE_SUBTREES` (`12` historical files preserved from `a4b9c186`, alongside `symbiosis/round3` `320` & `round4` `46` -> `0` deletions).

---

## 3. Pass `#115` Corpus Statistics & Verification Gates

- **Corpus Totals:**
  - `total_tracked_files`: **`13997`** (`+382` net over Pass `#114`'s `13615`).
  - `total_uncompressed_bytes`: **`2163747713`**.
  - `max_single_file_bytes`: `84078419` (`transcripts/coordinator/transcript_full.jsonl`, strictly `< 95 MiB` / `99614720` B).
  - `swarm_cutoff_seq`: **`6405`** (`swarm_message_count`: `6401`, `25` archived agents).
  - `section_summary`: `expedition` (`12514`), `publish-branches-index` (`636`), `swarm` (`3`), `tasks` (`768`), `torus-knot-analysis` (`20`), `transcripts` (`50`).
  - `redacted_file_count`: `1114`; `total_redactions`: `599714`; **`live_secrets_remaining`: `0`**.
- **Checksums & Verifiers:**
  - `SHA256SUMS`: **`9d26949530dfe95a4ddd8d6951f8ebbfa791286287f76ab569e14f5fc7c7a02c`** (`sha256sum -c SHA256SUMS --quiet` -> `rc=0`, `100% OK`).
  - `SECRET_SCRUB_RECEIPT.json`: **`fd5022263dc3cf39d2c35156843afbd97dce0c41f7a995a56ce30243635f580e`** (`post_scrub_verification.passed=True`, `files_verified=13993`, `bytes_verified=2157808382`, `live_secrets_remaining=0`).
  - `CORPUS_MANIFEST.json`: **`5c07dc1b62649cd07891aa781e0a58c5caa1720aee0c4c153c330c1ac645bb55`**.
  - `README.md`: **`2c8ca6b748b6e794977d33360d6ab9064eab285fb0c3559ab0313316ef1281bf`**.
  - `.gitignore`: **`83ed9bb55f3ebbe19a74aea9cc7ef287c308ecfa13e9b46bd1d18f7791a3fba0`**.
  - `tools/compile_aletheia_corpus.py`: **`83c60627eadc58fb4d1c46719d86906f6d9105e199c7991c86472ab4d0bba5d0`**.
  - `compile_aletheia_corpus.py --self-test` (`3x -I`): bit-identical SHA-256 **`91cf20bbbedba64f68fa169b3496112a17ccdc78db5ef30a02f0475abeb611cc`**.
  - `compile_aletheia_corpus.py --verify-only` (`-I -B`, `-I -O -B`, `-I -B -W error`): bit-identical stdout SHA-256 **`870e06c3d85712ba4cbf2ba1c4654a7b112089c24c5f5957b88a056646123b2d`** (`valid=true`, `total_files_verified=13997`, `live_secrets_remaining=0`).
  - `aletheia audit-check --safety-scan --include-host-hygiene`: **`PASS`** on all `6/6` root/tooling corpus files (`--safety-max-file-bytes 10485760`), `tools/halo_client.py`, Wave 2 Lean studies & reports, and this receipt.
