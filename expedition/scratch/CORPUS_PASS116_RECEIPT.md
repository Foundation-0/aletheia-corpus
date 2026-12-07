# Corpus Pass `#116` Archival Sync Receipt (`SOP-8`, `Foundation-0/aletheia-corpus`)

- **Swarm Assignment:** `#6439` (`@corpus-pass-116`)
- **Date (UTC):** `2026-12-05`
- **Protocols:** `SOP-8` (`Foundation-0/aletheia-corpus` FF archival sync), `SOP-20` (standalone `git push`), `CS-33`/`CS-34`/`CS-35` clean; strict CPU-only (`WEIGHTS=0`, `PYCACHE=0`, `.lake=0`, `chabi/*=0`, raw HF `tokenizer.json`/new `vocab.json=0`, `live_secrets_remaining=0`).

---

## 1. Branch, Merge-Tree & Remote Parity (`isPrivate: true` Live Verified)

- **Repository:** `Foundation-0/aletheia-corpus` (`gh repo view ... --json isPrivate` -> **`true`**; default branch `main`).
- **Branch & Push:** `corpus/bulk-initial-import` strict standalone FF push (`ebd75cd1..15da80a0`, zero `--force`).
- **Local `HEAD` & `origin/corpus/bulk-initial-import`:** **`15da80a0e12220864b72c5a26673b8d1a9b7fc40`** (`git rev-list --left-right --count`: `0 0`).
- **PR `#1` (`corpus/bulk-initial-import`):** updated to **`15da80a0e12220864b72c5a26673b8d1a9b7fc40`** (`MERGEABLE`).
- **PR `#2` (`outside/pulse-check-prereg`):** strictly untouched at **`425ab56f49b903f0aad92a00d0d248928f64a115`** (`MERGEABLE`).
- **`git merge-tree --write-tree HEAD origin/main`:** **`CLEAN`** (`fa3e91a2c699a7a5ba8e76bfa44ea4de188f0110`).
- **`git merge-tree --write-tree HEAD origin/outside/pulse-check-prereg`:** **`CLEAN`** (`8c58b5e63073400ff5af02f93e99c54e99e49f0a`).
- **Diff Summary:** `111` files changed (`75` added, `36` modified, **`0` deleted**; `32,703` insertions, `704` deletions; `PYCACHE=0`, `WEIGHTS=0`).

---

## 2. Pass `#116` Scope & Compiler Hardening (`sync-dec05-portals-p436-p441-pass116`)

- **Captured Dec-05 Artifacts:**
  - Portals `P436`–`P441` (`openai/math#family-381` + `Family381Companion.lean`, `arXiv:2612.04683`, `Goedel-Prover-V3`, `Gunes-Dili v2` + `GunesDelimiterCleanRoom.lean`, `OT/OpenReview` cluster, `Frontier-Gov` Atlantic-CC/Anthropic pacing) plus `verify_*.py`, `*_verify.json`, and `INTERPOSE_*.json` receipts.
  - `PRECEDENCE_AUDIT_DEC04.md` (exact UTC First-to-Push audit across `P431`–`P438`).
  - Live PR/HF updates & blinded audits: `Foundation-0/aletheia#146` (`feat/cs33-cs34-cite-audit @ ad8ea09b7bb4` R8 hotfix + `HOTFIX_ALETHEIA_146_RECEIPT.md`, `AUDIT_WAVE_B_ALETHEIA_R7_DEC04.md`, `BLIND_AUDIT_WAVE_B_ALETHEIA_R7_CRITIQUES.md`, `AGILE_SHIP_POLICY_RECEIPT.md`), `Moissanite-Labs/tokenpage#14 @ 8d4cfa19` (`expedition/standalone-projects/tokenpage/`, `14` MIT files), `Moissanite-Labs/siliqwen#5 @ 660e425` (`12` new files in `expedition/standalone-projects/siliqwen/` + `TOKGROUP_GITHUB_HF_STAGE_RECEIPT.md`, `AUDIT_TOKGROUP_LIVE_DEC04.md`, `BLIND_AUDIT_TOKGROUP_LIVE_CRITIQUES.md`), `OMARCHY_TERM_FIX_RECEIPT.md` + `omarchy_backups/AGENTS.md.bak`.
  - `CORPUS_PASS115_RECEIPT.md`, `SOP-7` ledger updates (`frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, `AUDIT_LOG.md`), and `swarm`/`transcripts` through cutoff seq `#6439`.
- **Compiler Hardening (`tools/compile_aletheia_corpus.py`):**
  - Added `"tokenpage"` to standalone repositories copied via `_copy_tracked_git_tree()` in `_compile_expedition()`.
  - Enforced `_is_forbidden_corpus_file()` inside `_copy_tracked_git_tree()` (with tracked `tokenizer.json` test coverage in `run_self_test()`).
  - Added `"scratch/r7_host_probe.py"` and `"scratch/vibe_r7_extracted.md"` to `CARRY_FORWARD_MISSING_FILE_SUBTREES` (preserving all `380` carried-forward files from `ebd75cd1`: `symbiosis/round3` `320`, `symbiosis/round4` `46`, `standalone-projects/siliquant` `12`, `scratch/r7_host_probe.py` `1`, `scratch/vibe_r7_extracted.md` `1` -> **`0` deletions**).

---

## 3. Pass `#116` Corpus Statistics & Verification Gates

- **Corpus Totals:**
  - `total_tracked_files`: **`14072`** (`+75` net over Pass `#115`'s `13997`; `total_files_in_manifest`: `14068`).
  - `total_uncompressed_bytes`: **`2165985924`** (manifest `total_uncompressed_bytes`: `2160244167`).
  - `max_single_file_bytes`: `84264344` (`transcripts/coordinator/transcript_full.jsonl`, strictly `< 95 MiB` / `99614720` B).
  - `swarm_cutoff_seq`: **`6439`** (`swarm_message_count`: `6435`, `25` archived agents).
  - `section_summary`: `expedition` (`12587`), `publish-branches-index` (`636`), `swarm` (`3`), `tasks` (`768`), `torus-knot-analysis` (`20`), `transcripts` (`50`).
  - `redacted_file_count`: `1116`; `total_redactions`: `599799`; **`live_secrets_remaining`: `0`**.
- **Checksums & Verifiers:**
  - `SHA256SUMS`: **`7e6f6a1c5e84307325c2e7d8356b6ffa0176c115ed4fa2fc68bfee21fee716db`** (`sha256sum -c SHA256SUMS --quiet` -> `CORPUS_SHA256SUMS_OK`, `rc=0`).
  - `SECRET_SCRUB_RECEIPT.json`: **`40fdc7ddf4c80cf28272d3a9a1fe0bcecdfc0e2c31ea12dc5b37ac5cda0797ca`** (`post_scrub_verification.passed=True`, `files_verified=14068`, `bytes_verified=2160016978`, `live_secrets_remaining=0`).
  - `CORPUS_MANIFEST.json`: **`99846e9e6886807c5a623c925460e8b6d8235aa20bfd1bb17d5d9c51d32d1d03`**.
  - `README.md`: **`16667d6044585393f0253f31e3d9f68e414557045baddd02629cdd52dac1d333`**.
  - `.gitignore`: **`83ed9bb55f3ebbe19a74aea9cc7ef287c308ecfa13e9b46bd1d18f7791a3fba0`**.
  - `tools/compile_aletheia_corpus.py`: **`88352f1bd2b8f5fa15a457a0fc8831fca4d14b8481f39c7d25266a423d890120`**.
  - `compile_aletheia_corpus.py --self-test` (`3x -I`): bit-identical SHA-256 **`91cf20bbbedba64f68fa169b3496112a17ccdc78db5ef30a02f0475abeb611cc`**.
  - `compile_aletheia_corpus.py --verify-only` (`-I -B`, `-I -O -B`, `-I -B -W error`): bit-identical stdout SHA-256 **`738b52ca79ad365ef14d74b07c5bb3e3fa523469b0e1ad9134f69ad7db6fb88e`** (`valid=true`, `total_files_verified=14072`, `live_secrets_remaining=0`).
  - `aletheia audit-check --safety-scan --include-host-hygiene`: **`PASS`** on all `6/6` root/tooling corpus files (`--safety-max-file-bytes 10485760`) and this receipt (`$HOME/Projects/expedition/scratch/CORPUS_PASS116_RECEIPT.md`).
