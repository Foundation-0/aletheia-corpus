# Corpus Pass `#117` Archival Sync Receipt (`SOP-8`, `Foundation-0/aletheia-corpus`)

- **Swarm Assignment:** `#6473` (`@corpus-pass-117`)
- **Date (UTC):** `2026-12-05`
- **Protocols:** `SOP-8` (`Foundation-0/aletheia-corpus` FF archival sync), `SOP-20` (standalone `git push`), strict `$0.00` CPU-only (`WEIGHTS=0`, `PYCACHE=0`, `.lake=0`, `chabi/*=0`, raw HF `tokenizer.json`/new `vocab.json=0`, `live_secrets_remaining=0`).

---

## 1. Branch, Merge-Tree & Remote Parity (`isPrivate: true` Live Verified)

- **Repository:** `Foundation-0/aletheia-corpus` (`gh repo view ... --json isPrivate` -> **`true`**; default branch `main`).
- **Branch & Push:** `corpus/bulk-initial-import` strict standalone FF push (`15da80a0..861662b4`, zero `--force`).
- **Local `HEAD` & `origin/corpus/bulk-initial-import`:** **`861662b4ad694c2a31e12441d4bb79dfdb4b29dc`** (`git rev-list --left-right --count`: `0 0`).
- **PR `#1` (`corpus/bulk-initial-import`):** updated to **`861662b4ad694c2a31e12441d4bb79dfdb4b29dc`** (`MERGEABLE`, `OPEN`).
- **PR `#2` (`outside/pulse-check-prereg`):** strictly untouched at **`425ab56f49b903f0aad92a00d0d248928f64a115`** (`MERGEABLE`, `OPEN`).
- **`git merge-tree --write-tree HEAD origin/main`:** **`CLEAN`** (`790138c500ed876e18b0ee7ad00e0b57e131edde`).
- **`git merge-tree --write-tree HEAD origin/outside/pulse-check-prereg`:** **`CLEAN`** (`c5f291d0be2fdc624f6ed8fc68adb1b4c8df4f9f`).
- **Diff Summary:** `85` files changed (`57` added, `28` modified, **`0` deleted**; `22,610` insertions, `361` deletions; `PYCACHE=0`, `.lake=0`, `WEIGHTS=0`).

---

## 2. Pass `#117` Scope (`sync-dec05-causal-endocrine-qsi-braids-b2pro-pass117`)

- **Three Pure-`Init` Lean `4.36.0` Studies (`38/38 []` zero-axiom, `.lake/` excluded):**
  - `studies/causal_endocrine_fv/*` (`CausalEndocrineGate.lean` `17/17 []`, `VerifyAxioms.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`)
  - `studies/qsi_halo_safety/*` (`QuorumQuenchingSafety.lean` `8/8 []`, `VerifyAxioms.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`)
  - `studies/emergent_braids/*` (`MultiChannelQSIContraction.lean` `13/13 []`, `VerifyAxioms.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`)
- **Cartography & Living Ledgers:**
  - `cartography/{ROADMAP_3TRACK_CONVERGENCE_DEC04.md,EMERGENT_BRAID_ATLAS_DEC04.md,COMPUTE_CREDITS.md,EXPERIMENTATION_QUEUE.md,frontier_portals.md}`
- **Verification & Blinded Audits:**
  - `verification/AUDIT_LOG.md`, `verification/reports/AUDIT_SILIQWEN4_B2PRO_LIVE_DEC04.md`, `verification/reports/AUDIT_WAVE_B_ALETHEIA_R8_DEC04.md`
- **Scratch Receipts, Expeditions, Specs, Preregistrations & Clean Python Probes:**
  - `BREV_SILIQWEN4_B2PRO_LIVE_RECEIPT.md`, `B2PRO_HOTFIX_R2_RECEIPT.md`, `DUAL_CENTER_NEUROMOD_EXPEDITION.md`, `QSI_HALO_CONVERGENCE_EXPEDITION.md`, `CAUSAL_ENDOCRINE_FV_WSC_EXPEDITION.md`, `BEND_CAUSAL_ENDOCRINE_THEORY_SPEC.md`, `PRECEDENCE_AUDIT_DEC04.md` (verified up-to-date), `OMARCHY_TERM_FIX_RECEIPT.md` (verified up-to-date), `ALETHEIA_146_CI_GREEN_RECEIPT.md`, `CORPUS_PASS116_RECEIPT.md`, `BLIND_AUDIT_{SILIQWEN4_B2PRO_LIVE,WAVE_B_ALETHEIA_R8}_CRITIQUES.md`, `PREREG_*.json`, `probe_{causal_endocrine_wsc,dual_center_neuromod,emergent_braids,qsi_halo_convergence}.py`, `*_results.json`, `INTERPOSE_DUAL_CENTER_NEUROMOD.json`, `qsi_interpose.json`, and wave `BRIEF_*.md` briefs.
- **Standalone & Plugin Sync:**
  - `expedition/standalone-projects/siliqwen/` updated to `6b1eea66` (`1` added `scripts/bench_rtx3080_8gb_nvml.py`, `9` modified closing R1-live `P1-1`/`P1-2` + `13/13` `P2`s).
  - `expedition/plugins/aletheia-research/` `SOP-22b` updates (`AGENTS.md`, `SKILL.md`, `QUICK_REFERENCE.md`), `publish-branches-index/` `aletheia-wave-b-cs33-cs34-cite-audit`, `swarm/`, and `transcripts/` through cutoff seq `#6474`.
- **Carry-Forward Continuity:** All `380` carried-forward files preserved from `15da80a0e122` (`symbiosis/round3` `320`, `symbiosis/round4` `46`, `standalone-projects/siliquant` `12`, `scratch/r7_host_probe.py` `1`, `scratch/vibe_r7_extracted.md` `1` -> **`0` deletions**).

---

## 3. Pass `#117` Corpus Statistics & Verification Gates

- **Corpus Totals:**
  - `total_tracked_files`: **`14129`** (`+57` net over Pass `#116`'s `14072`; `total_files_in_manifest`: `14127`; `post_scrub_verification.files_verified`: `14125`).
  - `total_uncompressed_bytes`: **`2167721152`** (manifest `total_uncompressed_bytes`: `2161981616`; post-scrub `bytes_verified`: `2161730335`).
  - `max_single_file_bytes`: `84554653` (`transcripts/coordinator/transcript_full.jsonl`, strictly `< 95 MiB` / `99614720` B).
  - `swarm_cutoff_seq`: **`6474`** (`swarm_message_count`: `6470`, `25` archived agents).
  - `section_summary`: `expedition` (`12646`), `publish-branches-index` (`636`), `swarm` (`3`), `tasks` (`768`), `torus-knot-analysis` (`20`), `transcripts` (`50`).
  - `redacted_file_count`: `1116`; `total_redactions`: `599925`; **`live_secrets_remaining`: `0`**.
- **Checksums & Verifiers:**
  - `SHA256SUMS`: **`f3a45c9db0a57afc1ab1813b36ccb047f9552913871e5ae7f0532eb2e0caa7f0`** (`sha256sum -c SHA256SUMS --quiet` -> `CORPUS_SHA256SUMS_OK`, `rc=0`).
  - `SECRET_SCRUB_RECEIPT.json`: **`91cf4d14c2210873b6438cf697217f362a00275e707033595976d4157a583652`** (`post_scrub_verification.passed=True`, `files_verified=14125`, `bytes_verified=2161730335`, `live_secrets_remaining=0`).
  - `CORPUS_MANIFEST.json`: **`7aebe79f9e458cb3d0059b9e1ffe165486274e29b16c4ac41d5b1ec75eef2e5d`**.
  - `README.md`: **`adfab9dcab67f929addb99f1c67d1cefd1abcece76e2a1ab494d6d39ee9e212a`**.
  - `.gitignore`: **`83ed9bb55f3ebbe19a74aea9cc7ef287c308ecfa13e9b46bd1d18f7791a3fba0`**.
  - `tools/compile_aletheia_corpus.py`: **`24a5fedd09ac64f83d13e1df9e06be6a1d5edb4baa8664617943fc4673b0ca23`**.
  - `compile_aletheia_corpus.py --self-test` (`3x -I`): bit-identical SHA-256 **`91cf20bbbedba64f68fa169b3496112a17ccdc78db5ef30a02f0475abeb611cc`**.
  - `compile_aletheia_corpus.py --verify-only` (`-I -B`, `-I -O -B`, `-I -B -W error`): bit-identical stdout SHA-256 **`de0a43372dc1aa56986f2f586e59e0091d9608eacd4a62e21cbd84625c873e82`** (`valid=true`, `total_files_verified=14129`, `live_secrets_remaining=0`).
  - `aletheia audit-check --safety-scan --include-host-hygiene`: **`PASS`** on all `6/6` root/tooling corpus files (`--safety-max-file-bytes 10485760`) and this receipt (`$HOME/Projects/expedition/scratch/CORPUS_PASS117_RECEIPT.md`).
