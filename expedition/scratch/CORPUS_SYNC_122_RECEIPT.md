# Corpus Sync Pass #122 Receipt (`Foundation-0/aletheia-corpus`)

- **Worker / Brief:** `corpus-sync-122` (`#7239`, `$HOME/Projects/expedition/scratch/BRIEF_CORPUS_SYNC_122.md`, profile `$HOME/.gemini/config/plugins/aletheia-research/profiles/corpus-compiler.md`, `SOP-8` / `SOP-11b` / `SOP-17` / `SOP-20`, CPU-only `$0.00`, `0` Modal, `0` Lean, `PYTHONDONTWRITEBYTECODE=1`, `PYCACHE=0`).
- **Date / Cutoff:** `2026-12-07T05:51Z` | Swarm cutoff seq `#7240` (`7,236` board messages across `26` archived agents incl. persistent `@kaizen-core`).
- **Private Repo & PR:** `Foundation-0/aletheia-corpus` (`isPrivate: true`, `visibility: PRIVATE`) | [`PR #1`](https://github.com/Foundation-0/aletheia-corpus/pull/1) (`corpus/bulk-initial-import` -> `main`, `OPEN`, `MERGEABLE`, `CLEAN`) | Pass #122 `apros` comment: [`#issuecomment-7473173695`](https://github.com/Foundation-0/aletheia-corpus/pull/1#issuecomment-7473173695).
- **Commit Lineage (DCO `-s`, Strictly Fast-Forward):** `4de030421f4b87d8fe88f0cb12724142cebbc307 -> fcc93d56f5e61e3a74b59fb05d4ae9d55705dce2` (`760` files changed, `+626,336/-10,773`, `DELETED_IN_GIT=0`).

## 1. Closed Waves Synced & Privacy/TOS Boundaries Enforced

- **Waves Synced:**
  - `Caelis-v1` live HF (`ahrazzle/caelis-v1` @ `1698fe9cc0e8`) + `Foundation-0/continuum#42/#43` + `Foundation-0/ground0#25` (`SOP-25` `2.5M×` Continuum Inversion, `206/206 []` Pure-`Init` Lean `4.36.0`) + `nedo-caelis-precond-v1` (`aska-physical/optifab#30`, `Foundation-0/ground0#17`).
  - `aletheia-mcp` v2.1.0 (`expedition/plugins/aletheia-research/`, `ahrazzle/soko#83`) + Persistent `@kaizen-core` Cycles 1–4 (`transcripts/kaizen-core/`) + `coordinator_crystal.md` (`80` eqs) + `kaizen-core.md` (`52` eqs) + `PI_IDEAS_LEDGER.md` + `CONVERGENCE_WEAVES.md`.
  - `Class-E Batch-2` (`S129` `SURFACE_STABLE_SYMBOLIC_EVAPORATION` `Foundation-0/aletheia#151`, `S20d` `Foundation-0/aletheia#152`, `S142` `Foundation-0/cave-expedition#41`, `S131` `Moissanite-Labs/holosphere#25`, lossless `EXPERIMENTATION_QUEUE_ARCHIVE_DEC06.md` pruning WIP `166 -> 16 -> 13/25`), `pc-wsc-v2-cloud` (`Moissanite-Labs/pc-wsc#5`, `280/280 []` Lean), and `unified-schur-certifier-v1` (`math0#81`, `point-charges#33`, `siliquant#142`, `aletheia#150`, `spectral-inertia#3`, `loom#12`).
  - `GW/QHW` braids (`Moissanite-Labs/pc-wsc#6` `198/198 []`, `aska-physical/optifab#31` `225/225 []`, `Foundation-0/ground0#26` `7,312` hosted / `13,355` total Pure-`Init` Lean `4.36.0` thms).
  - `EXP-SGQ4-V1` Stage-0/1/1B 3-arm findings (`Single-GT SFT Entropy-Collapse Law`: `Pass@1` `30%->39%->39%`, `Zero-Shot` `32%->38%->40%`, `Pass@8` `58%->55%->53%`, `single-mode` `15.63%->50.51%->56.84%`, Stage-2 GRPO halted saving `$65`, `PROPOSAL_V2_BASE_RLVR.md`) & `Meta Wave-2 Phase-2b` aggregate ledgers ONLY (`24/24` shards `leanchecker --fresh RC=0`, `22/24` saved `8,345` files / `28,142` thms, `$31.905875 <= $33.50` cap).
- **Compiler Hardening (`publish/aletheia-corpus/tools/compile_aletheia_corpus.py`, `sha256:28f3c3d1af6c3d61a4c916cf5b726e04b55eda73b8c156b4863c65b316de3b6d`):**
  - Added `kaizen-core` (`9d563908-35e8-4f79-b359-9d29f81b1c0e`) to `CORE_AGENTS` (`26` agents).
  - Excluded **`staged_phase2b_w2/`** (`0700`/`0600` Meta `HOLD_PRIVATE_TOS`), quarantined `license:null`/`AGPL-3.0`/third-party clones (`portal_thomasse/{DenseCaseSNC.lean,dense_snc_readme.md,pr1_files.json}`, `portals_nedo_eriksson/{nedo/src,eriksson/{hypercube_two_parity,tp_436_test}}`, `portals_gw_qhw/{p537/repo,p538}`), binary PDFs (`NO_BINARY_PDF_PORTAL_PREFIXES`), Lean binaries (`.olean`, `.ilean`, `.trace`), active in-flight `sgq4_v2_live_h200_r4_*` pipes, and active WIP `studies/eriksson-nonvacuous-filter` (while un-excluding closed `studies/pc-wsc-v2-cloud`).
  - Extended Pass-107 privacy sanitization to `EXPERIMENTATION_QUEUE_ARCHIVE_DEC06.md` and `EPISTEMIC_WEB_INDEX.json` (filtering `portal:P360`, `portal:[REDACTED_EXCLUDED:peer_doc]`, `track-s263-*` nodes and `top_connections` references).

## 2. Deterministic Verification, Scrub & Hygiene Gates

- **`3x -I --self-test` (`-I -B`, `-I -O -B`, `-I -B -W error`):** Bit-exact `sha256:91cf20bbbedba64f68fa169b3496112a17ccdc78db5ef30a02f0475abeb611cc` (`PASS`).
- **`3x -I --verify-only` (`-I -B`, `-I -O -B`, `-I -B -W error`):** Bit-exact `sha256:6425e61808aeb0a3c79afcb8e9219d5d3756cf702bc0ee10af2fdee2dcd9073b` (`valid: true`, `16,932` files, `2,308,519,361` bytes, max `90,102,941` B `transcripts/coordinator/transcript_full.jsonl` `< 95 MiB`).
- **`sha256sum -c SHA256SUMS --quiet`:** **`RC=0`** (`16,931/16,931 OK`).
- **`SECRET_SCRUB_RECEIPT.json` (`sha256:47fed59924ada6374ba9648cb18359bd43e704aede77a4ad192e8fc8d9933520`):** **`live_secrets_remaining: 0`**, `total_redactions: 607,612` across `1,349` files (`unix_home_path: 591,530`, `private_org_ref: 15,882`, `bearer_token: 92`, `macos_users_path: 34`, `sk_api_key: 22`, `github_ghp: 16`, `private_key_block: 12`, `jwt_token: 9`, `env_secret: 8`, `authorization_header: 3`, `aws_access_key: 3`, `github_ghu: 1`).
- **Hygiene & Disjoint Merge Safety:** `WEIGHTS=0`, `ELF=0`, `SQLITE_DB=0`, `LAKE=0`, `PYC=0`, `OLEAN=0`, `SYMLINKS=0`, `DELETED_IN_GIT=0`, `OVER_95MIB=0`, `REAL_USER_HOME_HITS=0`, `META_RAW_TOS_HITS=0`; `git merge-tree --write-tree RC=0` vs `origin/main` (`25c8a654`), `PR #2` (`origin/outside/pulse-check-prereg` @ `425ab56f`, untouched, `20d2a883`), and `origin/claude/aletheia-corpus-recovery-ho8z20` (`34eeef39`).
- **Single-Path `aletheia audit-check --safety-scan`:** `PASS` on root (`README.md`, `SECRET_SCRUB_RECEIPT.json`, `CORPUS_MANIFEST.json`, `SHA256SUMS`, `tools/compile_aletheia_corpus.py`, `publish-branches-index/INDEX.json`), `19` compiled study/track/cartography targets, `6` plugin subdirectories (`tests/test_deterministic_guards.py` holds `2` benign `rm -rf` hook unit-test strings), and this receipt + `AUDIT_LOG.md` appended slice.
- **Root Artifact SHA-256 Digests (`publish/aletheia-corpus/`):**
  - `README.md`: `64bdc0a2dbc036fff3faa437fb3ee3e001490b37c316fd8956271ad656eee894`
  - `SECRET_SCRUB_RECEIPT.json`: `47fed59924ada6374ba9648cb18359bd43e704aede77a4ad192e8fc8d9933520`
  - `CORPUS_MANIFEST.json`: `75e65382d6a0240ce416700aa673f45a73c68651a3e51db43fcc286732184ff2`
  - `SHA256SUMS`: `9fa3c0f8ed5c41664720daa2a0def161c926aa6971cbade1d3e771e767b966dc`
  - `tools/compile_aletheia_corpus.py`: `28f3c3d1af6c3d61a4c916cf5b726e04b55eda73b8c156b4863c65b316de3b6d`
