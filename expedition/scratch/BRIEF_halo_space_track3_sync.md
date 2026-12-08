# Brief: `halo-space-track3-sync` (Sync Track #3 `opt-gemma` into Local Staged Space, X Drafts & Private `wc-showcase#4`)

- **Role:** Ephemeral Tier-B Technical Writer & Release Synchronizer (`gemini-4-neon-xhigh`, strict `H4` `0`-Claude, `$0` local CPU).
- **Mandatory Skill:** Read `$HOME/.agents/skills/apros/SKILL.md` (+ `references/source-examples.md`) BEFORE drafting/editing any prose (`SOP-24`).
- **T^0 Inputs (Read Directly — 0 Invention, 0 Numbers Outside Verified Receipts):**
  1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_HALO_TRACK3_OPT_DEC08.md` (`sha256:a703e63f2e39`) — Track #3 `opt-gemma`: `2.4602x` (`+146.02%`), `3,032.2 -> 7,459.9 rows/s` on `gemma4-26b-a4b-data-processing-cpu16` (16 pinned CPUs, `hf` backend, `repeats=3`, `cold_launches 1.018`, `whole_launch +13.72s`, CPU-s `307.36 -> 137.02s`, bit-exact `content_sha256` & `batch_digests_sha256`, `changed_kit_files=[]`, `~$0.86` Modal).
  2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_HALO_3SEED_EVAL_DEC08.md` (`sha256:52650d158771`) — Track #1 `ft-gemma` & `ft-meta` 3-seed verified numbers (`seeds 42/43/44`, real NVML, clean-checkout smokes, `$5.4945` Modal, `$0` WC).
  3. Existing staged files:
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/halo_hf_space_stage/README.md`
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/halo_hf_space_stage/index.html`
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HALO_X_POSTS_DRAFT.md`
- **Tasks:**
  1. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/halo_hf_space_stage/README.md` & `index.html` cleanly in `apros` voice to present **all 3 verified HALO tracks together**: Track #1 Fine-Tuning (`ft-gemma` & `ft-meta`, 3-seed) AND Track #3 Optimization (`opt-gemma`, 3-repeat `2.4602x` bit-exact data-processing). Preserve exact verified numbers, honest Law-4 scope (including `ft-gemma` small-n `p` & `ft-meta` exact `p=7.28e-12` / `6.10e-5`, and `opt-gemma` single-pass PyArrow + CoW fork `encode_batch_fast` + vectorized FIFO BFD). **DO NOT** run `deploy_space.sh` or publish anything publicly!
  2. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HALO_X_POSTS_DRAFT.md` so the primary launch post options cleanly highlight all 3 tracks (`ft-gemma`, `ft-meta`, `opt-gemma` `2.46x`) while strictly respecting `<=280` chars per post (verify exact Python `len()` for every post!). **DO NOT** post to X!
  3. Inspect **PRIVATE** `Foundation-0/wc-showcase` PR `#4` (`feat/halo-v3-dec08-sync`): first verify via `gh api repos/Foundation-0/wc-showcase --jq .private` that it is `true`! Update PR `#4` branch cleanly with the synced 3-track numbers (`ft-gemma`, `ft-meta`, `opt-gemma`) & updated `apros` PR description. **NEVER** touch `wc-showcase#1` (`qualia-extract`), **NEVER** touch public `ahrazzle/halo`, **NEVER** flip any repo public!
- **Verification Gates:**
  - Exact Python check: `0` `[PENDING_3SEED_RERUN]` or TBD placeholders, `0` internal IDs (`Track S*`/`EXP-Q*`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#73xx`), `0` `/home/<user>` paths, `0` secrets, exact char counts `<=280` for every X post, valid HTML structure check on `index.html`.
  - Run `aletheia audit-check --safety-scan --include-host-hygiene` on all edited staged & `wc-showcase` files (`0` findings, `PYCACHE=0`).
  - Run Halo voice scan (`scan.py`) if present in `[REDACTED_SECRET:unix_home_path]/Projects/halo-private` (`0` tells).
- **Deliverable:** Write `<=25L` `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_HALO_SPACE_TRACK3_SYNC_DEC08.md` (updated SHA-256s, exact X post char counts, `wc-showcase#4` commit SHA & `private: true` proof, audit receipts), then post `<=8L/<=1500B` `@coordinator [done]` with path + SHA-256 and immediately call `swarm_wait` (0 `tool_calls=[]`).
