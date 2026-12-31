# Wave-4 Canon Sync + `ahrazzle/vibe-swarm#2` Round 7 Update + SOP-8 `aletheia-corpus` Sync

Execute all three steps cleanly in order inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition`:

## Authoritative Receipts to Read First (for exact SHAs, URLs, & verified numbers)
1. Shipped PR receipts (read exact URLs, commit SHAs, stdout SHAs):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_BUTSON_NONABELIAN_PR_RECEIPT.md` (`Foundation-0/math0#562`)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_PHYSICS0_50_PR_RECEIPT.md` (`Foundation-0/physics0#50`)
   - Also check the tail of `cartography/UPSTREAM_PR_QUEUE.md` and `verification/AUDIT_LOG.md` to see which of `math0#559`, `#560`, `#561` still need logging (append only what is not yet logged!).
2. Frontier breakthrough & referee receipts:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/ASTRA118_WITT_CARRY_15_28_RECEIPT.md` + `AUDIT_QWEN123_WITT_CARRY_16_28_VERDICT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/ASTRA119_WITT_UPPER_AND_FMM_BRIDGE_RECEIPT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_kdv_shtuka_oame/ASTRA117_ULAM_SHTUKA_KDV_RECEIPT.md` + `AUDIT_QWEN121_ULAM_SHTUKA_KDV_VERDICT.md` + `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FROBENIUS_KDV_CUSP_PKG_RECEIPT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_kdv_shtuka_oame/AUDIT_QWEN120_GLAZER_CUBIC_VERDICT.md` + `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/F3_COXETER_MARK_NINE_NODE_PKG_RECEIPT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS122_PV_KK_DESITTER_R1_VERDICT.md` + `FIX_PV_KK_DESITTER_R1_RECEIPT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_fmm_budnitz/FMM_BUDNITZ_HARVEST_RECEIPT.md`
3. Mandatory external writing skill (`apros` — READ BEFORE drafting the `ahrazzle/vibe-swarm#2` comment!):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate: `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>`
4. Prior corpus sync pattern:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/CORPUS_SYNC_DEC31_W2_RECEIPT.md`

## Step 1: Append-Only Canon Ledger Sync (Internal Ledgers in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`)
- Read the last 25 lines of each file BEFORE appending so formatting matches seamlessly. NEVER delete or overwrite prior entries!
- **1a. `verification/AUDIT_LOG.md`:** Append one clean Wave-4 Dec-31 block recording:
  - Shipped PRs `Foundation-0/math0#562` (`910e27fe824d`, stdout `12a984599d50`) & `Foundation-0/physics0#50` (`b3ee18e209cc`, stdout `d4936c5a9f43`, `AUDIT-OPUS122` pure `claude-opus-5-6` `P0:0 | P1:3 | P2:15` -> all closed by `mistral-5-0-flash` `cdcafe3d84a7`), plus any of `math0#559..#561` missing from the log.
  - Cross-family verified pure-math breakthroughs: `ASTRA-118` + `QWEN-123` (`P0:0`, Binary `[16,28]`, Ternary `[12,32]`, two-4D-mode all-length vanishing, order-5 min `36`, ternary diagonal min `32`), `ASTRA-119` (3-mode verified `ed4dc5034f1a`: Ternary `[13,32]`, repaired $C_7$ min `28`, universal `<2,2,2>` all-rank mod-4 liftability, AlphaTensor `<4,4,4>` rank-47 & `<5,5,5>` rank-96 dual mod-4 obstructions), `ASTRA-117` + `QWEN-121` (`CONFIRMED_SOUND P0:0 P1:0`) + `SOL-45` (`ad3138a462db`), `ASTRA-112` + `QWEN-120` (`CONFIRMED_SOUND P0:0 P1:0`) + `SOL-44` (`6d388c3df080`), and `FMM/Budnitz` portal harvest (`02dfe670a366`).
- **1b. `cartography/UPSTREAM_PR_QUEUE.md`:** Append rows for `Foundation-0/math0#562` and `Foundation-0/physics0#50` (and any of `math0#559..#561` not yet listed), plus mark queued next-up org PRs (`math0#563..#566`) and keep all 3rd-party PRs (`elliotglazer/*`, `dronperminov/*`, `heht24-cyber/*`, `lianglongwu01/*`) explicitly gated on PI sign-off (`SOP-23`).
- **1c. `cartography/PI_IDEAS_LEDGER.md`:** Append brief timestamped status updates under `LPI-445` (`ahrazzle/vibe-swarm#2` Round 7), `LPI-449` (`ASTRA-117` + `QWEN-121` + `SOL-45`), `LPI-450` (`QWEN-120` + `SOL-44`), and `LPI-451` (`physics0#50` shipped!).

## Step 2: Post Round 7 Update to `https://github.com/ahrazzle/vibe-swarm/issues/2` (`LPI-445`)
- Fetch the latest comment on `ahrazzle/vibe-swarm#2` (`gh issue view 2 -R ahrazzle/vibe-swarm --comments | tail -n 45`) to match tone and avoid duplication.
- Draft a clean public Round 7 progress comment in `/dev/shm/vibe_swarm_r7_$$.md` strictly following `apros` (`SKILL.md`):
  - ZERO internal IDs (`ASTRA-`, `SOL-`, `OPUS`, `QWEN`, `LPI-`, `SOP-`, `EXP-`, `AUDIT-`, `VIBE-`, `P0`/`P1`/`P2` internal jargon? Actually saying "zero critical findings" or plain English is cleaner!), ZERO `/home/` host paths, ZERO em/en dashes, concise Raz voice!
  - Report the newly shipped public PRs (`Foundation-0/math0#562` non-abelian Butson group cores; `Foundation-0/physics0#50` polarizable vacuum & 6D KK de Sitter exact audit — bringing the wave to 35 public deliverables), the newly sealed/verified pure-math studies in audit (`signed_f3_coxeter_mark_connecting_rank_and_nine_node_grid`, `frobenius_chain_ring_defect_moving_legs_and_kdv_cusp_kernel`, `binary_and_ternary_witt_carry_thresholds`), and the active frontier discoveries (binary `[16, 28]` & ternary `[13, 32]` Witt carry thresholds, universal `<2,2,2>` mod-4 liftability vs explicit dual mod-4 obstructions for AlphaTensor `<4,4,4>` rank-47 and `<5,5,5>` rank-96).
  - Include a brief honest evaluation of the Mistral 5 Flash / Nano worker division: where `mistral-5-0-flash` excelled (closing all 18 referee findings on `physics0#50` and finishing 12 polishes on `math0#562`, including live grandchild process-group timeout reaping and zero-lookup independent derivations) and where `mistral-5-0-nano` excelled (fast isolated `/dev/shm` clone shipping in `70s–148s` with 100% staged+live `apros` compliance, and rapid multi-repo/PDF portal harvesting).
- Gate staged comment: `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/vibe_swarm_r7_$$.md` -> MUST pass `0 failures, 0 warnings`!
- Post via `gh issue comment 2 -R ahrazzle/vibe-swarm --body-file /dev/shm/vibe_swarm_r7_$$.md`.
- Fetch back the live comment via `gh api repos/ahrazzle/vibe-swarm/issues/2/comments --jq '.[-1].body' > /dev/shm/vibe_swarm_r7_live_$$.md` and run `verify_apros_gate.py --dupes --strict` on the live comment -> MUST pass `0 failures, 0 warnings`! Delete `/dev/shm/vibe_swarm_r7_*.md` after verification.

## Step 3: SOP-8 `Foundation-0/aletheia-corpus` Secret-Scrubbed Sync
- Follow the exact verified SOP-8 workflow from `CORPUS_SYNC_DEC31_W2_RECEIPT.md`:
  1. Run `TMPDIR=/dev/shm PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/compile_aletheia_corpus.py`
  2. Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` (or wherever the compiler outputs — verify the repo path from the compiler stdout!):
     - Run 3-mode `--verify-only`:
       - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/compile_aletheia_corpus.py --verify-only`
       - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/compile_aletheia_corpus.py --verify-only`
       - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/compile_aletheia_corpus.py --verify-only`
     - Verify `sha256sum -c SHA256SUMS` exits 0 (`0` failures), `SECRET_SCRUB_RECEIPT.json` has `live_secrets_remaining == 0` & `passed == true`, and `PYCACHE == 0`.
     - Commit & push to `origin/corpus/sync-2026-12-24-clean` (confirm clean status, 0 conflicts, 0 new secrets).

## Receipt
Write a concise `<=24`-line receipt at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/WAVE4_CANON_R7_CORPUS_RECEIPT.md`
summarizing:
- Ledger line deltas & new SHA-256 prefixes for `AUDIT_LOG.md`, `UPSTREAM_PR_QUEUE.md`, `PI_IDEAS_LEDGER.md`
- `ahrazzle/vibe-swarm#2` Round 7 comment URL + staged & live `apros 0/0` confirmation
- `aletheia-corpus` commit SHA, push status, 3-mode `--verify-only` PASS, `sha256sum -c SHA256SUMS` count (`0` failures), `live_secrets_remaining=0`, `PYCACHE=0`.
