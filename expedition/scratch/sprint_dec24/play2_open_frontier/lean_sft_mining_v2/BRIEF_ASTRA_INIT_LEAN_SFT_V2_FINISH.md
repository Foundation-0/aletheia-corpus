# Resume & Finish `init-lean-437-sft-v2` (Reuse Completed `build.json` / `axioms.json` Census)

## Context
Your prior pass (`task-99792`) completed the ENTIRE 13-study census (`deliverable/receipts/build.json` and `deliverable/receipts/axioms.json`) and built the `.olean` caches in `[REDACTED_SECRET:unix_home_path]/lean437v2.XlfvoRvb`:
- **7 INCLUDED studies (100% `Init`-only Lean 4.37.1, ZERO `Classical.choice`, `leanchecker --fresh` RC=0, live Apache-2.0 `Foundation-0/math0` PRs `#438`–`#445`):**
  - **`train` (3 studies):** `Eim1Cert`, `FmmRigidity`, `A380592Congruence`
  - **`validation` (2 studies):** `QldpcKunneth`, `TcoreRank` (using `TcoreRank` since `DiscreteGeometryConvexity` was excluded by the choice check, per the original split policy!)
  - **`test` (2 studies):** `LubellRigidity` (exact `v1` test study!) + `CycleWilf`
- **6 EXCLUDED studies (cleanly recorded with `reason` + `witness` in `build.json` for `Classical.choice`):** `SimplicialTopology`, `OrderLatticeCombinatorics`, `FiniteGroupsSylow`, `ExtremalRamsey`, `FiniteFieldsCyclotomy`, `DiscreteGeometryConvexity`.

**DO NOT rebuild or re-audit the 6 excluded libraries!** Reuse the already-computed `deliverable/receipts/{build.json,axioms.json}` and the compiled workspace `[REDACTED_SECRET:unix_home_path]/lean437v2.XlfvoRvb` (cleanly deleting `[REDACTED_SECRET:unix_home_path]/lean437v2.XlfvoRvb` AFTER staging and verification finish!).

## Remaining Steps to Complete Now
1. **Mine & Verify All 7 Included Studies** (`full_proof`, `proof_continuation`, `hinted_proof`, `intermediate_lemma`, `proof_repair`) into `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/`:
   - Enforce K-1 (all 5 task types in train/val/test), K-2 (100% byte-exact source restoration, 0 forbidden axioms, 0 cross-split theorem IDs, 0 cross-split study overlap), and K-3 (100% repair mutations fail in `Probe.lean`, 100% restored modules compile, AND independent whole-file `lean` CLI replay trials spanning EVERY split AND EVERY included study verify both positive compilation and negative mutation rejection + diagnostics!).
   - Wrap EVERY Lean / `Probe.lean` / `lake` command in:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --wait-seconds 600 -- <cmd>`
   - Tag every row cleanly with `study`, `domain`, `split`, `lean_version` (`v4.37.1`), `axioms`, `source_sha256`, and `in_v1` (bool).
2. **Stage Complete HF Package at `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/` (DO NOT upload to HF!):**
   - `data/{train,validation,test}.parquet` (verified with `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, `pyarrow.parquet.read_table` exact row counts, 0 nulls in required columns).
   - `sources/` (clean `.lean`, `lakefile`, `lean-toolchain` for all 7 included studies — ZERO `.lake/`).
   - `LICENSE` (Apache-2.0), `NOTICE_UPSTREAM_LICENSE.txt`, `verification_receipt.json` (recording ALL 7 included studies with `math0` PR/commit SHAs AND the 6 excluded `Classical.choice` libraries with exact witnesses — zero host paths!).
   - `README.md` with proper HF YAML front-matter (`dataset_info`, `configs`, `license: apache-2.0`, `tags`, `task_categories`), comparison table vs `ahrazzle/init-lean-437-sft-v1`, written in Raz's voice per `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, passing `verify_apros_gate.py --dupes --strict README.md` -> `0/0`, ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO em dashes, ZERO internal IDs (`Track S*`, `LPI-*`, `SOP-*`, `EXP-Q*`, `KG-*`, `CS-*`, `AUDIT-*`, `#45xx`).
   - `SHA256SUMS` covering every file in `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/` (excluding `SHA256SUMS` itself) with `sha256sum -c SHA256SUMS` 100% OK.
3. **Verify Miner Deliverable & Clean Up:**
   - Run miner test suite in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining_v2/deliverable/` in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) -> RC=0.
   - Ensure ZERO `.lake/`, `__pycache__/`, `*.pyc`, or `.parquet`/`.jsonl` blobs inside `deliverable/`, pass `verify_apros_gate.py --dupes --strict deliverable/RUN.md` -> `0/0`, seal `deliverable/SHA256SUMS` (`sha256sum -c` 100% OK), and delete `[REDACTED_SECRET:unix_home_path]/lean437v2.XlfvoRvb` cleanly (`rm -rf [REDACTED_SECRET:unix_home_path]/lean437v2.XlfvoRvb`).
4. **Write Report:**
   - Write concise summary (<= 75 lines, `apros --dupes --strict` `0/0`) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining_v2/ASTRA_INIT_LEAN_SFT_V2_REPORT.md`
     with K-1..K-4 table, 13-candidate census (7 included + 6 excluded with exact choice witnesses), split & task counts, comparison vs `v1`, staged `SHA256SUMS` digest, and R4/`apros` receipts.
