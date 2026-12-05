# Track 2B `.slqw v5` R6 Surgical Fix — Close FINAL `1 P1` (`codec_histogram` Coverage + Strided `>4M` Slice) + `4 P2`s

You are an Aletheia engineer (`$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`).
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_TRACK2B_V5_R5_DEC05.md` FIRST (bounded slice) — `vibe` cleared `0|0|0`, and ONLY `1 P1 + 4 P2` remain!

## Exact Surgical Fixes (`feat/track2b-v5-adapters` ONLY — NEVER touch `main @ d092a47b`!)
1. **`P1-1` (`codec_histogram` Full-Codec SQNR Coverage in BOTH `v5_hf_packer.py` & `converged_v2_packer.py`):**
   - **Never skip `>4M`-element tensors (like `Qwen4` `MXFP8_G32` `embed_tokens`/`lm_head`):** For tensors with `numel > 4_000_000`, evaluate SQNR on deterministic strided/sampled rows (e.g., first/middle/last row slices totaling `<= 1M` elements, using exact stdlib `os.pread` / safetensors slice!) so `cpu-basic` stays low-RAM AND EVERY codec in `codec_histogram` (including `MXFP8_G32`!) is genuinely SQNR-verified!
   - **Multi-shard remote selection:** Instead of restricting remote Stage-2 verification to a single `chosen_sf` shard, select the minimal set of safetensors shards from `weight_map` needed to cover EVERY active codec present in `codec_histogram` (fetching & evicting one shard at a time to keep disk bounded!).
   - **Fail-closed `codec_histogram` gate in `evaluate_stage2_sqnr_gate`:** Require EVERY non-zero codec listed in `codec_histogram` to appear in checked SQNR results AND pass its codec floor (`D4*=6`, `D4=8`, `E8=14`, `MXFP8=20`, `FP32=60 dB`). Missing codec OR corrupt `MXFP8_G32` `embed_tokens` MUST return `FAIL`, write FAIL receipt, block `target_repo` promotion, and preserve `staging_repo`!
   - **R5 Regression Test:** Add deterministic test with a `>4M`-element corrupt `MXFP8_G32` tensor in shard-B + clean `D4` tensor in shard-A proving Stage-2 catches the corrupt `MXFP8_G32` tensor (`FAIL`, `staging_repo` preserved, `target_repo` NOT promoted!), AND a missing-codec negative control!
2. **`P2-1..4` (ALL 4 P2s Closed):**
   - `P2-1`: Write FAIL receipt cleanly on `--skip-upstream-sqnr` rejection.
   - `P2-2`: Harden `parse_hf_jobs_ps_active_ids` fail-closed on `r_name=None` & string `status` shapes.
   - `P2-3`: Require Stage-1 receipt cleanly (not optional silent skip).
   - `P2-4`: Sync `cost_summary` exact numbers across manifests/plan/receipts (`5997/200`, `3961/100`, reuse `5007/200`).
3. **Isolation & `$0` Gates:**
   - Isolated temp worktree `/tmp/wt_track2b_r6` (REMOVE before exit so `WT_GONE=1`; NEVER touch `main`!).
   - Sync updated files cleanly to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track2b_v2/`.
   - Run `ASan+UBSan`, `sass-audit` (`26/26 <= 48`, `LDL/STL=0`), `3x -I -B` (both `sili-vertical` & `track2b_v2`), `4/4` dry-run `38/38 RC=0`, `audit-check --safety-scan --include-host-hygiene` PASS.
   - Push `feat/track2b-v5-adapters` (standalone `git -C ... push`), verify `WT_GONE=1`, write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/TRACK2B_R6_FIX_RECEIPT.md` with exact commit SHA & file SHA-256s.
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` and immediately call `swarm_wait`. Zero `tool_calls=[]`!
