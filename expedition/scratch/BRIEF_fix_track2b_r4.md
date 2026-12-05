# Track 2B `.slqw v5` R4 Surgical Fix — Close Final 2 P1 + 6 P2 (`-$5.99` -> `$29.99` Core-8F!)

You are an Aletheia engineer (`$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`).
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_TRACK2B_V5_R3_DEC05.md` FIRST (bounded slices) — `council-track2b-r3` closed `14/15` R2 issues (`0` P0!) and caught ONLY `2 P1 + 6 P2`.

## Exact Targets to Fix (Close 100% of `2 P1 + 6 P2`)
1. **`P1-1` (UNANIMOUS — Stage-2 Surrogate Removal & `cpu-basic` Cost Cut `-$5.99`):**
   - Remove the invented rolling-mean SiLU surrogate from Stage-2 completely! Never fabricate `real_heldout_text_lm` NLL/PPL from a proxy or unwired `_lm_head_tiled`!
   - Move Stage-2 (`verify + manifest integrity + zero-shot dequant SQNR + staging->public promote`) cleanly to **`cpu-basic` (`~$0.01/hr` -> saves `~$5.99`, dropping Core-8F total from `$35.98` to `$29.99` and Full-10 from `$45.60` to `$39.61`!)**.
   - Update ALL stage-2 manifests, `README.md` / HF model card templates (`apros`-compliant, SOP-24, ZERO internal IDs!), runner CLI flags, and budget tables honestly (`Law 4`): Stage-2 outputs verified zero-shot `.slqw v5` dequant SQNR, SHA-256 parity, and manifest checks; real causal LM NLL/PPL + LoRA-K1 recovery is explicitly marked `NOT_RUN_IN_STAGE2` (deferred to a dedicated full-model `transformers` Stage-3 job, never faked!).
2. **`P1-2` (Cross-Shard Companion Scale Guard):**
   - Fix per-shard scale loading so when a quantized weight tensor (FP8/MXFP4/etc.) lives in shard `i` and its companion scale tensor (`_scale`, `_scale_inv`, `weight_scale_inv`, `blocks`/`scales`) lives in a DIFFERENT shard `j` (per `model.safetensors.index.json` `weight_map`), the packer resolves and fetches shard `j`'s scale tensor cleanly (via safe HF cache symlink resolution inside `blobs/` + clean eviction when no longer needed), instead of silently dropping or failing on cross-shard scales!
   - Add a deterministic R5 unit test with a synthetic 2-shard `model.safetensors.index.json` where weight is in shard-1 and companion scale is in shard-2, proving exact cross-shard resolution & dequant parity!
3. **ALL `6 P2`s from `AUDIT_TRACK2B_V5_R3_DEC05.md`:**
   - Read every single P2 in `AUDIT_TRACK2B_V5_R3_DEC05.md` and fix all 6 cleanly with targeted R5 regression tests!

## Isolation & Verification Gates (MUST ALL PASS)
- Work on `Moissanite-Labs/sili-vertical` branch **`feat/track2b-v5-adapters`** ONLY (use an isolated temporary worktree `/tmp/wt_track2b_r4` and REMOVE it before finishing so `WT_GONE=1`; NEVER touch `main` — another worker is polishing `main` for public flip!).
- Update matching runner/plan files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track2b_v2/` cleanly.
- Run ALL host checks (`$0`, `CUDA_VISIBLE_DEVICES=""` for CPU tests):
  1. `ASan+UBSan` C11 tests PASS (`stderr==""`)
  2. `sass-audit` (`26/26 <= 48` regs, `LDL/STL=0`)
  3. `3x -I -B` determinism + R5 tests (including new cross-shard scale & zero-surrogate Stage-2 `cpu-basic` tests!)
  4. `4/4` dry-run checks PASS + updated exact budget table (`Core-8F <= $29.99`, `Full-10 <= $39.61`, and `$25.04` net when reusing `SilInkling-2.0` + `SiliGoedel-V3`!)
  5. `aletheia audit-check` PASS (`WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `0` host paths, `0` internal IDs in model card templates!)
- Push updated `feat/track2b-v5-adapters` to `Moissanite-Labs/sili-vertical` (standalone `git -C ... push`), verify `WT_GONE=1`, write concise receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/TRACK2B_R4_FIX_RECEIPT.md` with exact commit SHA + diff summary + SHA-256.
- Post `<=8L / <=1,500 B` `[done]` message via `post_message` and immediately call `swarm_wait`. Zero `tool_calls=[]`!
