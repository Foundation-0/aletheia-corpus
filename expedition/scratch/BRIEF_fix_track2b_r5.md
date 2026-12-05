# Track 2B `.slqw v5` R5 Surgical Fix — Close the FINAL `1 P1` (`SQNR Floor + Conditional Card`) + `9 P2`s

You are an Aletheia engineer (`$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`).
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_TRACK2B_V5_R4_DEC05.md` FIRST (bounded slices) — `vibe` already cleared `0|0|0`, and `hermes` caught ONLY **`1 P1` (`0 P0`)**!

## Exact Surgical Fixes (Close `1/1 P1` + `9/9 P2` cleanly)
1. **`P1-1` (Strict SQNR Floor + Conditional Model Card Scope in BOTH `v5_hf_packer.py` & `converged_v2_packer.py`):**
   - **Enforce fail-closed finite positive SQNR floor in Stage-2 verify (`v5_hf_packer.py` & `converged_v2_packer.py`):**
     - Require `math.isfinite(min_sqnr_db)` and `math.isfinite(mean_sqnr_db)` AND `num_checked_tensors > 0` AND `min_sqnr_db >= min_sqnr_floor_db` (exact calibrated positive floor per quant mode — e.g. `>= 10.0 dB` for 2–4 bit / `>= 6.0 dB` for ultra-low `1.56 bpw` `D4*`, never `<= 0` or `-0.4683`!) AND `mean_sqnr_db >= mean_sqnr_floor_db` BEFORE allowing `PASS`, promoting `target_repo`, or deleting `staging_repo`!
     - If ANY check fails (`min_sqnr_db < floor` or NaN/inf or empty), return `FAIL`, DO NOT promote `target_repo`, and PRESERVE `staging_repo` intact!
   - **Conditional `render_hf_model_card` text (`apros`-compliant, `0` internal IDs):**
     - Only state Stage-2 manifest/SQNR verification when Stage-2 actually executed & passed for that model! For Stage-1-only models (the `9/10` models without a Stage-2 job), accurately state Stage-1 packing & packer-side dequant SQNR/SHA-256 verification (`Stage-2 standalone verify: NOT_RUN` — never claim a Stage-2 verification that did not run!).
   - **R5 Regression Test:** Add deterministic R5 negative-control test injecting `min_sqnr_db = -0.4683` (and `NaN`, and `0` tensors) proving Stage-2 returns `FAIL`, `target_repo` is NOT promoted, and `staging_repo` is PRESERVED! Also assert `render_hf_model_card` differs cleanly for Stage-1-only vs Stage-1+Stage-2 models!
2. **Close ALL `9 P2`s from `AUDIT_TRACK2B_V5_R4_DEC05.md`** cleanly so the next delta audit is an instant clean `CLEAR_FOR_LIVE_SPEND (0|0|0)`!

## Isolation & Verification Gates (MUST ALL PASS, `$0` Spend)
- Work on `Moissanite-Labs/sili-vertical` branch **`feat/track2b-v5-adapters`** ONLY via an isolated temp worktree `/tmp/wt_track2b_r5` (REMOVE before exit so `WT_GONE=1`; NEVER touch `main @ d092a47b`!).
- Sync updated runner/packer files cleanly to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track2b_v2/`.
- Run ALL `$0` gates: `ASan+UBSan`, `sass-audit` (`26/26 <= 48`, `LDL/STL=0`), `3x -I -B` (including new `-0.4683 dB` fail-closed R5 test!), `4/4` dry-run `38/38 RC=0`, `audit-check --safety-scan --include-host-hygiene` PASS (`0` weights/ELF/pycache/leaks).
- Push `feat/track2b-v5-adapters` (standalone `git -C ... push`), verify `WT_GONE=1`, write receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/TRACK2B_R5_FIX_RECEIPT.md` with exact commit SHA & file SHA-256s.
- Post `<=8L / <=1,500 B` `[done]` message via `post_message` and immediately call `swarm_wait`. Zero `tool_calls=[]`!
