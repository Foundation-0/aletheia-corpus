# Kaizen Delta 41 Ephemeral Audit Report

- **Window:** `2026-12-26T20:23:31Z` -> `2026-12-26T21:03:51Z` (`cartography/kaizen_delta_manifest.json`)
- **Counts:** `77` net files (`80` raw, `3` noise filtered, `new_files_truncated=false`), `39` board msgs (`#8642..#8680` in manifest; `#8681..#8684` live), `1` commit (`aletheia-corpus` `3dc85f41f`, already pushed to `origin/corpus/sync-2026-12-24-clean`), `0` new inbox, `6` updated PRs (`387` open).

## Verified Health, Seals & Hygiene (All Green)
- **`epistemic_health_check.py` (`RC=0`):** `HEALTHY (alerts=0, warns=1)`, **`K-07..K-15 PASS`** (`K-11b 51/51`, `K-15 unpeeled=0/peeled=40`), `K-16 WARN` (`open_pi=40, stale=29, portals_72h=17, closed_72h=1`).
- **`crystal_formula_check.py` (`RC=0`):** `4/4 PASS` (pre-patch `coordinator_crystal.md` `32,647 B`, `477` formulas, `9be801f93011`).
- **`9/9` `SHA256SUMS` manifests `RC=0` (`OK`):** `v5_1_gqa_union` (`6/6`), `v5_gqa_union` (`6/6`, sealing `GPU_BENCH_RESULTS_V5.json`), `stage3_v3_1` (`16/16`), `gpu_run_r9` (`3/3`), `portals_hkv_libdense_colonytech` (`2/2`), `frontier_braid` (`3/3`), `portal_polloxddd` (`2/2`), `cross_silicon_lut_bridge` (`2/2`), `wave5_r1` (`15/15`).
- **Hygiene:** `0` bare `/home/` leaks across new `.py`/`REPLY_*.md`/`PR_*BODY.md`/`COMMENT_*.md`; `0` `__pycache__`/`.pyc` in all 6 new `sprint_dec24/` dirs; `BLINDED_V5_R1_PASS_REPORT.md` fixed verbatim (`ffc8d6c6a456`). Legacy `publish/aletheia-s168-velocity-engine`: `18` dirty, `2` ahead (unchanged).

## Findings Ranked by Value

1. **[P0 / Live RTX 3080 Breakthrough — Ready to Seal & Ship `#8682`] `WD-CSD v5.1` verified `42/42` arms, `0` viol, `8.51x @ 128K`**
   - Evidence: `scratch/sprint_dec24/wd_csd_triton_decode/v5_1_gqa_union/GPU_BENCH_RESULTS_V5_1.json` (`c664c66c47d2`, `0600` mode, `42` arms, `viol_sum=0`, `bad_graph=0`, `bad_nvml=0` `99.5-100.0 Hz`, `bw_roofline_healthy=True` `42/42`, `teardown_allocated_bytes=0`, `exit_vram_mib=1.0625`):
     - `128K` Flash `1517.8 us` (`353.7 GB/s`) | `modeB int8k_int4v` **`178.4 us` (`8.51x`, `98.3%` pruned, `89.7 W`)** | `modeA int8k_int4v` **`525.2 us` (`2.89x`, `88.1%`)** | `modeA bf16` `866.8 us` (`338.3 GB/s`).
     - `65K` `modeB int8k_int4v` `124.5 us` (`6.20x`); `32K` `76.1 us` (`5.25x`); `16K` `56.7 us` (`3.69x`); `8K` `42.8 us` (`3.16x`).
     - `Dory L5 8K` (`G=3`): Flash `123.8 us` | `modeB int8k_int4v` **`75.8 us` (`1.63x`, `65.1%`)**, `modeA` `76.1 us` (`1.63x`).
   - Next action: `@convergence-weaver` finishes `#8682` sealing `GPU_BENCH_RESULTS_V5_1.json` (consider `chmod 0644` inside PR staging) + PR branch `feat/wd-csd-v5-1-gqa-union`.

2. **[P1 / Measurement Bug — `(a)` Process & Code] `WD-CSD v5.1` stage timings include eager Python launch gaps**
   - Evidence: `bench_wd_csd_v5_1_gpu.py:634-642` records `st_scr/st_cmp/st_gth/st_red` inside eager `bound.run(stage_events=ev_box)`, NOT inside CUDA Graph. Consequently stage sums exceed graphed `median_us`: `128K-B` `108.5+13.3+72.7+10.2 = 204.7 us > 178.4 us`; `Dory L5` `31.7+20.5+78.8+8.2 = 139.2 us > 75.8 us`; `8K/16K` `compact_us = 20.5-25.6 us` vs `32K` `5.2 us` (jitter, not `_compact_pack` threshold `wd_csd_v5_1_triton.py:415-416`).
   - Next action: Capture CUDA events inside a dedicated graph replay (or label stage columns eager-inclusive in `V5_1_FINDINGS.md` / `PR_BODY.md`) so `screen` / `compact` optimization targets stay honest.

3. **[P1 / Active GPU Run + Receipt Hygiene] `Stage-3 v3.1` live (`task-89649`) & `R1 -> R2` verdict-line lesson**
   - Evidence: `stage3_v3_1/gpu_run_r2/stage3_v3_1_gpu_results.json` (`run_id=stage3-v31-20261226T210241Z-255309-26263`, `PENDING_POST_EXIT_VRAM`, `seeds: {}`, active). Pre-GPU `BLINDED_STAGE3_V3_1_R1_REPORT.md:75` printed `## VERDICT: PASS_WITH_MINOR_NOTES` (plus `G4=SKIP`), requiring `R2` (`BLINDED_STAGE3_V3_1_R2_PASS_REPORT.md:105`, exact `VERDICT: PASS`, `0` blockers).
   - Next action: Monitor `task-89649` to exit; enforce exact `^VERDICT: PASS$` contract in `BRIEF_BLINDED_AUDIT_*.md` templates.

4. **[P1 / Verified Convergence — `(b)`] Exact-Q Bounds Converge Across `HKV`, `ANE Q15.16`, & `WD-CSD v5.1/v6`**
   - Bare form A (dual intersection): `U_braid = min(q^T mu + r||q||_2, q^T m + |q|^T h)` (`SOP27_WHY_PEEL_HKV_LIBDENSE_COLONYTECH.md:13-14`) preserves `0` viol while uniting `WD-CSD` isotropic (`1.407x`) + `DC-Box` anisotropic (`3.24x`) -> real `Dory L5` `-9.9%/-19.1%` slack (`0.3102`, `#8683` `v6` active).
   - Bare form B (order-independent `L1`/single-term ceiling + outlier peel): `CROSS_SILICON_LUT_SPEC.md:7` `S_l1 = A_max*||w_hat||_1 + K*2^-17 < 32768` + `FRONTIER_BRAID_FINDINGS.md:19` `exact-16` 2-term spike peel drops `Dory L6.down_proj` `38,448.5 -> 5,765.7` (`6.67x`). Transfer check: add 2-spike peel flag to `verify_cross_silicon_lut.py` (check `alpha_r` no longer shrinks bulk).

5. **[P1 / Unshipped & Ledger Sync Gaps — `(c)/(d)`]**
   - `0` hits in `PI/EX/UP/AU` for: `GPU_BENCH_RESULTS_V5_1`, `BLINDED_V5_1`, `BLINDED_STAGE3_V3_1`, `FRONTIER_BRAID`, `kernels#53` (`0a933f7194e9`), `kernels#51@d97657e9e0da`; `Portal 817` (`PolloXDDD`) is in `CW`/`FP` (+ `AU` `POLLOXDDD`) but `0` in `PI/EX/UP`. Wait until `#8681`/`#8682` finish so `@sleep-paper` syncs in one pass.
   - Number drift: `PRQ-HKV-01` RNE failure count is `1,030/2,000` in `PI_IDEAS_LEDGER.md:4902` (`EXCAVATION_FINDINGS.md`) vs `999/2,000` in `FRONTIER_BRAID_FINDINGS.md:4` (different sampling sets; cite dataset/seed alongside fraction).
   - `D40` inaccuracy in `coordinator_crystal.md:224`: cited `2xV/Q,Mu` for `v5`, refuted by PTX (`SOP27_WHY_PEEL_WD_CSD_V5.md:19`); patched in this pass.

6. **[P2 / Process Duplication — `(a)`] `4` OpenCode JSONL Extractors Created Today (`17` total `scratch/extract_*.py`)**
   - Evidence: `extract_stage3_r9_pass.py`, `extract_v5_r1_verdict.py` (old `[:160]` bug), `extract_stage3_v3_1_r1.py` (hardcoded paths), `extract_opencode_report.py` (clean CLI `log_p out_p`).
   - Next action: Retire/consolidate onto `extract_opencode_report.py` inside a reusable script path (and note `bench_wd_csd_v5_1_gpu.py:9-13` docstring mentions `$HOME/.venvs/aletheia-gpu`, benign; `finalizer.py:302` narrow lockfile unlink `except OSError: pass`, benign).

## Crystal & Changelog Actions Executed (Per `#8684`)
- Updated `cartography/crystals/coordinator_crystal.md` (`D40` root cause fixed + `D41` verbatim formulae added, `<= 32,768 B`, `crystal_formula_check.py RC=0`).
- Appended `kaizen-delta-41` to `cartography/KAIZEN_CHANGELOG.md`.
- Left `PI_IDEAS_LEDGER.md` untouched to avoid racing active `#8681`/`#8682`; queue single `@sleep-paper` sync after both return.
