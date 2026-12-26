# Kaizen Delta 40 Ephemeral Audit Report

- **Window:** `2026-12-26T19:20:23Z` -> `2026-12-26T20:23:31Z` (`cartography/kaizen_delta_manifest.json`)
- **Counts:** `62` net files (`66` raw, `4` noise filtered, `new_files_truncated=false`), `18` board msgs (`#8624..#8641` in manifest; `#8642` brief), `0` new commits, `0` new inbox, `7` updated PRs (`385` open).

## Verified Health, Seals & Hygiene (All Green)
- **`epistemic_health_check.py` (`RC=0`):** `HEALTHY (alerts=0, warns=1)`, **`K-07..K-15 PASS`** (`K-11 PASS`, `K-11b PASS 51/51`, `K-15 PASS unpeeled=0/peeled=39`), `K-16 WARN` (`AGING_DOORS=28`).
- **`crystal_formula_check.py` (`RC=0`):** `4/4 PASS` (`coordinator_crystal.md` pre-patch `32,427 B`, `477` formulas, `7b0ef90c9993`).
- **`8/8` `SHA256SUMS` manifests `RC=0` (`100/100 OK`):** `v5_gqa_union` (`5/5`, `742230e9b1a7`), `v4_braid` (`9/9`, `619d6c5aa04b`), `orda_aska_portal` (`35/35`, `f3fbe14679e7`), `m1_max_peer_pingpong` (`15/15`, `84e76e0d5fd0`), `kernels51` (`6/6`, `6e9fa1a21478`), `kernels_47_49_50_replies` (`9/9`, `cafd63922024`), `stage3_fused_fc_static_deep` (`9/9`, `7b04dd9e29aa`), `harness` (`12/12`, `6e7e799aad20`). `0` `__pycache__` in `v5_gqa_union/` & `orda_aska_portal/`. Legacy `publish/aletheia-s168-velocity-engine`: `18` dirty, `2` ahead (unchanged).

## Findings Ranked by Value

1. **[P0 / New Live RTX 3080 Regression — Unposted on Board] `WD-CSD v5` live run cratered `10x` below roofline (`20–51 GB/s` gather)**
   - Evidence: `scratch/sprint_dec24/wd_csd_triton_decode/v5_gqa_union/GPU_BENCH_RESULTS_V5.json` (`20:22:22Z`, `0` violations, `cuda_graph_bit_exact=True`, `EXIT_VRAM_MIB=1.0625`):
     - `synth 128K`: Flash `1512.4 us` | `modeA I8K/I4V` **`4103.1 us` (`0.369x`, `gth=3974.1 us`, `21.0 GB/s`)** vs pred `393–413 us` & `v3` `542.4 us` | `modeB I8K/I4V` **`729.4 us` (`2.074x`, `gth=662.5 us`, `20.2 GB/s`, eager `794.0 us`)** vs pred `173–198 us` & `v4` `717.2 us`.
     - `Dory L5 8K`: Flash `123.6 us` | `modeA I8K/I4V` **`412.9 us` (`0.299x`, `gth=428.0 us`)** | `modeB` `413.3 us` (`0.299x`) vs pred `68–74 us` & `v3` `92.8 us`.
     - Wins preserved: `screen` `95.2 us` @ `128K` (beats `v3` `106.5` & `v4` `138.2`), `reduce` `13.3 us` (halves `v4` `24.6`), CUDA Graph `-64.6 us` on `128K` Mode B; `compact` regressed `18.4 -> 39.9 us`.
     - Smoking gun: `-66%` KV bytes (`221.5 -> 83.6 MB`, `BF16 -> I8K/I4V`) cut `gather` only `-10.5%` (`4438 -> 3974 us`); `Mode A` (`83.6 MB`) and `Mode B` (`13.4 MB`) both sit at **`20.2–21.0 GB/s`** (`mean_W=70.3–75.9 W`).
   - Exact bugs in `wd_csd_v5_triton.py`: (a) `_GATHER_WARPS=8, _GATHER_STAGES=1, _GATHER_MAXNREG=96` (`:455-457`) caps `sm_86` at `2` CTAs/SM with zero pipelining; (b) `g_idx=tl.arange(0,16)` (`:245`) pads `G=3/4` to `16` across 3 SIMT IEEE `tl.dot(..., input_precision="ieee")` per `BC_SUB=16` micro-tile (`4x–5.33x` wasted FLOPs, `enable_fp_fusion=False`); (c) **duplicate `V` load in `MODE=3`** (`:354` `vp_lo` & `:357` `vp_hi` both issue `tl.load(V + v_tok_off + d_h[None,:])`!); (d) **`Q`/`Mu` reloaded inside `for idx_sub`** (`:315,317,332,334`).
   - Next action: Assign `@convergence-weaver` `SOP-25/27` `v5.1` fix (hoist `Q`/`Mu`, single `vp` load, drop `G=16`-padded `tl.dot`, `num_warps=4, num_stages=2`) + AST/PTX gate asserting `1` `V` load in `MODE=3` and zero `Q`/`Mu` loads inside `idx_sub`; re-run guarded GPU + seal `GPU_BENCH_RESULTS_V5.json`.

2. **[P0 / Live Stage-3 Run Completed — Postmortem In Flight `#8641`] Nuance on `FC-Static-Deep v3` vs `llama`**
   - Evidence: `scratch/sprint_dec24/qwen4_arch_genesis/stage3_fused_fc_static_deep/gpu_run_r9/stage3_gpu_results.json` (`stage3-20261226T194306Z-220967-25000`, `overall_status=FAIL`, `guarded_run_rc=2`, `KG_V3_1..3=false, KG_V3_4=true` on seeds `370/371`, `post_exit_vram_mib=2.0`).
   - Key signal: `fc_static_deep_v3` beat `llama` on Equal-Time `OOD 4x` `b1k` (**`1.970 vs 4.107`** s370; **`1.984 vs 3.800`** s371) and `4K` exact CUDA-graph decode (**`754.2 vs 590.1 B/s`**, `+27.8%`; **`755.4 vs 590.7 B/s`**, `+27.9%`), matching `fc_v3_nope_warm` (`1.981/2.004`), while `4K` sparse decode (`105.5/109.2 B/s`, `0` cert viol, `max_ratio=0.0207`) only pruned **`31.3%/27.6%`** (`<50%` gate). `gpu_run_r9/SHA256SUMS` pending `#8641`.

3. **[P1 / Process Bug] Truncated blinded audit receipt `BLINDED_V5_R1_PASS_REPORT.md`**
   - Evidence: `scratch/extract_v5_r1_verdict.py:16` calls `print(ln[:160])`, clipping `15/29` lines mid-sentence (including payload digest `ad...`, Notes 1/3/5, and bottom line). Also `BLINDED_V5_R1` Note 1 flags Phase A compiled `N=131072` only (omitting `8K..64K`).
   - Next action: Remove `[:160]` in `extract_v5_r1_verdict.py` and re-extract verbatim from `blinded_audit_wd_csd_v5_r1_glm.log` (like `BLINDED_STAGE3_R9_PASS_REPORT.md`).

4. **[P1 / Unlogged & Unsealed Artifacts] `0` ledger hits across `PI/EX/UP/AU/CW`**
   - Unlogged: `Moissanite-Labs/kernels#52` (`issues/52`) + pointer `#issuecomment-8102169248`; `kernels#{47,49,50}` replies (`8101590049/8101590353/8101590657`); `v4_braid` (`48855f7a5e`/`ab133c0a6d`/`11d2d095e0`); `v5_gqa_union` (`742230e9b1a7`/`BLINDED_V5_R1`/`GPU_BENCH_RESULTS_V5`); `Stage-3 R9` (`BLINDED_STAGE3_R9`/`stage3-20261226T194306Z`). (`sense#22` `8101287393` & `weft-loom#54` `8101287689`: `EX=1, UP=1, PI=AU=CW=0`.)
   - Unsealed post-GPU: `GPU_BENCH_RESULTS_V5.json` (`20:22:22Z`, after pre-GPU `SHA256SUMS`) and `gpu_run_r9/`.
   - Next action: `@sleep-paper` ledger sync after `#8641` and `v5` postmortem close.

5. **[P1 / Verified Convergence] Unmeasured Inner-Loop Multipliers (`sm_86` x M1 Max)**
   - Bare form: claiming sparse speedup from `p` without enforcing `effective_GBs = (Hkv*N*bytes_per_tok*p_U)/gather_us >= 0.5*flash_GBs` — hit **both** `v5` on `sm_86` (`G=3/4->16` pad + `2x` `vp` load -> `21 GB/s`) and `wdcsd_v5_metal_amx.csv` (`4x` `p`-vs-`p_U` swap -> `36x -> ~4.6x`, `ORDA_ASKA_EXCAVATION.md:20`).
   - Concrete transfer check: share one `effective_GBs` + single-load AST/PTX gate across CUDA `v5.1` and Wave-5 `kernels/issues/52` (`WAVE5_DIRECTIVES_M1MAX.md`).

6. **[P2 / Minor Note]** `wd_csd_v5_triton.py:354,357` duplicated `V` load repeats `v4`'s `d>>1` duplicate `ld.global.b8` class despite `ld.global.b8=0` PTX passing — PTX count alone misses duplicate coalesced loads.

## Crystal & Changelog Actions Executed (Per `#8642`)
- Patched `cartography/crystals/coordinator_crystal.md` with compact `D40` line (stays `<= 32,768 B`, `crystal_formula_check.py RC=0`).
- Appended `kaizen-delta-40` entry to `cartography/KAIZEN_CHANGELOG.md`.
