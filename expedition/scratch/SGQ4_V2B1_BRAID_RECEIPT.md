# Execution Receipt: `EXP-SGQ4-V2B-1` Inference-Only Orthogonal Weight-Space Braid Sweep (`Qwen4-35B-A3B` H200)

- **Worker:** `sgq4-v2b1-braid-exec` (`#7246`, strict `H4` 0-Claude, `--profile ahraz-arifuddin` ONLY, `mlabs $0`, `0` training steps, `WEIGHTS=0` in git, `PYCACHE=0`, `ORPHAN=0`)
- **Date (UTC):** `2026-12-07`
- **Model & Sealed Read-Only Source Adapters:** `Qwen/Qwen4-35B-A3B` BF16 (CPU-PLE bit-exact frozen, `9/9` co-packed BF16 PLE tensors verified bit-exact unchanged via pre/post `view(torch.uint8)` SHA-256 on every arm merge, `ple_shards_modified=0`) + mount-safe `O_NOFOLLOW` leaf-verified sealed adapters:
  - `A2` (`sgq4-v1-checkpoints/stage1_sft_lora/adapter_lora.safetensors`, `sha256: a7dca87559e4ee3980898b75d50698f8c1b777f2a905c19192cea82449d12353`, untouched)
  - `A4` (`sgq4-v1-checkpoints/v2_base_rlvr/final_adapter/adapter_lora.safetensors`, `sha256: 5557bed161a52b7dd12bfef29f560de3e33fa7e1a4c1157be168de638ac376c3`, untouched)
  - Isolated output subdir: `sgq4-v1-checkpoints/v2b1_braid/` ONLY (`stage1_*` and `v2_base_rlvr` sealed untouched; `WEIGHTS=0` in git).

## 1. Pre-Spend Verification & Blinded 2-Arch H4 (0-Claude) Clearance Chain (`$0.00`)
- **Preregistration:** `studies/siligoedel-qwen4/PREREG_SGQ4_V2B1_BRAID.json` (`R4`: `4953bdb6`, `R5`: `083f9a50c04c7223bad2d1f43a582f7ae3fffa7d31ba978a5dd90827db23c9a6`), locked in `verification/AUDIT_LOG.md` prior to live spend.
- **Offline CPU Unit Suite (`test_sgq4_v2b1_braid.py`, `0` bare `assert`s, `5/5 PASS`, `3x -I -B` bit-identical `sha256: 1edf741e5acc9154ec5c20200323fc006efdd6ff5c3800fc2a5c638d6e4a78c7`, `PYCACHE=0`):**
  - Mount-safe `O_NOFOLLOW` leaf adapter read & SHA-256 pinning, recursive fail-closed `G_dual` detection (`ERR_V2B1_G_DUAL_PRESENT_UNSUPPORTED`), isolated `/checkpoints/v2b1_braid/` guard
  - Exact float64 290-module inner product, low-rank QR norm, per-module Gram-Schmidt orthogonalization, dense rank-2r residual verification, and $\kappa_{\mathrm{add}}^\perp \le \sqrt{2}$ check
  - Co-packed BF16 PLE pre/post `uint8` SHA-256 invariance (`ERR_BRAID_PLE_MUTATED`, `ERR_BRAID_PLE_FORBIDDEN`, `ple_shards_modified==0`)
  - Real Lean `4.36.0` `leanchecker --fresh` execution through `ReadOnlyOleanPrefixCacheView`, 4-baseline paired McNemar + bootstrap alignment, integer-exact `KG-V2B1` + Track-2 `V2B-2` handoff gates, and strict `-0.0` JSON rejection (`artifacts/v2b1_test_report.json` `payload_sha256: 9b42bd6036a9a45f3f5e28dd3ce25b3de287c2f43716cb7d174469328d65b278`; `artifacts/v2b1_dry_run_plan.json` `payload_sha256: e2b001cf69a2d4466f5625b9caa87a29442ffff9c3ac5dd9c92762a82a6253540`, `v2b1_config_fingerprint_sha256: 893698de19e6ba4341253c9878f590118b80b4ed4ac9b98f5fa7ffa11c9af8f3`).
- **Blinded 2-Arch H4 Audits (0-Claude, `SNAP_GONE=1`):**

| Round | Peers | Verdict (`P0\|P1\|P2\|P3`) | Key Closures / Receipt |
| :---: | :--- | :--- | :--- |
| R1 | `devin:swe-2-1-fast` + `hermes:deepseek/deepseek-v4.1-flash-1017` | `HOLD` (`1\|3` & `0\|2`) | Decoupled 4-arm GPU-only `pass8_gen` + cross-arm dedup `verify_proofs_batch` (fits `$4.50` cap), explicit `360s` winner `repair3` reserve, recursive `G_dual` check, measured `ple_shards_modified`, real Lean `ReadOnlyOleanPrefixCacheView` test |
| R2 | `devin:swe-2-1-fast` + `hermes:deepseek/deepseek-v4.1-flash-1017` | `HOLD` (`0\|1` & `0\|2`) | Arm-by-arm cross-arm memoized verify (zero all-or-nothing cliff, per-arm commits), optional non-winner `repair3` failure isolation, `timeout=2340s`, `0.999` NVML tolerance |
| R3 | `devin:swe-2-1-fast` + `hermes:deepseek/deepseek-v4.1-flash-1017` | `HOLD` (`0\|1` & `0\|1`) | Scoped `nvml_all_complete` strictly to core segments at `0.999` (decoupled from V2 `pwr_fail==0`), `lean_threads=2` exact parity, `finalize_margin` protected, integer-exact `single_mode_le_30_0` |
| R4 | `devin:swe-2-1-fast` (`0\|0\|3\|9`) + `hermes:deepseek/deepseek-v4.1-flash-1017` (`0\|0\|2\|2`) | **Unanimous `CLEAR_FOR_LIVE_SPEND`** (`0\|0`) | `SGQ4_V2B1_R4_H4_CLEARANCE.json` (`34250545`), `AUDIT-SGQ4-V2B1-PRESPEND-H4-R4-DEC07`, `SNAP_GONE=1` |
| R5 | `devin:swe-2-1-fast` (`0\|0\|3\|3`) + `hermes:deepseek/deepseek-v4.1-flash-1017` (`0\|0\|2\|9`) | **Unanimous `CLEAR_FOR_LIVE_SPEND`** (`0\|0`) | Post-Run-#1 co-packed PLE `uint8` SHA-256 invariance hotfix + `timeout=2280s` (`$0.1104 + $4.3700 = $4.4804 <= $4.50`), `SGQ4_V2B1_R5_H4_CLEARANCE.json` (`151830e4d56d22317c7a15f1a4d849c0b6487cd3687e268a2fb2345078d54785`), `AUDIT-SGQ4-V2B1-HOTFIX-H4-R5-DEC07`, `SNAP_GONE=1` |

## 2. Live H200 Execution Summary & 290-Module Float64 Weight-Space Geometry
- **Run #1 Fail-Fast (`ap-vZLAxhIScBL6JzkiaIYBpq`, `57.621s` wall, `$0.096504` exact settled / `$0.1104` ledger bound, `ACTIVE_APPS=0`):** Caught co-packed PLE tensors inside `model-00032-of-00033.safetensors` (`ERR_BRAID_PLE_SHARD_TOUCHED`) while already verifying live 290/290 geometry and `200/200` RO prefix cache build (`23.44s`). Hotfixed and cleared unanimously in R5.
- **Run #2 Live Completion (`ap-0I5dVwqYQ9YJx3Ju0icPmv`, `2,136.671s` GPU / `2,154.181s` wall, `$4.027611` exact settled / `$4.1288` all-in bound / `$2.9919` GPU cons, `ACTIVE_APPS=0`, `containers=[]`, `0` OOMs):**
  - **290-Module Float64 Geometry (`artifacts/v2b1_braid_geometry.json`, `5cbfc7af`, `2.718s`, `g_dual_files_found=[]`):**
    - `global_norm_a2 = 5.37380537`, `global_norm_a4 = 0.51563571`, `global_norm_a4_perp = 0.51563470` (`norm_ratio = 10.421709x`)
    - `mean_rms_a2 = 1.480393e-4`, `mean_rms_a4 = 1.42882e-5` -> **`rms_ratio = 10.360955x`**, **`fisher_energy_ratio = 107.349385x`**
    - **`global_cos_a2_a4 = -0.00085262`** (`global_inner = -0.0023625484`, `global_proj_coeff = -8.181197e-5`, **`a4_perp_energy_retained = 99.9996%`**, `206/290` neg vs `84/290` pos; `min = -0.010021` on `shared_expert`, `median = -0.0007174`, `max = +0.00529545` on `router_gate`)
    - `global_kappa_add_linear_020_200 = 1.41451477` vs **`global_kappa_add_ortho_020_200 = 1.4139121 <= sqrt(2)`**
    - `max_module_orth_rel_residual = 5.79e-18`, `global_orth_inner_residual_abs = 3.05e-19`, `B4` merge `max_dense_orth_rel_residual = 1.42e-17`
  - **Per-Arm Merges (`8/33` shards rewritten, `25` symlinked, `9/9` co-packed BF16 PLE tensors cryptographically bit-exact unchanged `ple_shards_modified=0`):**
    - `B1 (0.20, 1.0 lin)`: `24.80s`, `max_abs=0.00065262`, `mean_rms=3.288e-5`
    - `B2 (0.35, 1.0 lin)`: `18.00s`, `max_abs=0.00113083`, `mean_rms=5.375e-5`
    - `B3 (0.20, 2.0 lin)`: `17.73s`, `max_abs=0.00078432`, `mean_rms=4.116e-5`
    - `B4 (0.20, 2.0 orth)`: `17.92s`, `max_abs=0.00078258`, `mean_rms=4.119e-5`, `dense_orth_res=1.42e-17`
  - **Cross-Arm Memoized Verification (`Phase 2`):** `200/200` RO prefix cache built in `22.057s`; `6,400` slots deduplicated to `3,298` unique `(record_id, cand)` pairs (**`48.47%` savings**) verified in `396.85s` (`deadline_hit=False`).
  - **Ranked `repair3` Schedule (`arm_ranking_order = [B4, B3, B1, B2]`):** `B4` COMPLETE (`50.0%`, `Union 62.5%`), `B3` COMPLETE (`53.5%`, `Union 63.5%`), `B1` COMPLETE (`50.0%`, `Union 60.5%`), `B2` `SKIPPED_WALL_BUDGET` (`rem=103.6s < 360.0s`).
  - **Zero-Colocation VRAM Teardown Certification:** All **`7/7`** subprocess boundaries (`B1..B4 pass8_gen`, `B4/B3/B1 repair3`) verified via `pynvml` at **`0.5911 GiB`** (`<= 2.0 GiB`, `0.000–0.002s`).

## 3. Complete 8-Arm Held-Out `test_pure_init` (`n=200/200`) Results & Honest Law-4 Kill Gates
- **Baselines (`A0 -> A2 -> A3B -> A4`) vs Braid Sweep (`B1 -> B2 -> B3 -> B4`):**
  - `B1 (0.20, 1.0 lin)`: `Pass@1 39.50% (79)`, **`Zero-Shot 41.00% (82)` [ALL-TIME HIGH, `+9.0pp` vs A0 `p<1e-4`, `+9.5pp` vs A4 `p=0.0019`]**, `repair3 50.00% (100: T1 82/T2 +11/T3 +7)`, `Pass@8 57.50% (115)`, `Union 60.50% (121, +6 rep-only)`, **`1-mode 13.86% (14/101, AST 38.61%)` [LOWEST OF ALL 8 ARMS]**, `distinct 299 (46.07%, AST 240)`, `tampered 0`, `sorry 5`, `acc 649`, `1/8 tail 13/20 (65%)`.
  - `B2 (0.35, 1.0 lin)`: **`Pass@1 40.50% (81)` [ALL-TIME HIGH, `+10.5pp` vs A0 `p=0.0001`, `+9.5pp` vs A4 `p=0.0009`]**, `Pass@8 57.00% (114)`, `1-mode 33.00% (33/100, AST 43.00%)` [confirms $\alpha^2$-KL collapse onset], `distinct 253 (38.69%, AST 221)`, `tampered 0`, `sorry 0`, `acc 654`, `1/8 tail 8/20 (40%)`, `repair3` rank-4 skipped.
  - `B3 (0.20, 2.0 lin)`: `Pass@1 37.50% (75)`, `Zero-Shot 37.50% (75)`, **`repair3 53.50% (107: T1 75/T2 +16/T3 +16)` [ALL-TIME HIGH, `+7.5pp` vs A0 `p=0.0041`, `+6.5pp` vs A3B `p=0.0294`]**, `Pass@8 59.00% (118, +6.0pp vs A3B p=0.0290)`, **`Union 63.50% (127, +9 rep-only)` [ALL-TIME HIGH, `+8.5pp` vs A3B `p=0.0033`, `+6.5pp` vs A2 `p=0.0192`]**, `1-mode 15.84% (16/101, AST 37.62%)`, `distinct 295 (45.18%, AST 237)`, `tampered 0`, `sorry 5`, `acc 653`, **`1/8 tail 14/20 (70%)` [HIGHEST POST-TRAINED]**.
  - **`B4 (0.20, 2.0 orth)` [WINNER]:** `Pass@1 38.00% (76, +8.0pp vs A0 p=0.0025, +7.0pp vs A4 p=0.0161)`, `Zero-Shot 38.50% (77, +6.5pp vs A0 p=0.0044, +7.0pp vs A4 p=0.0288)`, `repair3 50.00% (100: T1 77/T2 +21/T3 +2)`, **`Pass@8 61.00% (122)` [ALL-TIME HIGH, `+8.0pp` vs A3B `25/9 p=0.0090 [+2.5,+13.5]`, `+6.0pp` vs A2 `21/9 p=0.0428 [+1.0,+11.5]`, `+3.0pp` vs A0 `16/10 p=0.3269`, `+1.5pp` vs A4 `14/11 p=0.6900`]**, `Union 62.50% (125, +3 rep-only, +7.5pp vs A3B p=0.0135)`, `1-mode 16.35% (17/104, AST 32.69%)`, **`distinct 302 (45.55%, AST 250)` & `acc 663` [BOTH ALL-TIME HIGHS]**, **`tampered 3/1,600` (`-99.15%` / `118x` below A4 `355`)**, `sorry 3`, `1/8 tail 13/20 (65%)`. (`B4 vs B3`: `Pass@8 +2.0pp 10/6 p=0.4545`, `repair3 -3.5pp 11/18 p=0.2649`, `Union -1.0pp 11/13 p=0.8388`.)
  - **Ensemble Ceilings:** 4-arm `Pass@8` union = **`134/200 (67.00%)`**; full 4-arm union (`P@8 ∪ repair3`) = **`144/200 (72.00%)`**.
- **Kill Gates (`artifacts/v2b1_kill_gates_receipt.json`, `payload_sha256: e05016f56824aa99922ccb802b868662dc3f160b9b3907017c632d75489b6fcb`):**
  - `KG-V2B1`: **`FAIL_CLOSED`** (`protocol_complete=True`, `nvml_all_complete=True`; `B4` passes `6/7` sub-gates and misses ONLY `Pass@8 61.0% < 63.0%` by `2.0 pp` / `4` theorems).
  - **Track-2 `V2B-2` Handoff:** **`INIT_FROM_CLEAN_FORMAT_BRAID:B4`** (`B4` is the sole arm clearing all 6 Track-2 clean-format init gates: `arm_pass8_complete=True`, `Pass@8 61.0% >= 59.5%`, `tampered 3 <= 40`, `single-mode 16.35% <= 30.0%`, `0` accepted axiom violations, `0` accepted tamper/sorry violations).

## 4. Phase-4 Independent Local Re-Verification & Sustained H200 NVML
- **Local `leanchecker --fresh` (`modal_sgq4_v2b1_braid.py --reverify-local`, `workers=1`, `host_resource_guard.py --pool lean`, `ORPHAN=0`):**
  - **`620/620 (100.0%)`** unique accepted proofs across **all 4 arms** (`B1: 325/325`, `B2: 253/253`, `B3: 332/332`, `B4: 329/329`; `144/144` ensemble-solved theorems) passed `leanchecker --fresh RC=0` (`0` failed, `0` axiom violations, `144/144` RO prefix cache in `34.694s`, `202.75s` wall, `106.3 MiB` peak self RSS, `artifacts/v2b1_local_reverify_report.json` `payload_sha256: e4d171781676ee9144ccbe55dbf96fbb987769275b8398bf31f71927d228e42b`).
- **Sustained H200 NVML (`30,560/30,560 = 100.0%` valid across `7/7` segments, `0` fail, `telemetry_complete=true`):**
  - `Pass@8 GPU-only (4 arms incl. vLLM load)`: `13,244/13,244`, `680.96s`, `326.197 W` avg (`736.960 W` max), `39.52°C` mean (`64.0°C` max), `61.702 Wh`, `751,433` tok -> **`0.295607 J/tok`** (`3.3829 tok/J`; `B1 0.340214`, `B2 0.294854`, `B3 0.276020`, `B4 0.272513`).
  - `Total Sweep (4 Pass@8 + 3 repair3)`: `30,560/30,560`, `1,568.72s`, `237.246 W` avg (`736.960 W` max), `34.36°C` mean (`64.0°C` max), `103.381 Wh`, `925,676` tok -> **`0.402054 J/tok`** (`2.4872 tok/J`; `repair3`: `B4 0.836681`, `B3 0.835530`, `B1 0.917290`).

## 5. Exact Settled Modal Billing, Cleanup & Sealed Artifacts (`--profile ahraz-arifuddin` ONLY, `mlabs $0`)
- `ap-vZLAxhIScBL6JzkiaIYBpq` (Run #1 fail-fast): **`$0.096504` settled** (`$0.1104` ledger bound)
- `ap-0I5dVwqYQ9YJx3Ju0icPmv` (Run #2 live complete): **`$4.027611` settled** (`$4.1288` all-in bound / `$2.9919` GPU cons)
- **Total `EXP-SGQ4-V2B-1` Settled:** **`$4.124115` exact settled** (`$4.2392` ledger bound **`<= $4.50` conservative cap**)
- **Cumulative `EXP-SGQ4` (`S0+S1+S1B+V2+V2B-1`):** **`$35.301476` settled** (`$31.8127` ledger cons `<= $107.00` global ladder cap; updated remaining Modal balance `~$162.37`)
- **Post-Exit Teardown:** `modal --profile ahraz-arifuddin app list` -> `ACTIVE_APPS=0` (`state: stopped, tasks: 0`); `container list` -> `[]`; `MODAL_SPEND_RECEIPT_V2B1_BRAID.json` (`payload_sha256: 10dd193b`) confirms `active_apps_post_teardown: 0`, `teardown_verified_zero: true`.
- **Key Artifact File Digests (`studies/siligoedel-qwen4/`):**
  - `PREREG_SGQ4_V2B1_BRAID.json`: `083f9a50c04c7223bad2d1f43a582f7ae3fffa7d31ba978a5dd90827db23c9a6`
  - `modal_sgq4_v2b1_braid.py`: `111b596659cb8509ff5b69a1247af960899474ed86b11983d046f9961ba830ae`
  - `test_sgq4_v2b1_braid.py`: `4d823e89c63a74628e2cfa06d3fd96f252f66948e0ed885eb088ca5518d58289`
  - `artifacts/v2b1_braid_geometry.json`: `5cbfc7afae5390e877fae812560fbbee719fcd35d8d1f35ad29fb23b2c7680ce`
  - `artifacts/v2b1_live_h200_result.json`: `2f64e0966747b329d353b0420623832721376b0173a9af34da747346475da0d4`
  - `artifacts/v2b1_kill_gates_receipt.json`: `2b49ebd7fa1a67c84b02ef137adc3edf41ff198b70265bb4086c3df78a77e117` (`payload: e05016f5`)
  - `artifacts/v2b1_verified_test_proofs.json`: `f714d0092caa7afcf84821dedd2c7da7700f41f788b144733d05ab2ec28633ee` (`payload: 1143b604`)
  - `artifacts/v2b1_local_reverify_report.json`: `03ca387f1f023b0b1198e72575bead230afa28cee36ad44f4e0b57ae8764ba16` (`payload: e4d17178`)
  - `artifacts/MODAL_SPEND_RECEIPT_V2B1_BRAID.json`: `986731628602d648a80a0474bff675b30c744ba4b82dbd6e4efa1c5295bc0edf` (`payload: 10dd193b`)
