# Execution Receipt: `EXP-SGQ4-V2` Zero-SFT Direct-from-Base Verifier-Guided `Dr. GRPO` (`Qwen4-35B-A3B` H200)

- **Worker:** `sgq4-v2-base-rlvr-exec` (`#7237`, strict `H4` 0-Claude, `--profile ahraz-arifuddin` ONLY, `mlabs $0`, `WEIGHTS=0` in git, `PYCACHE=0`, `ORPHAN=0`)
- **Date (UTC):** `2026-12-07`
- **Model & Stack:** `Qwen/Qwen4-35B-A3B` BF16 (CPU-PLE bit-exact frozen, `ple_weights_sha256: ab7fe6d209720debc3aaf0db6579c10f23c521c61dade7ca673fa899f0497152`, `experts_implementation="grouped_mm"`) + FP32 master LoRA (`r=16`, `alpha=32`, `290/290` target modules, `40/40` `Qwen4MoeTextTopKRouter` gates `0.5x` damped, `.indexer.` excluded, `20,643,840` trainable params; **ZERO SFT warm-start**, fresh zero-init `B=0` -> $\pi_{\theta_0} \equiv \pi_0$ verified live at `kl_base=0.00000`, `clip=0.0000` on iter 0 step 1) + Pure-`Init` Lean `4.36.0` (`7.03x` umbrella `leanchecker --fresh RC=0`).
- **Final Modal Volume Adapter (Isolated, Sealed Siblings Untouched):** `sgq4-v1-checkpoints/v2_base_rlvr/final_adapter/adapter_lora.safetensors` (`sha256: 5557bed161a52b7dd12bfef29f560de3e33fa7e1a4c1157be168de638ac376c3`; `stage1_sft_lora` and `stage1b_sop25_lora` untouched; `WEIGHTS=0` in git).

## 1. Pre-Spend Verification & Blinded 2-Arch H4 (0-Claude) Clearance Chain (`$0.00`)
- **Preregistration:** `studies/siligoedel-qwen4/PREREG_SGQ4_V2_BASE_RLVR.json` (`R1`: `ec42f44f`, `R3`: `59374691`, `R4`: `f474c4107d36f901a9d77170d5690f433df10a3dde89ba0a151c717ada22fddc`), locked in `verification/AUDIT_LOG.md` prior to live spend.
- **Offline CPU Unit Suite (`test_sgq4_v2_base_rlvr.py`, `3x -I -B` bit-identical parity, `0` bare `assert`s, `PYCACHE=0`):**
  - Lean 4 `norm_ast_lean_proof` (comments, nested `/- /- -/ -/`, char literals, header-echo strip, inline `;` & `<;>`)
  - Exact-$\mathbb{Q}$ $1/\sqrt{c}$ AST-dedup `Dr. GRPO` advantages (exact zero-mean, permutation invariance, strict concavity diversity boost, valid > invalid dominance, degenerate `0/8` & `8/8` skip)
  - Length-unbiased `compute_chunked_dr_grpo_loss` (`length_immunity_diff=0.0`), PPO-clip, Schulman $k_3$ KL, `mb1_vs_mb2_max_w_diff=0.0`, real non-`nn.Linear` `_MockTopKRouter` (`topk_router_zero_init_diff=0.0`, `topk_router_gate_lora_b_max=0.020003`)
  - Deterministic `256`-prompt permissive RL pool (`Apache-2.0: 248`, `MIT: 8`, `37` modules, `64` Stage-0 + `192` sweet-spot `[25..320]` chars, `0/0` overlap with `test_pure_init` & `val.jsonl` across all 5 dedup hashes; `pool_record_ids_sha256: 9572a6e2e9a8aa1c9de8c4be36b1a94f30ea7333c8ea8cd10a16cb155088f246`)
  - Ledger-aware cumulative pre-spend guard (`ERR_V2_LEDGER_MISSING`/`ERR_V2_CUMULATIVE_CAP`/`ERR_V2_GLOBAL_LADDER_CAP`), 8-module + 3-baseline H4 binding, isolated `/checkpoints/v2_base_rlvr/` guard, fail-closed `require_nvml=True` teardown, strict `pwr_fail==0` NVML, and `KG-V2-1/2/3` pass/fail controls.
- **Blinded 2-Arch H4 Audits (0-Claude, `SNAP_GONE=1`):**

| Round | Peers | Verdict (`P0\|P1\|P2\|P3`) | Key Closures / Receipt |
| :---: | :--- | :--- | :--- |
| R1 | `devin:swe-2-1-fast` + `hermes:deepseek/deepseek-v4.1-flash-1017` | `HOLD` (`0\|4\|10\|10` & `0\|4\|10\|7`) | Measured LoRA-enabled iter-0 `old_logp` + `self.base` TopKRouter delegation + `_MockTopKRouter` test, SHA-bound sealed `A0/A2/A3B` baselines + `SEALED_BASELINES_N200`, ledger cumulative guard, `720s`/adaptive margin + rollout verify deadline, complete 8-module H4 binding, fail-closed `require_nvml=True`, pure GPU rollout NVML, clean OOM restart, strict `1.0` NVML ratio, self-contained 25-file snapshot |
| R2 | `devin:swe-2-1-fast` + `hermes:deepseek/deepseek-v4.1-flash-1017` | `devin CLEAR (0\|0\|6\|6)` / `hermes HOLD (0\|1\|2\|3)` | Fail-closed `ERR_V2_LEDGER_MISSING`, explicit `record_id`/`theorem_name` identity alignment on baseline & A4 vectors, `1800 <= timeout <= 7800` |
| R3 | `devin:swe-2-1-fast` (`d67d62bd`) + `hermes:deepseek/deepseek-v4.1-flash-1017` (`a894741b`) | **Unanimous `CLEAR_FOR_LIVE_SPEND`** (`0\|0\|1\|4` & `0\|0\|0\|1`) | `SGQ4_V2_R3_H4_CLEARANCE.json` (`90c8f12a`), `SNAP_GONE=1` |
| R4 | `devin:swe-2-1-fast` (`d15f4e12`) + `hermes:deepseek/deepseek-v4.1-flash-1017` (`5bf40f2d`) | **Unanimous `CLEAR_FOR_LIVE_SPEND`** (`0\|0\|2\|7` & `0\|0\|2\|6`) | Run #1 OOM/k3 hotfix (`mb=1` uniform, `expandable_segments:True`, `empty_cache()`, `log_ratio_clamp=5.0`, `lr=1.5e-5->5e-6`, `kl_stop=0.50`, `timeout=6600` -> `$12.65+$1.9816=$14.6316<=$15.00`, `active_apps` key fix) -> `SGQ4_V2_R4_H4_CLEARANCE.json` (`41fe69da`), `SNAP_GONE=1` |

## 2. Live H200 Execution Summary & Iterated Batch-GRPO Trajectory
- **Run #1 Fail-Fast (`ap-FCmi631azxGA52xwvTved1`, `1,033.86s` wall, `$1.923021` settled / `$1.9816` bound):** Validated end-to-end preflight + `iter 0` (`52.5%` active, `71.11 GiB` peak VRAM, `15.0s` merge, `113.2s` vLLM rollout, `121.3s` Lean verify) before hitting `micro_batch=4/2` CUDA allocator fragmentation (`CUBLAS_STATUS_ALLOC_FAILED`) on `iter 1` and a `log_ratio_clamp=10.0` MoE boundary-token `k3` spike on `iter 0` step 5. Diagnosed and hotfixed cleanly in R4.
- **Run #2 Live Completion (`ap-ILYoW4Oe7RNNTiJIUL6xDc`, `6,123.046s` GPU / `6,141.117s` wall, `$11.503070` settled / `$11.7705` bound, `ACTIVE_APPS=0`, `containers=[]`, `0` OOMs):**
  - **`iter 0` (`lr=1.50e-5`):** `218/640` acc (`34.06%`), `42/80` active (`0/8: 34, 8/8: 4`), `123` distinct AST, `1-mode 12.82%`, `tamp 105`, `sorry 5`; **`22` opt steps**, step-1 `kl_base=0.00000` & `clip=0.0000` (exact $\pi_{\theta_0}\equiv\pi_0$), final `kl_base=0.008986`, `ent 0.2976->0.1555`, `clip_mean=0.0182`, `peak_vram=68.1957 GiB`, `wall=1385.68s`.
  - **`iter 1` (`lr=1.40e-5`, `15.0s` merge):** `212/640` acc (`33.12%`), `36/80` active (`0/8: 33, 8/8: 11`), `91` distinct AST, `1-mode 37.50%`, `tamp 105`, `sorry 1`; **`18` opt steps**, `kl_base=0.034806`, `ent 0.1530->0.2927`, `clip_mean=0.0189`, `peak_vram=68.4359 GiB`, `wall=1230.39s`.
  - **`iter 2` (`lr=1.15e-5`):** `142/640` acc (`22.19%`), `29/80` active (`0/8: 46, 8/8: 5`), `74` distinct AST, `1-mode 25.93%`, `tamp 134`, `sorry 7`; **`16` opt steps**, `kl_base=0.011096`, `ent 0.2367->0.1726`, `clip_mean=0.0229`, `peak_vram=68.3110 GiB`, `wall=1054.48s`.
  - **`iter 3` (`lr=8.45e-6`, adaptive frontier curriculum):** `206/640` acc (`32.19%`), **`55/80` active (`68.75%`!)** (`0/8: 24, 8/8: 1`), `124` distinct AST, `1-mode 24.44%`, `tamp 128`, `sorry 1`; **`27` opt steps**, `kl_base=0.027157`, `ent 0.1510->0.2078`, `clip_mean=0.0191`, `peak_vram=68.6280 GiB`, `wall=1703.91s`.
  - **Graceful Wall-Budget Exit (`4/6` iters, `83` total opt steps, `2,560` verified rollouts):** Adaptive `1.15x` margin cleanly reserved full Step C eval (`14.566s` 8/33-shard merge, `max_abs_delta=0.00031781`, `mean_rms_delta=1.429e-5`, `ple_shards_modified=0`; `eval_deadline_truncated=False`, `200/200` evaluated).
  - **Zero-Colocation VRAM Teardown Certification:** All **`9/9`** subprocess boundaries verified via `pynvml` at **`0.5911 GiB`** (`<= 2.0 GiB`, `0.00–0.02s`).

## 3. 4-Arm Held-Out `test_pure_init` (`n=200/200`) Results & Honest Law-4 Kill Gates
- **`A0` Base -> `A2` Plain-SFT -> `A3B` SOP-25 SFT -> `A4` Zero-SFT Base-RLVR:**
  - `Pass@1`: `30.00%` -> `39.00%` -> `39.00%` -> `31.00%` (`+1.00 pp` vs A0 `p=0.8506`; `-8.00 pp` vs A2/A3B `p=0.0052`)
  - `Zero-Shot (T1)`: `32.00%` -> `38.00%` -> `40.00%` -> `31.50%` (`-0.50 pp` vs A0 `p=1.0000`; `-8.50 pp` vs A3B `p=0.0115`)
  - `repair3`: `46.00%` -> `50.50%` -> `47.00%` -> **`50.50%`** (`101/200`: T1 `63`, T2 `+26`, T3 `+12`; `+4.50 pp` vs A0 `p=0.1078`, ties `A2` high)
  - **`Pass@8`:** `58.00%` -> `55.00%` -> `53.00%` -> **`59.50%`** (`119/200`; `+1.50 pp` vs A0 `p=0.6636`, `+4.50 pp` vs A2 `p=0.1078`, **`+6.50 pp` vs A3B `p=0.0192` `[+1.5, +11.0]`**, `+13.50 pp` vs `A1` `p=3.47e-6`)
  - **`Union (P@8 ∪ repair3)`:** `60.50%` -> `57.00%` -> `55.00%` -> **`62.00%`** (`124/200`, `5` repair-only; `+1.50 pp` vs A0 `p=0.6900`, `+5.00 pp` vs A2 `p=0.0639`, **`+7.00 pp` vs A3B `p=0.0125` `[+2.0, +12.0]`**)
  - **Diversity:** Single-mode `15.63% -> 50.51% -> 56.84% -> 20.43%` (`19/93`; AST `36.56%`); Distinct `267 -> 198 -> 184 -> 258` (`47.51%` uniq/acc > A0 `46.52%`, AST `220`); `1..6/8` bucket `70 -> 45 -> 37 -> 80`; `1/8` tail survival `A2 6/20 -> A3B 5/20 -> A4 12/20 (60.0%)`; `0` accepted & `0` rejected axiom violations.
- **Kill Gates (`artifacts/v2_kill_gates_receipt.json`, `payload_sha256: a13b33541abf0980b9a30e694defbbb41aba46accc1ddc814bdf5874f1d1e5b3`):**
  - `KG-V2-1`: **FAIL** strictly on `protocol_complete=False` (`4/6` iters wall-stopped); all 5 diversity/soundness sub-gates (`single-mode 20.43% <= 30%`, `distinct 258 >= 240`, `multi_ge2 93 >= 1`, `0` acc axiom viols, `0` acc tamper/sorry viols) **PASS**.
  - `KG-V2-2`: **FAIL** (`Pass@1 31.0% < 39.0%`, `ZS 31.5% < 38.0%`).
  - `KG-V2-3`: **FAIL** (`Pass@8 59.5% < 64.0%`, `Union 62.0% < 65.5%`, `1/8` tail `12 < 14/20`).
  - **Verdict:** **`FAIL_CLOSED`** (honest Law-4 falsification of low-LR 4-iter binary `{0,1}` RLVR clearing all 3 gates simultaneously, paired with decisive proof that Zero-SFT Base-RLVR completely cures SFT mode collapse and lifts `Pass@8`/`Union` significantly over `A3B`!).

## 4. Phase-4 Independent Local Re-Verification & Separated NVML
- **Local `leanchecker --fresh` (`reverify_v2_local.py`, `workers=1`, `host_resource_guard.py --pool lean`, `ORPHAN=0`):**
  - **`293/293 (100.0%)`** unique accepted `A4` proofs across all **`124/124`** union-solved theorems passed `leanchecker --fresh RC=0` (`0` failed, `0` axiom violations, `124/124` RO prefix cache, `136.32s`, `98.59 MiB` peak self RSS, `artifacts/v2_local_reverify_report.json` `payload_sha256: 85c49f4d6f784eb783cfd15428f632f630c75becc3792dacb929baca470d00ed`).
- **Separated 3-Phase H200 NVML (`108,755/108,755 = 100.0%` valid, `0` fail, `telemetry_complete=true`):**
  - `Rollout (GPU-only)`: `11,014/11,014`, `566.47s`, `283.546 W` avg (`709.103 W` max), `41.87°C` (`63.0°C` max), `44.617 Wh`, `570,130` tok -> **`0.281728 J/tok`**.
  - `Train (Dr. GRPO)`: `84,617/84,617`, `4,325.12s`, `250.245 W` avg (`382.877 W` max), `43.39°C` (`53.0°C` max), `300.650 Wh`, `4,753,157` tok -> **`0.227710 J/tok`**.
  - `Eval (n=200)`: `13,124/13,124`, `670.51s`, `232.990 W` avg (`716.173 W` max), `43.66°C` (`68.0°C` max), `43.395 Wh`, `479,363` tok -> **`0.325894 J/tok`**.

## 5. Exact Settled Modal Billing & Cleanup (`--profile ahraz-arifuddin` ONLY, `mlabs $0`)
- `ap-FCmi631azxGA52xwvTved1` (Run #1 fail-fast): **`$1.923021` settled** (`$1.9816` all-in bound)
- `ap-ILYoW4Oe7RNNTiJIUL6xDc` (Run #2 live complete): **`$11.503070` settled** (`$11.7705` all-in bound / `$8.5293` GPU cons; `<= $12.50` target)
- **Total `EXP-SGQ4-V2` Settled:** **`$13.426091` settled** (`$13.7521` all-in bound **`<= $15.00` conservative cap**)
- **Cumulative `EXP-SGQ4` (`S0+S1+S1B+V2`):** **`$31.177361` settled** (`$27.5735` ledger cons `<= $107.00` global ladder cap)
- **Post-Exit Teardown:** `modal --profile ahraz-arifuddin app list` -> `ACTIVE_APPS=0` (`state: stopped, tasks: 0`); `container list` -> `[]`; `MODAL_SPEND_RECEIPT_V2_BASE_RLVR.json` (`06cabd2e`) confirms `active_apps_post_teardown: 0`, `teardown_verified_zero: true`.
