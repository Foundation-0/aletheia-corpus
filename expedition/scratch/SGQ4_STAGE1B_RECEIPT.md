# `EXP-SGQ4-V1B` (`SOP-25` Inversion) Live H200 Execution & Verification Receipt

- **Date (UTC):** `2026-12-07T03:25Z`
- **Worker / Assignment:** `sgq4-stage1b-inversion` (board `#7233`, `PREREG-AMEND-003`, strict `H4` 0-Claude)
- **Study Directory:** `$HOME/Projects/expedition/studies/siligoedel-qwen4/`
- **Modal Profile & Teardown:** `--profile ahraz-arifuddin` ONLY (`mlabs` `$0.00` untouched; post-run `modal --profile ahraz-arifuddin app list --json` -> `state: stopped`, `tasks: 0`, `ACTIVE_APPS=0`; `modal --profile ahraz-arifuddin container list --json` -> `[]`; `MODAL_SPEND_RECEIPT_STAGE1B.json` logged `active_apps_post_teardown: 1` during the `~6s` `stopping -> stopped` transition inside `finally:`, immediately verified `0` post-exit).
- **Scientific Verdict (Honest Law-4):** **`KG-1B-1 PASS | KG-1B-2 FAIL | KG-1B-3 FAIL | Parent KG-SGQ4-3 FAIL -> Stage-2 GRPO Remains HALTED ($65.00 Saved)`**
  - Scale-invariant dimensionless `G_dual` (`0.020869`), zero-extra-VRAM LoRA-toggle Forward KL (`0.392559`), and tempered `x3/x2/x1` weighting all worked cleanly (`peak_vram = 78.3333 GiB < Stage-1 79.11 GiB`, `val_ce -48.8%`, `0` cheats, `0` accepted axiom violations) and achieved the **highest `Zero-Shot T1` across all 3 arms (`40.00%`, `+8.00 pp`, `p=0.007000`)** alongside **`Pass@1 39.00%` (`+9.00 pp`, `23W/5L`, `p=0.000912`)**, yet `Pass@8` dipped to **`53.00%` (`-5.00 pp` vs `A0`, `-2.00 pp` vs `A2`)**, single-mode collapse reached **`56.84%` (`54/95`)**, and distinct accepted proofs dropped to **`184`**. This cleanly falsifies moderate SFT regularization (`lam*R_dual ~ 0.005`, `beta_kl = 0.10`) on single-GT-proof MLE corpora (`91.8%` single-proof `train.jsonl`) as a cure for `Pass@8` tail-mode collapse (`5/20` Stage-0 `1/8` tail theorems retained vs `6/20` in `A2`).

---

## 1. Pre-Spend Governance & Blinded 2-Arch `H4` (0-Claude) Audit Chain (`SNAP_GONE=1`)

| Round | External Peers (0-Claude, RO Snapshot) | Verdict (`P0\|P1\|P2\|P3`) | Key Closures / Artifact SHA-256 |
| :---: | :--- | :---: | :--- |
| R1 | `devin:swe-2-1-fast` + `hermes:deepseek/deepseek-v4.1-flash-1017` | `HOLD` (`0\|2\|8\|9` & `0\|2\|7\|9`) | Closed `--stage1-variant` non-default guard, sealed Stage-1 overwrite guard, SOP-25 config assertions, support-preserving LW shrinkage, `self.base` router toggle, saved-adapter KL recomputation, gate non-supersession |
| R2 | `devin:swe-2-1-fast` + `hermes:deepseek/deepseek-v4.1-flash-1017` | `HOLD` (`0\|2\|6\|11` & `0\|1\|5\|7`) | Closed all-in settled rate bound (`$6.90/hr`, `timeout=4080s` -> `$7.82 <= $8.00`), `steps=120`, protocol-completion binding, accepted-vs-rejected axiom split, worker SHA re-hash, `36/36 SHA256SUMS` |
| **R3** | **`devin:swe-2-1-fast` (`bfb44661`) + `hermes:deepseek/deepseek-v4.1-flash-1017` (`676d9e80`)** | **`CLEAR_FOR_LIVE_SPEND` (`0\|0\|7\|7` & `0\|0\|7\|8`)** | **`SGQ4_STAGE1B_R3_H4_CLEARANCE.json` (`a04461c4128445a7a3c5a829288f21b2a1abb1db19981a291cbcd1d276d0ff91`), `SNAP_GONE=1`** |

- **Offline Zero-Spend Test Gates:** `test_sgq4_stage1b_sop25.py` `3x -I` bit-exact (`e511f846...`, `5/5` checks incl. exact-$\mathbb{Q}$ `G->cG`/padding invariance through `s=0.15`, central finite-diff `2.16e-7`, chunked FP32 KL parity `0.0`, bit-exact LoRA toggle `0.0`), `test_sgq4_stage1.py` `3x -I` (`36e85caa...`), `test_sgq4_stage0.py` (`30/30` R5 PASS), `aletheia audit-check PASS` (`0` bare asserts, `0` pycache, `0` leaks).

---

## 2. Stage-1B Training, Mechanisms & Isolated Volume Merge (`1x H200 140.4 GiB`)

- **Base & Frozen CPU-PLE:** `Qwen/Qwen4-35B-A3B` BF16 (`grouped_mm`, `use_kernels=False`), `ple_bit_exact_unchanged: true`, `ple_weights_sha256: ab7fe6d209720debc3aaf0db6579c10f23c521c61dade7ca673fa899f0497152`.
- **LoRA & Tempered Zero-Leak Corpus (`payload_sha256: 8f7cae90...`):** `290/290` modules (`40/40` `Qwen4MoeTextTopKRouter` `0.5x`, `20,643,840` trainable FP32 params). `3,538` Apache-2.0/MIT rows (`Apache-2.0: 3,347`, `MIT: 79`; `0` Meta `HOLD_PRIVATE_TOS`, `0` AGPL, `0/0` test/val overlap): `80` adaptive `1..6/8` `x3` (`240`), `25` hard `0/8` GT `x2` (`50`), `3,248` clean `train.jsonl` GT `x1`, `9` trivial `7..8/8` excluded, `32` held-out `val.jsonl`.
- **Optimization & Active SOP-25 Telemetry (`120/120` steps, `protocol_complete=true`, `1,675,176` tok, `train_wall_s=1,637.981s`, `peak_train_vram_gib=78.3333 GiB`):**
  - Train completion-only CE: `0.488751 -> 0.237013`; held-out `val.jsonl` CE: step 0 `0.552101` -> step 30 `0.322308` -> step 60 `0.293275` -> step 90 **`0.282410`** (best restored!) -> step 120 `0.282619` (`-48.8%`).
  - Scale-invariant dimensionless `G_dual` (`dual_gram_weight=0.25`): `dual_gram_penalty_last = 0.020869` (`max = 0.021122`, `weighted = 0.005217`, calibrated on `>=31,050` benign / `>=21,349` target tokens, `fro_diff = 36.897893`).
  - Zero-extra-VRAM LoRA-toggle Forward KL (`kl_beta=0.10`): step-1 `0.000000`, train steps `0.12–0.23`, final restored adapter held-out val `kl_forward_to_base_last = 0.392559` (`weighted = 0.039256`), `kl_reverse_to_base_last = 0.484937`.
- **Isolated Adapter & 8-Shard Merge:** Saved solely to NEW Modal Volume path `/checkpoints/stage1b_sop25_lora/adapter_lora.safetensors` (`sha256: 2c895926ce2349a873f0ae3fa12f53029d73baf58972b639233443ac40c15bde`; `/checkpoints/stage1_sft_lora/` untouched; `WEIGHTS=0` in local git). Merge: `23.829s`, `8/33` shards rewritten, `25/33` symlinked (`ple_shards_modified=0`), `max_abs_delta=0.00308712`, `mean_rms_delta=0.00012521`.

---

## 3. Full 3-Arm Held-Out `test_pure_init` Comparison (`n=200/200`, Exact Same `T=0.7, top_p=0.8, top_k=20`)

| Metric (`n=200`) | `A0` Base (Stage-0) | `A2` Plain-SFT (`G_dual=0`, `x10`) | `A3B` SOP-25 (`G_dual=0.0209`, `KL=0.393`, `x3`) | `A3B vs A0` (`W/L`, McNemar `p`, 95% CI) | `A3B vs A2` (`W/L`, McNemar `p`, 95% CI) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **`Pass@1`** | `60 (30.00%)` | `78 (39.00%)` | **`78 (39.00%)`** | **`+9.00 pp`** (`23W/5L`, **`p=0.000912`**, `[+4.0, +14.5]`) | `0.00 pp` (`8W/8L`, `p=1.000000`, `[-4.0, +4.0]`) |
| **`Zero-Shot (T1)`** | `64 (32.00%)` | `76 (38.00%)` | **`80 (40.00%)`** | **`+8.00 pp`** (`24W/8L`, **`p=0.007000`**, `[+2.5, +13.5]`) | `+2.00 pp` (`12W/8L`, `p=0.503445`, `[-2.5, +6.5]`) |
| **`repair3` (3-Turn)** | `92 (46.00%)` | `101 (50.50%)` | **`94 (47.00%)`** *(T1 80, T2 +10, T3 +4)* | `+1.00 pp` (`13W/11L`, `p=0.838820`, `[-3.5, +6.0]`) | `-3.50 pp` (`9W/16L`, `p=0.229523`, `[-8.5, +1.5]`) |
| **`Pass@8` (Primary)** | **`116 (58.00%)`** | `110 (55.00%)` | **`106 (53.00%)`** *(`+7.0pp` vs `A1`, `p=0.004344`)* | `-5.00 pp` (`10W/20L`, `p=0.098737`, `[-10.5, +0.5]`) | `-2.00 pp` (`4W/8L`, `p=0.387695`, `[-5.5, +1.5]`) |
| **`Union (Pass@8 ∪ repair3)`** | **`121 (60.50%)`** | `114 (57.00%)` | **`110 (55.00%)`** *(4 repair-only)* | `-5.50 pp` (`10W/21L`, `p=0.070756`, `[-11.0, -0.5]`) | `-2.00 pp` (`6W/10L`, `p=0.454498`, `[-6.0, +1.5]`) |
| **Single-Mode (`>=2/8`)** | **`15/96 (15.63%)`** | `50/99 (50.51%)` | **`54/95 (56.84%)`** | `3.64x` (`+41.21 pp`, `KG-1B-2 FAIL`) | `+6.33 pp` |
| **Distinct Proofs (`uniq/acc`)** | **`267` (`46.52%`)** | `198` (`30.23%`) | **`184` (`28.35%`)** | `-31.1%` (`KG-1B-2 FAIL`) | `-7.1%` |
| **Accepted Proofs (`/1,600`)** | `574` | `655` | **`649`** | `+13.1%` | `-0.9%` |
| **`TAMPERED` / `SORRY`** | `279 / 14` | **`0 / 0`** | **`0 / 0`** | `100%` eliminated | identical |
| **Stage-0 `1/8` Tail Kept (`n=20`)** | `20/20` | `6/20` | **`5/20`** | `-15` tail theorems | `-1` |

- **Per-Family `Pass@8` (`A0 -> A2 -> A3B`, `n=40` each):** `swayarnqknormcert 40->39->38 (-5.0pp)`, `cwc_incentre 21->20->19 (-5.0pp)`, `vehicleoperators 19->19->17 (-5.0pp)`, `whitening_orth 19->18->17 (-5.0pp)`, `wscompilercert 17->14->15 (-5.0pp)`.

---

## 4. Independent Local `leanchecker --fresh` Re-Verification (`ORPHAN=0`)

- **Guard:** `host_resource_guard.py --pool lean --min-mem-gib 2.0 --wait-seconds 120 --timeout-seconds 900 --exec` (`workers=1`, `lean_threads=1`, `lean_memory_mb=1536`, `start_new_session=True` + `os.killpg`, `ORPHAN=0`).
- **Result (`artifacts/stage1b_local_reverify_report.json`, `payload_sha256: 71931251342b3208ec3311645ee12cbe54bb86dca92dda83617d1306cd11a683`):**
  - **`203 / 203 (100.0%)` PASS `leanchecker --fresh RC=0`** covering 100% of all `649` Pass@8 + `94` repair3 accepted proofs across all `110` union-solved theorems (`failed_count: 0`, `axiom_violations: 0`, `110/110` RO prefix cache in `26.18s`, total `106.58s`, `peak_self_rss_mib: 94.3 MiB`).
  - `4/1,600` rejected Pass@8 attempts (`c7027a6493e27565 routh_margin_pos_iff` attempts 3, 4, 7, 8) were fail-closed blocked (`verified=false, reward_bp=0, accepted_axiom_violations=0`).

---

## 5. Real Separated H200 NVML Telemetry (`45,527 / 45,527 = 100.0%` Valid) & Settled Spend

| Phase | Valid Samples | Duration (`s`) | Avg / Max Power (`W`) | Mean / Max Temp (`°C`) | Energy (`J` / `Wh`) | Tokens | `J/tok` | `tok/J` |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- | :---: | :---: |
| **Train (`nvml_train`)** | `30,803 / 30,803` | `1,637.96` | `319.846 / 471.926` | `38.50 / 45.0` | `523,894.67 J` (`145.526 Wh`) | `1,675,176` `processed_train_tokens_incl_load_and_gdual` | **`0.312740`** | `3.197544` |
| **Eval (`nvml_eval`)** | `14,724 / 14,724` | `769.22` | `166.284 / 709.045` | `30.47 / 50.0` | `127,909.00 J` (`35.530 Wh`) | `175,645` `generated_eval_tokens_incremental` | **`0.728225`** | `1.373203` |

> **NVML Disclaimer (Verbatim):** *"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."*

- **Exact Settled Modal Spend (`--profile ahraz-arifuddin` ONLY, `mlabs $0`, `ACTIVE_APPS=0`, `containers=[]`):**
  - App `ap-ON4SY1QjZhgVUUTnr5q7Ma` (`2,442.691s` GPU / `2,463.755s` wall): **`$4.611830` exact settled `modal billing report`** (`$3.1071` GPU est / `$3.4219` GPU cons ledger; `$3.39` under `$8.00` cap, `$1.89` under `$6.50` target).
  - Cumulative `EXP-SGQ4-V1 + V1B` (Stage-0 + Stage-1 + Stage-1B): **`$17.751270` exact settled** (`$7.547109 + $5.592331 + $4.611830`; GPU cons ledger `$13.8214 <= $107.00` global cap; `$65.00` Stage-2 GRPO remains saved).
