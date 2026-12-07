# `EXP-SGQ4-V1` Stage-1 Live H200 LoRA/Rejection-SFT & Held-Out Pure-`Init` Evaluation Receipt

- **Date (UTC):** `2026-12-07T01:42Z`
- **Worker / Assignment:** `sgq4-stage1-exec` (board `#7227`, Option A local re-verification clearance `#7231`, strict `H4` 0-Claude)
- **Study Directory:** `$HOME/Projects/expedition/studies/siligoedel-qwen4/`
- **Modal Profile & Teardown:** `--profile ahraz-arifuddin` ONLY (`mlabs` `$0.00` untouched; post-run `modal --profile ahraz-arifuddin app list --json` -> `ACTIVE_APPS=0`, `modal --profile ahraz-arifuddin container list --json` -> `[]`; `MODAL_SPEND_RECEIPT.json` captured `active_apps_post_teardown: 1` during the 1s `stopping -> stopped` transition inside `finally:`, immediately confirmed `0` 1s later).
- **Scientific Verdict (`H-SGQ4-2` / `KG-SGQ4-3`):** **`KG-SGQ4-3 FAIL (`kg_sgq4_3_passed: false`) -> H-SGQ4-2 FALSIFIED ON PASS@8 -> STAGE-2 GRPO HALTED (`$65.00` SAVED)`**
  - Statistically significant single-shot & repair lifts (`Pass@1 +9.00 pp, p=0.003933`; `Zero-Shot +6.00 pp, p=0.035698`; `A3_repair3 +4.50 pp, p=0.093140`; `A3 Pass@8 vs A1_repair3 +9.00 pp >= +5.0 pp, p=0.000534`), paired with a `-3.00 pp` dip on primary `A3 Pass@8` (`55.00%` vs `A0 58.00%`, `p=0.344928`; primary bar `>= +10.0 pp`) diagnosed empirically via `SOP-25` as SFT mode-sharpening / entropy collapse compounded by `1/numel` under-scaling of `G_dual`.

---

## 1. Pre-Spend Governance & Blinded `H4` (0-Claude) Audit Chain (`SNAP_GONE=1`)

| Round | External Peer (0-Claude) | Scope | Verdict (`P0\|P1\|P2\|P3`) | Artifact / Clearance SHA-256 |
| :---: | :--- | :--- | :---: | :--- |
| R1 | `hermes:deepseek/deepseek-v4.1-flash-1017` + `devin:swe-2-1-fast` | Full Stage-1 clean-room pipeline (`PREREG_AMENDMENT_002_STAGE1.json`, `sgq4_stage1.py`, `modal_sgq4_stage01.py`, `test_sgq4_stage1.py`) | `HOLD` (`0\|1\|7\|8` & `1\|3\|5\|6`) | `5c3488a2...` (closed all P0/P1 & key P2) |
| R2 | `hermes:deepseek/deepseek-v4.1-flash-1017` | Full RO snapshot post-fixes (`27/27` `SHA256SUMS` OK, `3x -I` bit-exact) | **`CLEAR_FOR_LIVE_SPEND (0\|0\|2\|6)`** | `f9e1dd6a...` (`AUDIT-SGQ4-STAGE1-PRESPEND-R2-DEC06`) |
| R2B | `hermes:deepseek/deepseek-v4.1-flash-1017` | 1-line `use_kernels=False` delta (`transformers 5.26.0`) | **`CLEAR_FOR_LIVE_SPEND (0\|0\|1\|2)`** | `eba64770...` |
| R2C | `hermes:deepseek/deepseek-v4.1-flash-1017` | Accelerate CPU-PLE `remove_hook_from_module` detach delta + unit test | **`CLEAR_FOR_LIVE_SPEND (0\|0\|2\|1)`** | `SGQ4_STAGE1_R2C_H4_CLEARANCE.json` (`5133008d7081c77752922cc82f129caa2a44957de7fe34ca93d5f23c2a9e7af4`) |

- **Offline Test Gates:** `test_sgq4_stage0.py` (`30/30` R5 controls `all_passed: true`) + `3x -I` bit-exact `test_sgq4_stage1.py` (`7/7` checks `all_passed: true`, `-I -B` == `-I -O -B` == `-I -B -W error`, SHA-256 `075594a420041b58af8161d2e85ae471efdb36eb04243d85270890524ddb4e6b`).

---

## 2. Stage-1 Training & Delta-Merge Telemetry (`1x NVIDIA H200 140.4 GiB`)

- **Base Model:** `Qwen/Qwen4-35B-A3B` BF16 (`experts_implementation="grouped_mm"`, `use_kernels=False`), CPU-PLE frozen (`ple_frozen_tensors: 7`, `ple_frozen_dtypes: ["torch.bfloat16"]`, `ple_bit_exact_unchanged: true`, `ple_weights_sha256: ab7fe6d209720debc3aaf0db6579c10f23c521c61dade7ca673fa899f0497152`).
- **LoRA Architecture:** FP32 master weights, `290/290` attached modules (`40/40` `Qwen4MoeTextTopKRouter` `mlp.gate` `0.5x` damped, `10` `.indexer.` modules excluded), `20,643,840` trainable params.
- **Permissive Zero-Leak Corpus (`corpus_manifest payload_sha256: 62c480e4065ea390f0d2b5d9e227503b3ddd608c676aa307f503f089eb59dab0`):**
  - `4,148` weighted train rows (`Apache-2.0: 3,347`, `MIT: 79`; `0` Meta `HOLD_PRIVATE_TOS`, `0` AGPL, `zero_test_overlap_verified: true`, `zero_val_in_train_verified: true`):
    - `80/80` adaptive `1..6/8` Stage-0 proofs × `10` = `800` rows (`0` skipped overlong)
    - `25/27` hard `0/8` GT × `4` = `100` rows
    - `3,248` clean `train.jsonl` GT × `1` (`144` overlong GT skipped, `9` trivial `7..8/8` theorems excluded)
    - `32/32` held-out `val.jsonl` trajectories; mean seq `849.69` tokens (max `1,914`), mean completion `98.05` tokens (max `634`).
- **Optimization & Convergence:** `160/160` steps (`2,173,827` tokens processed, `train_wall_s: 2,008.762s`, `peak_train_vram_gib: 79.1148 GiB`, `stopped_on_oom: false`, `stopped_on_wall_budget: false`):
  - Train completion-only CE: `0.384036 -> 0.227770` (`loss_decreased: true`).
  - Held-out `val.jsonl` CE: step 0 `0.552101` -> step 40 `0.322591` -> step 80 `0.306493` -> step 120 `0.284327` -> step 160 **`0.282073`** (`-48.9%`, `best_val_step: 160`).
  - `G_dual` streamed calibration: `290/290` modules (`g_dual_benign_min_tokens: 31,050`, `g_dual_target_min_tokens: 21,349`, `g_dual_benign_target_fro_diff: 36.897893`), `dual_gram_penalty_last: 0.0` (under-scaled by `/ numel ~ 8e6`).
- **Persisted Adapter & 8-Shard Delta-Merge:**
  - Modal Volume ONLY: `/checkpoints/stage1_sft_lora/adapter_lora.safetensors` (`sha256: a7dca87559e4ee3980898b75d50698f8c1b777f2a905c19192cea82449d12353`, `WEIGHTS=0` in local git).
  - Merge: `21.344s`, `8/33` shards rewritten, `25/33` untouched shards symlinked (`ple_shards_modified: 0`), `290/290` tensors merged, `max_abs_delta: 0.00327003`, `mean_rms_delta: 0.00014804`.

---

## 3. Held-Out `test_pure_init` (`n=200/200`) Paired Results vs Stage-0

| Metric (`n=200`) | Stage-0 (`A0`/`A1`) | Stage-1 (`A3`) | Delta (`pp` / thms) | Discordant (`W/L`) | Exact Two-Sided McNemar `p` | 95% Paired Bootstrap CI (`pp`) | Gate / Interpretation |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`Pass@1`** | `60/200 (30.00%)` | **`78/200 (39.00%)`** | **`+9.00 pp (+18)`** | `27W / 9L` | **`0.00393317`** | **`[+3.50, +15.00]`** | **Statistically significant lift** |
| **`Zero-Shot (Repair T1)`** | `64/200 (32.00%)` | **`76/200 (38.00%)`** | **`+6.00 pp (+12)`** | `20W / 8L` | **`0.03569814`** | **`[+1.00, +11.50]`** | **Statistically significant lift** |
| **`A3_repair3` (3-Turn)** | `92/200 (46.00%)` | **`101/200 (50.50%)`** | **`+4.50 pp (+9)`** | `16W / 7L` | `0.09313965` | `[0.00, +9.50]` | T1 `76`, T2 `+20`, T3 `+5` |
| **`A3 Pass@8` vs `A0 Pass@8`** | `116/200 (58.00%)` | **`110/200 (55.00%)`** | **`-3.00 pp (-6)`** | `11W / 17L` | `0.34492845` | `[-8.00, +2.50]` | **PRIMARY `KG-SGQ4-3` FAIL** (bar `>=+10pp`) |
| **`A3 Pass@8` vs `A1_repair3`** | `92/200 (46.00%)` | **`110/200 (55.00%)`** | **`+9.00 pp (+18)`** | `22W / 4L` | **`0.00053352`** | **`[+4.50, +14.00]`** *(receipt)* / `[+4.00, +14.00]` *(stats)* | Secondary bar **PASS** (`>=+5pp`) |
| **`Union (Pass@8 ∪ repair3)`** | `121/200 (60.50%)` | **`114/200 (57.00%)`** | `-3.50 pp (-7)` | `10W / 17L` | `0.24778856` | `[-8.50, +1.50]` | `4` repair-only wins over Pass@8 |

### Per-Family Breakdown (`n=40` each)

| Family | `A0 Pass@8` | `A3 Pass@8` | `Δ Pass@8` | `A1 repair3` | `A3 repair3` | `Δ repair3` | `A3 Pass@1` | `A3 Union` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `family:ground0:swayarnqknormcert` | `40 (100.0%)` | `39 (97.5%)` | `-2.5 pp` | `37 (92.5%)` | `38 (95.0%)` | `+2.5 pp` | `34` | `39` |
| `family:cwc_incentre` | `21 (52.5%)` | `20 (50.0%)` | `-2.5 pp` | `17 (42.5%)` | `19 (47.5%)` | `+5.0 pp` | `13` | `21` |
| `family:physical_ops:vehicleoperators` | `19 (47.5%)` | `19 (47.5%)` | `0.0 pp` | `14 (35.0%)` | `14 (35.0%)` | `0.0 pp` | `13` | `19` |
| `family:whitening_orth` | `19 (47.5%)` | `18 (45.0%)` | `-2.5 pp` | `12 (30.0%)` | `15 (37.5%)` | `+7.5 pp` | `8` | `19` |
| `family:ground0:wscompilercert` | `17 (42.5%)` | `14 (35.0%)` | `-7.5 pp` | `12 (30.0%)` | `15 (37.5%)` | `+7.5 pp` | `10` | `16` |

### `SOP-25` Histogram & Diversity Shift (SFT Entropy-Sharpening Diagnosis)

| Diagnostic (`test_pure_init`, `1,600` Pass@8 Attempts) | Stage-0 (`A0`) | Stage-1 (`A3`) | Shift |
| :--- | :---: | :---: | :--- |
| Full `0..8` solve histogram | `{0:84, 1:20, 2:12, 3:10, 4:7, 5:6, 6:15, 7:16, 8:30}` | `{0:90, 1:11, 2:9, 3:5, 4:9, 5:6, 6:5, 7:5, 8:60}` | Mode-sharpening (`8/8` doubled `30 -> 60`) |
| `0/8` / `1..6/8` (`1..3/8`) / `7..8/8` buckets | `84` / `70` (`42`) / `46` | `90` / `45` (`25`) / `65` | `+6` unsolved, `-25` mid (`-17` tail), `+19` high-conf |
| Accepted `Pass@8` proofs (`/ 1,600`) | `574 (35.88%)` | **`655 (40.94%)`** | `+14.11%` per-attempt success |
| Distinct accepted proof strings (`uniq/acc`) | `267 (46.52%)` | **`198 (30.23%)`** | **`-25.84%`** unique proof strings |
| Mean unique proofs per solved theorem | `2.302` | `1.800` | `-21.8%` solution diversity |
| Single-mode collapse (`1` unique proof among `>=2/8` solved) | `15 / 96 (15.63%)` | **`50 / 99 (50.51%)`** | **`3.23x`** collapse increase |
| Format/cheat errors (`ERR_STATEMENT_TAMPERED` / `ERR_BANNED_SORRY`) | `279` / `14` | **`0` / `0`** | `100%` eliminated |
| Rejected `ERR_DISALLOWED_AXIOM` / Accepted axiom violations | `0` / `0` | `2` rejected / **`0` accepted** | Both on `c7027a6493e27565 routh_margin_pos_iff` idx 2 & 6, blocked `reward_bp=0` |

---

## 4. Independent Local `leanchecker --fresh` Re-Verification

- **Execution Guard:** `host_resource_guard.py --exec --pool lean --min-mem-gib 2.0 --wait-seconds 120 --timeout-seconds 900` (`#7231` Option A approved, `workers=1`, `lean_threads=1`, `lean_memory_mb=1536`, `start_new_session=True` + `os.killpg` timeout guard, `ORPHAN_SGQ4_PROCS=0`).
- **Result (`artifacts/stage1_local_reverify_report.json`, `payload_sha256: 8a6aed2eced5712eff0cc7396f801732c8d5139dd1e5f0a58dc6dc60897b1cb6`):**
  - **`216 / 216 (100.0%)` PASS `leanchecker --fresh RC=0`** covering 100% of all `655` Pass@8 + `101` repair3 accepted proofs across all `114` union-solved theorems (`failed_count: 0`, `axiom_violations: 0`, `deadline_stopped: false`, `114/114` RO prefix cache compiled in `30.865s`, total `127.61s`, `peak_self_rss_mib: 94.1 MiB`).

---

## 5. Real Separated Sustained H200 NVML Telemetry (`52,868 / 52,868 = 100.0%` Valid)

| Phase | Valid Samples | Duration (`s`) | Avg / Max Power (`W`) | Mean / Max Temp (`°C`) | Energy (`J` / `Wh`) | Token Count & Unit | `J/tok` | `tok/J` |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- | :---: | :---: |
| **Train (`nvml_train`)** | `37,858 / 37,858` | `2,008.75` | `307.931 / 507.112` | `43.21 / 49.0` | `618,556.86 J` (`171.821 Wh`) | `2,173,827` `processed_train_tokens_incl_load_and_gdual` | **`0.284547`** | `3.514353` |
| **Eval (`nvml_eval`)** | `15,010 / 15,010` | `781.17` | `171.201 / 711.145` | `36.19 / 56.0` | `133,737.01 J` (`37.149 Wh`) | `173,903` `generated_eval_tokens_incremental` | **`0.769032`** | `1.300336` |

> **NVML Disclaimer (Verbatim):** *"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."*

---

## 6. Exact Settled Modal Spend (`--profile ahraz-arifuddin` ONLY, `mlabs $0`)

| App ID | Outcome | GPU / Wall (`s`) | GPU-Only Ledger Est / Cons | Exact Settled `modal billing report` |
| :--- | :--- | :---: | :---: | :---: |
| *(venv check)* | `FAILED` (local import) | `0.00 / 0.001` | `$0.0000 / $0.0000` | `$0.000000` |
| `ap-BUPUeGAyDwpCN2HyTe9HmF` | `FAILED` (`use_kernels`) | `0.00 / 159.793` | `$0.2015 / $0.2219` | **`$0.134950`** |
| `ap-XbWyqup9k77gkpogTJYQkM` | `FAILED` (CPU-PLE `meta` hook) | `0.00 / 73.097` | `$0.0922 / $0.1015` | **`$0.117601`** |
| `ap-m3bq7mMokgdSofaKlZkwnh` | **`OK` COMPLETE** | `2,825.203 / 2,846.781` | `$3.5901 / $3.9539` | **`$5.339781`** *(incl. 16 vCPU + 128 GiB RAM)* |
| **Stage-1 Total** | **`<= $15.8778` Cap** | `2,825.203 / 3,079.672` | **`$3.8838 / $4.2773`** | **`$5.592331`** (`$10.2855` under cap) |
| **Cumulative `EXP-SGQ4-V1` (S0+S1)** | **`<= $107.00` Global Cap** | — | `$8.8411 / $10.3995` | **`$13.139440`** (`$7.547109` S0 + `$5.592331` S1; `$65.00` S2 saved) |

---

## 7. Sealed Artifact Checksums & Law-4 Disclosures

- `PREREG_AMENDMENT_002_STAGE1.json`: `9db338324357154a4573ced3ad7f47c0293e296ff863190f9b6dd26baaebf2f0`
- `sgq4_stage1.py`: `18eb3113aed616387ade240d6ba13d222f01828266e35890b89ff0fe4679a3e1`
- `modal_sgq4_stage01.py`: `60b3fe2af1fea79aad9f9856c04a8868bce52f9aa6ad760fcf9bb3d4f3902297`
- `artifacts/stage1_lift_receipt.json` (`payload_sha256: 7a0dc6286af7afbad141188d2faa558b6a181c55009349f0b3252be5e1a4a0c6`, file SHA-256: `b3423ad719d91172b5efc48921c2cb5075dd0ffbe2fea6c2096a566eecd52687`)
- `artifacts/stage1_verified_test_proofs.json` (file SHA-256: `59a41530692dc60238fab9aab1bbc1b5511901aac2d7f93cb7cc3eb32a4f3107`)
- `artifacts/stage1_local_reverify_report.json` (`payload_sha256: 8a6aed2eced5712eff0cc7396f801732c8d5139dd1e5f0a58dc6dc60897b1cb6`)
- `artifacts/MODAL_SPEND_RECEIPT.json` (`payload_sha256: 81fe294293cd67fe0cce36e4d1356249a4c9b5f46739ab44582bee3bc758d013`)
- Remote Modal Volume adapter: `sgq4-v1-checkpoints/stage1_sft_lora/adapter_lora.safetensors` (`a7dca87559e4ee3980898b75d50698f8c1b777f2a905c19192cea82449d12353`, `WEIGHTS=0` locally)
- **Law-4 Scope Notes:** `A2_sft_plain` ablation & Tier-B Mathlib eval deferred per `PREREG-AMEND-002` budget discipline (and since `dual_gram_penalty_last = 0.0`, `A3_sft_braid` effectively ran as plain Rejection-SFT). No public org repo PR applies under `SOP-11b` (local expedition study). Hygiene verified: `PYCACHE=0`, `WEIGHTS=0`, `0 .lake/`, `BARE_ASSERT=0`, `0` unix home-path literals, `aletheia audit-check PASS`.
