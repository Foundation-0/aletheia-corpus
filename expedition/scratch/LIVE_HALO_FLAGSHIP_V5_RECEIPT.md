# Live Modal H200 Launch Receipt (v5): HALO Flagship #1 (`Gemma-4-31B-it` + `OrthTriad` + `J_q-CISPO` + Lean `Oracle-Lock`)

- **Worker:** `run-halo-live-v5` (Swarm `#6668`)
- **Date (UTC):** `2026-12-05T14:19Z`
- **Code Anchor (`wc-opti`):** `feat/orthtriad-qsi-gate-p441 @ ad9f2dd1942580963932fd056f6335d432e14565` (`dirty=0`, `pycache=0`; `TMPDIR=TEMP=TMP=/tmp` + `HALO_DATASET_NUM_PROC=1` + `dataset_num_proc: 1` fix from `#6666`)
- **Final Status:** **`BOTH_PHASES_PASSED_COMPLETED_LIVE_RLVR`**
  - **Phase 1 — Live Canary (`smoke-1h`, `--live-modal --confirm-live-spend`):** **`PASS` (`RC=0`, `status: COMPLETED_LIVE_RLVR`, `overall_pass: true`, `138.0s` H200 wall-clock, `8/8` optimization steps, `checkpoint-8` saved).** Verified local POSIX `/tmp` + `dataset_num_proc: 1` resolved v4 `Errno 95` cleanly; produced real non-zero HALO `v1.3.0` offline GRPO metrics (`train_loss=-0.1216`, `positive/pg_objective_mean=+0.4484`, `negative/pg_objective_mean=-0.6306`, `3,957` unmasked tokens), live White Circle P441 event (`http_status=200`, `416 ms`), clean watchdog (`5` polls, `0` errors), and `0` running apps teardown.
  - **Phase 2 — Full Flagship #1 (`flagship1-8h`, `--live-modal --confirm-live-spend`):** **`PASS` (`RC=0`, `status: COMPLETED_LIVE_RLVR`, `overall_pass: true`, `870.8s` H200 wall-clock, `256/256` optimization steps, `epoch: 1.525`, `checkpoint-256` saved).** Completed full 256-step offline GRPO (`loss_type: dapo`, `LoRA r=32/alpha=64`, `244.9M` bf16 params via fused Triton `AdamWBF16`, `58.71 GB` total param memory) on `google/gemma-4-31B-it @ 842da379` (`1188/1188` tensors loaded offline in `22s` at `53.11 it/s`), improving positive/negative unclamped log-prob separation from `-0.166` (step 8) to `+0.229` (`+0.395` nat shift, `111,485` unmasked output tokens seen), with live White Circle P441 event (`http_status=200`, `272 ms`), clean watchdog (`29` polls, `0` errors), and `0` running apps teardown.

---

## 1. Modal App IDs, Run IDs & Volume Checkpoint Paths (`ahraz-arifuddin` ONLY)

- **Modal Billing Profile:** `ahraz-arifuddin` (`$212.00` credit pool; `mlabs` NEVER targeted or touched)
- **Built Modal Image Layers (`ad9f2dd1`):** `im-japJMnXtVtKUx5QtwwJWXB` (`TMPDIR=TEMP=TMP=/tmp`, `HALO_DATASET_NUM_PROC=1`) -> `im-3hhrHSDVxldYZmcalCCOLS` (reused warm on `flagship1-8h`)
- **Phase 1 (`smoke-1h` Canary):**
  - **Modal App ID:** `ap-ruOEkzSHrPr3VO2pGZodin` (`halo-orthtriad-qsi-h200`, `State: stopped`, `Tasks: 0`, `2026-12-05 07:58:37-06:00 -> 08:01:29-06:00`)
  - **Run ID:** `20261205T135901Z_7cb5a59f` (`payload_sha256: 5da14eaba53034f69d4ed675b7e8c75c1033fd9399d02498fbb9d0577b1c6c3a`)
  - **Run Metadata Dir:** `wc-opti-cache:/orthtriad_runs/smoke-1h_meta_20261205T135901Z_7cb5a59f/` (`run_receipt.json`, `train.log`, `orthtriad_smoke-1h_recipe.yaml`)
  - **HALO Output Dir:** `wc-opti-cache:/orthtriad_runs/smoke-1h_out_20261205T135901Z_7cb5a59f/`
  - **Modal Volume Checkpoint Path:** `wc-opti-cache:/orthtriad_runs/smoke-1h_out_20261205T135901Z_7cb5a59f/checkpoint-8` (`adapter_model.safetensors`: `467.1 MiB`, `adapter_config.json`, `trainer_state.json`, `scheduler.pt`, tokenizer & `chat_template.jinja` — weights left on Modal volume, NOT downloaded to host)
- **Phase 2 (`flagship1-8h` Full Flagship #1):**
  - **Modal App ID:** `ap-mzDnQ4ex28xBEHX1KxD5tM` (`halo-orthtriad-qsi-h200`, `State: stopped`, `Tasks: 0`, `2026-12-05 08:02:58-06:00 -> 08:17:44-06:00`)
  - **Run ID:** `20261205T140305Z_f4ddb00a` (`payload_sha256: 481b7f6edca1dacbe1f7180f56e93ac3c0c52bd9bcb314602125580111bddef4`)
  - **Run Metadata Dir:** `wc-opti-cache:/orthtriad_runs/flagship1-8h_meta_20261205T140305Z_f4ddb00a/` (`run_receipt.json`, `train.log`, `orthtriad_flagship1-8h_recipe.yaml`)
  - **HALO Output Dir:** `wc-opti-cache:/orthtriad_runs/flagship1-8h_out_20261205T140305Z_f4ddb00a/`
  - **Modal Volume Checkpoint Path (Flagship #1 Artifact):** `wc-opti-cache:/orthtriad_runs/flagship1-8h_out_20261205T140305Z_f4ddb00a/checkpoint-256` (`adapter_model.safetensors`: `489,841,632 B` / `467.1 MiB`, `adapter_config.json`, `trainer_state.json`, `scheduler.pt`, tokenizer & `chat_template.jinja` — weights left on Modal volume, NOT downloaded to host)

---

## 2. Verified Real Cloud Spend & Mandatory Teardown (`SOP-17`)

- **Real Modal USD Spend Delta (`ahraz-arifuddin`, cap `<= $60.88`):**
  - **Workspace Billing Summary (`modal --profile ahraz-arifuddin billing summary`):**
    - Before launch (`modal_billing_before.txt`): `Metered Cost: $18.80` (`Ephemeral Apps: $18.22`, `Volumes: $0.34`, `Network Egress: $0.25`), `Credits: -$18.22`, `Billed Cost: $0.00`.
    - After `smoke-1h` (`modal_billing_after_smoke1h.txt`): `Metered Cost: $19.11` (`+$0.31` metered; `Ephemeral Apps: $18.53`), `Credits: -$18.53`, `Billed Cost: $0.00`.
    - After `flagship1-8h` (`modal_billing_after.txt`): `Metered Cost: $20.27` (**total workspace metered delta `+$1.47`**, `Ephemeral Apps: $19.69`), `Credits: -$19.69`, `Billed Cost: $0.00`.
  - **Per-App Exact Modal Billing Report (`modal_billing_today_after.txt`):**
    - `ap-ruOEkzSHrPr3VO2pGZodin` (`smoke-1h`): **`$0.20803511`** (script H200 wall-clock estimate `31326227/180000000` = `$0.174035`; cap `$4.54`).
    - `ap-mzDnQ4ex28xBEHX1KxD5tM` (`flagship1-8h`): **`$1.17737668`** (script H200 wall-clock estimate `39532277/36000000` = `$1.098119`; cap `$36.32`).
    - **Combined Exact App Cost:** **`$1.38541179`** (`+$1.47` workspace metered incl. image build/teardown; `$0.00` billed, covered by credits; **2.4%** of `$60.88` cap).
- **Real White Circle HALO API USD Spend Delta (`$500.00` pool, cap `<= $345.00`):**
  - Before (`halo_probe_before.json`): `auth_verified: true`, `default_condition_unlinked_policies: false`, `spent_micros: 0` (`$0.00`), `remaining_micros: 500000000` (`$500.00`), `message_count: 3`.
  - After `smoke-1h` (`halo_probe_after_smoke1h.json`): `spent_micros: 0`, `remaining_micros: 500000000`, `message_count: 4` (`+1` live P441 event, `http_status: 200`, `416 ms`).
  - After `flagship1-8h` (`halo_probe_after.json`): `auth_verified: true`, `default_condition_unlinked_policies: false`, **`spent_micros: 0 -> 0` (`$0.00` delta)**, `remaining_micros: 500000000` (`$500.00` remaining), **`message_count: 3 -> 5`** (`+2` live P441 events on env `23ef9924-f657-4a65-a67d-08a0593e4207` with 3 OrthTriad output policies live-linked).
- **Mandatory Teardown Proof (`0` Active Containers on BOTH Profiles):**
  - `modal --profile ahraz-arifuddin app list --json` (`modal_apps_after.json`): `5` apps listed (`ap-mzDnQ4ex28xBEHX1KxD5tM`, `ap-ruOEkzSHrPr3VO2pGZodin`, plus 3 prior runs), ALL `state: stopped`, `tasks: "0"` (**`0` running apps / `0` active containers**).
  - `modal --profile mlabs app list --json` (`modal_apps_mlabs_after.json`): `[]` (**`0` running apps / `0` active containers**; profile untouched).

---

## 3. Achieved GRPO Training & OrthTriad / Oracle-Lock Metrics

| Metric | Phase 1: `smoke-1h` (`checkpoint-8`) | Phase 2: `flagship1-8h` (`checkpoint-256`) |
| :--- | :---: | :---: |
| **Model & Base Snapshot** | `google/gemma-4-31B-it @ 842da379` (offline RO) | `google/gemma-4-31B-it @ 842da379` (offline RO) |
| **Optimization Steps / Epoch** | `8 / 8` (`epoch: 0.04769`) | `256 / 256` (`epoch: 1.525`) |
| **Train Runtime / Speed** | `43.32s` (`0.185 steps/s`, `0.739 samples/s`) | `776.1s` (`0.330 steps/s`, `1.319 samples/s`, `~3.03s/it`) |
| **Container Wall-Clock** | `138.001s` (`RC=0`, `COMPLETED_LIVE_RLVR`) | `870.755s` (`RC=0`, `COMPLETED_LIVE_RLVR`) |
| **Unmasked Output Tokens Seen** | `3,957` | `111,485` |
| **Loss (`dapo` offline GRPO)** | `-0.1216` | `-0.02979` |
| **`positive/logps_mean` (`std`)** | `-2.399` (`0.9544`) | **`-2.211`** (`1.69`, `+0.188` higher) |
| **`negative/logps_unclamped_mean` (`std`)** | `-2.233` (`1.197`) | **`-2.440`** (`1.855`, `-0.207` lower) |
| **Pos - Neg Unclamped Logp Margin** | `-0.166` | **`+0.229`** (**`+0.395` nat separation gain**) |
| **`negative/logps_mean` (clamped)** | `-0.3426` (`min: -0.6847`, `max: -0.05353`) | `-0.3669` (`min: -1.784`, `max: -0.007207`) |
| **`positive/pg_objective_mean` (`max`)** | `+0.4484` (`0.8251`) | `+0.4514` (`1.01`) |
| **`negative/pg_objective_mean` (`min`)** | `-0.6306` (`-0.9897`) | `-0.6552` (`-1.107`) |
| **`min_log_prob_restriction`** | `-2.688` | `-2.99` |
| **Trainable LoRA / Optimizer** | `244.9M` bf16 (`r=32, alpha=64`), `AdamWBF16`, `58.71 GB` | `244.9M` bf16 (`r=32, alpha=64`), `AdamWBF16`, `58.71 GB` |
| **OrthTriad QSI / Wiring / Dyadic** | `rho_inf=4/7`, `riccati_rho=3/5`, `g3=49/25`, `dyadic=1/1` (`stop_safe=true`), `bus_linf=25`, `rollback=0` | `rho_inf=4/7`, `riccati_rho=3/5`, `g3=49/25`, `dyadic=1/1` (`stop_safe=true`), `bus_linf=25`, `rollback=0` |
| **P441 Live WC Event & Watchdog** | `http_status=200` (`416ms`), `5` polls / `0` errs | `http_status=200` (`272ms`), `29` polls / `0` errs |
| **Lean 38-Thm Bundle Verified** | `true` (`7/7` pinned digests match) | `true` (`7/7` pinned digests match) |

> **Scope Note (Law 4):** Both stage recipes used HALO `v1.3.0`'s default `eval_steps: 500` / `logging_steps: 500`, so `trainer_state.json` records `log_history: []` and no separate post-training held-out generation/eval loop ran inside `grpo/offline`. Real offline GRPO training summary metrics above come directly from HALO's `train.log` / `log/run.log`, and the trained LoRA adapter (`checkpoint-256`, `467.1 MiB`) is persisted on `wc-opti-cache` ready for downstream held-out eval/serving.

---

## 4. Guardrail & Hygiene Proof

- **Zero Secrets Leaked:** `chabi/halo.txt`, `chabi/meta.txt`, and Modal/HF tokens untouched; secret-scrubbed tee logs + post-run regex scan confirmed `0` credential hits across all `36` files in `$HOME/Projects/expedition/scratch/live_halo_flagship_v5/` (only benign volume name `wc-spec-scale-cache`).
- **Zero Code Mutation / Zero Repo Contention:**
  - `wc-opti @ ad9f2dd1942580963932fd056f6335d432e14565` (`dirty=0`, `pycache=0`)
  - `wc-spec @ 7eb8eabfda5b8896c856196fb4e4bb6c2ed1e1c4` (`dirty=0`, `pycache=0`)
  - `wc-showcase @ c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f` (`dirty=0`, `pycache=0`, `wc-showcase#1` untouched)
- **H4 No-Claude & Local Host Guard:** `google/gemma-4-31B-it` only; zero checkpoints loaded on local RTX 3080; zero multi-GB weights pulled to host (only `<900 KiB` total logs/JSON/YAML downloaded).

---

## 5. Evidence Artifacts & SHA-256 Digests (`$HOME/Projects/expedition/scratch/live_halo_flagship_v5/`)

| Artifact | Purpose | SHA-256 |
| :--- | :--- | :--- |
| `dryrun_smoke1h_prelaunch.json` | Pre-launch `$0` `--dry-run` (`smoke-1h`, `ad9f2dd1`, `TMPDIR=/tmp`) | `822b05adbf7e00817a5ce5452bb95a4435c7fde7afd2a7518d6ae1e360dfac6b` |
| `dryrun_flagship1_prelaunch.json` | Pre-launch `$0` `--dry-run` (`flagship1-8h`, `ad9f2dd1`, `TMPDIR=/tmp`) | `ddee22a410120ab54b7daa18d1c3d2a8bb438eca4908a93021f91b85021caa3c` |
| `smoke_1h.log` | Secret-scrubbed Modal `smoke-1h` stdout/stderr (`ap-ruOEkzSHrPr3VO2pGZodin`, `RC=0`) | `7576b3a7620468fee048f8936036f2e186e02ed4ea70fc20a8abc97ffa560b55` |
| `flagship1_8h.log` | Secret-scrubbed Modal `flagship1-8h` stdout/stderr (`ap-mzDnQ4ex28xBEHX1KxD5tM`, `RC=0`) | `a7c3c4a36f689b58b8422e192522d8f97a5473600ee69c9ba0d7d7bb9f7c1c9b` |
| `halo_probe_before.json` | Pre-launch WC probe (`spent_micros: 0`, `message_count: 3`, `unlinked: false`) | `1adf61e0fe44dd9d0a489c266aba5a0932d1007a8617a2552b3b8a04a6f6ec37` |
| `halo_probe_after_smoke1h.json` | Post-canary WC probe (`spent_micros: 0`, `message_count: 4`, `$500.00` rem) | `92db76f3e93faa22168b41fd97e0e213f0432c969524f5756be114acab97d867` |
| `halo_probe_after.json` | Post-flagship WC probe (`spent_micros: 0`, `message_count: 5`, `$500.00` rem) | `1e5eefa0c1414946eed151c0e875c58aec23b159ffec821ac74f32031f8c54a7` |
| `modal_billing_before.txt` | Pre-launch `ahraz-arifuddin` billing (`Metered: $18.80`, `Billed: $0.00`) | `39a2e2cf6dd80fa10d1197da0a5084a80d8ba98ed1e0f5b4b438870d0c450c03` |
| `modal_billing_after_smoke1h.txt` | Post-canary `ahraz-arifuddin` billing (`Metered: $19.11`, `+$0.31`) | `8285e07813635b924dcbe94214159df14196ff1f4680d7110ee986673c28a11e` |
| `modal_billing_after.txt` | Post-flagship `ahraz-arifuddin` billing (`Metered: $20.27`, `+$1.47`, `Billed: $0.00`) | `96eb4f83d2c479c670072b0d1b9dfaf811e62886c666fb4e706e2fb5fe4b81e4` |
| `modal_billing_today_after.txt` | Per-app report (`smoke-1h: $0.20803511`, `flagship1-8h: $1.17737668`) | `d831761b9ea7dd6a6afae22a926b8062f35368556a66180168955c4ad33669f2` |
| `modal_apps_before.json` | Pre-launch `ahraz-arifuddin` apps (`3` stopped, `0` running) | `a304a389dc11aa60aacb480a6b920bced23d8decb8ef29093b3893bb94619bab` |
| `modal_apps_after_smoke1h.json` | Post-canary `ahraz-arifuddin` apps (`4` stopped, `0` running) | `fbc0d893e0fb22f5a74d057424ff099674c0eae31de64825423e2217bcb5c97d` |
| `modal_apps_after.json` | Final `ahraz-arifuddin` apps (`5` stopped, `0` running) | `d49c60253b9be468273ae71f5f893f378e53184b2a1892e649155fa54a8e4420` |
| `modal_apps_mlabs_before.json` | Pre-launch `mlabs` apps (`[]`, `0` running) | `37517e5f3dc66819f61f5a7bb8ace1921282415f10551d2defa5c3eb0985b570` |
| `modal_apps_mlabs_after.json` | Final `mlabs` apps (`[]`, `0` running, untouched) | `37517e5f3dc66819f61f5a7bb8ace1921282415f10551d2defa5c3eb0985b570` |
| `vol_smoke1h/meta/run_receipt.json` | Remote `smoke-1h` receipt (`COMPLETED_LIVE_RLVR`, `RC=0`) | `0439acbf5d4b9c01cef2b46d16fb5f103c5a3db59b5094e50ac01f6775b70a93` |
| `vol_smoke1h/meta/train.log` | Remote `smoke-1h` `halo launch` log (`8/8` steps, `train_loss=-0.1216`) | `bf52e01b1054d876325286d7d6f49926a13cb36b4e896e2714a14f55ec9692ff` |
| `vol_smoke1h/out/trainer_state.json` | `smoke-1h` `checkpoint-8` HuggingFace `trainer_state.json` | `99edb349f408e5260017bd4a2d9ff2071efdaee14b6700056339761cd6dd819b` |
| `vol_smoke1h/ckpt8_ls.json` | Volume listing proving `checkpoint-8` (`adapter_model.safetensors`, 9 files) | `c25dc096fbca48dd6f2fa73eed8985a946070e822c56bb41f73fcb0360513fab` |
| `vol_flagship1/meta/run_receipt.json` | Remote `flagship1-8h` receipt (`COMPLETED_LIVE_RLVR`, `RC=0`) | `bc9fc7decaa16823f1484ee539f6fe44dc1bb222df83935b8e43223bd649a748` |
| `vol_flagship1/meta/train.log` | Remote `flagship1-8h` `halo launch` log (`256/256` steps, `train_loss=-0.02979`) | `9d51f524bad32775cad04ca8966ee8de219a79f85d562845dc80dfc0222adbdc` |
| `vol_flagship1/meta/orthtriad_flagship1-8h_recipe.yaml` | Airlock-screened HALO `v1.3.0` recipe (`max_steps: 256`, `dataset_num_proc: 1`) | `7a949ad7c3cc9071a8308730fad6a6ab05a1690f9c9ffaf4edd871cb7d20ecf6` |
| `vol_flagship1/out/trainer_state.json` | `flagship1-8h` `checkpoint-256` `trainer_state.json` (`global_step: 256`) | `93c15403279b550175cd14c27b0e389512ef2953e611bc794344f33c7e3e6c97` |
| `vol_flagship1/out/adapter_config.json` | `flagship1-8h` LoRA adapter config (`r=32`, `alpha=64`, `CAUSAL_LM`) | `ac92b739c36a4231a622ee930b0a8713bd7d4f55adafe72b11510364d4806b85` |
| `vol_flagship1/ckpt256_ls.json` | Volume listing proving `checkpoint-256` (`adapter_model.safetensors`, 9 files) | `43c1c018cda733e17e54779710c1319a62b5db836b2eb6ec729f594d9bea1e9b` |
