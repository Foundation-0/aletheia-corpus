# Live Modal H200 Receipt: HALO Co-Entry #2 (`Muse-Glimmer-30B` `coentry2-3h`) + Flagship #1 Eval Canary

- **Worker:** `run-halo-eval-and-c2` (Swarm `#6726`, updated `#6742`)
- **Date (UTC):** `2026-12-05T16:08Z`
- **Code Anchor (`wc-opti`):** `feat/orthtriad-qsi-gate-p441 @ 14df69e7d855b29983e89282dd9413929499db89` (`R10 CLEAR_FOR_LIVE_SPEND`, `dirty=0`, `pycache=0`, `0` `halo-private` files committed)
- **Overall Execution Summary:**
  - **Stage A — Flagship #1 (`google/gemma-4-31B-it` `checkpoint-256`) `--smoke-eval --max-modal-usd 1.00` Canary (`ap-imG04iOgwuHS4dR0OE4Zct`):** **`FAILED_STOPPED_FAIL_CLOSED`** (`RC=1`, `OrthTriadError: ERR_MODAL_WALLCLOCK_CAP_EXCEEDED: eval Modal spend $1.00 exceeded cap $1.00 (elapsed_ms=795311)`). Loaded `1188/1188` tensors in `34s`, then `32` sequential `bs=1` `model.generate(max_new_tokens=256)` calls under `gemma4-reasoning-effort.jinja` default thinking mode exceeded the `792s` cap before White Circle API scoring (`0` WC calls, `$0.00` WC spend). `--full-eval` skipped (`SKIPPED_PER_COORDINATOR_6742`).
  - **Stage B — Co-Entry #2 (`meta-models/Muse-Glimmer-30B`, `coentry2-3h`, `<=$13.62` Modal Cap, `ap-0ygxpwM8r2yT6oUZaBVzGz`):** **`COMPLETED_LIVE_RLVR`** (`RC=0`, `overall_pass: true`, `349.906s` container wall-clock / `253.6s` train runtime, **`96/96` optimization steps**, `epoch: 0.2177`, `checkpoint-96` saved on `wc-opti-cache`). Supersedes prior pre-R9 `ad9f2dd1` / `bafda3dc` failure (`FileNotFoundError: muse-glimmer-reasoning-effort.jinja`).
  - **Stage C — Co-Entry #2 Base-vs-LoRA Held-Out Eval:** **`SKIPPED_PER_COORDINATOR_6742`** (eval harness being upgraded to batched H200 generation prior to running full Flagship #1 and Co-Entry #2 evals).

---

## 1. Stage B Live Co-Entry #2 (`Muse-Glimmer-30B`, `coentry2-3h`) — Passed Artifacts & Metrics

### Modal App, Run ID & Volume Checkpoint (`ahraz-arifuddin` ONLY)
- **Modal Profile:** `ahraz-arifuddin` (`mlabs` NEVER touched or billed)
- **Modal App ID:** `ap-0ygxpwM8r2yT6oUZaBVzGz` (`halo-orthtriad-qsi-h200`, `state: stopped`, `tasks: "0"`, `2026-12-05 10:00:57-06:00 -> 10:07:57-06:00`)
- **Image Build:** `im-SnqdbSSpMEA1n4FdO1wBFq` (`public.ecr.aws/whitecircle/halo:hopper-1.3.0` + SHA-pinned `halo-private @ 2e91de0e3aab1387d608845ecc3ec119c7924775` build-time overlay)
- **Run ID:** `20261205T160200Z_4e0b88c8` (`payload_sha256: 34415419df30955e8933804c6a37a74fb4a6e57b81b0ba8ee3c593de54821320`)
- **Run Metadata Dir:** `wc-opti-cache:/orthtriad_runs/coentry2-3h_meta_20261205T160200Z_4e0b88c8/` (`run_receipt.json`, `train.log`, `orthtriad_coentry2-3h_recipe.yaml`)
- **HALO Output Dir:** `wc-opti-cache:/orthtriad_runs/coentry2-3h_out_20261205T160200Z_4e0b88c8/`
- **Modal Volume Checkpoint Path:** `wc-opti-cache:/orthtriad_runs/coentry2-3h_out_20261205T160200Z_4e0b88c8/checkpoint-96` (`9` files verified via `modal volume ls --json`: `adapter_model.safetensors` `383,495,376 B` [`365.73 MiB`], `adapter_config.json` `1,321 B`, `trainer_state.json` `767 B`, `scheduler.pt` `1,465 B`, `tokenizer.json` `28,129,996 B`, `tokenizer_config.json` `79,984 B`, `processor_config.json` `1,140 B`, `chat_template.jinja` `10,774 B`, `README.md` `5,402 B` — **weights retained on Modal volume, `0` weights downloaded to host**)

### Container Pre-Launch & Runtime Verification Gates
- **Lean 38-Theorem Oracle-Lock:** `lean_38thm_bundle_verified: true` (`7/7` pinned digests verified).
- **SHA-Pinned `halo-private @ 2e91de0e` Runtime Overlay:** `overall_pass: true` (`manifest_sha256: 115edd9993a147c0f91b1186459f477b353b538ef849a828eaad9f57996d669d`, `9/9` file digests, `gemma4_compatible: true`, `muse_glimmer_compatible: true`, `MuseHeadTransform`, `muse_glimmer_text`, `muse-glimmer-reasoning-effort.jinja` `<|eom|>`/`<|eot|>`).
- **Offline Weight Resolution:** `resolution_mode: local_rw_snapshot`, `offline_mode: true`, `resolved_model_name_or_path: /opti_vol/hf_home/hub/models--meta-models--Muse-Glimmer-30B/snapshots/1297fd7dfeac4598948a5d15886968435c81c2b7`, **`1436/1436` tensors loaded in `28s` (`49.94 it/s`)**.
- **Datasets:** `491` train rows (`sha256:14999d1de4a474812a01eadb1be5faaea57d0ff12c08050a1c02802cf166d5fe`, `491` non-zero variance) -> `441` train (`1,764` examples) + `50` test (`200` examples); `113` held-out eval rows (`sha256:2e99cc6a147d444cf58ce42245f755cb64768156d4c8f8919890e95760b1b21b`).
- **OrthTriad & P441 Live Dispatch:** `qsi_certification`: `rho_inf_q=4/7`, `min_slack=6`, `wiring_certification`: `riccati_rho_q=3/5`, `riccati_g3_q=49/25`, `dyadic_stop_safe: true`, `anchor_rollback_count: 0`, `bus_step_linf: 25`, `p441_action: STAGE3_PACED_HALO_LIVE`, `http_status: 200` (`222 ms`) on env `23ef9924-f657-4a65-a67d-08a0593e4207` with all `3` OrthTriad policies attached (`63ce5b7f-0a80-4d64-8e16-dfb93893ff2c`, `0db9e9c1-8813-4436-84b8-17c50db45c1e`, `61c9be95-4237-42a5-ab4f-ec390a548e2a`).
- **Watchdog:** `12` credit polls, `0` credit poll errors, `delta_spent_micros: 0`, `watchdog_terminated: false`, `process_group_isolated: true`.

### Achieved Co-Entry #2 GRPO Training Metrics (`train.log:5750-5766` & `run_receipt.json`)
| Metric | Co-Entry #2 (`coentry2-3h`, `checkpoint-96`) |
| :--- | :---: |
| **Base Model & Revision** | `meta-models/Muse-Glimmer-30B @ 1297fd7dfeac4598948a5d15886968435c81c2b7` (`local_rw_snapshot`) |
| **Total / Trainable Params** | `29,968,319,488` (`55.82 GB` bf16) / `191,692,800` LoRA (`0.64%`, `r=32`, `alpha=64`, `dropout=0.05`) |
| **Optimizer & Loss** | `AdamWBF16` (stochastic rounding, `6 B/param`) / `dapo` (`min_log_prob: -0.5 -> -3.0`, `lr=5.0e-06` cosine) |
| **Optimization Steps / Epoch** | **`96 / 96`** (`epoch: 0.2177` [`0.21768707482993196` in `trainer_state.json`]) |
| **Train Runtime / Speed** | **`253.6s`** (`0.378 steps/s`, `1.514 samples/s`, `~2.49s/it`) |
| **Container Wall-Clock** | **`349.906s`** (`349,906 ms`, `RC=0`, `COMPLETED_LIVE_RLVR`) |
| **Unmasked Output Tokens Seen** | **`19,775`** |
| **Loss (`dapo` offline GRPO)** | **`-0.04531`** |
| **`positive/logps_mean` (`std`)** | **`-1.775`** (`0.3096`, `min: -2.424`, `max: -1.286`) |
| **`negative/logps_unclamped_mean` (`std`)** | **`-2.25`** (`0.4203`, `min: -2.966`, `max: -1.326`) |
| **Pos - Neg Unclamped Logp Margin** | **`+0.475` nats** (`-1.775 - (-2.25)`) |
| **`negative/logps_mean` (clamped)** | **`-0.7429`** (`min: -1.515`, `max: -0.1574`) |
| **`positive/pg_objective_mean` (`max`)** | **`+0.5827`** (`std: 0.3207`, `min: 0.2118`, `max: 1.008`) |
| **`negative/pg_objective_mean` (`min`)** | **`-0.4713`** (`std: 0.285`, `min: -0.9922`, `max: -0.1524`) |
| **`min_log_prob_restriction`** | **`-2.974`** |

> **Scope Note (Law 4):** `coentry2-3h` used HALO's default `logging_steps: 500` / `eval_steps: 500` (`> max_steps=96`), so `trainer_state.json` records `log_history: []` and held-out generation evaluation is deferred to the batched eval harness (`#6742`). Summary training metrics come directly from HALO's streamed `train.log:5766` on `wc-opti-cache`. Prior pre-R9 `ad9f2dd1` attempt (`ap-ftJcKZXKQLnWiSIEqI25SO`, run `20261205T142558Z_bafda3dc`) had failed at `tokenizer_setup.py:110` before the R9/R10 `halo-private @ 2e91de0e` build-time overlay was added (`$0.60973578` settled today).

---

## 2. Stage A Flagship #1 (`Gemma-4-31B-it` `checkpoint-256`) Eval Canary Failure Diagnosis

- **Command:** `MODAL_PROFILE=ahraz-arifuddin PYTHONDONTWRITEBYTECODE=1 modal --profile ahraz-arifuddin run scripts/modal_halo_eval_h200.py --target flagship1 --smoke-eval --max-modal-usd 1.00 --live-modal --confirm-live-spend`
- **Modal App ID:** `ap-imG04iOgwuHS4dR0OE4Zct` (`halo-orthtriad-eval-h200`, `state: stopped`, `tasks: "0"`, `2026-12-05 09:44:15-06:00 -> 09:58:25-06:00`)
- **Overlay & Weight Load:** Built image `im-Xk0iMwJx7nKKgnyXVdATgK` (`halo-private @ 2e91de0e`), loaded `google/gemma-4-31B-it` `1188/1188` tensors in `34s` from RO `loom-hf-cache`.
- **Exact Failure (`RC=1`):** `OrthTriadError: ERR_MODAL_WALLCLOCK_CAP_EXCEEDED: eval Modal spend $1.00 exceeded cap $1.00 (elapsed_ms=795311)` at `scripts/modal_halo_eval_h200.py:591` inside `_generate_base_and_lora_completions_gpu`, prior to White Circle scoring (`0` WC API calls made, `0 B` output written under `wc-opti-cache:/orthtriad_evals/`).
- **Root Cause:** `modal_halo_eval_h200.py:575-596` calls `model_obj.generate(..., max_new_tokens=256, do_sample=False)` sequentially (`batch_size=1`) for `32` generations (`16` Base + `16` LoRA) while `tokenizer.apply_chat_template(..., add_generation_prompt=True)` leaves `gemma4-reasoning-effort.jinja` thinking enabled (`enable_thinking` defaults on), so `34s` weight load + `~760s` decoding breached the `792s` (`$1.00`) wall cap. Linearly scaling to `--full-eval` (`113` prompts = `226` generations) projects `~5,360s` (`~$6.77`), exceeding both `--max-modal-usd 4.00` and `HARD_CEILING_MODAL_USD_Q = $6.00`. Per `#6742`, Flagship #1 `--full-eval` and Co-Entry #2 eval were skipped cleanly pending batched H200 generation.

---

## 3. Verified Real Cloud Spend & Mandatory Teardown (`SOP-17`)

- **Real Modal USD Spend (`ahraz-arifuddin` ONLY; `mlabs` untouched):**
  - **Workspace Billing Summary (`modal --profile ahraz-arifuddin billing summary`):**
    - Pre-flight (`modal_billing_before.txt`): `Metered Cost: $20.79` (`Ephemeral Apps: $20.11`, `Volumes: $0.34`, `Network Egress: $0.34`), `Credits: -$20.11`, `Billed Cost: $0.00`.
    - Post-Stage A (`modal_billing_after_smoke.txt`): `Metered Cost: $22.16` (`+$1.37` incl. image build), `Credits: -$21.48`, `Billed Cost: $0.00`.
    - Post-Stage B (`modal_billing_after_c2.txt`): `Metered Cost: $22.90` (**session total delta `+$2.11`**, `Ephemeral Apps: $22.22`, `Volumes: $0.34`, `Network Egress: $0.34`), `Credits: -$22.22`, **`Billed Cost: $0.00`**.
  - **Per-App Exact Modal Billing Report (`modal_billing_today_after_c2.txt`):**
    - Stage A `ap-imG04iOgwuHS4dR0OE4Zct` (`flagship1 --smoke-eval`): **`$1.12629842`**.
    - Stage B `ap-0ygxpwM8r2yT6oUZaBVzGz` (`coentry2-3h`): **`$0.50423584`** (`actual_modal_usd_q: 39714331/90000000` = `$0.441270` container wall-clock estimate; `3.7%` of `$13.62` cap).
    - **Combined Session App Total:** **`$1.63053426`** (`<= $22.00` Modal session budget; `$0.00` out-of-pocket billed).
- **Real White Circle HALO API Spend (`$500.00` Pool, Cap `<=$20.00`):**
  - `halo_probe_before.json` -> `halo_probe_after_smoke.json` -> `halo_probe_after_c2.json`:
    - `auth_verified: true`, `default_condition_unlinked_policies: false`, `spent_micros: 0 -> 0 -> 0` (**`$0.00` delta**), `remaining_micros: 500000000` (`$500.00` remaining), **`message_count: 6 -> 6 -> 7`** (`+0` Stage A, `+1` Stage B P441 live event on env `23ef9924-f657-4a65-a67d-08a0593e4207`).
- **Mandatory Teardown Proof (`0` Active Apps on BOTH Profiles):**
  - `modal --profile ahraz-arifuddin app list --json` (`modal_apps_after_c2.json`): ALL listed apps (`ap-0ygxpwM8r2yT6oUZaBVzGz`, `ap-imG04iOgwuHS4dR0OE4Zct`, `ap-ftJcKZXKQLnWiSIEqI25SO`, `ap-mzDnQ4ex28xBEHX1KxD5tM`) have `state: "stopped"`, `tasks: "0"` (**`0` running apps / `0` active containers**).
  - `modal --profile mlabs app list --json` (`modal_apps_mlabs_after_c2.json`): `[]` (**`0` running apps / `0` active containers**; profile untouched).

---

## 4. Guardrail & Hygiene Proof

- **Zero Code Mutation / Disjointness:**
  - `wc-opti @ 14df69e7d855b29983e89282dd9413929499db89` (`dirty=0`, `pycache=0`)
  - `wc-spec @ 7eb8eabfda5b8896c856196fb4e4bb6c2ed1e1c4` (`dirty=0`, `pycache=0`)
  - `wc-showcase @ c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f` (`dirty=0`, `pycache=0`, `wc-showcase#1` completely untouched)
- **Zero Secrets & Zero Local Weights (`WEIGHTS=0`):** `chabi/*` and Modal/HF tokens never printed, echoed, or logged; total local evidence size in `$HOME/Projects/expedition/scratch/live_halo_eval_and_c2/` is `820 KiB` (all files `<1 MiB`, `0` `.safetensors`/`.bin`/`.pt` files, `0` local GPU loads).

---

## 5. Evidence Artifacts & SHA-256 Digests (`$HOME/Projects/expedition/scratch/live_halo_eval_and_c2/`)

| Artifact | Purpose | SHA-256 |
| :--- | :--- | :--- |
| `dryrun_flagship1_smoke_eval.json` | `$0` `--dry-run` Stage A smoke-eval (`max_modal_usd=1.00`, `overall_pass: true`) | `973193a83b00894757352885200e0b1728848892c164c0b0435d1b3f71f000e9` |
| `dryrun_flagship1_full_eval.json` | `$0` `--dry-run` Stage A full-eval (`max_modal_usd=4.00`, `overall_pass: true`) | `cc6e86b027995f4e24bb58a2e136d974500f97b68e709621602ac89a2acaf23f` |
| `dryrun_coentry2_3h.json` | `$0` `--dry-run` Stage B (`coentry2-3h`, `overall_pass: true`) | `57526417a942fde2399338ddb6d459f56b140633d91a5242f97113cef00e85ff` |
| `flagship1_smoke_eval.log` | Stage A Modal stdout/stderr (`ap-imG04iOgwuHS4dR0OE4Zct`, `RC=1`, `elapsed_ms=795311`) | `8336ad9e987d51d270be9acb7b3930738a456a1494adc87d06ae22c9e692403d` |
| `flagship1_smoke_eval.rc` | Stage A exit code (`1`) | `4355a46b19d348dc2f57c046f8ef63d4538ebb936000f3c9ee954a27460dd865` |
| `coentry2_3h.log` | Stage B Modal stdout/stderr (`ap-0ygxpwM8r2yT6oUZaBVzGz`, `RC=0`, `COMPLETED_LIVE_RLVR`) | `ed38f9cc6d29573a44b86d9fe5ae56bdac95e23b083bf907d4ccdafeddeca0e0` |
| `coentry2_3h.rc` | Stage B exit code (`0`) | `9a271f2a916b0b6ee6cecb2426f0b3206ef074578be55d9bc94f6f3fe3ab86aa` |
| `vol_coentry2_new/meta/run_receipt.json` | Remote Stage B receipt (`overall_pass: true`, `checkpoint-96`) | `fd93907b6800c20a0ce6391b3f00eff58420a05b9bf5b491a0abbddf4db74904` |
| `vol_coentry2_new/meta/train.log` | Remote Stage B `halo launch` log (`96/96` steps, `train_loss=-0.04531`) | `185ca7b78b436001174d492381fe899352b9833bba9d1b7feff4d67a58f76a18` |
| `vol_coentry2_new/meta/orthtriad_coentry2-3h_recipe.yaml` | Airlock-screened HALO `v1.3.0` recipe (`max_steps: 96`) | `48948bf5831f3cb51021b7df9a84a904ede3c1b12e0f740f15f1e9321f48bf63` |
| `vol_coentry2_new/out/trainer_state.json` | Stage B `checkpoint-96` `trainer_state.json` (`global_step: 96`) | `8ea2f16e3f84cf5c42aa175d171ee46da1f9788953b9b0373e5b8bb30b451c9f` |
| `vol_coentry2_new/out/adapter_config.json` | Stage B LoRA adapter config (`r=32`, `lora_alpha=64`) | `7361d40a4102f0ffe01e5b82ca75953a72a15e345195980e8a8e6d0d1c759222` |
| `vol_c2_ckpt96_ls.json` | Volume JSON listing proving `checkpoint-96` (`9` files, `383,495,376 B` adapter) | `1599e4dfe05532b6700a9e255dbd9703fac77e491757e8f59d5651aaddfc4ea7` |
| `halo_probe_before.json` | Pre-flight WC probe (`spent_micros: 0`, `message_count: 6`) | `e323f86f0554d1cedeb7a452a1c1832ab48e08b89ed8b03976afdc686983013a` |
| `halo_probe_after_smoke.json` | Post-Stage A WC probe (`spent_micros: 0`, `message_count: 6`) | `fe13e2d6d576bea7a3e409cb9c321cc2da126005fdb784c2626f8ba8d11e1d7e` |
| `halo_probe_after_c2.json` | Post-Stage B WC probe (`spent_micros: 0`, `message_count: 7`, `$500.00` rem) | `1fc54ffa2e707cd0d16f9e79e45f4f3bf9a8e74e88f1c47d1b5659d267ef19e5` |
| `modal_apps_after_c2.json` | Final `ahraz-arifuddin` apps (`0` running, all `stopped`) | `f711e0cd826ef1a6083aa2888a7dce1277c08d12ec0e5bc0512bf19343b3c90d` |
| `modal_apps_mlabs_after_c2.json` | Final `mlabs` apps (`[]`, `0` running) | `37517e5f3dc66819f61f5a7bb8ace1921282415f10551d2defa5c3eb0985b570` |
| `modal_billing_before.txt` | Pre-flight Modal summary (`Metered: $20.79`, `Billed: $0.00`) | `c31d10b63ef4d740551378e9e60754bd553ef1fb6fc0722b5aafa583e28b46fb` |
| `modal_billing_after_smoke.txt` | Post-Stage A Modal summary (`Metered: $22.16`, `+$1.37`) | `a9c8483aa4c9da3ba32d7ca52a19715a3e3f6ef9451d7b26a8a01d5da72a9517` |
| `modal_billing_after_c2.txt` | Post-Stage B Modal summary (`Metered: $22.90`, `+$2.11` total, `Billed: $0.00`) | `8b2a5e8cffc09e627bf0bb36302923c57cae4d0901ff882aa267821d09fa198d` |
| `modal_billing_today_after_c2.txt` | Today per-app report (`Stage A: $1.12629842`, `Stage B: $0.50423584`) | `4af5bbfc056227b3ce7fbff8f515d83012114f8b75d8d401a9f1d6db27765087` |
