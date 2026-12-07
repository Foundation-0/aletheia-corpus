# Receipt: HALO Batched H200 Eval Harness + `stop_reason` Truncation Gate + Modal->HF Private LoRA Uploader (`$0` Local)

- **Worker:** `halo-batched-eval-opt` (Swarm `#6750`)
- **Date (UTC):** `2026-12-05T16:33Z`
- **Spend:** **`$0.00`** (`0` live Modal containers, `0` live Hugging Face calls, `0` live White Circle calls)
- **Repository / Branch:** `Foundation-0/wc-opti`, branch `feat/orthtriad-qsi-gate-p441`
- **Local Commit SHA (NOT pushed pending R11 blinded audit):** `f57a8fb844bc5bc51099b2756b6e37844085de3d` (parent `14df69e7d855b29983e89282dd9413929499db89`)
- **Working Tree & Disjointness:** `wc-opti` `dirty=0`, `PYCACHE=0`, `WEIGHTS=0`, `0` `halo-private` files tracked; `wc-showcase#1` untouched (`dirty=0`); `halo-private` read-only (`0` edits made by this worker).

---

## 1. Official `halo-private @ 2e91de0e` Template Findings (Read-Only Inspection)

Inspected `$HOME/Projects/halo-private` (`2e91de0e3aab1387d608845ecc3ec119c7924775`) strictly read-only across `jinja-templates/`, `agent-docs/models/{gemma4,muse-glimmer}.md`, `tests/cpu/config/test_{gemma4,muse_glimmer}_effort_template.py`, `halo/environments/rollout_config.py`, and `competition/submission.yaml`:

| Model | Official Template (`halo-private`) | `enable_thinking` Contract | `reasoning_effort` Contract | Stop Markers & Cutoff Rules |
| :--- | :--- | :--- | :--- | :--- |
| **Flagship #1 (`google/gemma-4-31B-it`)** | `jinja-templates/gemma4/gemma4-reasoning-effort.jinja` | **Supported (`True` default in HALO template; `False` matches HF hub default).** Line 186 sets `thinking = enable_thinking is not defined or enable_thinking is not false`; `enable_thinking=False` drops `<\|think\|>` and emits closed `<\|turn>model\n<\|channel>thought\n<channel\|>`. | Optional: `low`, `medium`, `high`, or `None` (no effort line injected when `None`). | `<eos>`, `<turn\|>`, `<\|tool_response>`; `attn_implementation="sdpa"`; `pad_token: "<pad>"`. |
| **Co-Entry #2 (`meta-models/Muse-Glimmer-30B @ 1297fd7`)** | `jinja-templates/muse-glimmer/muse-glimmer-reasoning-effort.jinja` | **NOT supported (`enable_thinking=False` refused fail-closed).** Verified via `muse-glimmer.md:32` and `test_muse_glimmer_effort_template.py:138-141` (`verify_template_closes_thinking` raises). | Sole reasoning switch (`reasoning_effort` overrides hub `reasoning_strength`, default `high`): `low`, `medium`, `high`, `xhigh`. Deterministic across dates (`current_date` omitted). | `<\|eot\|>` turn terminator (`<\|eom\|>` segment closer); generation prompt ends with `<\|start>assistant`. |
| **Competition Manifest (`competition/submission.yaml`, `schema: 1`)** | `competition/submission.yaml` | Cutoff **`2026-12-10 22:59 UTC`** (`Dec 10, 11:59 PM CET`). | `finetune.checkpoint`: *"Private while you work; make it public for your final submission."* | `result.repeats >= 3`, `final_review: false` until final commit, `extra.model` quoted Hub ID. |

---

## 2. Implemented Upgrades (`wc-opti @ f57a8fb8`)

### A. Official Template Alignment & Exact-Fraction `stop_reason` / Truncation Gate (`src/wc_opti/eval_orthtriad_wc.py` & `scripts/modal_halo_eval_h200.py`)
- Added `resolve_official_template_settings(...)` with explicit CLI flags `--enable-thinking auto|true|false` and `--reasoning-effort low|medium|high[|xhigh]` (fail-closed `ERR_UNSUPPORTED_ENABLE_THINKING` when `enable_thinking=False` is passed for `Muse-Glimmer-30B`, and `ERR_INVALID_REASONING_EFFORT` for out-of-domain levels).
- Every effective template switch (`enable_thinking`, `reasoning_effort`, `chat_template_kwargs`, `official_halo_defaults_matched`, `eval_batch_size`, `max_new_tokens`) is explicitly recorded in `live_eval_execution_spec`, `gpu_meta`, top-level `eval_report.json["template_settings"]`, and `eval_report.md`.
- Added pure-Python exact-`Fraction` `classify_generation_stop_reason(...)`, `summarize_arm_generation_telemetry(...)`, and `summarize_paired_generation_telemetry(...)`:
  - Scans each row's post-prompt generated tokens left-to-right for the FIRST token in `resolved_eos_ids`, stripping trailing batch padding tokens cleanly even when `pad_token_id == eos_token_id`.
  - Classifies every Base and LoRA completion as `eos`, `max_new_tokens` (`len(generated_ids) >= max_new_tokens` and no EOS -> `truncated=True`), `stopped_without_eos`, or `empty`.
  - Computes exact `Fraction` `truncated_count`, `truncation_rate_q`, `truncation_rate_pct`, exact 95% Wilson CI, paired McNemar `(b, c)` on truncation, and `gold_cap_truncation_detected`.
  - Supports optional fail-closed `--max-truncation-rate <decimal|p/q>` (persists `eval_report.json` + `eval_report.md` and commits volume in `finally` BEFORE raising `ERR_TRUNCATION_RATE_EXCEEDED`).

### B. Left-Padded Batched H200 `generate()` & Budget Calibration (`scripts/modal_halo_eval_h200.py`)
- Added `--eval-batch-size` (default `16`, validated strict `int` in `1..64`, fail-closed `ERR_INVALID_EVAL_BATCH_SIZE`).
- Added `configure_left_padding_safely(...)` setting `tokenizer.padding_side = "left"` and selecting a safe `pad_token_id` (native `pad_token_id` -> dedicated non-EOS `<pad>`/`<|pad|>` -> fallback `resolved_eos_ids[0]` with explicit `attention_mask`) while asserting `eos_token` / `eos_token_id` are never mutated (`ERR_EOS_SEMANTICS_MUTATED`).
- Added `tokenize_rendered_prompts_batch_for_generation(...)` enforcing `padding=True`, `add_special_tokens=False`, explicit `attention_mask`, contiguous left-pad mask validation (`ERR_NON_LEFT_PADDING`), and active-slice single-BOS enforcement (`ERR_DOUBLE_BOS_DETECTED`).
- Upgraded `_generate_base_and_lora_completions_gpu(...)` to batch Base (`with peft_model.disable_adapter():`) and LoRA over identical left-padded prompt batches (`do_sample=False`, `outputs[:, input_len:]` exact slicing, `torch.cuda.empty_cache()` after each arm batch, and per-batch wallclock watchdog checks before Base, between Base & LoRA, and after LoRA).
- Updated `DEFAULT_COENTRY2_LORA_CHECKPOINT` to the live trained checkpoint `/opti_vol/orthtriad_runs/coentry2-3h_out_20261205T160200Z_4e0b88c8/checkpoint-96` (retaining fail-closed rejection of any `_out_pending` placeholder).
- **Speedup Math & Realistic Modal Caps (`EVAL_MODE_SPECS`):**
  - `smoke-eval` (`16` prompts = `32` generations): at `bs=16` -> **`1` batch/arm = `2` GPU `generate()` calls** (down from `32` sequential calls that hit `795.3s` in Stage A canary). Default `--max-modal-usd`: **`$1.50`** (`1,189s` wall cap).
  - `full-eval` (`113` prompts = `226` generations): at `bs=16` -> **`8` batches/arm = `16` GPU `generate()` calls** (`7x16 + 1`, `ceil(226/16) = 15` pooled batch-equivalents). Default `--max-modal-usd`: **`$4.00`** (`3,171s` wall cap, well within `$6.00` ceiling).

### C. Fail-Closed Modal-to-HF Private LoRA Uploader (`scripts/modal_halo_hf_upload.py`)
- CPU-only Modal app (`halo-lora-hf-upload`, `cpu=2.0`, `memory=4096`, Modal profile strictly `ahraz-arifuddin` ONLY) mounting `wc-opti-cache` **READ-ONLY** (`/opti_vol:ro`) and staging strictly inside ephemeral container-local `/tmp` (deleted in `finally`), maintaining **`WEIGHTS=0` locally**.
- Defaults strictly to **`--dry-run`** (`network_calls=0`, `modal_containers_launched=0`) and **`--private` (`private=True`)**; switching to `--public` requires explicit `--confirm-public-flip` (`ERR_PUBLIC_FLIP_UNCONFIRMED`); live `--execute-upload` verifies live `repo_info.private is True` BEFORE `upload_folder` when `private=True` (`ERR_HF_REPO_NOT_PRIVATE`).
- Strict inference-only whitelist (`adapter_config.json`, `adapter_model.safetensors`, optional tokenizer/processor assets) explicitly stripping and fail-closed rejecting `trainer_state.json`, `optimizer*`, `scheduler*`, `rng_state*`, `global_step*`, `training_args.bin`, `*.pt`, `*.pth`, `*.ckpt`, `__pycache__`, symlinks, and subdirectories (`ERR_FORBIDDEN_TRAINING_ARTIFACT`, `ERR_STAGED_SYMLINK`).
- Generates full canonical Apache-2.0 `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, **`apros`-compliant** composed research prose `README.md` (`library_name: peft`, `license: apache-2.0`, `base_model`, verified offline GRPO metrics, honest pending held-out status, explicit NVML-absent energy disclaimer, `0` internal IDs/host paths/secrets), `SHA256SUMS`, and outer-sealed `verification_receipt.json`.

---

## 3. Verification Proof (`$0` Spend, `0` Live Cloud Calls)

### A. Unit Test Suite (`$HOME/.venvs/aletheia-gpu/bin/python3`)
- **`3x -I -B` (`test_halo_*.py` + `test_orthtriad_*.py`):** **`44/44 OK`** on Run 1 (`18 + 26`), **`44/44 OK`** on Run 2 (`18 + 26`), **`44/44 OK`** on Run 3 (`18 + 26`) — **`132/132 OK`** total!
  - Includes `6` new tests in `tests/test_halo_batched_eval_and_hf_upload.py`:
    1. `test_left_padded_batched_generation_exact_parity_vs_bs1` (`bs=1` == `bs=3` == `bs=16` bit-exact completions & `stop_reason` across 19 variable-length prompts with uneven final batches).
    2. `test_padding_safety_left_pad_negative_controls_and_batch_bounds` (`pad_token_id=None` preservation, `ERR_NON_LEFT_PADDING`, left-padded `ERR_DOUBLE_BOS_DETECTED`, `1..64` batch bounds, `226 @ bs=16 -> 15` pooled batch math).
    3. `test_stop_reason_and_truncation_gate_exact_accounting` (EOS, batched pad-after-EOS, `pad==eos`, `max_new_tokens` truncation, exact `Fraction` telemetry, persist-before-raise `ERR_TRUNCATION_RATE_EXCEEDED`).
    4. `test_official_halo_private_template_alignment_and_real_jinja_render` (live Jinja2 render of both read-only `halo-private` templates + Muse-Glimmer `ERR_UNSUPPORTED_ENABLE_THINKING`).
    5. `test_modal_to_hf_uploader_dryrun_strict_whitelist_and_r5_controls` (`--dry-run` for both targets, stripping `optimizer.pt`/`trainer_state.json`/`rng_state.pth`/`global_step96`, direct poison rejection, leak scanner, `SHA256SUMS` tamper, `--public` unconfirmed refusal, `mlabs` refusal, `WEIGHTS=0` repo staging refusal, mocked `create_repo(private=True)` + live private guard, symlink rejections).
    6. `test_muse_glimmer_pad_equals_eos_batched_parity_and_mid_batch_watchdog` (`pad_equals_eos` `bs=1 == bs=4` parity + per-batch watchdog mid-batch abort).
- **`-I -O -B` (`test_halo_*.py`):** **`18/18 OK`**.
- **`-I -B -W error` (`test_halo_*.py`):** **`18/18 OK`** (`0` warnings).

### B. `3x` Bit-Exact CLI Dry-Run Determinism (`-I -B`)
| Command | 3x Identical Stdout SHA-256 |
| :--- | :--- |
| `scripts/modal_halo_eval_h200.py --target flagship1 --smoke-eval --dry-run` | `4ac44e4a274d86c5bcfb1c1f67f29357e43e9b169566d450e4e6a2cf6eab91dd` (`3/3 PASS`) |
| `scripts/modal_halo_eval_h200.py --target flagship1 --full-eval --enable-thinking false --dry-run` | `d9f6033caaef69b92acf15494f53209a91de1e194f9a036f62cd22178b74100e` (`3/3 PASS`) |
| `scripts/modal_halo_eval_h200.py --target coentry2 --full-eval --reasoning-effort medium --dry-run` | `b483f93cb3280ae4cd2f93e7c33a0e4d23eadf2f46df8bba9e5ca24c820df9b5` (`3/3 PASS`) |
| `scripts/modal_halo_hf_upload.py --target flagship1 --dry-run` | `8ebd1303077c060770dab2db5d46855ff15940ae19e3267181f55df5718515bc` (`3/3 PASS`) |
| `scripts/modal_halo_hf_upload.py --target coentry2 --dry-run` | `a6527480818e997c136e50aaf2c395eef3cd2a8c0cc4c9e21830032ee5946c2d` (`3/3 PASS`) |

### C. Touched Files, SHA-256 Digests & Single-Path `aletheia audit-check --safety-scan`
| File (`wc-opti @ f57a8fb8`) | SHA-256 | `audit-check --safety-scan` |
| :--- | :--- | :---: |
| `src/wc_opti/eval_orthtriad_wc.py` | `69b3450fb2737622621c3c8817b981171c25d864730a8b3c7740ef6b9e367665` | **`PASS`** (`0` findings, `0` bare asserts, `0` leaks) |
| `scripts/modal_halo_eval_h200.py` | `2c71c49227ec6d683452b66b2c0ec91cca47015972832d20723e5f9a21261a3f` | **`PASS`** (`0` findings, `0` bare asserts, `0` leaks) |
| `scripts/modal_halo_hf_upload.py` | `30c1f19e275e42010c882f3caacddb8d1353ef55293abf1ac4c4f3c72949df06` | **`PASS`** (`0` findings, `0` bare asserts, `0` leaks) |
| `tests/test_halo_coentry2_and_eval.py` | `b5ce49450bfa5e127bf1382a873712b9fc3e62327a80bfa009e95dbdb4f072bc` | **`PASS`** (`0` findings, `0` bare asserts, `0` leaks) |
| `tests/test_halo_batched_eval_and_hf_upload.py` | `a3b7eb4bd2445b37de5bf6ef16117cf148ae374437ed723b6c6e45a3d9b440e3` | **`PASS`** (`0` findings, `0` bare asserts, `0` leaks) |

- **Hygiene:** `PYCACHE=0`, `WEIGHTS=0`, `HALO_PRIVATE_TRACKED=0` (`git ls-files` verified `0` `halo/` or `*.jinja` files), `wc-opti` clean (`dirty=0`), `wc-showcase#1` untouched (`dirty=0`), local commit NOT pushed pending R11 blinded audit.
