# Receipt: `EXP-SGQ4-V1` R3/R3B Pre-Spend Audit & Live Modal H200 Stage-0 Baseline (`PARTIAL_TIMEOUT_AT_CAP`, Hard Cap Honored)

- **Worker:** `sgq4-r3-stage0-exec` (`#7172` -> `[ready-for-modal]` `#7173` -> `[GO-MODAL]` `#7178`)
- **Date (UTC):** `2026-12-06T17:32Z`
- **Study Workspace:** `$HOME/Projects/expedition/studies/siligoedel-qwen4/`
- **Modal Profile:** `ahraz-arifuddin` ONLY (`mlabs` `$0.00` untouched; pre-run & post-run `--check-profile-guard` `RC=0` `active_apps=0`, `modal --profile ahraz-arifuddin container list --json == []`).
- **Stage-0 Status (Law-4 Honest Disclosure):** **`PARTIAL_TIMEOUT_AT_CAP`** — `Qwen/Qwen4-35B-A3B` BF16 on `1x NVIDIA H200` (`vllm/vllm-openai:qwen4`, `EngramConfig(cpu_offload=True)`) booted, cached (`sgq4-v1-hf-cache`), loaded into `65.45 GiB` VRAM (`52.75 GiB` KV cache / `114.90x` concurrency), compiled SM90a FlashInfer CuTe-DSL GDN kernels, and executed `8+` batched generation + 8-way Lean `4.36.0` verification chunks before Modal killed the container at its `2,400s` timeout inside `ThreadPoolExecutor-8` prior to `/checkpoints` commit. **Zero fabricated metrics:** Pass@1, Pass@8, `<=6/8` adaptive labels, and NVML `J/tok` are **`UNCOMMITTED`** (pending a `~$0.40–$0.60` warm-cache retry with shared-prefix `.olean` caching + per-chunk volume commits, strictly awaiting PI/coordinator budget approval since the `$4.00` Stage-0 hard cap is reached).

---

## 1. Blinded H4 Pre-Spend Audit Trail (`R3` -> Surgical Fix -> `R3B`, `$0.00` Spend)

1. **R3 RO Diff Sanity Check (`hermes` `deepseek/deepseek-v4.1-flash-1017`, STRICT H4 0-Claude, `SNAP_GONE=1`, `179.1s`, `rc=0`):**
   - Verified all `7/7` R2 findings (`P0-1`, `P0-2`, `P1-1..P1-5`) are **`CLOSED`**.
   - Issued **`VERDICT: HOLD (P0: 0 | P1: 1 | P2: 4 | P3: 3)`** (`scratch/hermes_sgq4_r3.log`): caught a guaranteed `2,700s` sequential timeout blowout (`2,712` unbatched `.generate()` + serial Lean calls, `0` deadline guard, `0` intermediate receipt).
   - Host preflight independently caught 3 additional live-spend P0 crashes: (a) `modal_sgq4_stage01.py:2739` `leanchecker --version` segfaults `RC=139` on Lean `4.36.0`; (b) `debian_slim(3.11)` + `serialized=True` crashes on host Python `3.12.16` AND `vllm/vllm-openai:qwen4` (`PYTHON_VERSION=3.14`, `ENTRYPOINT ["vllm","serve"]`, CUDA `13.2`) broke under `add_python="3.11"` + pip-overwriting `torch`/`transformers`; (c) `parse_modal_app_list_json` required uppercase `"State"` while `modal 1.7.0` emits lowercase `"state"`.
2. **Surgical R3B Fixes (`modal_sgq4_stage01.py`, `test_sgq4_stage0.py` `R5_28`; prereg/common/dataset/verifier/data untouched):**
   - Added batched `vllm` Stage-0 generation (`STAGE0_VLLM_BATCH_SIZE=256`, `enable_prefix_caching=True`, `tensor_parallel_size=1`, native Qwen4 chat template `reasoning_effort="off"`, deterministic per-request `seed`), `STAGE0_REMOTE_VERIFY_WORKERS=8` parallel Lean verification (`lean_threads=1` on `cpu=16`, `128 GiB` container RAM), 5-family deterministic round-robin stratification (`_select_stratified_records`), `<think>`/fence extraction (`_extract_candidate_proof`, zero weakening of `sgq4_lean_verifier.py`), wall-clock deadline (`timeout - 240s`), receipt self-validation, `serialized=False`, `vllm:qwen4` `.entrypoint([])` + `--no-deps nvidia-ml-py`, `test -x /usr/local/bin/leanchecker && command -v prlimit` + `util-linux`, `dtype=` for `transformers>=5.26`, and Modal 1.7.0 lowercase `"state"` support.
   - Local `$0.00` verification: `3x -I` `--dry-run` bit-exact (`549487c8...`), `3x -I` `--cpu-selftest` bit-exact (`773f98f5...`), `3x -I` `test_sgq4_stage0.py` (`28/28` R5 + `3/3` live `leanchecker --fresh RC=0`) bit-exact (`9d6f63e9...`), `SHA256SUMS` `15/15 OK` (`88656d6d...`), `aletheia audit-check PASS`.
3. **R3B RO Diff Sanity Check (`hermes` `deepseek/deepseek-v4.1-flash-1017`, STRICT H4 0-Claude, `SNAP_GONE=1`, `167.0s`, `rc=0`):**
   - **`VERDICT: CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0 | P2: 2 | P3: 3)`** (`scratch/hermes_sgq4_r3b.log`).
   - Cryptographic H4 clearance receipt staged & verified (`verify_h4_clearance_receipt` `RC=0`): `$HOME/Projects/expedition/scratch/SGQ4_R3B_H4_CLEARANCE.json` (`sha256:f4572be4266e081159f1c2589f087b7956fddad7d6d9e6d7f9364d198f069fd0`).

---

## 2. Live Modal 1x H200 Execution & Exact Spend Accounting (`--profile ahraz-arifuddin`)

| Attempt | Modal App ID | Outcome | H200 GPU Time | Client Wall | Actual H200 Est (`$4.54/hr`) | Conservative Ledger (`$5.00/hr`) | Notes |
|---|---|---|---:|---:|---:|---:|---|
| **1** | `ap-kj5qDCLsUsy5AC1QjruRE6` | `FAILED` (pre-GPU `FunctionCreate` `ConflictError`) | `0.0s` | `241.534s` | `$0.0000` | `$0.3355` | `vllm:qwen4` image built & cached (`im-EcoaNZ1C6hB97rgGawqbBG`), lacked `python` symlink during base probe; fixed via `setup_dockerfile_commands` (`ENTRYPOINT []` + `ln -sf python3 /usr/local/bin/python`). |
| **2** | `ap-3sZpRsyFtKe8RZc0f1Syw2` | `FAILED` (`FunctionTimeoutError` @ `2,400s`) | `2,400.0s` | `2,635.550s` | `$3.0267` | `$3.6605` | Full `Qwen/Qwen4-35B-A3B` BF16 loaded & served on `1x H200`; timed out inside `ThreadPoolExecutor-8` prior to `/checkpoints` commit (`MODAL_SPEND_RECEIPT.json` payload `411d9761...`). |
| **Total** | `0` active apps post-run | **Stopped cleanly at `$4.00` hard cap** | **`2,400.0s`** | `2,877.084s` | **`$3.0267`** | **`$3.9960 <= $4.00`** | `mlabs` `$0.00` untouched; Modal balance updated to **`~$204.18`** actual (`~$202.58` cons). |

### Measured Live H200 Hardware & `Qwen/Qwen4-35B-A3B` BF16 Serving Facts (Verified from `scratch/sgq4_stage0_live_run2.log`)
- **GPU & Runtime:** `1x NVIDIA H200` (`139.81 GiB` usable, `sm_90a`), `vllm/vllm-openai:qwen4` (`v0.1.dev26393+gf247de72b`, `tokenizer_mode=qwen4`, Python `3.14`, CUDA `13.2`).
- **Model Load & Native PLE CPU Offload:** `Qwen/Qwen4-35B-A3B` (`bfloat16`, `Qwen4ExpForConditionalGeneration`, `EngramConfig(cpu_offload=True)`) — **`65.45 GiB` GPU VRAM** (`66.9 GiB` total w/ non-torch, `3.38 GiB` peak activation, `0.91 GiB` CUDA graphs), **`52.75 GiB` KV cache (`941,299` tokens, `114.90x` max concurrency at `8,192` ctx)**, `30` `GDN_ATTN` + `1` `PLE_SHORT_CONV_ATTN` + `10` `QWEN4_EXP_QSA_TRITON` + `40` `FlashInferCuteDSLSm90Experts`.
- **Cold-Start Breakdown (Now Cached on `sgq4-v1-hf-cache`):** `355.24s` total model load (`21.83s` safetensors load from disk -> **`~333s` cold HF download now persisted on `sgq4-v1-hf-cache`**!) + `149.22s` engine init / SM90a FlashInfer CuTe-DSL JIT / CUDA graph capture (`23s`) = `504.46s` (`8.4 min`) before eval batch 0 started.
- **Stage-0 Benchmark Metrics (Honest Law-4):**
  - `Pass@1` (`test_pure_init`): **`UNCOMMITTED`** *(container killed at `2,400s` before final JSON return / `/checkpoints` commit)*
  - `Pass@8` (`test_pure_init`): **`UNCOMMITTED`**
  - `3-turn repair` (`A1_base_repair3`): **`UNCOMMITTED`**
  - `train` `<=6/8` adaptive difficulty labels: **`UNCOMMITTED`**
  - `NVML J/tok`: **`UNCOMMITTED`** *(NVML monitor ran inside container, summary lost on hard `FunctionTimeoutError` kill)*

---

## 3. Root Cause Diagnosis & Exact `~$0.45–$0.65` Warm-Cache Completion Plan

- **Root Cause (`ThreadPoolExecutor-8` Overrun Past `2,400s`):**
  1. Eval started at `t = 504s` (`16:59:22Z`) with `1,896s` remaining until `2,400s` (`17:30:13Z`) and `1,656s` until `deadline_mono` (`17:26:13Z`).
  2. `ThreadPoolExecutor-0..8` completed `8` verification batches (`~1,800+` candidates across `test_pass8` + `stage_repair` turns) and was mid-way through its 9th batch (`ThreadPoolExecutor-8`) when `17:30:13Z` hit.
  3. Two compounding factors prevented clean completion: (a) **`R2 P2-6`**: `verify_proof` recompiled the entire `context_prefix` (up to `306` theorems/module) from scratch on every single candidate (`~2,712` full-file Lean compiles); (b) `_verify_candidates_batch` used `pool.map` with no intra-batch `deadline_mono` check, so a slow final batch started at `~17:25Z` blew past both `deadline_mono` (`17:26:13Z`) and Modal's `2,400s` hard kill without committing the `test_pass8` results already finished!
- **Exact Fix Before Any Approved Warm-Cache Retry (`~$0.45–$0.65` on Warm `sgq4-v1-hf-cache`):**
  1. **Shared-Prefix `.olean` Cache (`R2 P2-6`):** Pre-compile each unique `module_id` prefix (only `5` test modules + `37` train modules) or compile via `import` of an immutable per-module read-only `.olean` context so candidate verification only typechecks the target theorem (`~10–20x` speedup: `1,800` candidates in `~2–3 min` instead of `~31 min`!).
  2. **Per-Chunk `/checkpoints` Persistence + Intra-Batch `deadline_mono`:** Commit `test_pass8`, `stage_repair`, and `train_pass8` incrementally to `/checkpoints` immediately after each phase (and check `deadline_mono` per future in `_verify_candidates_batch` via `as_completed` with bounded wait).
  3. **Budget Authorization:** Requires explicit PI/coordinator approval for a `$1.00` warm-cache Stage-0 retry (e.g. reallocating `$1.00` from Stage-1's `$18.00` cap while preserving the `$107.00` ladder ceiling).

---

## 4. Post-Run Teardown, Hygiene, & Sealed Digests

- **Modal Teardown Verified:** `modal --profile ahraz-arifuddin app list --json` -> **`0` active apps** (`4` `"stopped"` historical apps, `tasks="0"`), `--check-profile-guard` -> **`RC=0` (`active_apps=0, zero_deployments_verified=true`)**, `modal --profile ahraz-arifuddin container list --json` -> **`[]`**.
- **Study Hygiene:** `aletheia audit-check $HOME/Projects/expedition/studies/siligoedel-qwen4 --safety-scan --safety-max-file-bytes 8388608 --include-host-hygiene --strict-ancestors --strict-unseeded` -> **`PASS`** (`18` files, `5` py, `11` json, `0` CRLF, `0` pycache, `0` leaks, `0` bare asserts, `0` unseeded RNG warnings, `0` safety/path/symlink findings).
- **`SHA256SUMS` (`17/17 OK`):** `e7278f342dfdb93b6c12c173cd9df674a3137d240ff331edd7ec692fe362a987`
  - `modal_sgq4_stage01.py`: updated w/ R3B fixes + `setup_dockerfile_commands`
  - `artifacts/MODAL_SPEND_RECEIPT.json`: `payload_sha256: 411d976152720190335d5987b4a14f3aafca432cef5725bbbca05555d5425764`
  - `artifacts/modal_spend_ledger.json`: `cumulative_usd_by_stage.stage0_baseline = 3.996` (`within_global_ladder_cap: true`)
  - `PREREG_SGQ4_V1.md`, `prereg_sgq4_v1.json`, `sgq4_common.py`, `sgq4_dataset.py`, `sgq4_lean_verifier.py`, and all `data/*`: byte-identical / untouched.
- **Ledgers Updated:** `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md` (Section 12, Modal balance `~$204.18` actual / `~$202.58` cons) & `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (`EXP-SGQ4-V1-STAGE0-H200-DEC06`).
