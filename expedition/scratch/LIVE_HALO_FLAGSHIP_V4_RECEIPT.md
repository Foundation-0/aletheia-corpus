# Live Modal H200 Launch Receipt (v4): HALO Flagship #1 (`Gemma-4-31B-it` + `OrthTriad` + `J_q-CISPO` + Lean `Oracle-Lock`)

- **Worker:** `run-halo-live-v4` (Swarm `#6659`)
- **Date (UTC):** `2026-12-05T13:44:05Z`
- **Final Status:** **`CANARY_FAILED_STOPPED_FAIL_CLOSED`**
  - **Phase 1 (`smoke-1h`, `--live-modal --confirm-live-spend`):** **FAILED (`RC=1`, `0` blind retries, `86s` H200 wall-clock)** after **passing** ALL prior gates AND the new `c4b6ab42` `run_meta_dir` / empty `halo_output_dir` separation (`run_setup.py:77` PASSED!), PyTorch DDP (`World: 1`), offline `offline_grpo_train.jsonl` load (`269 -> 242 train / 27 test`), **full offline `google/gemma-4-31B-it @ 842da379` weight load onto H200 (`1188/1188` tensors in `22s`, `53.47 it/s`, `bfloat16`)**, `sdpa_flex_sliding` + `LoRA` (`r=32`, `alpha=64`) + `gemma4-reasoning-effort.jinja` setup, and live White Circle P441 event dispatch (`message_count: 2 -> 3`) — aborted one line before `OfflineGRPOTrainer` inside `datasets.Dataset.map(num_proc=12)` (`Applying chat templates`) because `build_container_env()` sets `TMPDIR=/opti_vol/tmp` on the Modal FUSE Volume, where `AF_UNIX` `socket.bind()` fails with `OSError: [Errno 95] Operation not supported` (`multiprocess.managers.SyncManager` -> `EOFError`).
  - **Phase 2 (`flagship1-8h`):** **SKIPPED (`NOT_LAUNCHED`)** per mandatory fail-closed canary gate.
- **Modal App & Volume Metadata (`ahraz-arifuddin` ONLY; `mlabs` NEVER touched):**
  - **Modal Profile:** `ahraz-arifuddin` (`$212.00` credit pool; `MODAL_PROFILE=ahraz-arifuddin` + `--profile ahraz-arifuddin` + `--modal-profile ahraz-arifuddin`)
  - **Modal App ID:** `ap-cM1lw4WEsfinlHX2ioBBYA` (`halo-orthtriad-qsi-h200`, `State: stopped`, `Tasks: 0`, created `2026-12-05 07:40:38-06:00`, stopped `2026-12-05 07:42:04-06:00`, `86s` wall-clock)
  - **Run ID / Split Directories (`c4b6ab42` verified live):**
    - `run_id`: `20261205T134046Z_ee4e8e39`
    - `run_meta_dir`: `wc-opti-cache:/orthtriad_runs/smoke-1h_meta_20261205T134046Z_ee4e8e39/` (`orthtriad_smoke-1h_recipe.yaml` `1,201 B`, `train.log` `41,757 B`)
    - `halo_output_dir`: `wc-opti-cache:/orthtriad_runs/smoke-1h_out_20261205T134046Z_ee4e8e39/` (`log/run.log` `41,055 B`; guaranteed-empty pre-launch, passed `run_setup.py:77` cleanly!)
  - **Modal Volume Checkpoint Path:** `NONE` (aborted in `Applying chat templates` immediately prior to `OfflineGRPOTrainer` instantiation and training step 1; zero checkpoints written).
- **Verified Real Cloud Spend & Teardown (`SOP-17`):**
  - **Modal USD Spend Delta (`ahraz-arifuddin`):** **`+$0.25` metered (`$0.00` billed; covered by credits, `<= $60.88` cap)**
    - Before launch (`modal_billing_before.txt`): `Metered Cost: $18.63` (`Ephemeral Apps: $18.05`, `Volumes: $0.34`, `Network Egress: $0.25`), `Credits: -$18.05`, `Billed Cost: $0.00`.
    - After teardown (`modal_billing_after.txt`, settled post-exit): `Metered Cost: $18.88` (`Ephemeral Apps: $18.30`, `Volumes: $0.34`, `Network Egress: $0.25`), `Credits: -$18.30`, `Billed Cost: $0.00`.
  - **White Circle HALO API USD Spend Delta (`$500.00` pool):** **`$0.00` (`spent_micros: 0 -> 0`, `remaining_micros: 500000000 -> 500000000`, `<= $345.00` cap)**
    - Before (`halo_probe_before.json`): `auth_verified: true`, `default_condition_unlinked_policies: false`, `spent_micros: 0` (`$0.00`), `remaining_micros: 500000000` (`$500.00`), `message_count: 2`.
    - After (`halo_probe_after.json`): `auth_verified: true`, `default_condition_unlinked_policies: false`, `spent_micros: 0` (`$0.00`), `remaining_micros: 500000000` (`$500.00`), **`message_count: 3`** (`+1` real live P441 event dispatched to env `23ef9924-f657-4a65-a67d-08a0593e4207`).
  - **Achieved GRPO / Eval Metrics:** `0` GRPO steps completed, `0` checkpoints saved, `0` eval scores (`halo launch grpo/offline` exited `RC=1` in `coordinated_map` chat-template preprocessing immediately before `OfflineGRPOTrainer`).
  - **Mandatory Teardown Proof (`0` Active Containers on BOTH Profiles):**
    - `modal --profile ahraz-arifuddin app list --json` (`modal_apps_after.json`): `ap-cM1lw4WEsfinlHX2ioBBYA`, `ap-GZoyGklCwJx6o6iHne2QAi`, `ap-hYapeqFW195qmvvstWUN6C` — all `state: stopped`, `tasks: "0"` (**`0` running apps / `0` active containers**).
    - `modal --profile mlabs app list --json` (`modal_apps_mlabs_after.json`): `[]` (**`0` running apps / `0` active containers**).
  - **Guardrail Compliance:**
    - Zero secrets printed, echoed, logged, or committed (`chabi/halo.txt`, `chabi/meta.txt`, Modal/HF tokens untouched; secret-scrubbed tee + post-run scan clean).
    - Zero code mutation across all repos (`wc-opti @ c4b6ab4209652dcb2fedbe2e6472dc7585b6201b` `dirty=0`, `wc-spec @ 7eb8eabfda5b8896c856196fb4e4bb6c2ed1e1c4` `dirty=0`, `wc-showcase @ c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f` `dirty=0` — `wc-showcase#1` untouched).
    - `H4` zero-Claude (`google/gemma-4-31B-it` only); zero weights loaded on local RTX 3080; zero multi-GB weights pulled to host (only `<85 KiB` of text logs/recipe downloaded).

---

## 1. Executed Commands & Observed Live Milestones

1. **Zero-Spend Pre-Launch Sanity (`PASS`):**
   - Verified `wc-opti` HEAD = `c4b6ab4209652dcb2fedbe2e6472dc7585b6201b` (`dirty=0`), `wc-spec` (`7eb8eabf`, `dirty=0`), `wc-showcase` (`c027fc8a`, `dirty=0`).
   - Verified `modal --profile ahraz-arifuddin app list` = `0` running, `modal --profile mlabs app list` = `[]` (`0` running).
   - Verified `halo_client.py probe` (`halo_probe_before.json`): `auth_verified: true`, `default_condition_unlinked_policies: false`, `spent_micros: 0`, `$500.00` remaining, `message_count: 2`, 3 OrthTriad policies live-linked on env `23ef9924-f657-4a65-a67d-08a0593e4207`.
   - Verified `scripts/modal_halo_orthtriad_h200.py --stage smoke-1h --dry-run` (`dryrun_smoke1h_prelaunch.json`): `overall_pass: true`, `run_meta_dir: /opti_vol/orthtriad_runs/smoke-1h_meta_dryrun_00000000`, `halo_output_dir: /opti_vol/orthtriad_runs/smoke-1h_out_dryrun_00000000`, `max_steps: 8`, `modal_cap_usd: 4.54`, `halo_api_cap_usd: 45.00`, `payload_sha256: d8989a1a7491e9ab12954420054b0dfc4a0bbfde5b0ec712238243052edc4920`.

2. **Phase 1 — Live Canary (`smoke-1h`, `FAILED`, `RC=1`, `86s` wall-clock, `+$0.25` Modal metered / `$0.00` WC spend):**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 MODAL_PROFILE=ahraz-arifuddin HALO_OPT_ORTHTRIAD_QSI=1 HALO_REQUIRE_LOCAL_WEIGHTS=1 \
   modal --profile ahraz-arifuddin run scripts/modal_halo_orthtriad_h200.py \
     --stage smoke-1h \
     --modal-profile ahraz-arifuddin \
     --environment-id 23ef9924-f657-4a65-a67d-08a0593e4207 \
     --policy-ids 63ce5b7f-0a80-4d64-8e16-dfb93893ff2c,0db9e9c1-8813-4436-84b8-17c50db45c1e,61c9be95-4237-42a5-ab4f-ec390a548e2a \
     --live-modal --confirm-live-spend
   ```
   - **Verified Live Milestones Passed on H200 (`ap-cM1lw4WEsfinlHX2ioBBYA`):**
     1. `c4b6ab42` split `run_meta_dir` / empty `halo_output_dir` PASSED `halo/entrypoints/run_setup.py:77` completely!
     2. PyTorch DDP initialized (`World: 1`, `1 nodes x 1 GPUs`).
     3. Offline dataset `/wc_cache/corpus_stage3/offline_grpo_train.jsonl` loaded and schema-normalized (`269` rows -> `242` train / `27` test, columns `['completions', 'prompt', 'rewards', 'task_id']`).
     4. Full offline weight load of `google/gemma-4-31B-it @ 842da3794eaa0b77d5f08bae87a17459d91ff475` (`Gemma4ForConditionalGeneration`, `bfloat16`) completed onto H200: **`1188/1188` tensors in `22s` (`53.47 it/s`)**!
     5. `sdpa_flex_sliding` registered, `3` rotary `inv_freq` buffers repaired to `float32` + `1` non-persistent buffer repaired, `LoRA` (`r=32`, `alpha=64`) configured, `gemma4-reasoning-effort.jinja` chat template loaded (`GemmaTokenizer`, `vocab_size=262144`, `bos_token_id=2`, `model_max_length=3072`), and live P441 prelaunch White Circle event dispatched (`message_count: 2 -> 3`).
   - **Exact Failure Point (`vol_smoke1h/meta/train.log:705-724,775-793`):**
     ```text
     12/05/2026 13:41:49 - INFO - halo.data.pipeline.coordinated_map - [map operation (Applying chat templates)] Main (rank 0)...
     Applying chat templates (num_proc=12):   0%|          | 0/242 [00:00<?, ? examples/s]Process SyncManager-13:
     ...
       File "/usr/local/lib/python3.12/dist-packages/multiprocess/connection.py", line 611, in __init__
         self._socket.bind(address)
     OSError: [Errno 95] Operation not supported
     ...
       File "/usr/local/lib/python3.12/dist-packages/datasets/utils/py_utils.py", line 602, in iflatmap_unordered
         with pool._ctx.Manager() as manager:
     ...
     EOFError
     ```

3. **Phase 2 — Full Flagship #1 (`flagship1-8h`, `SKIPPED`):**
   - Not launched per mandatory fail-closed canary gate (`smoke-1h` `RC=1`).

---

## 2. Exact Root-Cause Diagnosis & Minimal Surgical Fix (For Next Patch Worker — NOT Applied Here)

- **Primary Root Cause (`wc-opti/scripts/modal_halo_orthtriad_h200.py:352`):**
  - `build_container_env()` sets `"TMPDIR": f"{rw_root}/tmp"` (`/opti_vol/tmp`) in the runtime `sub_env` passed to `halo launch grpo/offline`.
  - `/opti_vol` is a mounted **Modal Volume (FUSE/networked object-backed FS)**, which does **not** support `AF_UNIX` Unix domain sockets (`bind()` raises `OSError: [Errno 95] Operation not supported`).
  - When `halo/data/pipeline/coordinated_map.py` invokes `datasets.Dataset.map(..., num_proc=12)`, `datasets.utils.py_utils.iflatmap_unordered` starts `multiprocess.managers.SyncManager`, which creates its `SocketListener` Unix domain socket in `tempfile.gettempdir()` (`$TMPDIR` = `/opti_vol/tmp`) and fails immediately with `Errno 95`, surfacing as `EOFError` in the parent.
  - Note: HALO's own `halo/environments/sandbox/bubblewrap.py:502,529` explicitly requires `TMPDIR` to reside on a local POSIX filesystem (`/tmp`), and `halo/trainers/grpo/offline/reference_cache.py:84-92` already handles non-locking mounts on `output_dir` gracefully (verified read-only).
- **Minimal Surgical Fix (`wc-opti/scripts/modal_halo_orthtriad_h200.py` + `tests/test_orthtriad_qsi_gate.py`):**
  1. **Keep `TMPDIR="/tmp"` in `build_container_env()`** (container-local POSIX tmpfs/overlayfs supporting `AF_UNIX` sockets for `multiprocess.SyncManager`, PyTorch `DataLoader` workers, `torch.distributed`, etc.) while keeping persistent caches (`HF_HOME`, `HF_HUB_CACHE`, `HF_DATASETS_CACHE`, `UV_CACHE_DIR`, `TRITON_CACHE_DIR`, `TORCH_HOME`, `TORCHINDUCTOR_CACHE_DIR`, `CUDA_CACHE_PATH`) on RW `/opti_vol/*`. Add a fail-closed assertion/R5 test verifying `TMPDIR` is NOT under any Modal Volume mount (`/opti_vol`, `/wc_cache`, `/hf_cache`) and supports `AF_UNIX` `socket.bind()`.
  2. **Defense-in-depth (`HALO_DATASET_NUM_PROC="1"` in `build_container_env()`):** `halo/data/pipeline/coordinated_map.py:71-105` honors `HALO_DATASET_NUM_PROC=1`, mapping `242` rows in-process (`effective_num_proc=None`) with zero post-CUDA-load `fork()` + `SyncManager` IPC overhead (<1s), while `TMPDIR=/tmp` still protects `dataloader_num_workers: 2` and any other `AF_UNIX` IPC!
  3. **(Optional tidy fix in `src/wc_opti/orthtriad_qsi_gate.py`):** Implement `OrthTriadError.__reduce__` (returning `(type(self), (self.code, self.message))`) so Modal can cleanly pickle/deserialize remote `OrthTriadError` instead of wrapping it in `ExecutionError('TypeError: OrthTriadError.__init__() missing 1 required positional argument: message')`.

---

## 3. Evidence Artifacts & SHA-256 Digests (`$HOME/Projects/expedition/scratch/live_halo_flagship_v4/`)

| Artifact | Purpose | SHA-256 |
| :--- | :--- | :--- |
| `dryrun_smoke1h_prelaunch.json` | Pre-launch `$0` `--dry-run` receipt (`overall_pass: true`, `c4b6ab42`) | `518e1441137068200b9d49c5f963da6c5731222b8aaf6fde655ef6cc8c78867a` |
| `halo_probe_before.json` | Pre-launch read-only WC probe (`spent_micros: 0`, `message_count: 2`, `unlinked: false`) | `87fdf79ca0275d27746a23fcc0f50306e3b03c3f89e90731c1acaef6be13e126` |
| `halo_probe_after.json` | Post-teardown read-only WC probe (`spent_micros: 0`, `message_count: 3`, `$500.00` rem) | `7f81d987eb24b629f34279b6709b863e0d8763310edad14d9e0ddfc749de22f0` |
| `smoke_1h.log` | Secret-scrubbed Modal `smoke-1h` stdout/stderr (`ap-cM1lw4WEsfinlHX2ioBBYA`, `RC=1`) | `61cf3d57a59cf2d832be69a8b74d16c7ae735f9695daffe38ba6567b1762700a` |
| `modal_billing_before.txt` | Pre-launch `ahraz-arifuddin` billing (`Metered: $18.63`, `Billed: $0.00`) | `ed8bf10a71a9fa942aec51a8f27ad42189381a4bf7c1ded6702c7f94202fcefc` |
| `modal_billing_after.txt` | Post-teardown `ahraz-arifuddin` billing (`Metered: $18.88`, `+$0.25`, `Billed: $0.00`) | `e6153ca83cef7367a7a8680c5195f4df451a73d9e2bd8ec5b9b906bcfe842418` |
| `modal_apps_before.json` | Pre-launch `ahraz-arifuddin` app list (`0` running) | `97fd3975c360dc51440baa789d70b6d6b8e282f18a379348dded4c8f384b9383` |
| `modal_apps_after.json` | Post-teardown `ahraz-arifuddin` app list (`0` running, `ap-cM1lw4WEsfinlHX2ioBBYA` stopped) | `a304a389dc11aa60aacb480a6b920bced23d8decb8ef29093b3893bb94619bab` |
| `modal_apps_mlabs_before.json` | Pre-launch `mlabs` app list (`[]`) | `37517e5f3dc66819f61f5a7bb8ace1921282415f10551d2defa5c3eb0985b570` |
| `modal_apps_mlabs_after.json` | Post-teardown `mlabs` app list (`[]`, untouched) | `37517e5f3dc66819f61f5a7bb8ace1921282415f10551d2defa5c3eb0985b570` |
| `vol_smoke1h/meta/train.log` | Remote H200 `halo launch` log (`1188/1188` weights loaded, `Errno 95` `SyncManager` bind error) | `67ecd3685cd829e59d71b672b383c28af78cb4562ddd57ba8d8d4cb671004727` |
| `vol_smoke1h/meta/orthtriad_smoke-1h_recipe.yaml` | Generated Airlock-screened HALO `v1.3.0` recipe with split `halo_output_dir` | `90e88b6403619a302b1cfcfa531fd46c00fbed03256f98ba242b75bd37c1de77` |
| `vol_smoke1h/out/run.log` | HALO `v1.3.0` internal run log inside `halo_output_dir/log/run.log` | `724708c2e4d27acb64a3469d7598e3000ebff5770d8dc9c8a3055181ae48093c` |
