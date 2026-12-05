# Live Modal H200 Launch Receipt (v2): HALO Flagship #1 (`Gemma-4-31B-it` + `OrthTriad` + `J_q-CISPO` + Lean `Oracle-Lock`)

- **Worker:** `run-halo-live-v2` (Swarm `#6641`)
- **Date (UTC):** `2026-12-05T13:02:15Z`
- **Final Status:** **`CANARY_FAILED_STOPPED_FAIL_CLOSED`**
  - **Phase 1 (`smoke-1h`, `--live-modal --confirm-live-spend`):** **FAILED (`RC=1`, `0` blind retries)** at Modal container volume mount BEFORE H200 GPU training started:
    `Runner failed with exception: cannot mount volume on non-empty path: "/opti_vol"`
  - **Phase 2 (`flagship1-8h`):** **SKIPPED (`NOT_LAUNCHED`)** per mandatory fail-closed canary gate.
- **Modal App & Image Metadata (`ahraz-arifuddin` ONLY; `mlabs` NEVER touched):**
  - **Modal Profile:** `ahraz-arifuddin` (`$212.00` credit pool; `MODAL_PROFILE=ahraz-arifuddin` + `--profile ahraz-arifuddin` + `--modal-profile ahraz-arifuddin`)
  - **Modal App ID:** `ap-hYapeqFW195qmvvstWUN6C` (`halo-orthtriad-qsi-h200`, `State: stopped`, `Tasks: 0`, created/stopped `2026-12-05 06:59 CST`)
  - **Modal Image ID Built:** `im-7xmkyXQ6kPjAKN0oonevR4` (built in `4.36s`; image save `2.59s`)
  - **Modal Volumes (`ahraz-arifuddin`):** `wc-opti-cache` (created at `2026-12-05 06:59 CST`, `0` files / empty), `wc-spec-scale-cache` (intact), `loom-hf-cache` (intact)
  - **Modal Volume Checkpoint Path:** `NONE` (container aborted prior to volume mount and prior to `execute_live_h200_rlvr_stage` / `Gemma-4-31B-it` weight load)
- **Verified Real Cloud Spend & Teardown (`SOP-17`):**
  - **Modal USD Spend Delta (`ahraz-arifuddin`):** **`$0.00`**
    - Before launch (`modal --profile ahraz-arifuddin billing summary`): `Metered Cost: $18.57` (`Ephemeral Apps: $17.99`, `Volumes: $0.34`, `Network Egress: $0.25`), `Credits: -$17.99`, `Billed Cost: $0.00`.
    - After teardown (`modal --profile ahraz-arifuddin billing summary`): `Metered Cost: $18.57` (`Ephemeral Apps: $17.99`, `Volumes: $0.34`, `Network Egress: $0.25`), `Credits: -$17.99`, `Billed Cost: $0.00`.
  - **White Circle HALO API USD Spend Delta (`$500.00` pool):** **`$0.00`**
    - Before (`halo_probe_before.json`): `auth_verified: true`, `default_condition_unlinked_policies: false`, `spent_micros: 0` (`$0.00`), `remaining_micros: 500000000` (`$500.00`), `message_count: 1`.
    - After (`halo_probe_after.json`): `auth_verified: true`, `default_condition_unlinked_policies: false`, `spent_micros: 0` (`$0.00`), `remaining_micros: 500000000` (`$500.00`), `message_count: 1`.
  - **Mandatory Teardown Proof (`0` Active Containers on BOTH Profiles):**
    - `modal --profile ahraz-arifuddin app list`: `ap-hYapeqFW195qmvvstWUN6C` (`State: stopped`, `Tasks: 0`) — **`0` running apps / `0` active containers**.
    - `modal --profile mlabs app list`: empty table (`[]`) — **`0` running apps / `0` active containers**.
  - **Guardrail Compliance:**
    - Zero secrets printed, echoed, logged, or committed (`chabi/halo.txt`, `chabi/meta.txt`, Modal/HF tokens untouched).
    - Zero code mutation across all repos (`wc-opti @ 6504f6efa7876e2091a68c793ba270da03f5f17a` `dirty=0`, `wc-spec @ 3f42862507f180b9713c3963ea59fd6d4b581cbf` `dirty=0`, `wc-showcase @ c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f` `dirty=0` — `wc-showcase#1` untouched).
    - `H4` zero-Claude (`google/gemma-4-31B-it` only); zero weights loaded on local RTX 3080.

---

## 1. Executed Commands & Observed Results

1. **Zero-Spend Pre-Launch Sanity (`PASS`):**
   - Verified `wc-opti` HEAD = `6504f6efa7876e2091a68c793ba270da03f5f17a` (`dirty=0`), `modal --profile ahraz-arifuddin app list` = empty (`0`), `modal --profile mlabs app list` = empty (`0`), `whitecircle-halo-api` secret & `wc-spec-scale-cache` / `loom-hf-cache` volumes present on `ahraz-arifuddin`.
   - Verified `halo_client.py probe`: `auth_verified: true`, `default_condition_unlinked_policies: false`, `spent_micros: 0`, `$500.00` remaining.
   - Verified `modal_halo_orthtriad_h200.py --stage smoke-1h --dry-run` with live environment/policy UUIDs (`overall_pass: true`, `modal_cap: 4.54`, `halo_cap: 45.00`, `max_steps: 8`).

2. **Phase 1 — Live Canary (`smoke-1h`, `FAILED`, `RC=1`, `~12s` wall clock, `$0.00` spend):**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 MODAL_PROFILE=ahraz-arifuddin HALO_OPT_ORTHTRIAD_QSI=1 HALO_REQUIRE_LOCAL_WEIGHTS=1 \
   modal --profile ahraz-arifuddin run scripts/modal_halo_orthtriad_h200.py \
     --stage smoke-1h \
     --modal-profile ahraz-arifuddin \
     --environment-id 23ef9924-f657-4a65-a67d-08a0593e4207 \
     --policy-ids 63ce5b7f-0a80-4d64-8e16-dfb93893ff2c,0db9e9c1-8813-4436-84b8-17c50db45c1e,61c9be95-4237-42a5-ab4f-ec390a548e2a \
     --live-modal --confirm-live-spend
   ```
   - Local preflight checks passed (including `HALO_REQUIRE_LOCAL_WEIGHTS=1` check against `loom-hf-cache:/hf/hub/models--google--gemma-4-31B-it` and `wc-spec-scale-cache:/corpus_stage3`).
   - Modal initialized app `ap-hYapeqFW195qmvvstWUN6C`, built image `im-7xmkyXQ6kPjAKN0oonevR4` (`4.36s`), uploaded all 7 local code/data mounts to `/opt/orthtriad/...`, and dispatched `run_orthtriad_h200_smoke_1h.remote(...)`.
   - Modal container runner aborted immediately before entering user Python code:
     ```text
     Runner failed with exception: cannot mount volume on non-empty path: "/opti_vol"
     Stopping app - uncaught exception raised locally: RemoteError('').
     ```
   - Zero GRPO steps executed; zero `Gemma-4-31B-it` weights loaded; zero White Circle `POST /api/event` calls dispatched; zero OrthTriad/eval/Lean runtime metrics produced.

3. **Phase 2 — Full Flagship #1 (`flagship1-8h`, `SKIPPED`):**
   - Not launched due to fail-closed canary gate (`smoke-1h` `RC=1`).

---

## 2. Exact Root-Cause Diagnosis & Minimal Fix for Next Patch Worker

- **Root Cause (`wc-opti/scripts/modal_halo_orthtriad_h200.py:2097-2116` & `252-271`):**
  - `orthtriad_h200_image` bakes `_IMAGE_ENV = build_container_env(...)` directly into the container image via `.env(_IMAGE_ENV)`, emitting image-level `ENV` directives pointing **inside the RW volume mountpoint `/opti_vol`**:
    - `Step 6: ENV HF_HOME=/opti_vol/hf_home`
    - `Step 7: ENV HF_HUB_CACHE=/opti_vol/hf_home/hub`
    - `Step 8: ENV HF_DATASETS_CACHE=/opti_vol/hf_datasets`
    - `Step 9: ENV UV_CACHE_DIR=/opti_vol/uv`
    - `Step 10: ENV TRITON_CACHE_DIR=/opti_vol/triton`
    - `Step 11: ENV TORCH_HOME=/opti_vol/torch_home`
    - `Step 12: ENV TORCHINDUCTOR_CACHE_DIR=/opti_vol/torchinductor`
    - `Step 13: ENV CUDA_CACHE_PATH=/opti_vol/cuda_cache`
    - **`Step 14: ENV TMPDIR=/opti_vol/tmp`**
  - By elimination: (a) upstream `public.ecr.aws/whitecircle/halo:hopper-1.3.0` does not contain `/opti_vol`; (b) all `add_local_dir`/`add_local_file` mounts target `/opt/orthtriad/...`, never `/opti_vol`; (c) `wc-opti-cache` is newly created and empty; (d) RO volumes `/wc_cache` and `/hf_cache` (which have no standard cache/temp `ENV` pointing inside them) did not fail.
  - Setting `ENV TMPDIR=/opti_vol/tmp` (and/or `UV_CACHE_DIR=/opti_vol/uv`, etc.) at the **image** level causes Modal's image builder finalizer or container pre-mount `Runner` to create `/opti_vol/tmp` (or subdirectories under `/opti_vol`) in the container rootfs **before** Modal mounts `wc-opti-cache` onto `/opti_vol`. Modal strictly refuses to mount a `Volume` onto any non-empty directory (`cannot mount volume on non-empty path: "/opti_vol"`).
- **Minimal Surgical Fix (`wc-opti/scripts/modal_halo_orthtriad_h200.py`, for next fix worker — NOT applied here per Guardrail #3):**
  1. Do **NOT** set `TMPDIR=/opti_vol/tmp` (or any `/opti_vol/*` writable cache path) inside image-level `orthtriad_h200_image.env(...)`.
     - Keep image-level `.env(...)` strictly to non-mount-creating vars: `PYTHONDONTWRITEBYTECODE=1`, `HALO_OPT_ORTHTRIAD_QSI=1`, `HF_HUB_OFFLINE=1`, `TRANSFORMERS_OFFLINE=1`, `TOKENIZERS_PARALLELISM=false`, `HALO_READONLY_WEIGHT_CACHE=/wc_cache/hf/hub:/hf_cache/hf/hub`, `PYTHONPATH=/opt/orthtriad/src:/opt/orthtriad/scripts:/opt/orthtriad/tools` (and optionally `TMPDIR=/tmp`).
  2. Apply the RW `/opti_vol/*` cache env vars (`HF_HOME`, `HF_HUB_CACHE`, `HF_DATASETS_CACHE`, `UV_CACHE_DIR`, `TRITON_CACHE_DIR`, `TORCH_HOME`, `TORCHINDUCTOR_CACHE_DIR`, `CUDA_CACHE_PATH`) at **runtime inside `execute_live_h200_rlvr_stage`** (`os.environ.update(...)` + `sub_env` — lines `1744-1755` and `1834-1838` ALREADY create these subdirs and inject `resolved_container_env` into `halo launch`'s `sub_env` after `/opti_vol` is mounted!).
  3. Keep `TMPDIR=/tmp` (container local ephemeral disk) rather than on the network-backed Modal Volume `/opti_vol`, avoiding both pre-mount `/opti_vol/tmp` creation and network-FS temp-socket/lockfile contention during PyTorch/NCCL/Triton execution (note `/tmp` is still completely isolated from `:ro` mounts `/wc_cache` and `/hf_cache`, so `assert_no_writable_env_on_readonly_mounts` remains satisfied).
  4. Verify on Modal with `smoke-1h` canary after patching (zero changes needed to White Circle policies, Modal secret, or `/corpus_stage3/`).

---

## 3. Evidence Artifacts & SHA-256 Digests (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/live_halo_flagship_v2/`)

| Artifact | Purpose | SHA-256 |
| :--- | :--- | :--- |
| `dryrun_smoke1h_prelaunch.json` | Pre-launch `$0` `--dry-run` receipt with live WC env & policy UUIDs (`overall_pass: true`) | `cc3f4a80186eba7fcf10ea840bd5e55fcb3c3e208f45b5df1d20e46ce75840ee` |
| `halo_probe_before.json` | Pre-launch read-only White Circle API probe (`spent_micros: 0`, `unlinked: false`) | `7a08d3a3684ae4c287697865cd9df13ecad4c169112f93bb82b7063c928252ed` |
| `smoke_1h.log` | Complete redacted stdout/stderr of Modal `smoke-1h` run (`ap-hYapeqFW195qmvvstWUN6C`, `RC=1`) | `874beedfe4788be26ed0dc401cba95f16912487c8fe58e9a904e2f4c0eee51c4` |
| `halo_probe_after.json` | Post-teardown read-only White Circle API probe (`spent_micros: 0`, `$500.00` remaining) | `c82f05519896c5bc1ca4dab866dc1a2f44f3e9cce7cb438828c6d3654c05f2ac` |
