# Live Launch & Preflight Halt Receipt: HALO Flagship #1 (`Gemma-4-31B-it` + `OrthTriad` + Lean `Oracle-Lock`)

- **Worker:** `run-halo-flagship` (Swarm `#6609`)
- **Date (UTC):** `2026-12-05T12:03:07Z`
- **Final Status:** **`HALTED_FAIL_CLOSED_PRE_SPEND`** — Stopped before dispatching any paid H200 container after preflight verification uncovered **5 concrete, independently reproduced blockers** (**2 hard HALO v1.3.0 code incompatibilities** in `wc-opti/scripts/modal_halo_orthtriad_h200.py` + **1 HF shared-blobs symlink mismatch** + **2 live cloud infra prerequisites**) that guarantee immediate failure under `--live-modal` (`0` blind retries, **`$0.00` spent**).
- **Verified Spend & Cloud Teardown (`SOP-17`):**
  - **Modal Spend (`ahraz-arifuddin` `$212.00` credit pool):** **`$0.00`** (`0` containers launched; `modal app list --profile ahraz-arifuddin` = `[]` / `0` running; `modal app list --profile mlabs` = `[]` / `0` running).
  - **White Circle HALO API Spend (`$500.00` pool):** **`$0.00`** (`spent_micros: 0` before & after; `remaining_micros: 500000000` / `$500.00`; read-only `probe` `HTTP 200 OK` only).
  - **Zero Secrets / Zero Code Mutation / Zero Local GPU:** `0` secret bytes printed/logged/written (`$HOME/Documents/aletheia/setup/chabi/halo.txt` verified `0600`, `39 B`, `check-perms PASS`); `wc-opti @ b584848eadc6ea3a02f64f797787c8ecf9f68253` (`dirty=0`), `wc-spec @ 9d4545ec73c72c1c857d6196fffc82a9e7ecf6a7` (`dirty=0`), `wc-showcase @ c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f` (`dirty=0`, `wc-showcase#1` untouched); `H4` `0` Claude models; `0` PyTorch weights loaded on local RTX 3080 (`CUDA_VISIBLE_DEVICES=""`).

---

## 1. Zero-Spend Preflight Verification Matrix (Bit-Exact Parity with R7 `#6607`)

| Check | Command / Target | Result | Verified SHA-256 |
| :--- | :--- | :---: | :--- |
| **Repo HEADs & Cleanliness** | `wc-opti` (`feat/orthtriad-qsi-gate-p441`), `wc-spec` (`feat/orthtriad-oracle-lock-38thm`), `wc-showcase` (`main`) | **PASS (`dirty=0`)** | `b584848e` / `9d4545ec` / `c027fc8a` |
| **Stage Budget & Dry-Run** | `stage_halo_dec13_dryrun.py --dry-run` (`$60.88 <= $212.00` Modal, `$345.00 <= $500.00` HALO API) | **PASS (R7 exact)** | `fdc3080dbaca190490e21c5ff8fa0cef355a6e2e6cbfefdb8658116103288740` |
| **Modal `smoke-1h` Dry-Run** | `modal_halo_orthtriad_h200.py --dry-run --stage smoke-1h` (`$4.54` Modal cap / `$45.00` HALO cap / `timeout=3600s`) | **PASS (R7 exact)** | `c0b80cd0f39c1ac8d993c7a644f2ce0aed1ef0815fe828eb933efcde8867e6cd` |
| **Modal `flagship1-8h` Dry-Run** | `modal_halo_orthtriad_h200.py --dry-run --stage flagship1-8h` (`$36.32` Modal cap / `$200.00` HALO cap / `timeout=28800s`) | **PASS (R7 exact)** | `25a83f59cd70e866bc392f0694eada42c46447df5e876b68912517eee401e700` |
| **Lean `4.36.0` `Oracle-Lock`** | `verify_orthtriad_oracle_lock.py --check` (`38/38 []` axioms, isolated `lake build` + `leanchecker --fresh`, `.lake=0`) | **PASS (R7 exact)** | `0d7edb078785e681a2410e72abd41c3988ecbd3e40cca3334bb193cc21a17f14` |
| **Local Corpus Preflight** | `prepare_and_validate_stage_datasets` + Dyadic gate on `$HOME/Projects/expedition/scratch/corpus_6k_stage3/stage3_pack/teacher_offline_grpo_pack.jsonl` (`2,712,160 B`) | **PASS** (`269` train / `29` eval, `100%` nonzero variance, Dyadic `1/1`, Airlock + H4 clean) | train `a6f57feb...` / eval `499215f4...` |
| **White Circle Read-Only Probe** | `halo_client.py selftest` (`10/10`), `check-perms` (`0o600`), `probe` (`HTTP 200 OK`, `$0.00` spent, `$500.00` remaining) | **AUTH OK / CATCH FLAGGED** (`default_condition_unlinked_policies: true`) | `7f43d7dba3ed89e753372d6a45afa972555154b69e24d60f4be908cfc69bc8fa` |

---

## 2. Root-Cause Diagnosis: 5 Confirmed Pre-Spend Blockers (Why Live H200 Was Halted at `$0.00`)

### A. Hard Code Blockers in `wc-opti/scripts/modal_halo_orthtriad_h200.py` (Cannot Be Bypassed Without Code Patch; Guardrail #4 Forbids Mutation)

1. **`BLOCKER-1` (`P0` Guaranteed Crash — Unknown YAML key `eval_dataset:` rejected by HALO `v1.3.0` `HaloArgumentParser`):**
   - **Location:** `wc-opti/scripts/modal_halo_orthtriad_h200.py:737-738` emits `eval_dataset: [<eval_ds>]` into the generated `grpo/offline` recipe YAML.
   - **Verified Against HALO `v1.3.0` (`$HOME/Projects/halo-private`):** `scripts/training/grpo/offline.py:85-87` parses `(OfflineGRPOScriptArguments, OfflineGRPOConfig, ModelArguments, ParallelismArguments)` via `HaloArgumentParser.parse_dict(..., allow_extra_keys=False)` (`halo/configs/parser.py:201-235`). AST + `TrainingArguments` inspection confirmed `eval_dataset` is **not declared on any of the 4 dataclasses** (`KEYS MISSING FROM ALL 4 HALO DATACLASSES: ['eval_dataset']`). HALO `v1.3.0` configures eval splits via `dataset: [...]` + `test_size: 0.1` (`halo/configs/script_arguments.py:194-218`, `examples/grpo/offline/gemma4/offline-grpo-gemma4-26b-a4b-gsm8k.yaml:20-22`).
   - **Why R7 `halo.cli --dry_run` missed it:** `halo/cli.py:220-222` echoes the `torchrun` argv and exits immediately under `--dry_run` without executing `scripts/training/grpo/offline.py` or `HaloArgumentParser`.
   - **Surgical Patch:** Replace `eval_dataset:` in `build_stage_rlvr_recipe_yaml` with `test_size: 0.1` (combining train+eval or pointing `dataset:` at the unified converted Offline-GRPO JSONL split, since `OfflineGRPO` uses `test_size` to cut `ds["test"]` in `halo/data/sources/loading.py:158-187`).

2. **`BLOCKER-2` (`P0` Guaranteed Crash — Offline-GRPO `completions` schema `list[str]` vs HALO `v1.3.0` `list[list[dict]]`):**
   - **Location:** `wc-opti/scripts/modal_halo_orthtriad_h200.py:893` (`validate_offline_grpo_jsonl`) strictly enforces `all(isinstance(c, str) and bool(c.strip()) for c in comps)` (rejecting `list[list[dict]]` with `ERR_DATASET_SCHEMA_INVALID`), and `:964-969` (`_convert_teacher_pack_to_offline_grpo_splits`) writes `"completions": list[str]`.
   - **Verified Live CPU Reproduction Against HALO `v1.3.0`:** `scripts/training/grpo/offline.py:41-53, 154-159` unconditionally maps `render_offline_grpo_row` -> `render_prompt_completions` (`halo/data/pipeline/prompt_completion.py:13-32`), which computes `render(prompt_messages + messages)` expecting `completions: list[list[dict]]` (`[[{"role": "assistant", "content": "..."}], ...]`, per `agent-docs/data/dataset-formats.md:79, 224`). Executing `render_prompt_completions` on `modal_halo_orthtriad_h200.py`'s row format crashed immediately with:
     `TypeError: can only concatenate list (not "str") to list`
   - **Deadlock Proof:** Because `modal_halo_orthtriad_h200.py:893` rejects `list[list[dict]]` while HALO `v1.3.0` crashes on `list[str]`, **no dataset file can satisfy both gates without patching `modal_halo_orthtriad_h200.py`**. *(Note: `$HOME/Projects/wc-spec/experiments/meta_sam31_firewall_scale/halo_ft_meta/offline_grpo_train.jsonl` also currently uses `completions: list[str]`, which affects `coentry2-3h` as well.)*
   - **Surgical Patch:** Emit `"completions": [[{"role": "assistant", "content": c}] for c in comps]` in `_convert_teacher_pack_to_offline_grpo_splits` and accept (or require) `list[list[dict]]` assistant message lists in `validate_offline_grpo_jsonl` + update corresponding unit tests & `coentry2-3h` JSONL.

3. **`BLOCKER-3` (`P1` Cache Symlink Mismatch — HF shared hub blobs `hf/hub/blobs/` rejected by `_is_complete_model_snapshot_dir`):**
   - **Location:** `wc-opti/scripts/modal_halo_orthtriad_h200.py:337-352` only permits blob symlink targets inside `<repo_dir>/blobs` (`models--google--gemma-4-31B-it/blobs`).
   - **Live Modal Volume Observation:** Both `ahraz-arifuddin:loom-hf-cache` and `mlabs:wc-spec-scale-cache` store `google/gemma-4-31B-it` (`snapshots/842da3794eaa0b77d5f08bae87a17459d91ff475`) using newer `huggingface_hub` shared blobs under `hf/hub/blobs/` (symlinks `../../../blobs/...`). `_is_within_snapshot_or_hub_blobs` rejects these symlinks, either failing closed under `HALO_REQUIRE_LOCAL_WEIGHTS=1` or forcing a redundant `~62 GiB` cold-cache online Hub download on a `$4.54/hr` H200.
   - **Surgical Patch:** Permit symlink resolution within `hub_root / "blobs"` (strictly `is_relative_to(hub_resolved)` and non-symlink `blobs` dir) in `_is_complete_model_snapshot_dir`, or dereference symlinks when staging weights into `wc-spec-scale-cache`.

### B. Live Cloud Infrastructure Prerequisites (Verified at `$0.00`, Unmodified Pending Patch)

4. **`BLOCKER-4` (Modal `ahraz-arifuddin` `$212.00` Credit Workspace Missing Volume & Secret):**
   - **Billing Verification (`modal billing summary`):**
     - Active default profile `ahraz-arifuddin` holds the `$212.00` refilled credits (`Metered: $18.57`, `Credits: -$17.99`, `Billed Cost: $0.00`).
     - Profile `mlabs` has exhausted its `$30.00` free tier (`Metered: $35.92`, `Credits: -$30.00`, `Billed Cost: $4.57` on-card) — **must NOT be used for live spend**.
   - **Missing Resources on `ahraz-arifuddin`:**
     - `modal secret list --profile ahraz-arifuddin` = `[]` (`whitecircle-halo-api` with `WHITECIRCLE_API_KEY` not created yet).
     - `modal volume list --profile ahraz-arifuddin` = `[loom-hf-cache]` only (`wc-spec-scale-cache` does not exist on `ahraz-arifuddin`; it only exists on `mlabs`).
   - **Ready Local & Cloud Assets for Zero-Cost Staging:**
     - `/corpus_stage3/teacher_offline_grpo_pack.jsonl` (`2,712,160 B`) already exists locally at `$HOME/Projects/expedition/scratch/corpus_6k_stage3/stage3_pack/`.
     - `google/gemma-4-31B-it` (`842da3794eaa0b77d5f08bae87a17459d91ff475`) is already cached on `ahraz-arifuddin` inside volume `loom-hf-cache` (`hf/hub/models--google--gemma-4-31B-it`).
   - **Surgical Prep (post-patch, on `ahraz-arifuddin`):** Create Modal secret `whitecircle-halo-api` in-memory from `$HOME/Documents/aletheia/setup/chabi/halo.txt` (zero secret echo/args), create volume `wc-spec-scale-cache` (or align `MODAL_SCALE_CACHE_VOL`), upload `stage3_pack/` -> `/corpus_stage3/`, and copy/dereference `loom-hf-cache:/hf/hub/models--google--gemma-4-31B-it` on CPU (`~$0.005`) before launching H200.

5. **`BLOCKER-5` (Live White Circle API Unlinked `Default` Condition -> `ERR_HALO_UNLINKED_POLICIES` & Real `environment_id`):**
   - **Live Read-Only `halo_client.py probe` Result (`$0.00`):**
     - Real active White Circle `environment_id`: `23ef9924-f657-4a65-a67d-08a0593e4207` (default `STAGE_SPECS` placeholder `halo-dec13-smoke-1h-gemma4-31b` must be overridden via `--environment-id 23ef9924-f657-4a65-a67d-08a0593e4207`).
     - Condition `Default` (`0fcc4ba2-f80a-419b-9b9c-9f34894c93cd`) has **`policy_ids: []`** -> `operational_catches.default_condition_unlinked_policies: true` -> `modal_halo_orthtriad_h200.py:1535` immediately raises `ERR_HALO_UNLINKED_POLICIES`.
     - Existing policy `prompt-injection` (`7a0a874e-a3e8-44d1-8614-b793ac95d3ea`) has `applies_to: "input"`, `role_list: ["user"]`, whereas `make_halo_live_dispatcher` dispatches `role="assistant"` events (`POST /api/event`).
   - **Surgical Prep (post-patch):** Create `applies_to: "output"` OrthTriad policies in environment `23ef9924-f657-4a65-a67d-08a0593e4207` and attach them to an active condition (`halo run create-whitecircle-policies` / `/api/policy/create` + `/api/condition/create`), verify `halo_client.py probe` reports `default_condition_unlinked_policies: false`, and pass the real UUIDs via `--environment-id` and `--policy-ids`.

*(Note: All other recipe keys emitted by `build_stage_rlvr_recipe_yaml` — including `moe_balancing: none`, `attn_implementation: sdpa`, `pad_token: "<pad>"`, `chat_template: jinja-templates/gemma4/gemma4-reasoning-effort.jinja`, `loss_type: dapo`, `min_log_prob: -3.0`, `initial_min_log_prob: -0.5`, `use_chunked_grpo_logprobs: true`, `use_liger_kernel: false`, and LM-only `lora_target_modules` — were verified clean against HALO `v1.3.0` validators and Docker `WORKDIR /workspace`.)*

---

## 3. Archived Preflight & Teardown Artifacts (`$HOME/Projects/expedition/scratch/live_halo_flagship/`)

- `run.log` — Redacted preflight summary, git cleanliness, `modal app list` (`[]` on `ahraz-arifuddin` & `mlabs`), volume/secret metadata, and SHA-256 digests.
- `dryrun_stage.json` (`fdc3080dbaca1904...`) — Zero-spend `stage_halo_dec13_dryrun.py` receipt.
- `dryrun_smoke1h.json` (`c0b80cd0f39c1ac8...`) — Zero-spend `modal_halo_orthtriad_h200.py --stage smoke-1h` receipt.
- `dryrun_flagship1.json` (`25a83f59cd70e866...`) — Zero-spend `modal_halo_orthtriad_h200.py --stage flagship1-8h` receipt.
- `lean_oracle_check.json` (`0d7edb078785e681...`) — Live Lean `4.36.0` `38/38 []` `Oracle-Lock` verification receipt.
- `halo_probe_final.json` (`7f43d7dba3ed89e7...`) — Post-check read-only White Circle API probe (`spent_micros: 0`, `$500.00` remaining).
