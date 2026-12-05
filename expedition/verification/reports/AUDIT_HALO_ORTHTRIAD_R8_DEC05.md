# Pre-Spend Blinded 2-Arch Tier-P1 Non-Claude Delta Audit R8 (`SOP-11` / `SOP-11b` / `SOP-20`): HALO `OrthTriad` (`wc-opti@6504f6ef` + `wc-spec@3f428625` + `ahraz-arifuddin`)

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-halo-r8` (`#6635`) per `SOP-11` / `SOP-11b` / `SOP-20` / `profiles/council-router.md` (**`H4` STRICT ZERO CLAUDE**, Pareto Model DB Tier-P1 selection via `select_pareto_model.py --task delta_audit --domain rl_ml --private`, `0` `opencode-go`/`grok`, `$0.00` live Modal/HALO spend, `0` `chabi/*` secrets read/copied/printed, `wc-showcase#1` untouched, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/halo_triad_r8_audit/snap` deleted post-verdict `SNAP_GONE=1`).
- **Final Pre-Spend Verdict:** **`BLOCK_SPEND`** — **`P0: 2 | P1: 2 | P2: 6`**
  - **Component Scope Split (Critical Distinction):**
    - **`Foundation-0/wc-opti @ 6504f6ef` (`smoke-1h`, `flagship1-8h`, `coentry2-3h`) + `$HOME/Projects/expedition/tools/halo_client.py` (`f351e39f`) + `ahraz-arifuddin` Modal & White Circle Infrastructure:** **`0 P0 | 0 P1`** (`3` non-blocking `P2` polish items: `P2-1`..`P2-5` below). All `5/5` Flagship #1 preflight blockers (`B1`..`B5`) and all `6/6` R7 `P2` hardening items on the Modal H200 `grpo/offline` launch path are verified closed against real HALO `v1.3.0` (`HaloArgumentParser`, `render_prompt_completions`, `gemma4-reasoning-effort.jinja`) and real read-only `ahraz-arifuddin` Modal volumes/secrets (`wc-spec-scale-cache:/corpus_stage3/`, `loom-hf-cache:/hf/hub`, `whitecircle-halo-api`).
    - **`Foundation-0/wc-spec @ 3f428625` (`Dec-9` Meta FT Launch Stack `sft` / `preference/dpo` / `grpo/offline`):** **`2 P0 | 2 P1 | 3 P2`** — **UNANIMOUSLY BLOCKED** across Panel A (`hermes` `deepseek/deepseek-v4.1-flash-1017`, `BLOCK_SPEND` `1|0|6`), Panel B (`vibe` `mistral-large-4-0`, `BLOCK_SPEND` `2|2|0`), and Council Live Host Reproduction (`BLOCK_SPEND` `2|2|6`). R8 `B1` (`eval_dataset:` -> `test_size: 0.1`) patched ONLY `offline_grpo_muse_glimmer_30b.yaml`, leaving `eval_dataset:` intact inside BOTH `sft_lora_muse_glimmer_30b.yaml:13-14` (`P0-1`) and `dpo_muse_glimmer_30b.yaml:9` (`P0-2`), while `launch_meta_ft_orthtriad.py:938-941` (`P1-1`) and `stage_meta_dec9_dryrun.py:287-290` (`P1-2`) omit any `eval_dataset:` rejection gate and mask both broken YAMLs under `overall_pass: true`.
- **Audited Targets (Delta R7 `b584848e` / `9d4545ec` -> R8):**
  1. **`Foundation-0/wc-opti`** (`feat/orthtriad-qsi-gate-p441 @ 6504f6efa7876e2091a68c793ba270da03f5f17a`, `5` files `+734/-102`, `dirty=0`, `PYCACHE=0`, `.lake=0`, `WEIGHTS=0`)
  2. **`Foundation-0/wc-spec`** (`feat/orthtriad-oracle-lock-38thm @ 3f42862507f180b9713c3963ea59fd6d4b581cbf`, `14` files `+776/-649`, `dirty=0`, `PYCACHE=0`, `.lake=0`, `WEIGHTS=0`)
  3. **`Foundation-0/wc-showcase`** (`main @ c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f`, untouched, `dirty=0`)
  4. **Shared Client:** `$HOME/Projects/expedition/tools/halo_client.py` (`sha256:f351e39ffbf7a736cf6d4a8098c9e8a7607d04af78e083995faffbc2fa4a0d8e`)
  5. **Fix & Cloud Receipts:** `$HOME/Projects/expedition/scratch/HALO_R8_FIX_RECEIPT.md` (`sha256:d27c44f48a037bda48f0ba2106a86768c581e98eb8b293edea7aa442e2cae284`), `$HOME/Projects/expedition/scratch/LIVE_HALO_FLAGSHIP_RECEIPT.md`, `$HOME/Projects/expedition/scratch/live_halo_flagship/halo_probe_r8_post_fix.json` (`sha256:a5cbb8c2a8942830860fcdd32f133babb30f2137608ec04c3e8654f66c02712c`)

---

## 1. External Cross-Family Tier-P1 Auditor Panel (`H4` Zero-Claude, Pareto DB Selected)

Pareto selector (`select_pareto_model.py --task delta_audit --domain rl_ml --private`) returned Slot 1 `hermes/deepseek-v4.1-flash-1017` (`P1_high_pareto_workhorse`, eastern, `cost=2`, `score=58.75`) and Slot 2 `vibe/mistral-large-4-0` (`P1_high_pareto_workhorse`, western, `cost=3`, `score=39.17`). Prompts `PROMPT_R8_A.md` (`sha256:8246d0ac...`), `PROMPT_R8_B.md` (`sha256:faafdb2a...`), and snapshot spec docs passed strict zero-hit blindness scanning (`BLINDNESS=0`) and `ext_worker_run.py --dry-run` (`route=PASS h4=PASS`).

| Reviewer CLI | Model | Isolation & Telemetry | Raw Verdict | Cross-Checked Disposition |
| :--- | :--- | :--- | :--- | :--- |
| `hermes` **(Panel A)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480` (`chmod -R a-w` 35-file RO snapshot, `PYTHONDONTWRITEBYTECODE=1`, `239.3s`, `12,901 B` log `sha256:d5d8fdf3...`, `homing=ORBITING p_fail=0.29 score=+0.42`, `POST_RUN_SNAP_PYCACHE=0`; CLI returned `rc=1` post-output) | **`BLOCK_SPEND`** (`1\|0\|6`) | Caught `eval_dataset:` in both `wc-spec` SFT & DPO YAMLs plus missing fail-closed launcher/dry-run gates (bundled as 1 `P0`), verified Modal H200 / `halo_client` / Offline-GRPO / shared-blob / profile checks clean, and surfaced `6` verified `P2` items (`P2-1`..`P2-6`). |
| `vibe` **(Panel B)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--enabled-tools read_file`, `chmod -R a-w` RO snapshot, `rc=0`, `84.6s`, `3` assistant turns, `28` RO `effect` entries, `0` shell/write, `373,995 B` log `sha256:c05b8a8c...`, `homing=ORBITING p_fail=0.29 score=+0.43`, `POST_RUN_SNAP_PYCACHE=0`) | **`BLOCK_SPEND`** (`2\|2\|0`) | Independently flagged exact `2 P0` (`sft_lora_muse_glimmer_30b.yaml:13-14`, `dpo_muse_glimmer_30b.yaml:9` `eval_dataset:`) + `2 P1` (`launch_meta_ft_orthtriad.py:936-940`, `stage_meta_dec9_dryrun.py:288-290` missing fail-closed rejection) and confirmed `B2`–`B5` + `R7 P2-1..P2-6` clean. |
| Council Host Cross-Check | Host `$0.00` live `halo-private` `v1.3.0`, Modal `1.7.0`, Lean `4.36.0`, `3x -I`, & `audit-check` | RO snapshot deleted post-verdict (`SNAP_GONE=1`); live `HaloArgumentParser` on all 6 YAMLs, live `render_prompt_completions` on ALL `269/29` Flagship #1 (Modal volume) + `491/113` Co-Entry #2 rows with real Jinja templates | **`BLOCK_SPEND`** (`2\|2\|6`) | Live-reproduced **`P0-1`**, **`P0-2`**, **`P1-1`**, **`P1-2`** against real HALO `v1.3.0` (`ValueError: Some keys are not used by the HfArgumentParser: ['eval_dataset']`), confirmed `wc-opti` (`smoke-1h`/`flagship1-8h`/`coentry2-3h`) + `ahraz-arifuddin` `0 P0 | 0 P1`, and verified all `6` Panel A `P2` items. |

Full verbatim critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_ORTHTRIAD_R8_CRITIQUES.md`.

---

## 2. Independent Deterministic, HALO `v1.3.0`, Modal, and Lean Verification (`$0.00` Spend)

| Target | Check | Result / Verified Digest |
| :--- | :--- | :--- |
| **`wc-opti` Unit + R5** | `tests/test_orthtriad_qsi_gate.py` (`3x -I`: `-I -B`, `-I -O -B`, `-I -B -W error`, real `halo-private` imported) + `pytest` (`test_orthtriad_qsi_gate.py`, `test_opti_synth_v2.py`) | **PASS:** `23/23 OK` (`11.272s` / `18.240s` / `11.563s`); `pytest`: **`28 passed in 12.79s`** |
| **`wc-opti` Runtime Verifier** | `verify_orthtriad_runtime.py` (`3x -I` `/usr/bin/python3`) + `SHA256SUMS` | **Bit-exact** `9fcf8c56c503a2c84376df39cdf0836fbda4eb676f59ba441d16dcca4f847794` == `STAGE1_VERDICT.json` (`SHA256SUMS` `3/3 OK`, `verify_orthtriad_runtime.py` `27cf6fe0...`) |
| **`wc-opti` Dry-Runs** | `stage_halo_dec13_dryrun.py --dry-run` (`3x -I`) + `modal_halo_orthtriad_h200.py --dry-run` across `3/3` stages (`3x -I`) | **Bit-exact:** `fdc3080dbaca190490e21c5ff8fa0cef355a6e2e6cbfefdb8658116103288740`; `smoke-1h` `6739c44b...`, `flagship1-8h` `80cd67d5...`, `coentry2-3h` `b4b3f306...` |
| **`wc-spec` Unit + Lean + Firewall** | `tests/test_orthtriad_oracle_lock.py` (`3x -I`), `test_firewall_scale.py` (`3x -I`), `pytest`, `verify_meta_firewall_scale.py --check` (`3x -I`), `verify_orthtriad_oracle_lock.py --check` (Lean `4.36.0`), `stage_meta_dec9_dryrun.py --dry-run` (`3x -I`) | **PASS:** `12/12 OK` (`3x`), `6/6 OK` (`3x`), `pytest` **`18 passed in 15.17s`**, `verify_meta_firewall_scale` bit-exact `7b4e3293...` (`SHA256SUMS` `66/66 OK`), Lean `38/38 []` bit-exact `0d7edb07...`, dry-run bit-exact `16f717c4...` |
| **`halo_client.py`** | `selftest` (`3x -I`) + `check-perms` | **Bit-exact** `7b330760b90b60e0d1b7f3e514adc70dba3ede53692f2ce306158e2359c2cba7` (`10/10` PASS, `0` HTTP on `LLM\|` variants); `chabi/halo.txt` `0o600` (`39 B`) |
| **HALO `v1.3.0` YAML Parser** | Real `HaloArgumentParser(allow_extra_keys=False)` on `smoke-1h`, `flagship1-8h`, `coentry2-3h`, `offline_grpo_muse_glimmer_30b.yaml`, `sft_lora_muse_glimmer_30b.yaml`, `dpo_muse_glimmer_30b.yaml`, + `halo.cli --dry_run` | **4/6 PASS, 2/6 FAIL:** `smoke-1h`, `flagship1-8h`, `coentry2-3h`, `offline_grpo_muse_glimmer_30b.yaml` **PASS** (`halo.cli --dry_run` `4/4 RC=0`); **`sft_lora_muse_glimmer_30b.yaml` & `dpo_muse_glimmer_30b.yaml` FAIL** (`Some keys are not used by the HfArgumentParser: ['eval_dataset']`) |
| **HALO `v1.3.0` Dataset & Jinja Render** | Real `datasets.load_dataset("json")`, `reject_image_columns`, `reject_image_content`, `render_prompt_completions` (`add_generation_prompt=False`) with real `gemma4-reasoning-effort.jinja` (on Modal vol `/corpus_stage3/` files) & `muse-glimmer-reasoning-effort.jinja` (on `wc-spec` files) | **PASS:** Flagship #1 (`wc-spec-scale-cache:/corpus_stage3/` `offline_grpo_train.jsonl` `8c254333...` `269` rows -> `242/27`, `eval` `140a4ce1...` `29` rows) `269/269` + `29/29` clean; Co-Entry #2 (`491` -> `441/50`, `eval` `113` rows) `491/491` + `113/113` clean (`0` `TypeError`) |
| **Modal `1.7.0` & Cloud RO** | `modal --profile ahraz-arifuddin {app,volume,secret} list`, `volume ls --json`, `mlabs` guard tests (`MODAL_PROFILE=mlabs` & `modal --profile mlabs run ... --dry-run`), `halo_probe_r8_post_fix.json` | **PASS ($0.00):** `apps=[]` on `ahraz-arifuddin` & `mlabs`; `ahraz-arifuddin` holds secret `whitecircle-halo-api`, `wc-spec-scale-cache`, and `loom-hf-cache` (`Gemma-4-31B-it @ 842da379` complete w/ 2-hop shared blobs); `mlabs` fails closed (`ERR_FORBIDDEN_MODAL_PROFILE`); WC `spent_micros: 0`, `unlinked: false` |
| **Hygiene & Safety** | `aletheia audit-check --safety-scan --include-host-hygiene` + `git status` across `wc-opti`, `wc-spec`, `wc-showcase`, `halo_client.py`, reports | **PASS:** `wc-opti` (`349`), `wc-spec` (`352`), `halo_client.py` (`1`) `0` findings (`PYCACHE/LAKE/WEIGHTS=0`, `dirty=0`, `wc-showcase#1` `c027fc8a` untouched, `SNAP_GONE=1`) |

---

## 3. Adversarial Audit Focus Checklist (`B1`–`B5` + `R7 P2-1`–`P2-6`)

| Item | Target | Disposition | Notes |
| :--- | :--- | :---: | :--- |
| **`B1` (Modal 3 Stages)** | `wc-opti/scripts/modal_halo_orthtriad_h200.py:686-722, 806-904` | **PASS** | `test_size: 0.1`, `eval_dataset:` rejected (`ERR_FORBIDDEN_HALO_YAML_KEY`), real `HaloArgumentParser` passes `smoke-1h`/`flagship1-8h`/`coentry2-3h`. |
| **`B1` (`wc-spec` 3 Recipes + Launchers)** | `wc-spec/experiments/meta_sam31_firewall_scale/halo_ft_meta/*.yaml`, `launch_meta_ft_orthtriad.py`, `stage_meta_dec9_dryrun.py` | **FAIL (`2 P0 + 2 P1`)** | `offline_grpo_muse_glimmer_30b.yaml` passes, **but `sft_lora_muse_glimmer_30b.yaml:13-14` & `dpo_muse_glimmer_30b.yaml:9` still fail HALO `v1.3.0` (`eval_dataset:`), and launcher/dry-run lack fail-closed rejection.** |
| **`B2` (`list[list[dict]]`)** | `modal_halo_orthtriad_h200.py:1004-1145`, `export_ft_meta.py:403,535`, `verify_meta_firewall_scale.py:353-376`, `launch_meta_ft_orthtriad.py:368-398` | **PASS** | All `269/29` Flagship #1 (Modal vol) & `491/113` Co-Entry #2 rows pass real `render_prompt_completions` + real Jinja templates (`0` `TypeError`). |
| **`B3` (Shared Blobs + Mount)** | `modal_halo_orthtriad_h200.py:322-632, 2081-2152` + `loom-hf-cache:ro` | **PASS** | Non-symlink `<hub>/blobs` confinement verified; escape/direct symlinks fail closed; `loom-hf-cache` verified on `ahraz-arifuddin` with complete `google/gemma-4-31B-it @ 842da379`. |
| **`B4` (`ahraz-arifuddin` Guard)** | `modal_halo_orthtriad_h200.py:207-227, 2074-2085, 2214-2220, 2291-2295` | **PASS** | `whitecircle-halo-api`, `wc-spec-scale-cache`, `loom-hf-cache` all confirmed on `ahraz-arifuddin`; `mlabs` fails closed on import, `modal_main`, and `main()`. (`P2-1`/`P2-2` polish on default placeholder env/policy IDs.) |
| **`B5` / `R7 P2-1..P2-6`** | `halo_client.py:136-171`, `launch_meta_ft_orthtriad.py:473-479,534-542`, `modal_halo_orthtriad_h200.py:230-237,381,1441-1448,1484,1697-1706`, `verify_orthtriad_runtime.py:1565-1570`, `orthtriad_qsi_gate.py:978,1031-1047,1456-1474` | **PASS (`1` P2 residual)** | Zero regressions across all 6 fixes; `P2-3` documents that NFKC re-entry doubles stream count cap (`16 -> 32`) instead of sharing `stream_count`. |

---

## 4. Blocking Findings (`P0 = 2`, `P1 = 2` — All in `wc-spec@3f428625`)

1. **`P0-1` (`wc-spec/experiments/meta_sam31_firewall_scale/halo_ft_meta/sft_lora_muse_glimmer_30b.yaml:13-14`) — Unknown YAML key `eval_dataset:` crashes HALO `v1.3.0` SFT at startup:**
   - **Evidence:** Lines `13-14` still emit `eval_dataset:\n- experiments/meta_sam31_firewall_scale/halo_ft_meta/sft_vlm_firewall_eval.jsonl`. Live execution against real `HaloArgumentParser((SFTScriptArguments, SFTConfig, ModelArguments, ParallelismArguments)).parse_dict(..., allow_extra_keys=False)` raised `ValueError: Some keys are not used by the HfArgumentParser: ['eval_dataset']` (`WITHOUT_EVAL_DATASET_OK` when replaced with `test_size: 0.1`).
   - **Minimal Fix:** Replace `eval_dataset:` block with `test_size: 0.1` (and update `SHA256SUMS` / `STAGE1_VERDICT.json` / `STAGE_DRYRUN_META_DEC9.json` / tests).

2. **`P0-2` (`wc-spec/experiments/meta_sam31_firewall_scale/halo_ft_meta/dpo_muse_glimmer_30b.yaml:9`) — Unknown YAML key `eval_dataset:` crashes HALO `v1.3.0` DPO at startup:**
   - **Evidence:** Line `9` still emits `eval_dataset: experiments/meta_sam31_firewall_scale/halo_ft_meta/dpo_vlm_firewall_eval.jsonl`. Live execution against real `HaloArgumentParser((DPOScriptArguments, DPOConfig, ModelArguments, ParallelismArguments)).parse_dict(..., allow_extra_keys=False)` raised `ValueError: Some keys are not used by the HfArgumentParser: ['eval_dataset']` (`WITHOUT_EVAL_DATASET_OK` when replaced with `test_size: 0.1`).
   - **Minimal Fix:** Replace `eval_dataset:` with `test_size: 0.1` (and resync digests/receipts/tests).

3. **`P1-1` (`wc-spec/scripts/launch_meta_ft_orthtriad.py:938-941`) — Preflight launcher permits `eval_dataset:` without fail-closed schema check:**
   - **Evidence:** `validate_and_stage_ft_meta_launch` sets `min_ds_paths = 1 if has_test_size else 2` and extracts paths via `_extract_yaml_dataset_paths` without rejecting `eval_dataset:`, allowing invalid SFT/DPO recipes to reach `halo launch` and burn paid GPU boot time before crashing (`tests/test_orthtriad_oracle_lock.py:203-229, 1173` also only invokes `HaloArgumentParser` on the GRPO YAML).
   - **Minimal Fix:** Reject `eval_dataset:` fail-closed with `ERR_FORBIDDEN_HALO_YAML_KEY`, require `test_size` in `(0, 1)` when splitting, and extend `test_orthtriad_oracle_lock.py` to test all 3 YAMLs through real `HaloArgumentParser(..., allow_extra_keys=False)`.

4. **`P1-2` (`wc-spec/scripts/stage_meta_dec9_dryrun.py:287-290`) — Dry-run staging check masks `eval_dataset:` under `overall_pass: true`:**
   - **Evidence:** `build_meta_dryrun_receipt` mirrors `min_ds_paths = 1 if has_test_size else 2` with no `eval_dataset:` rejection, producing `"overall_pass": true` in `results/STAGE_DRYRUN_META_DEC9.json` while `verified_yaml_dataset_paths` records 2 paths (`dataset` + `eval_dataset`) for both SFT and DPO.
   - **Minimal Fix:** Mirror the fail-closed `eval_dataset:` rejection + `test_size` validation and regenerate `STAGE_DRYRUN_META_DEC9.json`.

---

## 5. Non-Blocking Hardening Residuals (`P2 = 6` — Verified Across Panel A & Host Cross-Check)

1. **`P2-1` (`wc-opti/scripts/modal_halo_orthtriad_h200.py:142, 158, 174, 1621, 1681-1693`):** Placeholder `environment_id` defaults (`halo-dec13-...`) are not cross-checked against `probe_res["environment_ids_discovered"]` before `_evaluate_prelaunch_real_data_gates` calls `POST /api/event`. Non-blocking because authorized launch CLI passes `--environment-id 23ef9924-...` and `POST /api/event` fails closed before `halo launch`.
2. **`P2-2` (`wc-opti/scripts/modal_halo_orthtriad_h200.py:184-188, 1260-1296, 1735-1739`):** Placeholder `DEFAULT_POLICY_IDS` (`pol_orthtriad_*`) are not cross-checked against `probe_res["policies_summary"]`, and `make_halo_live_dispatcher` sets `inline_policies=event_payload.get("inline_policies")` (`None`), relying on server-side `halo-grpo` condition `41c95ce7`.
3. **`P2-3` (`wc-opti/src/wc_opti/orthtriad_qsi_gate.py:1464-1474`):** On NFKC re-entry (`_already_raw_scanned_utf8=True` with `nfkc_text != text`), creating a fresh `_AirlockScanBudget(..., max_stream_count=budget.max_stream_count)` resets `stream_count=0`, allowing `16 + 16 = 32` streams across the two views instead of `16` total (live-verified: 16 NFKC-mutating streams returned `cleared=True`). Bounded fail-safe cap (`<= 32`), zero active payload escape.
4. **`P2-4` (`wc-opti/scripts/modal_halo_orthtriad_h200.py:837, 1783-1802`; `wc-spec/.../offline_grpo_muse_glimmer_30b.yaml:8-10`):** With `test_size: 0.1`, HALO `v1.3.0` splits `offline_grpo_train.jsonl` internally (`242/27` Flagship #1, `441/50` Co-Entry #2), leaving the separate validated `offline_grpo_eval.jsonl` (`29` / `113` rows) unused during training.
5. **`P2-5` (`scratch/HALO_R8_FIX_RECEIPT.md:43` vs `wc-opti/.../SHA256SUMS:2-3`):** Receipt row 2 cites `9fcf8c56...` (the stdout / `STAGE1_VERDICT.json` digest) in the Verified SHA-256 column alongside `verify_orthtriad_runtime.py` (`27cf6fe0...`). Labeling nit only.
6. **`P2-6` (`wc-spec/.../dpo_muse_glimmer_30b.yaml:38`, `offline_grpo_muse_glimmer_30b.yaml:44`):** `use_peft: false` on 30B `Muse-Glimmer-30B` vs 1x H200 (`141 GB` HBM) budget assumption (`$5.20`/`$5.50`); confirm `use_peft: true` or multi-GPU ZeRO/FSDP before Meta Dec-9 launch (already blocked by `P0-1`/`P0-2`).

---

## 6. Pre-Spend Authorization Verdict

- **Overall R8 Delta Scope (`wc-opti@6504f6ef` + `wc-spec@3f428625` + `ahraz-arifuddin`):** **`BLOCK_SPEND`** (`P0: 2 | P1: 2 | P2: 6`). Close `P0-1`, `P0-2`, `P1-1`, and `P1-2` in `wc-spec` before any `launch_meta_ft_orthtriad.py` live spend.
- **Note for `@coordinator`:** `wc-opti@6504f6ef` (`modal_halo_orthtriad_h200.py` stages `smoke-1h`, `flagship1-8h`, `coentry2-3h`) + `tools/halo_client.py` (`f351e39f`) + `ahraz-arifuddin` Modal & White Circle infra independently scored **`0 P0 | 0 P1`** (`P2-1`..`P2-5` only).
