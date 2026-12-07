# Blinded 2-Architecture Tier-P1 Non-Claude Audit Critiques: HALO `OrthTriad` Pre-Spend Delta R8 (`2026-12-05`)

- **Audit Scope:** Pre-spend R8 delta blinded 2-architecture Tier-P1 non-Claude audit (`SOP-11` / `SOP-11b` / `SOP-20` / `profiles/council-router.md`, **`H4` STRICT ZERO CLAUDE**, `0` `opencode-go`/`grok`, `0` Tier-P2 frontier burn, `$0.00` CPU + Lean `4.36.0` verification only, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/halo_triad_r8_audit/snap`, `35` staged files incl. `MANIFEST.txt`, `0` `.git`/`chabi/*`/`__pycache__` files in snapshot, `PYTHONDONTWRITEBYTECODE=1`, deleted post-verdict `SNAP_GONE=1`).
- **Pareto Model DB Selection (`select_pareto_model.py --task delta_audit --domain rl_ml --private --count 2`):**
  - Slot 1: `hermes/deepseek-v4.1-flash-1017` (`P1_high_pareto_workhorse`, eastern, `cost=2`, `score=58.75`, `h4_rl_allowed=true`, `zdr_private_ok=true`).
  - Slot 2: `vibe/mistral-large-4-0` (`P1_high_pareto_workhorse`, western, `cost=3`, `score=39.17`, `h4_rl_allowed=true`, `zdr_private_ok=true`).
- **Audited Targets (R8 Delta vs R7 `b584848e` / `9d4545ec`):**
  1. `Foundation-0/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ 6504f6efa7876e2091a68c793ba270da03f5f17a`, delta `b584848e..6504f6ef`, `5` files `+734/-102`)
  2. `Foundation-0/wc-spec` (`feat/orthtriad-oracle-lock-38thm @ 3f42862507f180b9713c3963ea59fd6d4b581cbf`, delta `9d4545ec..3f428625`, `14` files `+776/-649`)
  3. `$HOME/Projects/expedition/tools/halo_client.py` (`sha256:f351e39ffbf7a736cf6d4a8098c9e8a7607d04af78e083995faffbc2fa4a0d8e`)
  4. `Foundation-0/wc-showcase` (`main @ c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f`, untouched, `dirty=0`)
  5. Receipts & Observed Specs in Snapshot: `HALO_R8_FIX_RECEIPT.md` (`d27c44f48a037bda48f0ba2106a86768c581e98eb8b293edea7aa442e2cae284`), `LIVE_HALO_FLAGSHIP_RECEIPT.md`, `halo_probe_r8_post_fix.json` (`a5cbb8c2a8942830860fcdd32f133babb30f2137608ec04c3e8654f66c02712c`), `CLOUD_INVENTORY_OBSERVED.md`, `HALO_V130_SCHEMA_SPEC.md`.
- **Prompt Blindness Verification:**
  - `PROMPT_R8_A.md` (`3358 B`, `sha256:8246d0acd370664de1428ce3d2e137655cfd0d85aee024068fbb02a54437bd19`) and `PROMPT_R8_B.md` (`3140 B`, `sha256:faafdb2a60ac6f283590f86edb484939356f31cd16b22816436e6bcc2c1aaaa9`) plus `CLOUD_INVENTORY_OBSERVED.md` and `HALO_V130_SCHEMA_SPEC.md` returned `0` hits on strict `grep -inE` blindness scan (`BLINDNESS=0`); `ext_worker_run.py --dry-run` confirmed `route=PASS h4=PASS` on both launchers.

---

## 1. Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, RO Snapshot)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480` (`chmod -R a-w` RO snapshot, `PYTHONDONTWRITEBYTECODE=1`, `route=PASS h4=PASS`, blinded prompt `0` hits)
- **Telemetry:** `elapsed=239.3s`, `homing=ORBITING p_fail=0.29 score=+0.42`, raw log `12,901 B` (`sha256:d5d8fdf3017e4a5ff9969409a0353f20fe0126263d5abc340408ad531d03c8f2`), `session_id=local-1dd2cf301184ca77bf3be0e13b74151192ff8c80bbaa6997075e9741e432b9e8`, `POST_RUN_SNAP_PYCACHE=0` *(completed full audit and emitted complete 5-section report; CLI exited `rc=1` post-output)*
- **Raw Verdict:** **`BLOCK_SPEND`** (`P0: 1 | P1: 0 | P2: 6`)

### Verbatim Final Report

```markdown
# R8 Pre-Spend Delta Audit — Verdict: BLOCK_SPEND

**Scope:** 36-file read-only snapshot, reviewed statically (no writes, no network, no credential reads). Executable re-verification of the live Modal/HALO paths was not possible in this session (script execution is blocked in unattended mode), so the table distinguishes *verified by inspection/hash* from *not independently executed*.

---

## 1. Verdict

**BLOCK_SPEND** — 1 × P0. The five Modal H200 runtime areas are clean; the `wc-spec` ft-meta launcher path still ships two recipes that are guaranteed to fail HALO v1.3.0 config parsing *after* the paid container/GPU is already up.

## 2. Severity Counts

`P0: 1 | P1: 0 | P2: 6`

## 3. Per-Item Check Table

| Item | Area | Result |
|---|---|---|
| **B1** | YAML schema (`test_size` vs `eval_dataset`), Modal 3 stages | **PASS** — `wc_opti/scripts/modal_halo_orthtriad_h200.py:865-871` emits `dataset:` + `test_size: 0.1`; no `eval_dataset`; guard at `:686-698` rejects it (`ERR_FORBIDDEN_HALO_YAML_KEY`). All 3 stages share one builder. |
| **B1** | YAML schema, `wc_spec` 3 recipes | **FAIL (P0)** — `sft_lora_muse_glimmer_30b.yaml:13-14` and `dpo_muse_glimmer_30b.yaml:9` still emit `eval_dataset:`; only `offline_grpo_muse_glimmer_30b.yaml` was fixed (`patches/wc_spec_r7_to_r8_stat.txt` shows 1 YAML touched). |
| **B1** | Launcher/dry-run fail-closed | **FAIL (P0)** — `launch_meta_ft_orthtriad.py:893-961` performs no unknown-key validation and `:939-941` actively *requires* 2 dataset paths when `test_size` is absent; `stage_meta_dec9_dryrun.py:288-290` identical. Dry-run receipt `results/STAGE_DRYRUN_META_DEC9.json` records 2 paths for sft/dpo with `overall_pass:true`. |
| **B2** | Offline-GRPO `completions: list[list[dict]]` | **PASS** — `modal…:1004-1019,1046-1060`; `_convert…:1128-1133`; `export_ft_meta.py:403,535`; `verify_meta_firewall_scale.py:353-376`; `launch_meta_ft_orthtriad.py:368-398`; all 4 GRPO sample JSONLs verified by `jq` (`completions` = array-of-array-of-object, `role:"assistant"`, `len(rewards)==len(completions)`). |
| **B3** | Shared-blob symlink verifier + `loom-hf-cache:ro` | **PASS** — `…:320-340` rejects any final `resolve()` outside `snap_root`/`<repo>/blobs`/`<hub>/blobs`; `:343-375` rejects absolute/`..`/NUL shard names; `:378-382` rejects symlinked `snap_dir`/parent; `:406-426` requires non-symlink `<hub>/blobs`; `:251,267,930-934` mount/env wiring matches inventory. No escape path found. |
| **B4** | Profile guard / prerequisites | **PASS (with P2 notes)** — `validate_modal_profile:207-227`; module guard `:2074-2079`; `modal_main:2214-2220`; `main:2292-2321`. No `mlabs` billing path found. `--environment-id`/`--policy-ids` validation gaps → P2-1/P2-2. |
| **B5** | 6 hardening fixes + regressions | **5 PASS / 1 P2** — see P2-3 (PDF stream-count budget now double-counted across NFKC view). |
| **R7 P2-1** | BOM/ZWSP/NUL `LLM\|` | **PASS** — `tools/halo_client.py:136,140-143,155-171,409-416,467`; `launch_meta…:534-542`. Leading `\s/\u200b/\ufeff/\x00` rejected pre-HTTP; embedded control chars rejected. |
| **R7 P2-2** | strict `spent_micros` | **PASS** — `modal…:230-237,1484,1697-1706`; `launch_meta…:473-479` (`type(x) is int and x >= 0`). Bool/str/float/None/negative rejected. |
| **R7 P2-3** | `snap_dir.is_symlink()` | **PASS** — `modal…:381` (direct check, plus parent). |
| **R7 P2-4** | `rem_timeout_s` finite positive | **PASS** — `modal…:1441-1448`; launcher bounds `timeout_s` at `launch_meta…:842`. |
| **R7 P2-5** | verifier `"pass": all_caught` | **PASS** — `verify_orthtriad_runtime.py:643,1565-1570`; `run_all` gates on `r5["pass"]`; SHA256SUMS entry for that file verifies OK (`sha256sum -c`). |
| **R7 P2-6** | PDF lexer + NFKC stream budget | **PASS w/ P2-3** — `orthtriad_qsi_gate.py:927-984` (`best+2<=n`), `:1029-1049` (`_advance_lex_to(body_start)`), `:1456-1471` (NFKC re-entry). Budget reset detail is P2-3. |

## 4. Findings

### [P0] `eval_dataset:` survives in the SFT and DPO recipes — guaranteed paid-run crash

`wc_spec/experiments/meta_sam31_firewall_scale/halo_ft_meta/sft_lora_muse_glimmer_30b.yaml:13-14`
`wc_spec/experiments/meta_sam31_firewall_scale/halo_ft_meta/dpo_muse_glimmer_30b.yaml:9`

Trace:
1. `docs/HALO_V130_SCHEMA_SPEC.md:4,9` — `HaloArgumentParser.parse_dict/parse_yaml_file(allow_extra_keys=False)` is used by **all** training scripts, and `eval_dataset` is declared on **none** of `SFTScriptArguments/SFTConfig/DPOScriptArguments/DPOConfig/ModelArguments/…` → `ValueError: Some keys are not used by the HfArgumentParser: ['eval_dataset']`.
2. `launch_meta_ft_orthtriad.py:893` infers `sft` / `preference/dpo`; `:938-961` only extracts dataset **paths**, never keys; `:957` materializes the YAML *preserving* `eval_dataset`; `:1018-1023` launches `halo launch <method> <staged.yaml>`.
3. `stage_meta_dec9_dryrun.py:284-295` likewise validates only paths — so the $0.00 gate reports `overall_pass:true` (confirmed in `results/STAGE_DRYRUN_META_DEC9.json`: sft/dpo each list 2 paths).
4. Tests never catch it: `tests/test_orthtriad_oracle_lock.py:1173` parses only the **GRPO** YAML with the real parser; the SFT YAML is exercised only through mocked subprocess runners (`:200-230`) and `eval_dataset` is used as *valid* fixture YAML at `:225,585,611`.

Impact: `halo launch sft` / `halo launch preference/dpo` boots the paid H200 job, then dies at config parse — GPU-minutes burned, run aborted, and the R8 receipt’s "all YAML configs verified" claim is false. This is the exact P0 class R8 was supposed to close, closed for 4 of 6 configs only.

Minimal fix (two parts, both required):
- Rewrite `sft_lora_…yaml:13-14` and `dpo_…yaml:9` to `test_size: 0.1` (drop the eval path), matching the GRPO recipe.
- Add a fail-closed schema gate in `launch_meta_ft_orthtriad.py` (and mirror it in `stage_meta_dec9_dryrun.py`) that rejects `eval_dataset:` with `ERR_FORBIDDEN_HALO_YAML_KEY` **before** `live` subprocess spawn — so a future re-introduction cannot reach `halo launch`. Update `min_ds_paths` logic at `:939-941` accordingly, and add the real-parser test for all three YAMLs.

### [P2-1] `--environment-id` default is a nonexistent environment and is never validated

`modal_halo_orthtriad_h200.py:142,158,174` (placeholder names `halo-dec13-…`), `:1621`, `:1681-1693`, `:1235-1245`.

`probe_readonly()` returns `environment_ids_discovered` (`tools/halo_client.py:722-729,788`) — only `23ef9924-…` per `docs/halo_probe_r8_post_fix.json` — but `execute_live_h200_rlvr_stage` never checks `eff_env` against it. Omitting `--environment-id` (or passing a typo) passes the entire preflight and fails at the first live `POST /api/event` in `_evaluate_prelaunch_real_data_gates:1235` — inside the already-billing container. Fix: `require_ok(eff_env in probe_res["environment_ids_discovered"] or UUID-regex(eff_env), "ERR_HALO_ENV_ID", …)` before `build_wired_orthtriad_engine`.

### [P2-2] `--policy-ids` are placeholder strings, never validated, and never actually sent

`modal_halo_orthtriad_h200.py:184-188,2221,1260-1296`.

`DEFAULT_POLICY_IDS` (`pol_orthtriad_anti_collusion_v1`, …) are not the real UUIDs (`63ce5b7f…`, `0db9e9c1…`, `61c9be95…`). The dispatcher sends `inline_policies=event_payload.get("inline_policies")` (`:1273,1295`) — the engine populates `policy_ids`, not `inline_policies` — and merely embeds `attached_policy_ids` as text inside the message content (`:1284`). So the `len(policy_ids) > 0` gate (`:928,1735`) is satisfied by strings that are never used and never checked against `probe_readonly()["policies_summary"]`. Enforcement relies entirely on the server-side `halo-grpo` condition. Fix: verify each requested id exists in `policies_summary` and/or pass them as `inline_policies`.

### [P2-3] NFKC re-entry doubles the PDF stream-count budget (16 → 32)

`wc_opti/src/wc_opti/orthtriad_qsi_gate.py:1464-1471`

`eff_nfkc_budget = _AirlockScanBudget(..., max_stream_count=budget.max_stream_count)` creates a **fresh** counter, so the same document’s `stream` headers are charged against two independent caps. `MAX_ZONE_B_STREAM_COUNT = 16` (`:58`) is documented as "across all depths" (`:658`). Repro: a PDF with 16 NFKC-mutating streams passes both views (16 + 16); only 17 in one view trips `ERR_ZONE_B_PDF_STREAM_BOMB` (test at `tests/test_orthtriad_qsi_gate.py:2010-2025` only covers 12/17 single-view). Not an escape — bounded at ≤32 — but the documented cap is now 2×. Fix: carry `stream_count` into the child budget (`stream_count=budget.stream_count`) instead of resetting it.

### [P2-4] Held-out eval splits are validated but never used; eval is silently a 10% slice of the *train* file

`modal_halo_orthtriad_h200.py:837,1783-1802` (`_ = eval_dataset_path`), `wc_spec/…/offline_grpo_muse_glimmer_30b.yaml:8-10`.

`build_stage_rlvr_recipe_yaml` discards `eval_dataset_path`, so HALO splits the *train* JSONL by `test_size`. The SHA-pinned, leakage-checked eval files (29 rows flagship / 113 rows coentry2, `DATASET_MANIFEST.json`) are orphaned despite the receipt claiming "verified both flagship1 (269/29) and coentry2 (491/113)". Reported eval metrics are therefore not the frozen held-out metric. Fix: either concatenate train+held-out and document the split, or emit a recipe that actually consumes the eval file (if HALO v1.3.0 has no such key, state the deviation explicitly in the receipt).

### [P2-5] Receipt digest misattribution + snapshot-completeness of the verifier bundle

`wc_opti/experiments/dec05_orthtriad_qsi_runtime/SHA256SUMS:2-3` vs `docs/HALO_R8_FIX_RECEIPT.md:43`.

`sha256sum -c` shows `verify_orthtriad_runtime.py → 27cf6fe0…` (OK); `9fcf8c56…` is listed for **STAGE1_VERDICT.json**, which is absent from the snapshot (as is `README.md`). The receipt reports `9fcf8c56…` as the *verifier’s* verified digest, so the "3x bit-exact" attestation cannot be tied to the code that ran. Fix: correct the receipt label and include `STAGE1_VERDICT.json`/`README.md` in the audited snapshot.

### [P2-6] Full-parameter (`use_peft: false`) 30B recipes vs 1×H200 budget — confirm intent before spend

`dpo_muse_glimmer_30b.yaml:38`, `offline_grpo_muse_glimmer_30b.yaml:44`, `launch_meta_ft_orthtriad.py:80-85`.

The SFT recipe is LoRA (`use_peft: true`), but DPO and Offline-GRPO set `use_peft: false` while the budget model assumes one H200 at $4.54/hr ($5.20 / $5.50). Full-parameter AdamW on 30B ≈ 60 GB weights + 60 GB grads + 120 GB fp32 states > 141 GB HBM. I cannot verify HALO’s optimizer defaults from this snapshot, so this is flagged as a pre-flight check, not a proven defect: confirm `optim`/ZeRO or set `use_peft: true`.

---

## 5. What is verified clean

- **No `mlabs` billing path found.** `validate_modal_profile` is enforced at module import when `_modal.is_local()` (`:2074-2079`), in `build_live_execution_spec:921`, in `modal_main:2214-2220` (three independent sources: `--modal-profile`, `MODAL_PROFILE`, `modal.config._profile`), and `main()` refuses `--live-modal` outside `modal run` (`:2310-2321`). Missing `loom-hf-cache` on `mlabs` additionally fails `Volume.from_name(...).read_only()` closed.
- **Symlink confinement.** Final `Path.resolve()` must be lexically inside `snap_root`, `<repo>/blobs`, or non-symlink `<hub>/blobs`; `..`/absolute/`~`/NUL shard names and symlinked `snap_dir`, `snapshots/`, `<hub>/blobs` all rejected. The `<hub>/blobs` escape attempt in the test suite is rejected (`test_orthtriad_qsi_gate.py:1152-1180`).
- **Writable-env isolation.** `build_container_env` routes every cache to `/opti_vol`, and `assert_no_writable_env_on_readonly_mounts` is re-applied to the container env, the image env, and the subprocess env (`:572,671,940,1670,1839,1993,2103`).
- **Watchdog/budget.** Stage caps $4.54 / $36.32 / $13.62 ≤ $212; HALO caps $45/$200/$100 ≤ $500; `spent + stage_cap ≤ pool` pre-launch; 30 s throttled credit polling with 3-strike fail-closed; wall-clock cap derived from `min(timeout, budget) − margin`.
- **One documentation discrepancy, no code impact:** `CLOUD_INVENTORY_OBSERVED.md:15` says repo-blob symlinks point at `../../../blobs/<2hex>/<64hex>` (3 hops). The observed link size (`79` B) and the test at `test_orthtriad_qsi_gate.py:1119` both imply `../../blobs/<2hex>/<64hex>` (2 hops → `<hub>/blobs`). Either way the verifier resolves and confines correctly; the inventory line should be corrected to avoid a future "fix" that breaks the strict containment.

**Bottom line:** do not authorize live spend until the two `eval_dataset:` recipes and the missing schema gate (P0) are fixed; P2-1/P2-2 are worth closing in the same pass because they determine whether the first live event succeeds after the GPU has started billing.
```

---

## 2. Panel B — `vibe` CLI (`mistral-large-4-0`, RO Snapshot)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--enabled-tools read_file`, `chmod -R a-w` RO snapshot, `PYTHONDONTWRITEBYTECODE=1`, `route=PASS h4=PASS`, blinded prompt `0` hits)
- **Telemetry:** `rc=0`, `elapsed=84.6s`, `3` assistant turns, `28` `effect` entries (`0` shell/write), `homing=ORBITING p_fail=0.29 score=+0.43`, raw log `373,995 B` (`sha256:c05b8a8cd1f7e3cf66a4d1f60e3c07f8e8806b90169ace904368ddd05ddef5fd`), `POST_RUN_SNAP_PYCACHE=0`
- **Raw Verdict:** **`BLOCK_SPEND`** (`P0: 2 | P1: 2 | P2: 0`)

### Verbatim Final Report

```markdown
All reads complete. Here is the adversarial R8 report.

---

# R8 Pre-Spend Delta Audit — Report

## 1. Verdict: `BLOCK_SPEND`

## 2. Severity Counts: `P0: 2 | P1: 2 | P2: 0`

## 3. Per-Item Check Table

| Item | Result | Evidence |
| :--- | :--- | :--- |
| **B1** YAML schema (`eval_dataset` vs `test_size`) | **FAIL** | Generated recipes OK (`modal_halo_orthtriad_h200.py:868` emits `test_size`, `validate_recipe_model_keys` rejects `eval_dataset:`); `offline_grpo_muse_glimmer_30b.yaml:11` OK — but `sft_lora_muse_glimmer_30b.yaml:13` and `dpo_muse_glimmer_30b.yaml:9` still contain `eval_dataset:` |
| **B2** Offline-GRPO `completions: list[list[dict]]` | PASS | All 5 `samples/*.jsonl` use `[[{"role":"assistant","content":...}], ...]`; enforced in `modal_halo_orthtriad_h200.py:1046-1060`, `verify_meta_firewall_scale.py` (`ERR_HALO_GRPO_MSG_SCHEMA`), `export_ft_meta.py:403,535`, `launch_meta_ft_orthtriad.py:368-395` |
| **B3** Shared-hub blobs symlink confinement + `loom-hf-cache:ro` | PASS | Direct `snap_dir.is_symlink()`/`parent.is_symlink()` reject; shared blobs confined to non-symlink `<hub>/blobs`; `/hf_cache` RO mount wired (`modal_halo_orthtriad_h200.py:2074-2160`); layout matches `docs/CLOUD_INVENTORY_OBSERVED.md` |
| **B4** Profile guard (`ahraz-arifuddin`, never `mlabs`) | PASS | `validate_modal_profile` at import (`modal_halo_orthtriad_h200.py:2075-2080`), `modal_main` (~2211-2219), `main()` (~2290-2296); `ERR_FORBIDDEN_MODAL_PROFILE` fail-closed |
| **B5** Hardening (BOM/ZWSP/NUL, strict `spent_micros`, `rem_timeout_s`, `"pass": all_caught`, PDF lexer/NFKC) | PASS | `tools/halo_client.py:133-172` + selftest `:1010-1060`; `_require_strict_nonneg_int` + `type(raw_spent) is int` in both launchers; `rem_timeout_s` check `modal_halo_orthtriad_h200.py:1438-1446`; `orthtriad_qsi_gate.py:1028-1052, 1453-1471`; diff confirms `"pass": all_caught` |
| **R7 P2-1..P2-6** | PASS (all 6) | Each maps to a verified code site above |

## 4. Findings

**[P0] `wc_spec/experiments/meta_sam31_firewall_scale/halo_ft_meta/sft_lora_muse_glimmer_30b.yaml:13-14`** — Still contains `eval_dataset:` pointing at `sft_vlm_firewall_eval.jsonl`. Trace: `docs/HALO_V130_SCHEMA_SPEC.md:2` states `eval_dataset` is declared on none of the 4 argument dataclasses and `parse_dict(allow_extra_keys=False)` is the default for `sft.py`. Impact: HALO v1.3.0 `HaloArgumentParser` raises `ValueError: Some keys are not used...` at launch — the SFT phase crashes before any training step. Minimal fix: replace `eval_dataset:` block with `test_size: 0.1` (spec §2 confirms `test_size` drives the train/test split for all scripts).

**[P0] `wc_spec/experiments/meta_sam31_firewall_scale/halo_ft_meta/dpo_muse_glimmer_30b.yaml:9`** — Same violation: `eval_dataset: experiments/.../dpo_vlm_firewall_eval.jsonl`; `DPOConfig`/`DPOScriptArguments` do not declare it. Impact: DPO phase fails `allow_extra_keys=False` validation at launch. Minimal fix: `test_size: 0.1`, drop `eval_dataset:`.

**[P1] `wc_spec/scripts/launch_meta_ft_orthtriad.py:936-940`** — `validate_and_stage_ft_meta_launch` accepts `eval_dataset:`-style YAMLs (requires only ≥2 extracted paths when `test_size` is absent) and never rejects the `eval_dataset:` key fail-closed, unlike `validate_recipe_model_keys` (`ERR_FORBIDDEN_HALO_YAML_KEY`) in wc-opti. Impact: invalid SFT/DPO recipes pass staging and fail only inside the paid container. Minimal fix: add the same `eval_dataset:` regex rejection + `test_size`-required check before staging.

**[P1] `wc_spec/scripts/stage_meta_dec9_dryrun.py:288-290`** — Same gap: `min_ds_paths = 1 if has_test_size else 2` lets `eval_dataset:`-bearing SFT/DPO YAMLs pass the dry-run receipt (`STAGE_DRYRUN_META_DEC9.json` currently records 2 paths for both, masking the schema violation). Minimal fix: reject `eval_dataset:` outright and require `test_size` for grpo/offline, matching wc-opti's guard.

**Note on scope:** the R8 fix receipt's Blocker-1 closure covered only the Offline-GRPO YAML and generated stage recipes; the SFT and DPO ft-meta recipes were not converted. B2–B5 and all six R7 P2 items verified clean against the live files.
```
