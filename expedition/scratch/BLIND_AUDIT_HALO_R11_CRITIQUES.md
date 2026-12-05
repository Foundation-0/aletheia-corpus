# Blinded External Audit Critiques: `wc-opti @ f57a8fb8` (HALO R11 Batched Eval + `stop_reason` Gate + Modal->HF Private LoRA Uploader)

- **Audit Round:** R11 Pre-Spend & Pre-Upload Audit (`$0.00`, CPU-Only, `H4` Zero-Claude Enforced)
- **Blinded Prompt:** `$HOME/.gemini/antigravity-cli/brain/0cc6fe79-0dc3-47cb-852e-4a8c692d432e/scratch/PROMPT_BLIND_HALO_R11.md` (`sha256:96e1857974b6e65ac90612377081bb1eeb55f1c20f5454482d3c6531e29e46be`, zero model/vendor/tier/CLI/prior-verdict strings)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/halo_r11_audit/` (`9` read-only files `0444`/`0555`, deleted post-verdict `SNAP_GONE=1`):
  - `src/wc_opti/eval_orthtriad_wc.py` (`69b3450fb2737622621c3c8817b981171c25d864730a8b3c7740ef6b9e367665`)
  - `scripts/modal_halo_eval_h200.py` (`2c71c49227ec6d683452b66b2c0ec91cca47015972832d20723e5f9a21261a3f`)
  - `scripts/modal_halo_hf_upload.py` (`30c1f19e275e42010c882f3caacddb8d1353ef55293abf1ac4c4f3c72949df06`)
  - `tests/test_halo_coentry2_and_eval.py` (`b5ce49450bfa5e127bf1382a873712b9fc3e62327a80bfa009e95dbdb4f072bc`)
  - `tests/test_halo_batched_eval_and_hf_upload.py` (`a3b7eb4bd2445b37de5bf6ef16117cf148ae374437ed723b6c6e45a3d9b440e3`)
  - Supporting unchanged imports: `src/wc_opti/orthtriad_qsi_gate.py` (`26592505...`), `scripts/modal_halo_orthtriad_h200.py` (`a233a640...`), `scripts/stage_halo_dec13_dryrun.py` (`1c73f993...`), `HALO_BATCHED_EVAL_OPT_RECEIPT.md` (`717bc95a...`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`--read-only --timeout 480`, `rc=0`, `229.9s`, `13,194 B` log, `sha256:647f9b8b542fe070980e6d95ce611628216f0907b5aa554933219914644398e8`)
  2. **Panel B (`vibe`):** `mistral-large-4-0` (`--read-only --thinking low --timeout 360` -> `--enabled-tools read_file`, `rc=0`, `107.0s`, `6` assistant turns, `16` RO `file_system.read_file` tool calls, `700,043 B` JSON log `sha256:8295e2613e3ac28561df1ac2fba0b772e59ff11d254c64b1fb675f8453f74158`, extracted `25`L `sha256:8d83204ce339dfd0b67fb3523b40547e9a25b1603ec931da97ec7e7a4395d1d1`)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Raw Critique

~~~~text
VERDICT: BLOCK_SPEND
COUNTS: P0=1 | P1=6 | P2=10

SUBSYSTEM TABLE:
| # | Subsystem | Status | Exact file:line evidence |
| 1 | Left-padded batched generation (`configure_left_padding_safely`, mask/BOS, `outputs[:, input_len:]`, uneven batch, Base/LoRA parity, cache, watchdog, VLM fallback) | FAIL | scripts/modal_halo_eval_h200.py:713-728, 767-803, 839-877, 996-1015, 1034-1050 |
| 2 | Official template resolution + `stop_reason`/truncation gate | FAIL | scripts/modal_halo_eval_h200.py:280-300, 641-662; src/wc_opti/eval_orthtriad_wc.py:1505-1529, 1604-1612 |
| 3 | Modal→HF private uploader (RO mount, /tmp+finally, private guard, whitelist, receipt chain) | FAIL | scripts/modal_halo_hf_upload.py:164, 655-657, 962-965, 1094, 1453-1463 |
| 4 | Budget caps / CLI fail-closed / test fidelity | FAIL | src/wc_opti/eval_orthtriad_wc.py:55-72; scripts/modal_halo_eval_h200.py:332-336, 1649-1654; tests/test_halo_batched_eval_and_hf_upload.py:196-221 |
| 5 | Receipt claims vs implemented behaviour | FAIL | HALO_BATCHED_EVAL_OPT_RECEIPT.md:37,47 vs eval:713-728, upload:1456-1463 |

FINDINGS BY SEVERITY:

- P0 (uploader cannot execute its primary live path; fails closed, so no leak):
  `scripts/modal_halo_hf_upload.py:962-965` copies `adapter_config.json` (and every whitelisted tokenizer file, `:106`) byte-for-byte into the bundle, then `verify_staged_lora_bundle` runs `scan_staged_bundle_for_leaks` (`:1094`) which rejects any `_INTERNAL_MOUNT_PREFIXES` hit (`:164`, raise at `:655-657`). A real checkpoint's `adapter_config.json` carries `base_model_name_or_path` and `tokenizer_config.json` carries `name_or_path` set to the path used at train time; the training stage writes `model_name_or_path: {resolved_model_path}` from the local snapshot (`scripts/modal_halo_orthtriad_h200.py:2756-2760`, `:1707`), where resolution returns a mount path (`:1486`, `:1505`) such as `/opti_vol/hf_home/hub/models--…` or `/wc_cache/hf/hub/models--…`. Trigger: any upload of a checkpoint produced by the offline-gated training path — i.e. the default `DEFAULT_FLAGSHIP1_LORA_CHECKPOINT` / `DEFAULT_COENTRY2_LORA_CHECKPOINT`. Result: deterministic `ERR_HOST_PATH_LEAK` after the GPU eval spend, no upload. Minimal fix: in `stage_inference_lora_bundle`, parse `adapter_config.json`, rewrite `base_model_name_or_path` to `UPLOAD_TARGETS[target]["base_model"]` (and drop any local `revision`), canonicalise/drop `name_or_path` in `tokenizer_config.json`/`special_tokens_map.json`, write the sanitised copies, and hash those (PEFT only warns on a mismatched base path, so this is safe).

- P1: explicit `--max-truncation-rate` is silently unenforced when generation metadata is absent. `scripts/modal_halo_eval_h200.py:1268-1272` extracts `base/lora_gen_meta` from `gpu_meta["per_item_generation_meta"]`; `:1288-1293` initialises `trunc_gate_ok = True` and only overwrites it if telemetry exists; `:1336-1341` then asserts on that flag. Downstream, `src/wc_opti/eval_orthtriad_wc.py:1545-1551` + `:1604-1612` compute `generation_telemetry` (and therefore evaluate the gate) only when `has_gen_meta`. Trigger: any `completion_generator_fn` that returns completions without `per_item_generation_meta` (the repo's own fixture does exactly this at `tests/test_halo_coentry2_and_eval.py:1434-1438`), or any future refactor of the generator. Result: `eval_report.json["overall_pass"] == true` while the operator's fail-closed gate was never evaluated. Fix: if `max_trunc_q is not None` and telemetry is missing, raise `ERR_MISSING_STOP_META` before writing `overall_pass`.

- P1: default generation budget makes truncation the norm and the gate is off by default. `scripts/modal_halo_eval_h200.py:136` sets `DEFAULT_MAX_NEW_TOKENS = 256`, while the training recipe allowed `max_completion_length: 2048` (`scripts/modal_halo_orthtriad_h200.py:1750`) and the defaults enable thinking (`:162`) / `reasoning_effort="high"` (`:178`). With no `--max-truncation-rate` (`:1709`, default `None`), `src/wc_opti/eval_orthtriad_wc.py:1505-1518` reports `truncation_gate_enforced=false`, `gate_passed=true`, so `overall_pass` stays true (`scripts/modal_halo_eval_h200.py:1300-1301,1330`). Trigger: default smoke/full invocation on a reasoning model. Result: mid-thought completions are scored as if valid, and the Base-vs-LoRA OrthTriad delta is measured on truncated text. Fix: raise the default `max_new_tokens` toward the training completion budget and/or make `--max-truncation-rate` mandatory (or default non-trivial) for live mode.

- P1: documented HF secret is never attached. `scripts/modal_halo_hf_upload.py:1456-1463` builds `_UPLOAD_SECRETS` only from `HALO_MODAL_HF_SECRET_NAME` or `from_local_environ`; `DEFAULT_HF_SECRET_NAME` is imported at `:60` but used solely as a label in the spec (`:1231`). The live path then requires `HF_TOKEN` inside the container (`:1319-1325`). The eval script has the identical pattern (`scripts/modal_halo_eval_h200.py:1497-1505`). Trigger: a normal Modal account where the token lives in a secret named `huggingface-secret` and `HALO_MODAL_HF_SECRET_NAME` is unset. Result: `ERR_HF_TOKEN_MISSING` after staging (uploader), and no token for cold-cache weight downloads (eval). Fix: default `hf_secret_name` to `DEFAULT_HF_SECRET_NAME` when the env override is empty, and attach it.

- P1: model-card training claims are target-level constants, not bound to the checkpoint. `scripts/modal_halo_hf_upload.py:426-433` and `:455-467` hard-code steps, epoch, unmasked tokens, loss and logp margins; `generate_apros_lora_readme` prints them (`:757-760`, `:783-787`); `stage_inference_lora_bundle` accepts any `checkpoint_path` under `/opti_vol` (`:1201-1203`) and never compares `checkpoint-<N>` to `optimization_steps`, nor `adapter_config.base_model_name_or_path` to the target `base_model`, nor `target` to the adapter family. Trigger: `--checkpoint-path …/checkpoint-128` of the same run, a different run directory, or a Muse adapter uploaded under `--target flagship1`. Result: a public/private HF card asserts metrics and an upstream base that do not belong to the uploaded weights. Fix: require `basename(checkpoint) == f"checkpoint-{optimization_steps}"` (or record the actual step), and require the adapter config's base model to match `UPLOAD_TARGETS[target]["base_model"]` before staging.

- P1: Muse-Glimmer intermediate segment closer is treated as a terminal stop. `scripts/modal_halo_eval_h200.py:641-649` adopts `generation_config.eos_token_id` wholesale, and `:655-662` only adds `<|eot|>` explicitly; `<|eom|>` is never excluded, and `tests/test_halo_coentry2_and_eval.py:882` enshrines `[200001, 200008]` as the stop set. The receipt itself distinguishes `<|eot|>` (turn terminator) from `<|eom|>` (segment closer) at `HALO_BATCHED_EVAL_OPT_RECEIPT.md:19`. Trigger: if the hub `generation_config` lists `<|eom|>` (as the repo's own test assumes), `generate` stops at the first segment boundary and `classify_generation_stop_reason` (`src/wc_opti/eval_orthtriad_wc.py:1363-1379`) labels it `eos`, not `max_new_tokens`. Result: `truncated_count`/`truncation_rate` under-report real cut-offs, defeating the gate. Fix: subtract a configured segment-closer set (`<|eom|>`) from the resolved stop ids, or classify a stop on a segment closer as `stopped_without_eos`.

- P1: false-green batch-parity and uploader tests. `tests/test_halo_batched_eval_and_hf_upload.py:196-221` makes each row's generation a pure function of its own active prompt tokens and the adapter flag, so bs=1/bs=3/bs=16 equality at `:404-426` is tautological and cannot detect real GPU reduction-order drift, `generate()` padding behaviour, or the `pad==eos` path under CUDA. Separately, `:275-295` creates an `adapter_config.json` with no `base_model_name_or_path` and `tokenizer_config.json` with no `name_or_path`, so the P0 above is invisible to the suite. Fix: drive the parity test with a mock that introduces batch-shape-dependent noise (assert *semantic* equality, or gate bit-exactness behind a GPU-marked test), and add a fixture whose `adapter_config.json` contains a realistic local `base_model_name_or_path`.

- P2: right-side truncation at `max_length=2048` is unguarded (`scripts/modal_halo_eval_h200.py:857-864` does not set `truncation_side`, and `:1025-1030` never checks whether a prompt hit the cap). For Gemma/Muse the chat template ends in the generation marker, so a >2048-token prompt silently loses exactly the suffix that asks the model to answer. Fix: tokenise with `truncation_side="left"` or fail closed when any active length equals `max_length`.

- P2: `configure_left_padding_safely` only replaces the pad token when the native `pad_token_id` is `None` (`:713-728`); a native `pad_token_id == eos_token_id` is left in place even when a dedicated non-EOS `<pad>` exists, contradicting the receipt's "native → dedicated non-EOS → fallback" ordering (`HALO_BATCHED_EVAL_OPT_RECEIPT.md:37`). Correctness is preserved by the explicit attention mask, so non-blocking; fix the selection order or the receipt.

- P2: the `$1.50/$4.00` cap can be overshot by up to one batch and excludes container startup. `_check_modal_wall_cap` is only invoked at batch/item boundaries (`:1145-1153`, `:1021-1050`), while the Modal function timeout is the `$6.00` ceiling (`:1545-1551`), and image pull/mount time before `t_start` is unbilled. Fix: pre-estimate per-batch worst case and leave headroom, or pass the per-run cap as the function timeout.

- P2: a wall-clock breach after generation and scoring discards the paid report. `:1285-1286` raises before the report is built (`:1332-1335`), so a run that exhausted its cap during scoring loses its telemetry even though the volume is committed in `finally`. Fix: persist a partial report before the post-scoring cap check, as the truncation gate already does.

- P2: unknown model ids silently fall back to the Gemma-4 contract. `scripts/modal_halo_eval_h200.py:265-273` selects `gemma4` for any `model_id` that is neither Gemma nor Muse, recording `official_halo_defaults_matched` as if verified. Fix: fail closed on an unclassified family.

- P2: checkpoint validation accepts `adapter_model.bin` (`:420-429`) but `REQUIRED_ADAPTER_FILES` requires `adapter_model.safetensors` and `FORBIDDEN_TRAINING_EXACT` rejects `.bin` (`scripts/modal_halo_hf_upload.py:89-92`, `:123-137`). A bin-only adapter passes the preflight then fails staging. Fix: align both checks.

- P2: import-time profile enforcement makes the documented `$0 --dry-run` depend on `MODAL_PROFILE`. `scripts/modal_halo_eval_h200.py:1481-1487` calls `enforce_public_modal_profile(..., require_env=True)` at module import whenever Modal is importable and local; the uploader imports this module (`scripts/modal_halo_hf_upload.py:53-57`), so `python scripts/modal_halo_hf_upload.py --dry-run` raises `ERR_FORBIDDEN_MODAL_PROFILE` before `main()` when the env var is unset, unlike `main()`'s own non-required validation (`:1585`). Fix: move the forced check inside the live entrypoint only.

- P2: Muse-Glimmer records `enable_thinking: true` although the family has no toggle (`:306`, kwargs at `:641-643`), and `--reasoning-effort none` silently becomes `"high"` for Muse (`:200-208`, `:287-288`). Fix: record `enable_thinking: null` for `supports_enable_thinking=false`, and reject an explicit `none` where no default suppression is possible.

- P2: licence claims overreach. `scripts/modal_halo_hf_upload.py:415-416` sets `license: apache-2.0` with `license_link` pointing at the Gemma terms, and `:710`/`:870` state the adapter licence is "inherited from" the base model. Fix: state Apache-2.0 for the adapter and attribute the upstream model under its own terms, without claiming inheritance.

- P2: `run_upload_local_dryrun` previews the card with hard-coded weight sizes and an all-zero digest (`:1404-411`), so the previewed `preview_readme_sha256` is not representative; and the real-template render test silently skips when `jinja2`/`halo-private` are absent (`tests/test_halo_batched_eval_and_hf_upload.py:662-666`), so "live Jinja render" can no-op green. Fix: mark skipped coverage explicitly and label the preview sizes as placeholders.

Verified as sound (no finding): `EVAL_MODE_SPECS` caps and the exact `budget_wall_s` arithmetic (`src/wc_opti/eval_orthtriad_wc.py:55-72`; `scripts/modal_halo_eval_h200.py:331-372` ⇒ 1189 s / 3171 s / 4757 s at $4.54/h from `scripts/stage_halo_dec13_dryrun.py:51`); the `$6.00` ceiling check and `6.01` rejection; persist-before-raise for `ERR_TRUNCATION_RATE_EXCEEDED` (report written at `:1333-1335`, raised at `:1336-1341`, `finally` commit at `:1368-1370`); `outputs[:, input_len:]` slicing and uneven-final-batch handling; base/LoRA reuse of the identical `encoded_dev`; the read-only `wc-opti-cache` mount (`scripts/modal_halo_hf_upload.py:1453-1454`); `private=True` live `repo_info` check before `upload_folder` (`:1332-1356`); the `--public`+`--confirm-public-flip` guard (`:1193-1198`); the `/tmp` + `finally` staging cleanup (`:1279-1379`); and the SHA256SUMS/receipt seal chain (`:990-1030`, `:1096-1146`).

session_id: local-47e8a8153798b173b54c6460f2279858e16f2da4a08ace500bbf37d74e64aa9c
~~~~

---

## Panel B — `vibe` (`mistral-large-4-0`) Extracted Final Critique (`16` RO `read_file` Calls)

~~~~markdown
Audit complete. All nine in-scope files were read in full (multi-range reads for the truncated ones). No shell, network, or write actions were taken.

VERDICT: CLEAR_FOR_LIVE_SPEND | BLOCK_SPEND
→ **CLEAR_FOR_LIVE_SPEND**

COUNTS: P0=0 | P1=0 | P2=4

SUBSYSTEM TABLE:
| # | Subsystem | Status | Exact file:line evidence |
|---|---|---|---|
| 1 | Left-padded batched GPU generation | PASS | `scripts/modal_halo_eval_h200.py:829-875` (`configure_left_padding_safely`: left side, pad fallback chain, `ERR_EOS_SEMANTICS_MUTATED`), `:990-1160` (batch loop: per-batch `wall_check_fn` before Base / between arms / after LoRA, `outputs[:, input_len:]` via `full_row[input_len:]`, `disable_adapter()` parity, `torch.cuda.empty_cache()` per arm, VLM→CausalLM fallback), `:940-985` (`tokenize_rendered_prompts_batch_for_generation`: `padding=True`, `add_special_tokens=False`, `ERR_NON_LEFT_PADDING`, `ERR_DOUBLE_BOS_DETECTED`) |
| 2 | Template alignment & stop_reason/truncation gate | PASS | `scripts/modal_halo_eval_h200.py:280-330` (`resolve_official_template_settings`: Muse `ERR_UNSUPPORTED_ENABLE_THINKING`, effort whitelists), `:855-905` (`resolve_generation_eos_token_ids`), `src/wc_opti/eval_orthtriad_wc.py:1330-1400` (`classify_generation_stop_reason` first-EOS scan, pad==eos-safe), `:1477-1520` (`summarize_paired_generation_telemetry` gate), `:1150-1165` + `:1290-1310` (persist report JSON/MD + `finally` volume commit BEFORE `ERR_TRUNCATION_RATE_EXCEEDED`); flags recorded in `live_eval_execution_spec`/`gpu_meta`/report via `:1240-1260`, `:1594-1660` |
| 3 | Modal→HF private LoRA uploader | PASS | `scripts/modal_halo_hf_upload.py:1050-1075` (`:ro` volume spec + `read_only()`), `:1150-1180` (`/tmp` staging + `finally: shutil.rmtree`), `:1195-1215` (private default + `ERR_PUBLIC_FLIP_UNCONFIRMED`), `:1325-1345` (live `repo_info.private is True` before `upload_folder`), `:1440-1470` (strict whitelist, symlink/subdir/training-artifact rejection), `:1490-1620` (SHA256SUMS + sealed receipt + leak scan) |
| 4 | Budget, security, CLI entrypoints, test fidelity | PASS | `src/wc_opti/eval_orthtriad_wc.py:63-80` (`EVAL_MODE_SPECS` $1.50/$4.00, `HARD_CEILING_MODAL_USD_Q=$6`), `scripts/modal_halo_eval_h200.py:335-375` (`validate_eval_caps`), `:1560-1779` (`modal_main` vs fail-closed `main`), `scripts/modal_halo_hf_upload.py:1540-1621` (`main` rejects `--execute-upload` locally), `scripts/modal_halo_orthtriad_h200.py:160-185` (`validate_modal_profile` ahraz-arifuddin-only) |

FINDINGS BY SEVERITY:
- P0: none found. All live-spend paths (GPU eval, HF upload) are gated behind explicit confirm flags, dry-run defaults, hard USD caps, and fail-closed error codes; volume commit in `finally` is verified at `scripts/modal_halo_eval_h200.py:1310-1312`.
- P1: none found. Mock-based tests (`tests/test_halo_batched_eval_and_hf_upload.py:430-520`, `tests/test_halo_coentry2_and_eval.py:700-900`) exercise the real orchestration functions with injected fakes and assert the negative controls (wall-cap trip, call-cap pre-GPU abort, spend-cap teardown, truncation-gate persist-before-raise); no false-green masking of a fail-open path was identified.
- P2 (non-blocking hardening):
  1. `scripts/modal_halo_eval_h200.py:945` & `:985` — `truncation=True, max_length=2048` without explicit `truncation_side="left"`; HF default right-truncation would drop the generation-prompt suffix on >2048-token prompts. Add `truncation_side="left"`.
  2. `scripts/modal_halo_hf_upload.py:1445-1455` — `DEFAULT_HF_SECRET_NAME` (`huggingface-secret`) imported but never used as fallback in `_UPLOAD_SECRETS`; secret attachment relies solely on `HALO_MODAL_HF_SECRET_NAME` env or local `HF_TOKEN`. Live path still fails closed (`ERR_HF_TOKEN_MISSING` before any upload), so non-blocking.
  3. `src/wc_opti/eval_orthtriad_wc.py:1385-1395` — a `stopped_without_eos` row in a batch whose max length is set by a truncated row would count trailing pads in `generated_token_count` when pad≠eos; practically unreachable with `eos_token_id` passed + greedy decode, but a pad-strip-before-length heuristic would harden it.
  4. Test fidelity: real HF `generate()` left-pad parity and `disable_adapter()` behavior are verified only against mocks (`tests/test_halo_batched_eval_and_hf_upload.py:230-330`); the first live smoke run should confirm bit-parity vs bs=1 as the tests assume.

Assumption noted: line numbers are anchored to the read offsets of this snapshot; behaviors cited were directly observed in the read content.
~~~~
