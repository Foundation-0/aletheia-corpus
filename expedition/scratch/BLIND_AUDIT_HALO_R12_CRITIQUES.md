# Blinded External Audit Critiques: `wc-opti @ aedca34c` (HALO R12 Delta Closure & Regression Sign-Off)

- **Audit Round:** R12 Pre-Spend & Pre-Upload Delta Audit (`$0.00`, CPU-Only, `H4` Zero-Claude Enforced)
- **Blinded Prompt:** `$HOME/.gemini/antigravity-cli/brain/c8906e33-845f-430e-a1ab-32a68269107e/scratch/PROMPT_BLIND_HALO_R12.md` (`sha256:0fc82b4ca7bac6170ec2960b6bc4609fc393687e0eba1ad8c706921f113ef58c`, zero model/vendor/tier/CLI/prior-verdict/host-path strings)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/halo_r12_audit/` (`11` read-only files `0444`/`0555`, deleted + `rmdir` post-verdict `SNAP_GONE=1`):
  - `src/wc_opti/eval_orthtriad_wc.py` (`9148d2347e745221b216eff7e9f36fdf168e68ef6d9ebeb04e97e532231c55e6`)
  - `scripts/modal_halo_eval_h200.py` (`d976bdff216db210d7cbe212edf358080edd66b511cebee3960e3a7a60835d6a`)
  - `scripts/modal_halo_hf_upload.py` (`cd109b27bd3840242dd11b3c26d1b7f28245e02f19f9ea115cfc0da7b3614fa8`)
  - `tests/test_halo_coentry2_and_eval.py` (`767df72b7faaa93ba245dbe5a09ab3a449b146e13e4fa12af8cdb92018ec8af4`)
  - `tests/test_halo_batched_eval_and_hf_upload.py` (`995d1e459cd43decf8f95f041dae4ee9ae4aa12ccac7949175ecf0bc98ccd55b`)
  - Supporting unchanged imports + context: `src/wc_opti/orthtriad_qsi_gate.py` (`26592505...`), `scripts/modal_halo_orthtriad_h200.py` (`a233a640...`), `scripts/stage_halo_dec13_dryrun.py` (`1c73f993...`), `HALO_R12_FIX_RECEIPT.md` (`4d534d72...`), `R11_PRIOR_FINDINGS.md` (`d303f8ad...`), `R12_DELTA.patch` (`8b6c359d...`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540`, `rc=0`, `293.2s`, `11225 B` / `63L` log, `sha256:e6064b5a0d7b1973fe536095cd0a4d812f4639dfe8ca9953e1e4b274a0517e6d`, `homing=ORBITING p_fail=0.27 score=+0.46`)
  2. **Panel B (`vibe`):** `mistral-large-4-0` (`ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `rc=0`, `326.1s`, `10` assistant turns, `27` RO `file_system.read_file` effects, `1` blocked `file_system.bash`, `565059 B` JSON log `sha256:25934b5355e86592e673445126038a4380a2211995fa9e169bc6f552bc757729`, extracted `22L` `sha256:e0b5cb8bcfe1b14fe3696bb09a04466eedc3a7c3bfea568c8dc2ba4d6b47628c`)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Raw Critique

~~~~text
VERDICT: HOLD_FOR_FIX
COUNTS: P0=0 | P1=4 | P2=9

---

R11 CLOSURE TABLE:

| ID | Status | Exact file:line evidence |
| :--- | :--- | :--- |
| P0-1 | CLOSED | `scripts/modal_halo_hf_upload.py:649-749` (family/repo/slug/rev guard + rewrite), `:1490-1514` (wiring), `:1521-1544` (sanitized `adapter_config.json`, `name_or_path`/`_name_or_path` strip), `:1619-1620` (receipt leak-scan), `:1656-1666` (staged base-model + revision assertion), `:1702-1729` (SHA-256/receipt seal re-verified), `:2103-2109` (O_NOFOLLOW reads) |
| P1-1 | CLOSED | `scripts/modal_halo_eval_h200.py:1288-1303` (pre-scoring per-item meta gate), `:1328-1336` (`truncation_gate_enforced is True` + threshold equality), `:1353-1359` (`COMPLETED_LIVE_EVAL` only when gate+cap pass), `:1400-1405` (raise before success return); `src/wc_opti/eval_orthtriad_wc.py:1558-1579` (meta presence/validity before any `score_completion`), `:1517-1530` |
| P1-2 | PARTIAL | Binding/omission closed at `modal_halo_hf_upload.py:777-851`, `:952-1012`, `:1604-1606`; but `training_metrics_override` self-certifies provenance (`:979-994`) and eval-summary field checks are all optional (`:872-935`) — see P1-2/P1-4 below |
| P1-3 | PARTIAL | Fixtures upgraded (`tests/test_halo_batched_eval_and_hf_upload.py:845-862`, `:1007-1053`) but no negative control exists for revision mismatch, non-v1 eval summary, or `--training-metrics-json`; "wrong-size" control is a repo-name mismatch only (`:974-988`) |
| P2-1 | CLOSED | `modal_halo_hf_upload.py:1783-1806`, `:1882-1883`, `:2261-2266`; test `tests/...:1096-1098` |
| P2-2 | CLOSED | `modal_halo_eval_h200.py:664-668`; test `tests/test_halo_coentry2_and_eval.py:866-892` (genuine: `<|eom|>`=200008 present in vocab/generation_config) |
| P2-3 | OPEN | `modal_halo_eval_h200.py:136` unchanged (`DEFAULT_MAX_NEW_TOKENS = 256`) |
| P2-4 | CLOSED | `modal_halo_eval_h200.py:821-831`, `:867-878` (`truncation=True` + `truncation_side="left"`); test `tests/...:421` (`tok.truncation_side == "left"`) |
| P2-5 | CLOSED | `modal_halo_eval_h200.py:1344-1349`; `src/wc_opti/eval_orthtriad_wc.py:1726-1734`; test `tests/...:643-649` |
| P2-6 | CLOSED | `src/wc_opti/eval_orthtriad_wc.py:1388-1411` (strip only when `pad not in eos_set`, `raw_generated_len = len(raw_ids)`); test `tests/...:545-555` |
| P2-7 | PARTIAL | `modal_halo_eval_h200.py:1316-1325`, `:1395-1399`, `:1432-1434`, `:1653` (`commit_volume_fn=opti_cache_vol.commit`) — but a cap breach *during* scoring still discards the report (`eval_orthtriad_wc.py:1582-1592`) |
| P2-8 | OPEN | `modal_halo_eval_h200.py:420-429` accepts `adapter_model.bin`, while `modal_halo_hf_upload.py:611-626` hard-requires `adapter_model.safetensors` |
| P2-9 | CLOSED (outside delta) | `modal_halo_hf_upload.py:2135-2140` (profile enforced only when `_modal.is_local()`, no `require_env=True`) |
| P2-10 | CLOSED | `modal_halo_hf_upload.py:1101-1107` (internal-ID exemption only for `BPE_VOCAB_FILES`, path/secret checks retained); test `tests/...:1087-1093` proves `/hf_cache/` in `tokenizer.json` still fails `ERR_HOST_PATH_LEAK` |

---

FINDINGS BY SEVERITY:

P0 — none. Core P0-1 sanitization path is coherent on real container layouts: `/opti_vol/.../models--meta-models--Muse-Glimmer-30B/snapshots/<40-hex>` passes family+slug+rev (`scripts/modal_halo_hf_upload.py:680-724`), is rewritten to `meta-models/Muse-Glimmer-30B` + pinned rev (`:726-729`), re-hashed into `SHA256SUMS` (`:1521-1527`, `:1570-1574`), and the receipt is leak-scanned before write (`:1617-1620`). `verify_staged_lora_bundle` re-reads from disk with `O_NOFOLLOW` and re-checks sums+seal (`:1646-1666`, `:1704-1754`). No crash path found in the new code; `commit_volume_fn` is actually supplied in production (`modal_halo_eval_h200.py:1653`).

P1 — 4 findings.

1. `scripts/modal_halo_hf_upload.py:936-943` — **Unverified eval summary is published as "verified paired Base-vs-LoRA evaluation".** The v1 branch is skipped entirely unless `schema == "orthtriad_wc_eval_report.v1"`; any other dict is accepted verbatim (`:943`). Trigger: `modal run ... --eval-summary-json '{"target":"coentry2"}'` (or `{"schema":"orthtriad_wc_eval_report.v2",...}`) → `clean` is non-None → `heldout_eval_status = "Attached paired Base-vs-LoRA evaluation"` (`:964-968`) → receipt `heldout_eval_attached: true` + `eval_summary` published (`:1605-1606`) → dry-run reports `overall_pass: true` (`:2119`). `verify_staged_lora_bundle` never inspects `eval_summary` (`:1635-1764`), so this ships. `HALO_R12_FIX_RECEIPT.md:24` claims full v1 receipt validation — that claim is false for this branch. Minimal fix: in the `else` branch, fail closed (`ERR_EVAL_SUMMARY_UNVERIFIED`) unless the schema is exactly v1, and require `target`, `model_id`, `lora_checkpoint_path`, `payload_sha256` to be present in the v1 branch (`:872-935` currently treats every binding as optional).

2. `scripts/modal_halo_hf_upload.py:979-994` — **`--training-metrics-json` lets the uploaded receipt self-certify audited provenance with fabricated numbers.** `eff = dict(training_metrics_override)` then `eff.setdefault("metrics_provenance", ...)` and `setdefault("objective"/"hardware")`: the operator-supplied JSON can set `"metrics_provenance": "audited_default_run"` plus arbitrary margin/loss/token values; only `optimization_steps` is cross-checked, and only when `observed_step is not None` (`:980-985`). Trigger: default checkpoint + `--training-metrics-json` with `{"optimization_steps":96,"metrics_provenance":"audited_default_run","pos_minus_neg_unclamped_logp_margin_nats":"+0.999"}` → published receipt claims audited provenance. Contradicts `HALO_R12_FIX_RECEIPT.md:23` ("binds training metrics strictly to verified checkpoint provenance"). Minimal fix: force `eff["metrics_provenance"] = "explicit_training_metrics_override"` (no `setdefault`) and reject a supplied `metrics_provenance`/`heldout_eval_status` key.

3. `scripts/modal_halo_hf_upload.py:1151` — **README re-sanitization downgrades an already-validated v1 report into the permissive branch.** `generate_apros_lora_readme` calls `sanitize_eval_summary_override(eval_summary_override, target=target)` on the dict that `stage_inference_lora_bundle` already cleaned; the cleaned dict carries `"eval_schema"` (not `"schema"`) (`:910`), so the second pass takes the generic branch (`:936-943`) and re-accepts without `overall_pass`, model or checkpoint checks. Net effect: the README's "Held-out evaluation metrics supplied from a verified paired Base-vs-LoRA evaluation receipt" block is validated only by leak-scan. Same minimal fix as (1) closes this.

4. `tests/test_halo_batched_eval_and_hf_upload.py:1055-1064` — **false-green coverage of the eval-summary contract.** The only eval-summary negative controls are `overall_pass=*** and target mismatch; there is no test for a non-v1 dict, a v1 dict missing `target`/`model_id`/`lora_checkpoint_path`/`payload_sha256`, or `--training-metrics-json` at all (grep of `tests/` returns zero `training_metrics` fixtures). Because `{"schema":"orthtriad_wc_eval_report.v1","overall_pass":True}` passes today, a regression here is invisible. Minimal fix: add negative controls for each omitted binding and one positive/negative pair for `training_metrics_override`.

P2 — 9 findings (non-blocking hardening).

1. `scripts/modal_halo_hf_upload.py:772-774` — `_checkpoint_matches_audited_default_path` falls back to a pure 3-component path-suffix match and **ignores `allowed_checkpoint_root`** on that branch; combined with `:841-843` (`observed_step is None` ⇒ `matches_audited_default=True`) any copy placed at `.../orthtriad_runs/<audited-run>/checkpoint-96` without a `trainer_state.json` is treated as the audited run.

2. `scripts/modal_halo_hf_upload.py:2076-2086` — `run_upload_local_dryrun` derives `obs_step` from the directory name only and calls `resolve_effective_training_metrics(matches_audited_default=...)`, whose audited branch ignores `observed_step` (`:996-1000`). `--checkpoint-path /opti_vol/orthtriad_runs/<audited-run>/checkpoint-48` therefore previews "96 optimisation steps / +0.475" while the real staging path correctly rejects it (`:819-825`). Preview/receipt inconsistency only.

3. `scripts/modal_halo_hf_upload.py:707-729` — pinned-revision verification is vacuous for the common case where `base_model_name_or_path` is the bare repo id (no `snapshots/<rev>` segment, `:709-717` requires 40-hex) and `adapter_config["revision"]` is null: the code then *asserts* `revision = 1297fd7d...` (`:729`) with no evidence the adapter was trained at that rev, and `verify_staged_lora_bundle` re-asserts it (`:1661-1666`).

4. `scripts/modal_halo_hf_upload.py:897-908` — checkpoint binding compares only the last two path components, so `.../A/custom_run/checkpoint-48` binds to `.../B/custom_run/checkpoint-48`. Bind on `(run_dir, step, trainer_state.global_step)` or the eval report's payload hash instead.

5. `src/wc_opti/eval_orthtriad_wc.py:1582-1592` — `wall_check_fn=_check_modal_wall_cap` is invoked inside the scoring loop, so a wall-clock breach *during* scoring raises out of `evaluate_paired_completions_end_to_end` before any report exists; the paid WC results are discarded. P2-7 only covers the post-scoring call at `modal_halo_eval_h200.py:1316-1325`.

6. `scripts/modal_halo_eval_h200.py:1432-1434` — `finally: commit_volume_fn()` runs after `raise wall_cap_exc` (`:1398-1399`); if `opti_cache_vol.commit` itself raises, it masks the wall-cap error code and the report-persisted signal.

7. `src/wc_opti/eval_orthtriad_wc.py:1388-1399` — pad-strip runs before the truncation test, so a genuinely `max_new_tokens`-truncated row whose final token equals `pad_token_id` becomes `stopped_without_eos`, under-counting `truncated_count` and letting the gate pass. Guard on `raw_generated_len >= max_new_tokens` or only strip pads when `raw_generated_len > max_new_tokens`.

8. `scripts/modal_halo_hf_upload.py:1095-1096` — any file containing a NUL byte in its first 8 KiB is skipped by the staged leak scan entirely (only the filename is scanned at `:1093`), so a text/JSON artifact with an embedded NUL escapes path/secret/internal-ID detection.

9. `scripts/modal_halo_hf_upload.py:167` — `_INTERNAL_MOUNT_PREFIXES` covers `/opti_vol/`, `/wc_cache/`, `/hf_cache/` but not `/workspace/`, `/tmp/`, or `/root/`; a `/workspace/halo-private/...` string surviving in an operator-supplied eval summary or tokenizer config is not classified as a host/mount leak (and is published verbatim at `:1606`). Also `tests/...:853` uses `snapshots/1234` (non-40-hex), so no fixture exercises the snapshot-revision mismatch rejection at all.

Net: the P0 credential/path leak is genuinely closed and the P1-1 fail-closed gate is real and correctly ordered (pre-`score_completion`, pre-`COMPLETED_LIVE_EVAL`). Blocking items before upload/live spend are the four P1s above — chiefly the permissive non-v1 eval-summary branch and the self-certifying `--training-metrics-json` path, both of which can put fabricated "verified held-out evaluation" claims into a published HF model card and receipt.

session_id: local-f37e1a5d2fc3cd1dee425f00d7d2de9e3dcf9f76d78724cff199c0b602a9e458
~~~~

---

## Panel B — `vibe` (`mistral-large-4-0`) Extracted Final Critique (`27` RO `read_file` Calls)

~~~~markdown
All target files read end-to-end across the delta-touched regions plus helpers. Compiling the audit.

VERDICT: CLEAR_FOR_LIVE_SPEND | HOLD_FOR_FIX → **CLEAR_FOR_LIVE_SPEND**
COUNTS: P0=0 | P1=0 | P2=3 (non-blocking hardening; P2-3/P2-8/P2-9 remain open from R11 by design)

R11 CLOSURE TABLE:
| ID | Status | Exact file:line evidence |
| :--- | :--- | :--- |
| P0-1 | CLOSED | `scripts/modal_halo_hf_upload.py:649` `validate_and_sanitize_adapter_config` (family/slug/repo/pinned-rev guard, `ERR_LORA_CHECKPOINT_TARGET_MISMATCH`, rewrite to canonical repo + pinned `revision`); `:1481` `stage_inference_lora_bundle` (O_NOFOLLOW reads, `name_or_path`/`_name_or_path` strip in tokenizer/processor/preprocessor configs, re-hash into `SHA256SUMS`); `:1650` `verify_staged_lora_bundle` (asserts staged `base_model_name_or_path == expected_base_model` and `revision == pinned`); `:1094` `scan_staged_bundle_for_leaks` (O_NOFOLLOW + leak scan on all staged text); receipt sealed at `:1587-1640` with `payload_sha256` + `SHA256SUMS` seal verified at `:1700-1730` |
| P1-1 | CLOSED | `scripts/modal_halo_eval_h200.py:1288-1305` pre-scoring `ERR_MISSING_STOP_META` when `max_trunc_q` set and `per_item_generation_meta` missing/short/per-item; `:1330-1340` pre-`COMPLETED_LIVE_EVAL` require `truncation_gate_enforced is True` + threshold match; `src/wc_opti/eval_orthtriad_wc.py:1558-1580` fail-closed meta validation in `evaluate_paired_completions_end_to_end` |
| P1-2 | CLOSED | `scripts/modal_halo_hf_upload.py:737` `inspect_checkpoint_run_metadata` (`checkpoint-<N>` vs `trainer_state.json["global_step"]`, default-path step + r=32/lora_alpha=64 checks); `:905` `resolve_effective_training_metrics` (custom checkpoints → `custom_checkpoint_metrics_omitted`); `:805` `sanitize_eval_summary_override` (v1 schema, `overall_pass is True`, payload SHA-256, checkpoint-tail binding); `:1139` `generate_apros_lora_readme` omission branches; CLI/`modal_main`/`run_upload_local_dryrun` wiring at `:2188-2330` |
| P1-3 | CLOSED | `tests/test_halo_batched_eval_and_hf_upload.py:275-330` realistic `/opti_vol/...`/`/hf_cache/...` fixtures; `:648-700` P1-1 negative controls asserting `wc_no_spend.calls == 0`; `:940-1010` cross-target/wrong-size/step-conflict/custom-checkpoint negative controls — no false-green masking found |

FINDINGS BY SEVERITY:
- P0: none. End-to-end trace on realistic `/hf_cache/...`, `/opti_vol/...` container paths confirms rewrite → re-hash → seal → verify is fail-closed, and symlink reads raise `ERR_STAGED_FILE_UNREADABLE`.
- P1: none. Both P1-1 fail-closed gates fire pre-scoring and pre-`COMPLETED_LIVE_EVAL`; P1-2/P1-3 closures are backed by genuine negative-control tests, not masked greens.
- P2:
  - `scripts/modal_halo_hf_upload.py:2090-2100` — `run_upload_local_dryrun` preview uses path-only `checkpoint_matches_audited_default` (no `trainer_state.json` step check) for `matches_audited_default`, so a tail-matching path with a contradictory step could show `audited_default_run` in the $0 preview while real staging would reject; preview-only, synthetic placeholder already flagged via `preview_is_synthetic_placeholder: True`.
  - R11 `P2-3` (256-token budget vs reasoning truncation), `P2-8` (unknown-model fallback / `.bin` vs `.safetensors`), `P2-9` (import-time `require_env=True`) remain open hardening, unchanged by R12 — non-blocking.
  - `scripts/modal_halo_orthtriad_h200.py:1180-1186` — `_is_gemma4_model` is substring-based (`"gemma-4" in low`), so wrong-size `gemma-4-27B` passes the family guard; it is still rejected downstream by the slug/repo match (`modal_halo_hf_upload.py:685-693`) and covered by the wrong-size negative test — defense-in-depth note only.

No newly introduced P0/P1 regressions found in the delta; all claimed P2 closures (P2-1, P2-2, P2-4, P2-5, P2-6, P2-7, P2-10) verified present in the modified files with corresponding tests.
~~~~
