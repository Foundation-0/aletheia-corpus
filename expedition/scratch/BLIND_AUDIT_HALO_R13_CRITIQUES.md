# Blinded External Audit Critiques: `wc-opti @ bf156408` (HALO R13 Delta Closure & Regression Sign-Off)

- **Audit Round:** R13 Pre-Spend & Pre-Upload Delta Audit (`$0.00`, CPU-Only, `H4` Zero-Claude Enforced)
- **Blinded Prompt:** `$HOME/.gemini/antigravity-cli/brain/a7ef707e-1706-4560-b4ae-6dbadd7a1a93/scratch/PROMPT_BLIND_HALO_R13.md` (`sha256:82619f86c9528300946944dad144054b9db4d482475b470bf2c84aea4d5278d1`, zero model/vendor/tier/CLI/prior-verdict/host-path strings)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/halo_r13_audit/` (`11` read-only files `0444`/`0555`, deleted + `rmdir` post-panel `SNAP_GONE=1`):
  - `scripts/modal_halo_hf_upload.py` (`0ae385e984a74f8b6078bdc56be7486c32f0c1768bfabf528713d17e17736573`) [MODIFIED IN R13]
  - `tests/test_halo_batched_eval_and_hf_upload.py` (`3475dda5d4eb52c76c099d6f7c656c5769b286935a29335d6dcc2c8c979ab709`) [MODIFIED IN R13]
  - `scripts/modal_halo_eval_h200.py` (`d976bdff216db210d7cbe212edf358080edd66b511cebee3960e3a7a60835d6a`) [UNTOUCHED]
  - `src/wc_opti/eval_orthtriad_wc.py` (`9148d2347e745221b216eff7e9f36fdf168e68ef6d9ebeb04e97e532231c55e6`) [UNTOUCHED]
  - `tests/test_halo_coentry2_and_eval.py` (`767df72b7faaa93ba245dbe5a09ab3a449b146e13e4fa12af8cdb92018ec8af4`) [UNTOUCHED]
  - Supporting unchanged imports + context: `src/wc_opti/orthtriad_qsi_gate.py` (`26592505...`), `scripts/modal_halo_orthtriad_h200.py` (`a233a640...`), `scripts/stage_halo_dec13_dryrun.py` (`1c73f993...`), `HALO_R13_FIX_RECEIPT.md` (`9f6013eb...`), `R12_PRIOR_FINDINGS.md` (`72e812ae...`), `R13_DELTA.patch` (`96b295ea...`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540`, `rc=0`, `178.1s`, `12315 B` / `60L` log, `sha256:63c8558da133e7157a48eeeb82c17baf4855f62a15ea3f65f33275da00065942`, `homing=ORBITING p_fail=0.29 score=+0.41`)
  2. **Panel B (`vibe`):** `mistral-large-4-0` (`ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `rc=0`, `295.2s`, `8` assistant turns, `21` RO `file_system.read_file` effects, `2` denied `file_system.bash`, `460578 B` JSON log `sha256:056809795c914d406f098e8ebbabe8ae247d10112bdc26da900f84aaa614b340`, extracted `19L` `sha256:79d12c38493d865396192e54f33bad3b58960abfa564fb6349cdf7512e6fce85`, `homing=ORBITING p_fail=0.19 score=+0.62`)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Raw Critique

~~~~text
VERDICT: CLEAR_FOR_LIVE_SPEND
COUNTS: P0=0 | P1=0 | P2=17

Scope actually read: full `R13_DELTA.patch`, `R12_PRIOR_FINDINGS.md`, `HALO_R13_FIX_RECEIPT.md`, all 2,693 lines of `scripts/modal_halo_hf_upload.py`, all 1,782 lines of `tests/test_halo_batched_eval_and_hf_upload.py`, the report-producing paths of `src/wc_opti/eval_orthtriad_wc.py` (`compute_paired_eval_summary`, `load_and_verify_heldout_eval_suite`, `summarize_paired_generation_telemetry`, `evaluate_paired_completions_end_to_end`) and `scripts/modal_halo_eval_h200.py` (`EVAL_TARGETS`, `build_live_eval_execution_spec`, `_generate_base_and_lora_completions_gpu`, `execute_live_h200_eval`), plus `payload_sha256`/`canonical_json_bytes` in `orthtriad_qsi_gate.py:284-289` and the eval-side negative controls in `tests/test_halo_coentry2_and_eval.py`.

R12 P1 & P2 CLOSURE TABLE:
| ID | Status | Exact file:line evidence |
| :--- | :--- | :--- |
| P1-1 | CLOSED | `scripts/modal_halo_hf_upload.py:1132-1136` (hard `schema` require, permissive `else:` gone), `:893-1053` (required v1 fields), `:1151-1162` (checkpoint binding), `:1164-1179` (64-hex + recomputed `payload_sha256`), `:1070-1114` (`_validate_sanitized_eval_summary` allowlist), `:1430-1443` (override/sanitized mutual exclusion), `:1865`, `:2444` (pre-sanitized `eval_schema` dicts no longer re-enter the raw path), `:2081-2103` (receipt `heldout_eval_attached`/`eval_summary` enforcement) |
| P1-2 | CLOSED | `:1220-1226` (reserved-key rejection), `:1227-1256` (strict-int, no-bool on steps/observed/tokens), `:1265-1269` (unconditional provenance + custom objective), `:1446-1455` (README provenance allowlist), `:2064-2080` (receipt allowlist + custom≠audited block) |
| P1-3 | CLOSED | `:707-736` (snapshot segment + `adapter_config["revision"]` 40-hex/pin enforcement incl. trailing `snapshots`, non-40-hex, wrong 40-hex); `tests/test_halo_batched_eval_and_hf_upload.py:1379-1779` |
| P2-1 | OPEN (retained) | `:784-786` (3-part suffix ignores `allowed_checkpoint_root`); `:853-855` (`observed_step is None` clause — practically unreachable because a path match forces the `checkpoint-N` dir name, but still unconditioned) |
| P2-2 | OPEN (retained) | `:2425-2426` (dryrun `obs_step` derived from directory name only) |
| P2-3 | OPEN (retained) | `:738-741` (bare repo id + `revision=None` for coentry2 stamps pinned rev with no adapter_config proof) |
| P2-4 | OPEN (retained) | `:1155-1157` (`ev_parts[-2:] == cur_parts[-2:]` tail-only checkpoint binding) |
| P2-5 | OPEN (retained) | `:167` (`_INTERNAL_MOUNT_PREFIXES` lacks `/workspace/`, `/tmp/`, `/root/`); `:1373` (`b"\x00" in raw[:8192]` skips scan) |
| P2-6 | OPEN (retained) | `src/wc_opti/eval_orthtriad_wc.py:1582-1583`, `:1590-1591` (mid-scoring `wall_check_fn()` raises before report write); `scripts/modal_halo_eval_h200.py:1432-1434` (unguarded `commit_volume_fn()` in `finally`) |
| P2-7 | OPEN (retained) | `eval_orthtriad_wc.py:1388-1399` (pad-strip before `effective_len >= max_new_tokens`) |
| P2-8 | OPEN (retained) | `modal_halo_eval_h200.py:136` (`DEFAULT_MAX_NEW_TOKENS = 256`) |
| P2-9 | OPEN (retained) | `modal_halo_eval_h200.py:271-273` (unknown-model falls back to flagship1/gemma4 template) |
| P2-10 | OPEN (retained) | `modal_halo_orthtriad_h200.py` import-time `enforce_public_modal_profile` still reached via `modal_halo_eval_h200.py:1546-1551` and `modal_halo_hf_upload.py:2483-2489` |

FINDINGS BY SEVERITY:

- P0: none.
  P0-1 invariants confirmed intact with no delta regression: `O_NOFOLLOW` readers at `:501-522`, `:537-560`, `:563-588`; symlink/whitelist classification `:591-646`; adapter-config sanitization/rewrite `:738-761`; `tokenizer_config.json` `name_or_path` strip `:1830-1842`; `SHA256SUMS` build/verify `:1872-1876`, `:2008-2031`; sealed receipt `:1919-1922`, `:2033-2056`; `scan_text_for_public_leaks` `:1333-1387`; `_UPLOAD_SECRETS` + `secrets=_UPLOAD_SECRETS` `:2494-2501`, `:2528`. No path in the 551-line delta weakens any of them.

- P1: none.
  Real-report compatibility cross-check (this was the main risk and it holds):
  * `modal_halo_eval_h200.py:1361-1394` emits `schema="orthtriad_wc_eval_report.v1"`, `status` ∈ {`COMPLETED_LIVE_EVAL`,`FAILED_WALLCLOCK_CAP`,`FAILED_TRUNCATION_GATE`}, `target`, `eval_mode`, `eval_suite`, `model_id`, `lora_checkpoint_path`, `summary`, `generation_telemetry`, `leakage_proof`, `overall_pass`, `payload_sha256` over the whole report minus itself — exactly what `_validate_v1_eval_payload` + `sanitize_eval_summary_override` consume.
  * `summary["combined_orthtriad_violation_all"]` is a non-empty mapping (`eval_orthtriad_wc.py:1310-1318`); `generation_telemetry["combined"]` is non-empty and `truncation_gate_passed` exists and is `True` unless the gate was enforced-and-failed, in which case `overall_pass` is already `False` (`:1532-1541`, `modal_halo_eval_h200.py:1353-1360`).
  * `leakage_proof.train_rows` / `selected_prompt_count` / overlap counts are genuine `int`s (`eval_orthtriad_wc.py:668-687`), satisfying the strict-int checks at `modal_halo_hf_upload.py:998-1014`.
  * `model_id` agrees with `UPLOAD_TARGETS[...]["base_model"]` for both targets (`modal_halo_eval_h200.py:154,168` vs `modal_halo_hf_upload.py:413,440`). `eval_mode` ∈ {`smoke-eval`,`full-eval`} for both smoke and full/flagship1/coentry2 paths.
  * Digest recomputation is byte-stable: the producer writes `canonical_json_bytes(report)` (`modal_halo_eval_h200.py:1395`) and the uploader re-derives `payload_sha256` over the parsed dict (`modal_halo_hf_upload.py:1170-1179`) using the same `allow_nan=False`, sorted, `\n`-terminated canonicalizer (`orthtriad_qsi_gate.py:284-289`).
  * No precedence bypass: `eval_summary_override` + `sanitized_eval_summary` is rejected (`:1430-1434`); `stage` (`:1802-1806`, `:1865`) and `run_upload_local_dryrun` (`:2420-2424`, `:2444`) only ever pass `clean_eval` through the sanitized path, so the old double-sanitize/`else:` route is structurally unreachable.
  * `heldout_eval_attached` / `heldout_eval_status` cannot diverge in the shipped flow: both derive from `clean_eval is not None` (`:1807-1814`, `:1907`, `:2460`), and `generate_apros_lora_readme` prefers the receipt's own `heldout_eval_status` (`:1480-1485`).
  * The negative matrix in `tests/test_halo_batched_eval_and_hf_upload.py:1445-1573` is genuine (not false-green): every case recomputes a valid signature before asserting so that the failure provably comes from the field check, and every case asserts the exact error code, including `ERR_EVAL_SUMMARY_FAILED` vs `ERR_EVAL_SUMMARY_INVALID` ordering. Pre-existing tests (`:1015-1065`) still pass the new validator because that fixture carries every newly required field.

- P2 (non-blocking):
  1. `:784-786` — audited-default detection is suffix-based and ignores `allowed_checkpoint_root`; any `/opti_vol/.../orthtriad_runs/<default-run>/checkpoint-96` directory (different weights) is labelled `audited_default_run` and inherits the hardcoded +0.475/96-step metrics. Contained by `private=True` + `validate_lora_checkpoint_path`, but it is a real provenance-mislabel vector.
  2. `:2425-2426` — dry-run preview infers the step from the directory name only, so a non-`checkpoint-N` path is previewed with `observed_step=None` while the real staging path would read `trainer_state.json`; preview and stage can disagree.
  3. `:738-741` — bare repo id + `revision=None` on coentry2 gets the pinned revision stamped into `adapter_config.json` without any on-disk proof that the weights came from that revision.
  4. `:1155-1157` — 2-part checkpoint tail match means `.../other/checkpoint-48` is accepted for a report claiming `.../custom_run/checkpoint-48`. The new test's positive custom-eval case at `tests/test_halo_batched_eval_and_hf_upload.py:1450` actually depends on this fallback (temp-dir checkpoint vs `/opti_vol/...` report path), so fixing P2-4 requires updating that fixture.
  5. `:167`, `:1373` — leak scan omits `/workspace/`, `/tmp/`, `/root/` and skips any file whose first 8 KiB contains a NUL, so a non-binary-extension file carrying a mount path past the first 8 KiB or after a NUL is unscanned.
  6. `eval_orthtriad_wc.py:1582-1583`, `:1590-1591` + `modal_halo_eval_h200.py:1432-1434` — a mid-scoring wall-clock trip raises before the report is written, and an exception inside `commit_volume_fn()` in `finally` can replace the original error.
  7. `eval_orthtriad_wc.py:1388-1399` — trailing-pad stripping races the `>= max_new_tokens` test; a degenerate all-pad emission of exactly `max_new_tokens` is classified `stopped_without_eos`, under-counting truncation.
  8. `modal_halo_eval_h200.py:136` — `DEFAULT_MAX_NEW_TOKENS=256` with thinking-on/high-effort defaults can truncate reasoning chains unless the operator raises it; a truncation-gate-less run still reports `overall_pass=*** with `gold_cap_truncation_detected=True`, which the uploader will happily attach.
  9. `modal_halo_eval_h200.py:271-273` — unknown `model_id` silently falls back to the gemma4/flagship1 template contract instead of failing closed.
  10. `modal_halo_hf_upload.py:2483-2489` / `modal_halo_eval_h200.py:1546-1551` — import-time `enforce_public_modal_profile` still runs merely on import, coupling dry-run/CPU imports to Modal profile config.
  11. `:1093-1098` — `_validate_sanitized_eval_summary` only shape-checks `eval_report_payload_sha256`; it never recomputes it, so the digest in a receipt's `eval_summary` is decorative. Combined with the unkeyed SHA design, a fabricated report with a self-consistent digest passes `sanitize_eval_summary_override` (nothing binds it to `report_json_path` or `run_id` on the volume).
  12. `:2075` — `if not bool(ckpt_meta.get("matches_audited_default"))` coerces truthiness; a receipt with `"matches_audited_default": "false"` is treated as audited. Use `type(...) is bool` like the `heldout_eval_attached` check at `:2082-2086`.
  13. `:1457-1463` — when `effective_training_metrics` is omitted, `generate_apros_lora_readme` hardcodes `matches_audited_default=True` and the spec's steps, so any direct caller gets audited-run claims for an arbitrary checkpoint. Not reachable from the shipped stage/dryrun callers, but it is a footgun on a public function.
  14. `:1477-1487` — `heldout_eval_status` is taken from the caller-supplied metrics dict and never cross-checked against `clean_eval is not None`, so a direct caller can emit "Pending batched held-out evaluation" while attaching an eval block (or vice versa).
  15. `modal_halo_eval_h200.py:1406-1430` — the stdout artifact (`remote_res`) omits `gpu_meta`/`paired_records`/`wc_prelaunch` and forces `overall_pass: True`, so feeding it to `--eval-summary-json` fails at `:1170-1179` with "payload_sha256 verification failed". Only the volume's `eval_report.json` re-hashes; worth a doc string or an explicit `ERR_EVAL_SUMMARY_NOT_CANONICAL_REPORT`.
  16. `:2033-2103` — verification never binds receipt `repo_id`/`base_model`, nor the README's training-metrics block, to the receipt/eval payload; a fully self-consistent but internally inconsistent bundle passes. Same-capability attacker can already forge the unkeyed receipt, so this is hardening, not a hole.
  17. Test coverage gaps in `tests/test_halo_batched_eval_and_hf_upload.py:1379-1779`: no fixture built from an actual `execute_live_h200_eval` report (the exact incompatibility the audit asked about is proven only by reading, not by a test), no negative for `heldout_eval_attached=False` + non-null `eval_summary` or receipt eval-target mismatch (`:2087-2103`), no non-`str` `adapter_config["revision"]` case (`:707-713`), and the positive eval case depends on P2-4's tail fallback (`:1450`).

Bottom line: the three R13 P1s are genuinely closed, no new P0/P1 was introduced, no real `smoke-eval`/`full-eval` report from either target is wrongly rejected, and no failed/`overall_pass:False`/wrong-target/wrong-model/tampered-digest report gets through. Spend and upload may proceed. If anything is fixed before the public flip, prioritize P2-13, P2-15, and P2-1/P2-4 — they are the ones that can put a misleading "audited" or "verified eval" claim on the card even though the gate is fail-closed.

session_id: local-a749c995ea7559c75fe66ae0f293e3e22b8c66ecc5c17d62698603b57b0bbea9
~~~~

---

## Panel B — `vibe` (`mistral-large-4-0`) Extracted Final Critique (`21` RO `read_file` Calls)

~~~~markdown
Audit complete. All target files read in full or in relevant part; every claim below is tied to lines I directly read.

VERDICT: CLEAR_FOR_LIVE_SPEND | HOLD_FOR_FIX → **CLEAR_FOR_LIVE_SPEND**
COUNTS: P0=0 | P1=0 | P2=2 (new, non-blocking; prior P2-1..10 remain OPEN as non-blocking hardening)

R12 P1 & P2 CLOSURE TABLE:
| ID | Status | Exact file:line evidence |
| :--- | :--- | :--- |
| P1-1 | CLOSED | `scripts/modal_halo_hf_upload.py:1131-1135` (schema gate, no `else:` fallback), `:1117-1190` full strict path, `:893-1066` `_validate_v1_eval_payload`, `:1069-1113` `_validate_sanitized_eval_summary` (allowlist + 64-hex `eval_report_payload_sha256`), `:1434-1456` mutual exclusivity in `generate_apros_lora_readme`, `:1862-1871` + `:2441-2450` pass `sanitized_eval_summary=clean_eval`, `:2054-2106` receipt `heldout_eval_attached`/`eval_summary` enforcement in `verify_staged_lora_bundle`. Cross-schema verified against real producer: `scripts/modal_halo_eval_h200.py:1355-1408` (report keys incl. `status="COMPLETED_LIVE_EVAL"`, `lora_checkpoint_path`, `payload_sha256` via `payload_sha256`), `src/wc_opti/eval_orthtriad_wc.py:678-697` (leakage_proof keys), `:1306` (`combined_orthtriad_violation_all`), `:1093-1102` GPU meta always supplies `generation_telemetry.combined`; sha semantics match `src/wc_opti/orthtriad_qsi_gate.py:289-291`. Real smoke/full, flagship1/coentry2 reports satisfy the validator; forged/failed/tampered reports fail closed. |
| P1-2 | CLOSED | `scripts/modal_halo_hf_upload.py:1228-1235` reserved-key rejection, `:1239-1265` strict `type(...) is int` checks, `:1274` unconditional `metrics_provenance` assignment, `:1275-1279` objective separation, `:1448-1458` README allowlist, `:2076-2093` receipt allowlist + custom-checkpoint `audited_default_run` block. |
| P1-3 | CLOSED | `scripts/modal_halo_hf_upload.py:707-736` (all `snapshots/<seg>` incl. trailing/non-40-hex, backslash-normalized at `:695`, 40-hex on cfg `revision`); tests `tests/test_halo_batched_eval_and_hf_upload.py:1379-1779` assert exact error codes for every bad-rev case plus positive default-checkpoint control. |
| P2-1..P2-10 | OPEN (non-blocking, untouched by R13 delta) | e.g. P2-1 `modal_halo_hf_upload.py:795-800` (`observed_step is None` → `matches_audited_default=True` still possible); P2-4 tail fallback retained at `:1155-1163`; P2-5 `_INTERNAL_MOUNT_PREFIXES` at `:162`. No P0/P1 introduced. |

FINDINGS BY SEVERITY:
- P0: none. P0-1 controls verified intact: whitelist/forbidden sets `modal_halo_hf_upload.py:86-160`, O_NOFOLLOW readers `:499-560`, SHA256SUMS + outer-seal receipt `:1988-2050`, leak scan `:1362-1395`, `_UPLOAD_SECRETS` `:2470-2480`.
- P1: none. No bypass found in `_validate_v1_eval_payload` / `_validate_sanitized_eval_summary` / `sanitize_eval_summary_override` / `generate_apros_lora_readme` / `stage_inference_lora_bundle` / `verify_staged_lora_bundle` / `run_upload_local_dryrun`; `eval_summary_override` vs `sanitized_eval_summary` mutual exclusivity enforced at `:1434-1438`. New test has no false-green masking: every negative case asserts an exact `OrthTriadError.code`, positive controls assert provenance values.
- P2 (non-blocking hardening):
  1. `scripts/modal_halo_hf_upload.py:2098-2106` — when receipt `heldout_eval_attached=True` but `eval_summary` is missing/None, `_validate_sanitized_eval_summary` raises `ERR_EVAL_SUMMARY_INVALID` instead of `ERR_RECEIPT_INVALID`; fail-closed either way, only the error code is inconsistent.
  2. `scripts/modal_halo_hf_upload.py:1041-1066` — the sanitized form intentionally drops `lora_checkpoint_path` (not in `_SANITIZED_EVAL_ALLOWED_KEYS` at `:867-883`), so `verify_staged_lora_bundle` re-validates content but not checkpoint binding; binding is only enforced at `sanitize_eval_summary_override` time (`:1149-1163`). Acceptable given receipt `checkpoint_metadata`, but worth a comment-level note.
~~~~
