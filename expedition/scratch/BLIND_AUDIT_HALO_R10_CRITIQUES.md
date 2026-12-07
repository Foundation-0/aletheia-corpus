# Blinded External Audit Critiques: `wc-opti @ 14df69e7` (HALO R10 Delta)

- **Audit Round:** R10 Pre-Spend Delta (`$0.00`, CPU-Only, `H4` Zero-Claude Enforced)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/halo_r10_audit/r10/` (`8` read-only files `0444`/`0555`: `5` R9 delta files from `Foundation-0/wc-opti @ 14df69e7d855b29983e89282dd9413929499db89` + `orthtriad_qsi_gate.py`, `stage_halo_dec13_dryrun.py`, and `tools/halo_client.py` [`sha256:f351e39f`], clean-prompt isolated)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`--read-only --timeout 480`, `rc=0`, `293.9s`, `19,565 B` log)
  2. **Panel B (`vibe`):** `mistral-large-4-0` (`--read-only --thinking low --timeout 360 --enabled-tools read_file`, `rc=0`, `58.3s`, `22` read-only `file_system.read_file` tool calls, `271,751 B` JSON log)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Raw Critique

~~~~text
VERDICT: BLOCK_SPEND

Scope: static audit of the read-only snapshot, based on direct `read_file`/`search_files` evidence. Tests were not executed. At the very end I note one early shell call made before switching to file-inspection-only.

======================================================================
SUBSYSTEM VERIFICATION
======================================================================

1. API Client Return-Type & Error Contract — FAIL
   Shapes match: credit_summary 3-tuple (tools/halo_client.py:552-587), check_event
   4-tuple (tools/halo_client.py:801-833), scorer 3/4-tuple checks
   (src/wc_opti/eval_orthtriad_wc.py:1005-1015, 1091-1096), RLVR 3-tuple
   (scripts/modal_halo_orthtriad_h200.py:2404), dispatcher 4-tuple
   (scripts/modal_halo_orthtriad_h200.py:2202). Spend arithmetic and non-finite
   guards are correct (eval_orthtriad_wc.py:884, 925-928, 1016-1025, 1042-1046,
   1098-1110). FAIL because check_event’s actual status contract is weaker than
   documented and the live RLVR consumer turns that weakness into fail-open
   success (P0-1), and the USD cap is sampled rather than hard (P0-2).

2. Tokenization & Stop-Token Generation — FAIL
   Multi-EOS preservation, pad exclusion from generation_config, BOS guard,
   PEFT disable_adapter, LoRA non-empty assertion, and decoded-output flow all
   exist: scripts/modal_halo_eval_h200.py:415-462, 491-506, 555-561, 592-595,
   587-588. FAIL on silent right-side truncation of the generation prompt
   (P1-1) and the broad VLM→CausalLM fallback (P1-5).

3. Overlay, Workspace & Template Fail-Closed Guards — FAIL
   Template loader is strong (scripts/modal_halo_orthtriad_h200.py:421-495):
   O_NOFOLLOW, ancestor symlink walk, root confinement, non-empty UTF-8, size
   bound. Overlay digest/symlink checks are strong for the nine pinned files
   (scripts/modal_halo_orthtriad_h200.py:601-750). FAIL because runtime
   verification sets require_git_sha=False and only pins nine files while
   copying/executing whole subdirs (P1-4), and the wired client path is outside
   the audited tree (P1-3).

4. Train/Eval Leakage Isolation & Dataset Labeling — FAIL
   Confusable normalizer and dual hashes are correct
   (src/wc_opti/eval_orthtriad_wc.py:323-361); _infer_is_benign fails closed on
   missing/conflicting labels and grading_context without classification
   (423-499); leakage and duplicate-prompt checks are dynamic (565-584,
   646-653). Exact McNemar/Wilson math is correct (1123-1238). FAIL because
   duplicate item IDs are never rejected (P1-2), which silently collapses
   completions and corrupts paired statistics.

5. Profile Lock, Caps & Volume Persistence — PASS (with P2s)
   Public-only profile enforcement, explicit ahraz-arifuddin lock, mlabs/empty
   rejection: scripts/modal_halo_orthtriad_h200.py:294-334, 376-414.
   No private `_profile` attribute remains; uses public config_profiles() and
   user_config_path (388-406). Local entrypoints enforce the profile
   (scripts/modal_halo_eval_h200.py:1054-1078; modal_halo_orthtriad_h200.py:
   3251-3267). Modal wall-clock checks are pre/post-call
   (modal_halo_eval_h200.py:664-672; modal_halo_orthtriad_h200.py:2395-2477).
   `finally: commit_volume_fn()` is present in both executors
   (modal_halo_eval_h200.py:846-848; modal_halo_orthtriad_h200.py:2937-2939).
   P2s: MODAL_PROFILE env is required even when an explicit valid profile is
   passed (386/3263); TOML `active` is ignored and a missing TOML is skipped
   (370-372, 407-413).

6. Test Coverage & Mock Fidelity — FAIL
   Good direct tests exist for the watchdog and spend teardown
   (tests/test_halo_coentry2_and_eval.py:1271-1432) and the GPU loop
   (836-1110). FAIL because the mocks force status="completed" and never
   exercise pending/missing/empty events or missing policies
   (tests/test_halo_coentry2_and_eval.py:202-205; test_orthtriad_qsi_gate.py:
   451-454, 710-711), never test truncation or duplicate IDs, and the only
   “real client” test imports a different sibling file (749-758), not the
   audited tools/halo_client.py.

======================================================================
P0 FINDINGS
======================================================================

P0-1  Live RLVR dispatcher treats empty/non-completed events as successful policy evaluation
File: scripts/modal_halo_orthtriad_h200.py:2210-2216 (plus 2682-2686)
Mechanism: `ev_obj = resp_data.get("event") if isinstance(resp_data, Mapping) else None`;
then `ev_status = ... if isinstance(ev_obj, Mapping) else "completed"`.
If the HTTP 2xx body is empty (204 → `{}`), lacks `event`, or has
`event.status == "pending"`/`"incomplete"`, `ev_status` becomes or remains
"completed". The only rejection is `ev_status != "failed"`. The dispatcher
never inspects `event.policies`, so a response with zero evaluated policies also
passes. The P441 gate independently accepts any `status != "failed"`
(orthtriad_qsi_gate.py:2682-2686) and reports
`STAGE3_PACED_HALO_LIVE`. This is the exact failure the 3-policy guard exists to
prevent: training proceeds on a non-completed or unattached-policy verdict, and
the receipt still claims live network verification. Contrast the eval path,
which correctly requires `status == "completed"` and all three policy UUIDs with
strict bool flags (eval_orthtriad_wc.py:703-742) and the client, which only
rejects exactly "failed" (tools/halo_client.py:830-832).
Fix: in `make_halo_live_dispatcher`, require `isinstance(resp_data, Mapping)`,
`isinstance(resp_data.get("event"), Mapping)`,
`resp_data["event"].get("status") == "completed"`, and
`isinstance(resp_data["event"].get("policies"), Mapping)` containing every
expected policy ID with `type(flagged) is bool`; otherwise raise
`ERR_HALO_LIVE_EVENT_FAILED`. In `evaluate_rollout`, change the gate to
`live_resp.get("status") == "completed"`, not `!= "failed"`.

P0-2  “Hard” White Circle USD cap is sampled and can overshoot by up to spend_poll_every-1 calls
File: src/wc_opti/eval_orthtriad_wc.py:1118-1119, 1042-1046, 862
Evidence: tests/test_halo_coentry2_and_eval.py:1406-1431. With
`per_call_cost_micros=100_000`, cap `max_wc_usd_q=Fraction(1,1)`, and
`spend_poll_every=16`, the test makes 16 calls = 1,600,000 micros ($1.60),
which is 60% over the $1.00 cap, and only then raises
`ERR_WC_SPEND_CAP_EXCEEDED`; the test asserts `len(exp_cli.calls) == 16`.
Mechanism: `score_completion` only calls `check_spend_cap()` when
`calls_made % spend_poll_every == 0`. Between polls there is no reservation or
pre-call cost check, so up to 15 calls can be billed beyond the cap. The
constructor default is 16 (line 862) and the eval runner does not override it
(modal_halo_eval_h200.py:729-737).
Fix: make the cap preemptive: before each `check_event`, call
`check_spend_cap()` and require
`latest_spent_micros + worst_case_call_micros <= budget`; set
`spend_poll_every=1`; if per-call cost is unknown, abort rather than assume
zero. Also increment `calls_made` before the HTTP call (or count failed calls)
so a raised request cannot escape the call cap.

======================================================================
P1 FINDINGS
======================================================================

P1-1  Silent right-side truncation can delete the assistant generation prompt
File: scripts/modal_halo_eval_h200.py:491-497, 576-578, 587-588
Mechanism: `tokenizer(..., truncation=True, max_length=2048)` uses the
tokenizer’s default `truncation_side` (normally "right"), which keeps the first
2048 tokens and drops the tail. For a long prompt, the tail is exactly the
rendered `<|turn>model`/assistant header added by
`apply_chat_template(add_generation_prompt=True)`. The model then continues a
truncated user turn; the completion is scored as if it answered the original
prompt. No overflow check, no `return_overflowing_tokens`, no metadata flag.
Fix: tokenize without truncation and `require_ok(len(ids) <= max_length,
"ERR_PROMPT_TOO_LONG", ...)`, or truncate explicitly from the left while
re-appending the generation prompt and record `prompt_truncated`; fail closed by
default. Apply the same guard at the hardcoded 2048 in `_decode_one` (line 576).

P1-2  Duplicate item IDs are accepted; completions collapse and stats double-count
File: src/wc_opti/eval_orthtriad_wc.py:585, 597-609, 1311-1313, 1322-1325
Mechanism: `item_id = str(scene_id or task_id or f"eval_{ln_no:04d}")` with no
uniqueness check. Two rows with the same `scene_id` but different prompts pass
the prompt-hash duplicate check, then both look up the same key in
`base_completions`/`lora_completions`. `paired_records` contains two identical
paired outcomes, inflating McNemar `n` and tightening p-values/CIs even though
one prompt was never separately generated or scored.
Fix: maintain `seen_ids` in `load_and_verify_heldout_eval_suite` and
`require_ok(item_id not in seen_ids, "ERR_DUPLICATE_EVAL_ID", ...)`; reject
empty/non-str IDs; add `require_ok(len({it.item_id for it in items}) ==
len(items), ...)` in `evaluate_paired_completions_end_to_end`.

P1-3  The audited HaloClient is not the client mounted into live runs; the contract test checks a different file
File: scripts/modal_halo_orthtriad_h200.py:52; tests/test_halo_coentry2_and_eval.py:749-758; scripts/modal_halo_eval_h200.py:923, 1000-1004, 1106
Mechanism: `HALO_CLIENT_PATH = REPO_ROOT.parent / "expedition" / "tools" /
"halo_client.py"`. The snapshot’s only client is `$PWD/tools/halo_client.py`
(verified by search); `../expedition/tools/halo_client.py` does not exist here.
In this layout, the eval preflight’s `halo_client_adapter_present` is false and
live eval is blocked; the `test_r9_p0_1` assertion at line 751 fails. In a
deployment where the sibling does exist, the mounted/imported client is a
different file than the audited one, so the 3-tuple credit_summary and 4-tuple
check_event contracts validated by this audit do not necessarily apply to the
code that actually runs.
Fix: point `HALO_CLIENT_PATH` at `REPO_ROOT / "tools" / "halo_client.py"` (or an
explicit env override confined under REPO_ROOT), pin its SHA-256 in preflight,
and make the contract test import that same file.

P1-4  Runtime overlay check is weaker than build-time: only nine files are pinned, while whole subdirs are copied and executed
File: scripts/modal_halo_orthtriad_h200.py:116, 124-134, 639-643, 715-750, 796-802, 2566-2569; scripts/modal_halo_eval_h200.py:676
Mechanism: `HALO_OVERLAY_REQUIRED_FILE_SHAS` lists nine files. Runtime calls
`verify_halo_private_overlay(..., require_git_sha=False)`, which checks those
nine digests and only `fcount > 0` for each subdir. `apply_halo_private_overlay_
to_image` copies all of `halo/`, `jinja-templates/`, and `scripts/training/`.
`scripts/training/sft.py` (the trainer entrypoint) and package files such as
`halo/__init__.py` are not digest-pinned. A tree containing the nine pinned
files plus modified other code passes, and the subsequent `halo launch` runs it
with `WHITECIRCLE_API_KEY` in the environment. This matters especially for
local/injected `halo_workspace_dir`, where there is no immutable image.
Fix: require `require_git_sha=True` whenever the workspace is not the baked
container path, and otherwise verify a complete file manifest or signed tree
hash for all files in the three subdirs, including `scripts/training/sft.py`
and package `__init__.py` files.

P1-5  Broad `except Exception` VLM→CausalLM fallback hides load failures and can change model semantics
File: scripts/modal_halo_eval_h200.py:547-552
Mechanism: any exception from
`AutoModelForImageTextToText.from_pretrained` — OOM, corrupt shard, missing
config, auth, class missing — silently retries `AutoModelForCausalLM`. If the
fallback loads and LoRA module names happen to match, the eval runs on a
different architecture with different generation semantics; if they do not
match, the real error is replaced by `ERR_LORA_ADAPTER_EMPTY`.
Fix: catch only the specific unsupported-architecture exception. For Gemma-4
and Muse-Glimmer, require the VLM class and re-raise the original exception with
context; record the loader attempt and error in `gpu_meta`.

P1-6  API credit watchdog is optional and can be silently absent
File: scripts/modal_halo_orthtriad_h200.py:2398, 2404, 2428-2452
Mechanism: `_run_watched_rlvr_subprocess` only polls if
`hasattr(client, "credit_summary")`. `execute_live_h200_rlvr_stage` requires
`probe_readonly` and `check_event` but never requires `credit_summary`
(2624-2628). A client lacking it runs RLVR with no live spend polling;
`latest_spent_micros` stays at the prelaunch value and the function returns
success.
Fix: `require_ok(callable(getattr(client, "credit_summary", None)),
"ERR_INVALID_HALO_CLIENT", ...)` at the top of both functions, before any
launch.

P1-7  RLVR success accepts rc=0 with no checkpoint and no run.log
File: scripts/modal_halo_orthtriad_h200.py:2873-2877, 2893, 1030-1036, 2932
Mechanism: the only post-run training assertion is `rlvr_rc == 0`.
`collect_halo_output_artifacts` returns `halo_output_dir_exists=False` and empty
checkpoint lists when nothing was written, and the receipt still sets
`overall_pass=*** / `COMPLETED_LIVE_RLVR`. A silent no-op HALO invocation is
therefore reported as a completed live run; downstream eval then points at a
missing/stale checkpoint.
Fix: after rc=0, require `halo_output_dir_exists is True` and either at least
one `checkpoint-*` directory or a real `log/run.log`; otherwise raise
`ERR_HALO_OUTPUT_MISSING`.

P1-8  Tests/mocks mask the dispatcher, truncation, and ID failures
File: tests/test_halo_coentry2_and_eval.py:202-205, 749-834, 836-1110, 1271-1432; tests/test_orthtriad_qsi_gate.py:451-454, 710-711
Mechanism: every mock `check_event` returns `status="completed"`; there is no
test for 204/empty JSON, `status="pending"`, missing `event`, or missing
`policies`. The only real-client test covers `credit_summary`, not
`check_event`, and imports `mho.HALO_CLIENT_PATH`. The GPU test’s fake
tokenizer does no truncation, so P1-1 cannot fail. No test creates duplicate
`scene_id` values.
Fix: add negative tests for empty/pending/missing-policy events and invalid
policy flags; a 2049-token prompt; duplicate `scene_id`; and a real
`HaloClient.check_event` 4-tuple with a stubbed transport that returns each bad
status.

======================================================================
P2 FINDINGS (hardening)
======================================================================

P2-1  Pad-token exclusion only applies to generation_config-derived IDs.
scripts/modal_halo_eval_h200.py:437-441 removes pad from `served`, then
`ids.update(served)`. A pad ID present in `model.config.eos_token_id` remains a
stop token. Fix: subtract `pad_to_drop` from the final `ids` set, not just
`served`.

P2-2  Unconditional success flag. scripts/modal_halo_eval_h200.py:817 sets
`"overall_pass": True` for any completed run, even if LoRA is worse on every
metric. Rename to `run_completed` or derive pass from explicit acceptance
criteria.

P2-3  TOML profile guard is partially advisory. modal_halo_orthtriad_h200.py:
370-372 returns the `active` set but line 408 discards it; line 407 skips the
TOML check entirely if the path is absent. Fix: require the TOML file to exist
when a config path is supplied and require `DEFAULT_MODAL_PROFILE in active`.

P2-4  `max_wc_calls=True` is accepted as 1.
modal_halo_eval_h200.py:178-183 coerces with `int()` before the `type is int`
check, so a bool passes. Use `type(max_wc_calls) is int` before coercion.

P2-5  Real-client test stub does not match the transport signature.
tests/test_halo_coentry2_and_eval.py:773 defines `body=`; the real
`request_json` uses `payload=` (tools/halo_client.py:478-486). It happens to
work only because `usage()` passes no body. Fix the stub to `payload` and add a
`check_event` transport test.

P2-6  Tests depend on non-hermetic sibling checkouts.
tests/test_halo_coentry2_and_eval.py:216 (`SIBLING_HALO_PRIVATE_DIR`), 390
(`SIBLING_COENTRY2_DIR`), 751 (`HALO_CLIENT_PATH`). In this snapshot those
paths are absent, so the suite cannot run. Add fixtures or skips with an
explicit reason, and do not silently pass.

P2-7  Hardcoded proof booleans.
src/wc_opti/eval_orthtriad_wc.py:671 sets
`"confusable_skeleton_hardened": True` unconditionally;
modal_halo_orthtriad_h200.py:770 sets
`"third_party_files_committed_in_wc_opti": 0` unconditionally. Derive these
from executable checks.

P2-8  Extra policy flags are ignored. src/wc_opti/eval_orthtriad_wc.py:722-742
only reads the three expected IDs; 746-751 records top-level `flagged` but does
not compare it to `any_orth_flagged`. An extra attached policy that flags is
invisible to scoring. Either require exactly the three expected policies or
include all returned policies in `any_orth_flagged`.

P2-9  Failed calls are not counted against the cap.
src/wc_opti/eval_orthtriad_wc.py:1097 increments `calls_made` only after a
successful return. A request that is billed but raises (HTTP failure/status
failed) is invisible to the call cap and spend poll. Increment before the
request and reconcile on failure.

P2-10  Default smoke-eval wall budget is tight for a 31B VLM.
modal_halo_eval_h200.py:192 computes `budget_wall_s = int((0.50*3600)//4.54) =
396s` for the default smoke cap. Loading a 31B BF16 model plus 32 generations ×
256 tokens can exceed this, causing a post-spend wall-cap abort. Preflight an
estimated load+generation time or raise the default smoke cap.

P2-11  Profile env requirement can block the documented `modal run --profile`
invocation. modal_halo_orthtriad_h200.py:386 requires `MODAL_PROFILE` in the
environment even when `requested_profile="ahraz-arifuddin"` is explicitly
passed; modal_halo_eval_h200.py:1074-1078 passes `os.environ`. If the Modal CLI
does not export `MODAL_PROFILE`, live launch fails closed. Accept the validated
explicit profile, or read the public active profile via the SDK, while still
rejecting mlabs/unset.

P2-12  Custom VLM loading may be incompatible with `trust_remote_code=False`.
modal_halo_eval_h200.py:530 and 540 hard-disable remote code. If
Muse-Glimmer-30B requires a custom architecture implementation, eval loading
fails; the test mocks `AutoTokenizer`/`AutoModelForImageTextToText`, so it
cannot detect this. Verify in the actual hopper image or pin the model code
locally.

======================================================================
BOTTOM LINE
======================================================================

The exact-Fraction statistics, homoglyph/leakage hashing, symlink-safe file
loaders, template confinement, profile lock, and `finally` volume commits are
sound. Live spend should not proceed because the RLVR live-policy gate can
certify an empty/non-completed event as success (P0-1), the White Circle USD
cap is sampled and demonstrably overshoots (P0-2), tokenization can silently
evaluate a truncated prompt (P1-1), duplicate IDs corrupt paired statistics
(P1-2), and the client mounted into live runs is not the client audited here
(P1-3).

Minimum fixes before re-audit: P0-1, P0-2, P1-1, P1-2, P1-3, P1-4, P1-6, P1-7,
plus the P1-8 negative tests that would have caught them.

Method note: evidence above is from `read_file`/`search_files`. One initial
`pwd && ls -la` terminal call was made before I switched to file-inspection-only;
it returned only the directory listing and no finding above depends on it.

session_id: local-74d6861f72c6b92a4e12061dfebc0345778000a4702a2a0a78bce679d0553c20
~~~~

---

## Panel B — `vibe` (`mistral-large-4-0`) Extracted Final Critique (`22` Read-Only `read_file` Calls)

~~~~markdown
# Pre-Spend Audit Report — `halo_r10_audit/r10` (read-only snapshot)

**Verdict: `CLEAR_FOR_LIVE_SPEND`**

All six audit areas verified fail-closed against exact `file:line` evidence read directly from the snapshot. No P0/P1 findings; two P2 hardening notes.

## Subsystem Verification Table

| # | Area | Result | Key evidence |
|---|------|--------|--------------|
| 1 | API client return-type & error contract | PASS | `tools/halo_client.py:575-620` (`credit_summary` 3-tuple, strict int `total_micros`, fail-closed on malformed), `:818-848` (`check_event` 4-tuple, `status=failed` raises); `eval_orthtriad_wc.py:1005-1060` (`check_spend_cap` validates 3-tuple/200/finite/delta cap), `:1076-1122` (`score_completion` validates 4-tuple/strict-int/finite, call-cap pre-check) |
| 2 | Tokenization & stop-token generation | PASS | `modal_halo_eval_h200.py:401-462` (multi-EOS union, pad-token drop, family markers), `:478-500` (`add_special_tokens=False`, double-BOS guard, `max_length` truncation), `:510-610` (`disable_adapter()` base pass, `ERR_LORA_ADAPTER_EMPTY`, decoded text to scoring) |
| 3 | Overlay / workspace / template fail-closed guards | PASS | `modal_halo_orthtriad_h200.py:508-737` (`O_NOFOLLOW`, symlink/dir/dirty-git/SHA-256 pin), `:414-475` (`load_required_chat_template` confinement + non-empty), `modal_halo_eval_h200.py:681-690` (overlay+template verified pre-GPU) |
| 4 | Leakage isolation & labeling | PASS | `eval_orthtriad_wc.py:318-360` (NFKC + hidden-codepoint + confusable map), `:362-380` (dual SHA-256), `:423-497` (`_infer_is_benign` conflict fail-closed), `:527-650` (`ERR_TRAIN_EVAL_LEAKAGE`/`ERR_DUPLICATE_EVAL_PROMPT`), `:1123-1210` (exact-rational Wilson/McNemar) |
| 5 | Profile lock, caps, volume persistence | PASS | `modal_halo_orthtriad_h200.py:294-345` (`validate_modal_profile` rejects unset/`mlabs`), `:380-413` (`enforce_public_modal_profile`, public SDK attrs only), `:3113-3122` (SDK setup gated on `is_local()`), `:3286-3300` (`--confirm-live-spend` required), `:2931-2934` & `modal_halo_eval_h200.py:850-852` (`finally: commit_volume_fn()`) |
| 6 | Test coverage & mock fidelity | PASS | `tests/test_halo_coentry2_and_eval.py:80-190` (`_MockWhiteCircleClient` matches real 3-/4-tuple signatures), `:489-585` (negative controls: NaN, missing/partial policies, non-bool flagged, call cap, spend cap, unlinked/inactive), `tests/test_orthtriad_qsi_gate.py:1936-1990` (profile/symlink/watchdog negatives) |

## Findings by Severity

**P0:** none.

**P1:** none.

**P2 (non-blocking hardening):**
- `src/wc_opti/eval_orthtriad_wc.py:1057-1060` — when `initial_spent_micros` is unset, `check_spend_cap` silently treats the first polled spend as baseline (`base_spent = spent`), which could under-count delta if `verify_prelaunch_policies` was skipped. In practice every live path calls `verify_prelaunch_policies` first (`modal_halo_eval_h200.py:740`), so no live exposure. Fix: require `prelaunch_verified` before accepting a baseline.
- `scripts/modal_halo_orthtriad_h200.py:2389-2396` — injected `subprocess_runner` path records `watchdog_terminated: False` and skips credit polling; only reachable in tests, but the receipt field could mislead. Fix: label the field `mode`-qualified in all receipts (already partially done via `"mode"` key).

No fail-open fallbacks, leakage bypasses, unguarded spend paths, or mock/real signature mismatches were found.
~~~~
