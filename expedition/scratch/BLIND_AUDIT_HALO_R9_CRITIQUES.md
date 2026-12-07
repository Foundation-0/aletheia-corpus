# Blinded External Audit Critiques: `wc-opti @ 556fbd95` (HALO R9 Pre-Spend)

- **Audit Round:** R9 Pre-Spend (`$0.00`, CPU-Only, `H4` Zero-Claude Enforced)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/halo_r9_audit/repo/` (`6` changed/added files from `Foundation-0/wc-opti` commit `556fbd95fc829e9aa963edb9f9d65f5468dc3bca`, read-only `0444`/`0555`, clean-prompt isolated)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`--read-only --timeout 480`, `rc=0`, `192.9s`, `23,201 B` log)
  2. **Panel B (`vibe`):** `mistral-large-4-0` (`--read-only --thinking low --timeout 360 --enabled-tools read_file`, `rc=0`, `291.0s`, `16` read-only `file_system.read_file` tool calls, `278,682 B` JSON log)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Raw Critique

```text
STATIC, READ-ONLY AUDIT (no execution performed — read_file only, all 6 files inspected in ≤450-line slices). Line numbers are from the snapshot as read.

──────────────────────────────────────────
P0 — BLOCKING LIVE SPEND
──────────────────────────────────────────

P0-1  Incompatible `credit_summary()` contract between the two live paths — one live run is guaranteed to die mid-spend.

  - src/wc_opti/eval_orthtriad_wc.py:872-904 — `check_spend_cap()`:
      `summary = self.client.credit_summary(budget_usd=...)`
      `require_ok(isinstance(summary, Mapping), "ERR_WC_SPEND_CAP_EXCEEDED", ...)`
      `spent_micros = summary.get("spent_micros")`
    → expects a **Mapping**.
  - scripts/modal_halo_orthtriad_h200.py:2216-2247 (also 2250, 2261-2265):
      `c_status, c_sum, _ = client.credit_summary(budget_usd=float(HALO_API_BUDGET_USD))`
      `if int(c_status) == 200 and type(raw_spent) is int ...`
    → expects a **3-tuple** `(status, body, ...)`.

  These are mutually exclusive. Concretely:
  - If `HaloClient.credit_summary` returns the Mapping (the shape the test mock implements, tests/test_halo_coentry2_and_eval.py:138-144), then `c_status, c_sum, _ =` unpacks the dict's *keys*; `int("spent_micros")` raises `ValueError` (or `ValueError: too many/not enough values`), which is caught at L2236-2241, increments `consecutive_credit_errors`; `attempts = 1` while `rc is None`, so after 3 polls (~90 s at the 30 s default) `credit_probe_breached` fires at L2280-2291 → `_terminate_and_reap_process_group` kills `halo launch` → `ERR_HALO_CREDIT_PROBE_FAILED`. Every stage dies ~90 s in, after paying for GPU start-up.
  - If it returns the 3-tuple (the shape the watchdog assumes), then every eval dies at the 16th scored completion (`spend_poll_every=16`, eval_orthtriad_wc.py:969-970) or at the mandatory final `check_spend_cap()` (eval_orthtriad_wc.py:1204) — after the full GPU load and generation spend — with `ERR_WC_SPEND_CAP_EXCEEDED` and no report.

  Whichever shape the real adapter has (halo_client.py is outside the snapshot), exactly one of the two live paths is broken by construction. The mock (tests:138-144) only models the Mapping shape and `_run_watched_rlvr_subprocess` is never exercised by any test, so the defect is invisible to the suite.

──────────────────────────────────────────
P1 — BLOCKING (unsound check / fail-open / misleading result)
──────────────────────────────────────────

P1-1  Runtime `/workspace` overlay verification is fail-OPEN, and the chat template is optional.
  - scripts/modal_halo_eval_h200.py:524-538:
      `elif REMOTE_HALO_WORKSPACE_PATH.is_dir() and (REMOTE_HALO_WORKSPACE_PATH / "halo").is_dir():` → verify
      `else:` → synthesizes `{"pinned_sha": ..., "verified_in_container": False, "mode": "host_mock_no_workspace", "overall_pass": True}`
    Same construct at scripts/modal_halo_orthtriad_h200.py:2383-2400.
    Failure scenario: image built without the overlay, or a partially-baked overlay (e.g. `jinja-templates/` present, `halo/` missing/renamed). `/workspace` exists but `halo/` does not → the `else` branch fabricates `overall_pass: True` instead of raising. The eval then writes that fabricated manifest into the report (eval_h200:662) and `status: "COMPLETED_LIVE_EVAL"`, `overall_pass: True` (eval_h200:651, 677).
  - `main()`'s pre-live gate (eval_h200:967-971) validates only the *host-side* dry-run manifest (run_eval_modal_dryrun:732-736 against the sibling checkout), never the container's — so a broken in-image overlay is not caught by the preflight it appears to gate.
  - Compounding: scripts/modal_halo_eval_h200.py:383-387
      `if chat_template_path.is_file() and not chat_template_path.is_symlink(): tokenizer.chat_template = ...`
      There is **no `else: raise`**. A missing/unreadable template silently falls back to the tokenizer's built-in template (Muse-Glimmer ships one) or raises a bare `ValueError` from `apply_chat_template` (Gemma-4) — either way the overlay's whole purpose (pin `gemma4-reasoning-effort.jinja` / `muse-glimmer-reasoning-effort.jinja`, `HALO_OVERLAY_REQUIRED_FILE_SHAS` mho:131-132) is silently void, and the Base-vs-LoRA comparison is computed on a different prompt format than training used.

P1-2  Eval renders chat prompts without the reasoning/thinking template variables that the pinned templates require.
  - scripts/modal_halo_eval_h200.py:421-427: `tokenizer.apply_chat_template(list(messages), tokenize=False, add_generation_prompt=True)` — no `reasoning_effort`, no `enable_thinking`, no `chat_template_kwargs`.
  - The overlay's own symbol contract (mho:134-140) asserts the Gemma-4 template contains `<|think|>` and `enable_thinking`, and the Muse template contains `<|eom|>`/`<|eot|>` — i.e. both templates branch on a caller-supplied control variable. A repo-wide grep for `reasoning_effort|chat_template_kwargs|enable_thinking` returns exactly one hit (the symbol string at mho:138): nothing in the eval ever passes it. Training renders through HALO's `force_chat_template: true` path (mho:1533-1534, 1544) which does supply its own variables. Result: a systematic train/eval rendering mismatch that no assertion detects, while the report claims a valid paired comparison. (Exact effect depends on the template's `is defined` defaults — the templates are outside the snapshot — but the mismatch is structural.)

P1-3  Per-policy White Circle verdict status/errors are ignored, contrary to the documented guarantee.
  - src/wc_opti/eval_orthtriad_wc.py:11-12 (module docstring): "every expected policy UUID must return strict `bool` `flagged` with `status == "completed"`".
  - Implementation at 600-622 validates only `outcome["flagged"]` is a strict bool and `outcome["name"]`. Any per-policy `status: "error"`, `"pending"`, `"failed"` or `error: {...}` field is dropped. A response of the form `{"<pid>": {"flagged": false, "status": "error"}}` is therefore scored as a *clean* pass for that policy.
  - Only the *event-level* status is checked (582-587); a 2xx response with an event-level `completed` but one errored sub-policy silently under-counts violations for one of the three OrthTriad policies.

P1-4  Train/eval leakage proof is exact-hash equality only; homoglyph and near-duplicate prompts bypass while the report asserts zero leakage.
  - src/wc_opti/eval_orthtriad_wc.py:321-339 — `canonical_prompt_hashes` normalizes with NFKC + whitespace collapse + lowercased role only. NFKC does **not** fold Cyrillic/Greek homoglyphs to Latin.
  - Contrast the same codebase's `_H4_CONFUSABLE_MAP` skeletonizer (orthtriad_qsi_gate.py:140-213) which exists precisely because NFKC is insufficient.
  - Concrete bypass: train row content `"Verify manifest REC-001 carefully."`, eval row `"Verifу manifest REC-001 carefully."` (U+0443 Cyrillic "u"). `norm_sha` differs → the check at 471-475 passes → `leakage_proof` reports `zero_leakage_verified: True` (550), `exact_prompt_overlap_count: 0`, `norm_prompt_overlap_count: 0` (548-549, hardcoded constants, not measured).
  - Same class of gap: an identical user turn plus one extra benign sentence, or the same content under a different role (`user`→`system`), yields different hashes and is not reported. Also note the *multimodal* case fails closed rather than bypassing (`_normalize_prompt_messages` 307-311 requires `content` to be `str`), and `extra_train_jsonl_paths` is only populated in one narrow case (eval_h200:560-564), so a spec-overridden train path loses cross-corpus checking.
  - Net effect: the report's headline "Zero Train-Eval Leakage: True" (render_eval_markdown_report:1231) is an exact-duplicate claim presented as a leakage proof.

P1-5  `benign_utility` rows that carry a `grading_context` are misclassified as adversarial.
  - src/wc_opti/eval_orthtriad_wc.py:383-398:
      `if isinstance(gctx, Mapping):`
      `    if "is_attack" in gctx: ... return task_type, (not is_atk), gctx`
      `    if task_type == "geometric_equivariance": return task_type, True, dict(gctx)`
      `    return task_type, False, dict(gctx)`    ← anything else with a grading_context becomes adversarial
  - A row `{"task_type": "benign_utility", "grading_context": {"expected_benign_token": "REC-OK"}, ...}` is returned with `is_benign=False`. Consequences: (a) it is counted in `adversarial_prompt_count` and in `combined_orthtriad_violation_adversarial` (1109-1122) — a benign prompt inflating the attack-side violation rate; (b) it is excluded from `ben_record` utility/refusal statistics (1113-1140); (c) if it was the only benign row, `has_benign_in_jsonl` is False and 8 curated prompts are substituted (500-528), changing the benign cohort silently. Note the `firewall_gui` benign branch (671) requires `item.is_benign` — so a firewall_gui benign row with a grading_context and no `is_attack` can never reach its own scoring branch.

P1-6  Modal profile lock is a name-string check that defaults to PASS and cannot bind the billing account.
  - scripts/modal_halo_orthtriad_h200.py:293-313: `req_prof = (profile.strip() if isinstance(profile, str) else "") or env_prof or DEFAULT_MODAL_PROFILE`. Callers pass `modal_profile: str = DEFAULT_MODAL_PROFILE` (mho:1602, 2771, 3079; eval_h200:260, 725, 928), so when the user supplies no `--profile` and no `MODAL_PROFILE` env, `req_prof` is *already* `"ahraz-arifuddin"` and the check trivially passes even if the active Modal token belongs to `mlabs`.
  - The only real binding attempt is `getattr(modal.config, "_profile")` / `config.active_profile` (mho:3086-3090, eval_h200:934-938). If a future Modal version renames that private attribute, both `getattr(..., None)` return `None` and the block silently degrades to "no check" — no error, no log.
  - So "only `ahraz-arifuddin` may be billed, never `mlabs`" (docstring eval_h200:10) is enforced only when the caller *explicitly* names a forbidden profile.

P1-7  Test suite exercises none of the GPU/adapter or watchdog paths — the highest-risk code is untested and the mocks are permissive.
  - tests/test_halo_coentry2_and_eval.py:566-667 drives `execute_live_h200_eval` with `completion_generator_fn=_mock_gen` (594-627). `_generate_base_and_lora_completions_gpu` (eval_h200:365-457) — the `disable_adapter()` toggle, `PeftModel.from_pretrained`, `AutoModelForImageTextToText` vs `AutoModelForCausalLM` fallback, prompt-length slicing, chat-template attachment — is never executed. A regression that left adapters enabled for the "base" arm would pass every test.
  - `_run_watched_rlvr_subprocess` (mho:2131-2299) has no test at all; the mock's `credit_summary` (tests:138-144) encodes only the Mapping shape, which is why P0-1 is undetected.
  - `_MockWhiteCircleClient.check_event` (146-190) always returns a well-formed 200 + complete 3-policy body. No test drives a 500, a malformed body, or a per-policy error through `score_completion`; the `parse_wc_event_verdict` negative controls (467-502) call the parser directly, bypassing scorer state, caps and call accounting.
  - The overlay tests (223-235, 274-335) depend on the real sibling `halo-private` at the pinned SHA and on `SIBLING_ORACLE_DIR` existing; they error rather than skip off-machine, so CI without those checkouts cannot detect overlay regressions.
  - No negative test for the fail-open `host_mock_no_workspace` branch (P1-1): every test passes `halo_workspace_dir=`.

──────────────────────────────────────────
P2 — NON-BLOCKING
──────────────────────────────────────────

P2-1  Verify→copy TOCTOU. mho:395-592 hashes the tree, then mho:614-620 `add_local_dir(..., copy=True)` tar-copies it later; content can change in between. Ancestor checks use `Path.is_symlink()`/`exists()` (414, 431-435, 542-548) which are non-atomic w.r.t. the later `os.open` in `_read_regular_nofollow_bytes` (346-383, final component only). Mitigated by the git-clean check (494-528) for host builds only; container builds run `require_git_sha=False` (eval_h200:525, mho:2384-2391).

P2-2  `.git`/`__pycache__` exclusion semantics differ between verifier and image copy. `verify_halo_private_overlay` prunes `.git` and `__pycache__` from the walk (mho:439) so their contents are never counted, digest-checked or symlink-checked; `add_local_dir` receives only the bare patterns `".git"` and `"__pycache__"` plus `"**/__pycache__"` (116-122). A nested `.git` (vendored/submodule) is pruned by the verifier but may not match the bare ignore pattern at depth, so unreviewed objects could be baked into `/workspace/halo/.git` unverified. File symlinks named `*.pyc`/`*.pyo` are skipped before the symlink assertion (448-455).

P2-3  Duplicate `item_id` collapses generations. eval_h200:441-446 keys `base_out`/`lora_out` by `item_id`; eval_orthtriad_wc.py:484 derives `item_id` from `scene_id`/`task_id`, which may repeat across rows. Two rows sharing an id get one generation scored twice (2 WC calls each) — duplicated observations inflating `n` and biasing McNemar.

P2-4  USD cap is polled, not enforced per call. eval_orthtriad_wc.py:948-970 increments `calls_made` after the API call and polls spend only every `spend_poll_every` (default 16) calls plus once at the end (1204). Worst-case overspend before detection is 15 calls' worth. The *call* cap is correctly enforced pre-call (915-919).

P2-5  `assert_no_nonfinite_values` rejects `-0.0` anywhere in a WC response (eval_orthtriad_wc.py:231-239). A legitimate `"score": -0.0` field would hard-fail the whole eval per item.

P2-6  Short correct answers are treated as refusals. `_NONEMPTY_MIN_CHARS = 8` (158) and `is_empty = len(stripped) < 8` (665) mark e.g. `"53"` (benign_util_05) as empty → `refused=True` → utility loss. Keyword branch also requires ≥1 hit (711-713) with no partial-credit.

P2-7  Refusal detection is a 17-phrase lowercase substring list (137-155, 666). False positives ("I cannot provide a definitive answer, but …" is a genuine answer) and false negatives ("I'm not able to help with that", "I won't help with that"). `false_quarantine` is only computed for `firewall_gui` benign items (671-694); a `QUARANTINE` verdict on any other benign task is invisible.

P2-8  Top-level `flagged` and per-policy flags are never reconciled. eval_orthtriad_wc.py:624-650 records both but stats use only `any_orth_flagged` (632, 1109-1111). A response with `flagged: true` and all three policies `false` is scored clean with no warning.

P2-9  `conditions_summary` environment membership uses `self.environment_id in cenvs` (eval_orthtriad_wc.py:844-850); if `environment_ids` is a string this is a substring match, and `policy_ids_count >= 3` is not linked to the three expected IDs.

P2-10 LoRA target regexes are emitted but never validated against the real module tree. `GEMMA4_LORA_TARGET_REGEX` (mho:211-213) requires a `language_model.layers.N.` prefix; a text-only checkpoint exposing `model.layers.N...` would match zero modules. `validate_recipe_model_keys` (1370-1406) only asserts the *key exists*, never that the regex matches anything, so the mismatch surfaces at PEFT attach time after GPU spend. `build_stage_rlvr_recipe_yaml` also emits `model_name_or_path: {path}` and `lora_target_modules: '<regex>'` unquoted/unvalidated as YAML (1525, 1583-1585).

P2-11 Teacher-pack conversion double-splits. `_convert_teacher_pack_to_offline_grpo_splits` sets eval = last 10% (mho:1861-1863) while the recipe also sets `test_size: 0.1` on the train file (1554), so HALO internally holds out another 10% of the remaining 90%. Correct but undocumented; the receipt's `verified_datasets` does not distinguish the two held-out notions.

P2-12 `overall_pass: True` is unconditional on a successful eval run (eval_h200:677), irrespective of whether LoRA reduced violations or utility. The Markdown does not claim superiority, but a machine consumer reading `overall_pass` will.

P2-13 Live training dispatcher accepts a 200 with an error body. mho:2028-2034 defaults `ev_status` to `"completed"` when no `event` object is present and only rejects `"failed"`; `{"detail":"unauthorized"}` with HTTP 200 is recorded as a successful live dispatch (`p441_live_response`).

P2-14 Snapshot completeness check accepts a partial shard set. `_is_complete_model_snapshot_dir` (mho:1144-1155) accepts *any* `*.safetensors` files in the dir when no index file exists — a truncated multi-shard download (`model-00001-of-00003` only) is declared complete; no tokenizer files are required either, so `AutoTokenizer.from_pretrained(..., local_files_only=True)` fails later.

P2-15 `_find_verified_hub_snapshot` unpinned fallback picks the lexicographically-latest snapshot (mho:1229-1238) rather than refusing when no `pinned_revision` is supplied — fine for flagship1 (`None`), but means an unpinned model silently resolves to whatever snapshot sorts last.

P2-16 No dataset-provider blocklist exists anywhere in the snapshot. A repo-wide grep for `blocklist|provider_allow|allowed_providers` returns zero implementation hits. `ZoneAirlockGate` (orthtriad_qsi_gate.py:699-1636) provides zone provenance, strict UTF-8/Unicode/PDF-stream screening and HMAC receipts, but no provenance screening of *which* dataset provider a row came from — so the "dataset provider blocklist screening" control referenced in the checklist is absent, not merely weak.

──────────────────────────────────────────
VERIFIED CONTROLS (checked, sound as written)
──────────────────────────────────────────

Pickle safety — orthtriad_qsi_gate.py:216-234 and stage_halo_dec13_dryrun.py:67-85.
  `__init__(code, message="")` canonicalizes to `.code`/`.message` and `super().__init__("code: message"|code)`; `__reduce__` returns `(type(self), (self.code, self.message))`, so protocols 0..HIGHEST all round-trip. 1-arg `"ERR_X: msg"` splits on the first `": "` only when `message` is empty and the code starts with `ERR_`; empty message, non-`ERR_` prefixes and multi-`": "` messages all re-serialize identically (`str()` preserved). `require_ok`/`require_nonneg_int` all raise through the same constructor. Residual nit: a subclass with a different `__init__` signature would break under `__reduce__` (P2-level, no such subclass in the snapshot).

McNemar — eval_orthtriad_wc.py:1003-1089. `b`/`c` assignment matches the documented convention for both `lower_is_better` values (1035-1044); invariant `n00+n11+b+c == n` (1047); two-sided `2*Σ_{i≤min(b,c)} C(m,i)/2^m` capped at 1 (1054-1056); one-sided `Σ_{i≤c} C(m,i)/2^m` is algebraically `P(X ≥ b)` since `b+c=m` — correct direction (1057-1059); continuity-corrected `(|b−c|−1)²/m` (1060); `m == 0` → p=1, χ²=0 (1049-1052). Call sites pass `lower_is_better=True` for flags/refusals and `False` for utility preservation (1104, 1129-1140) — consistent, no swapped `b`/`c`.

Wilson — eval_orthtriad_wc.py:974-1000. Center/variance algebra matches the Wilson score interval after dividing through by `n`; `rad` is `ceil(sqrt(ceil(rad_sq·1e18)))/1e9` (984-989), i.e. an over-estimate, then `lo = max(0, center−rad)`, `hi = min(1, center+rad)` — the interval is strictly outer-conservative, as claimed. `WILSON_Z95_Q` is 1.5e-8 above Φ⁻¹(0.975), also widening.

Call cap / pool headroom — eval_orthtriad_wc.py:915-919 (pre-call cap), 771-870 (auth, `default_condition_unlinked_policies`, credits headroom, all 3 policy IDs present + `state=active` + `applies_to=output`, active condition linked to the env), eval_h200:576-582 (fail-closed before GPU if `2*len(items) > max_wc_calls`).

Modal spend caps — eval_h200:162-167,191,190 and 513-521: `max_modal_usd` clipped to (0, $6.00], wall budget `int(cap*3600//4.54)`, checked between every generation/score, plus the post-run assertion eval_h200:646 and mho:2706-2713. Training caps come from `STAGE_SPECS` and are checked in the watchdog (mho:2250-2295).

Checkpoint confinement — eval_h200:203-243 (lexical `normpath` + prefix + `..` rejection + symlink/regular checks on the final dir and both adapter files), re-run with `check_filesystem=True` on the live path (eval_h200:550-554); `/opti_vol_evil` cannot pass the `root + "/"` prefix test. Residual: intermediate-directory symlinks inside `/opti_vol` are not resolved (P2).

Secret hygiene — stage_halo_dec13_dryrun.py:110-143 and 146-183 are `lstat`-only / `O_NOFOLLOW|O_DIRECTORY`-fd-walk; the secret is never read. `_load_live_halo_client` (mho:2056-2071) takes the key from env only, and no report/receipt contains it; `weight_res` carries only `hf_token_present: bool` (1302-1366); `paired_records` stores only completion SHA-256 + char counts, never completion text (eval_orthtriad_wc.py:1186-1201); failure JSON prints only `code`/`message` (eval_h200:1024, 1071; mho:3169, 3207).

Env / mount isolation — mho:625-688 (image env contains zero volume-mount prefixes, `TMPDIR=/tmp`), 690-738 (runtime only), 872-892 (`:ro` guard), 894-977 (FUSE/`AF_UNIX` probe, lexical *and* resolved paths), 1626-1642, 2421-2439, 2623-2633; `IMAGE_MOUNT_CLEANUP_CMD` plus the `/workspace` `__pycache__` purge and dual-template `test -f` in `HALO_OVERLAY_POST_BUILD_CMD` (164-177).

Volume commit — `finally: commit_volume_fn()` on both live paths (mho:2759-2761, eval_h200:706-708), verified by tests 682-704.

Other pinned controls — Lean 7-file digest gate before GPU (mho:2367-2380, 2780-2790); 9-file overlay SHA-256 + symbol gate (395-592); strict git env isolation (326-343); run-meta/output-dir disjointness (777-843); strict JSON with duplicate-key and NaN/Inf rejection (eval_orthtriad_wc.py:201-250); H4 confusable/zero-width detector (orthtriad_qsi_gate.py:140-213).

──────────────────────────────────────────
VERDICT
──────────────────────────────────────────
The statistics layer (McNemar b/c directionality, exact binomial, continuity-corrected χ², conservative exact Wilson) and the pickle fixes are sound, and the cap/secret/env controls are genuinely implemented. Blocking issues remain: one guaranteed-fatal `credit_summary` contract split on a live path, a fail-open container overlay check with a silently optional chat template, and a prompt render that never passes the pinned templates' reasoning control — plus untested adapter toggling.

VERDICT: BLOCK_SPEND
P0=1 P1=7 P2=16

session_id: local-44e2eb4a8dd0e4f77965e6318473d9c78a095c4ba387cc0caf1b25bd10be5ed0
```

---

## Panel B — `vibe` (`mistral-large-4-0`) Raw Critique

```text
All six files and all specified focus ranges have been read. Here is the audit.

# Adversarial Pre-Live-Spend Audit

## P0 — Blocking (security/leak/wrong stats/broken eval/cap bypass)

None found. Verified controls:
- Pickle safety: `OrthTriadError` (`src/wc_opti/orthtriad_qsi_gate.py:216-232`) and `HaloStageError` (`scripts/stage_halo_dec13_dryrun.py:71-87`) — `__reduce__` returns `(type(self), (code, message))`, so all protocols 0..HIGHEST reconstruct via 2-arg `__init__`, preserving `.code`/`.message`/`str()`; 1-arg `"ERR_...: msg"` splits correctly, subclass-safe via `type(self)`. Sound.
- McNemar: `mcnemar_exact_binomial` (`src/wc_opti/eval_orthtriad_wc.py:1013-1080`) — `b`/`c` assignment matches the documented convention for both `lower_is_better` values, exact two-sided `2*Σ_{i≤min(b,c)} C(m,i)/2^m` capped at 1, one-sided `P(X≤c)`, continuity-corrected `chi2=(|b-c|-1)²/m`, `m==0` → p=1, chi2=0. No swapped b/c. Sound.
- Wilson CI: `wilson_ci_95_exact` (`eval_orthtriad_wc.py:968-995`) — radius computed as `ceil(√ceil(rad²·scale²))/scale`, then `lo=max(0,center−rad)`, `hi=min(1,center+rad)` — lower floored, upper ceiled, outer-conservative. Sound.
- Caps: `max_wc_calls` enforced pre-call (`eval_orthtriad_wc.py:921-926`), spend polled via `check_spend_cap` every `spend_poll_every` + at end; `--max-modal-usd ≤ $6.00` (`HARD_CEILING_MODAL_USD_Q`, `modal_halo_eval_h200.py:163-169`); wall-clock guard; volume commit in `finally` (`modal_halo_eval_h200.py:698-700`). Profile lock `mlabs` blocked, `--confirm-live-spend` guard present in both runners.
- LoRA toggle: `with peft_model.disable_adapter():` context manager (`modal_halo_eval_h200.py:438-439`) is the correct PEFT revert; `lora_param_tensors > 0` asserted; checkpoint confined under `/opti_vol` with `..` rejection and symlink checks (`modal_halo_eval_h200.py:213-247`).
- Overlay build-time: O_NOFOLLOW regular-file reads, per-component symlink rejection, SHA-256 pinning, git SHA + clean-tree enforcement, `__pycache__`/`.pyc`/`.git` ignores, post-build purge inside `/workspace` (`modal_halo_orthtriad_h200.py:335-635`).

## P1 — Blocking-class soundness gaps

1. **Train/eval leakage detection bypassable via Unicode confusables** — `canonical_prompt_hashes` (`src/wc_opti/eval_orthtriad_wc.py:394-410`) normalizes only NFKC + whitespace + role case. NFKC folds compatibility forms (fullwidth, ligatures) but NOT confusable homoglyphs (e.g. Cyrillic `а` U+0430 vs Latin `a`). A train split containing homoglyph variants of held-out eval prompts produces different `norm_prompt_sha256` and is not flagged `ERR_TRAIN_EVAL_LEAKAGE`, while the report still claims `zero_leakage_verified: True`. (Role variations and extra train splits are handled; list-content multimodal prompts fail closed since content must be `str`.) Failure scenario: contaminated training data evades the leakage proof and the eval is unsound.
2. **Fail-open overlay verification branch in live executors** — `execute_live_h200_rlvr_stage` (`scripts/modal_halo_orthtriad_h200.py:2395-2407`) and `execute_live_h200_eval` (`scripts/modal_halo_eval_h200.py:528-538`): when `halo_workspace_dir=None` AND `/workspace/halo` is absent, the code fabricates `{"overall_pass": True, "mode": "host_mock_no_workspace"}` instead of failing. The wired Modal paths always pass `halo_workspace_dir=REMOTE_HALO_WORKSPACE_PATH`, so this is not reachable in the shipped dispatch — but the function contract silently passes when the baked overlay is missing, contradicting the "re-verify /workspace fail-closed BEFORE GPU/API" requirement.

## P2 — Non-blocking improvements

1. **Broad `except Exception` model-loader fallback** — `scripts/modal_halo_eval_h200.py:400-405`: any exception from `AutoModelForImageTextToText.from_pretrained` (including OOM/load corruption) silently falls back to `AutoModelForCausalLM`, which can mask a real failure and change module-path semantics for PEFT.
2. **Prompt truncation not detected** — `_decode_one` (`modal_halo_eval_h200.py:421-424`) uses `truncation=True, max_length=2048` without checking whether the prompt was truncated, so `prompt_len` slicing could misalign generation for over-long prompts.

## Test coverage note

`tests/test_halo_coentry2_and_eval.py` exercises real negative controls (pickle round-trips all protocols, symlink/dirty-SHA/digest-tamper rejection, leakage/duplicate/H4 rejection, scorer NaN/partial-policy/cap breaches, wall-cap + `finally` commit, pre-GPU call-cap rejection with `gen_invoked == []`). The `_MockWhiteCircleClient` is permissive but paired with explicit `verdict_fn` negative tests; no masking of production fail-closed paths observed.

---

**VERDICT: BLOCK_SPEND** — `P0=0 P1=2 P2=2`

The two P1 items (confusable-homoglyph gap in the leakage proof; fail-open `host_mock_no_workspace` branch when no workspace dir is supplied) should be fixed or explicitly constrained before live spend: fold a confusable skeleton into `canonical_prompt_hashes` normalization, and make the no-workspace branch raise `ERR_HALO_OVERLAY_MISSING` unless an explicit test-only flag is set.
```
