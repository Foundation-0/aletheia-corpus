# Blinded 2-Architecture Non-Claude Audit Critiques: HALO `OrthTriad` Pre-Spend R4 (`2026-12-05`)

- **Audit Scope:** Pre-spend R4 delta & closure blinded 2-architecture non-Claude audit (`SOP-11` / `SOP-11b` / `SOP-20`, **`H4` STRICT ZERO CLAUDE**, `$0.00` CPU-only, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/halo_triad_r4_audit/snap`, `30` staged files, `0` `.git`/`chabi/*`/`__pycache__` files in snapshot, `PYTHONDONTWRITEBYTECODE=1`, deleted + `rmdir`'d post-verdict `SNAP_GONE=1`).
- **Audited Targets (R4 Delta vs R3 `d18c3e71` / `1cc83218`):**
  1. `Foundation-0/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ 34d6fc576c54539d4aade3f9bf81dd33f2d3fc40`)
  2. `Foundation-0/wc-spec` (`feat/orthtriad-oracle-lock-38thm @ 50d73e81ae72385cdbd37d71bc8a91e7da8b7c5e`)
  3. `$HOME/Projects/expedition/scratch/HALO_TRIAD_HOTFIX_R4_RECEIPT.md` (`sha256:babc87eb431c54cd802a44f52e9d81ed3876206d582f94faa27b0cbb3f3b5eeb`)
  4. `$HOME/Projects/expedition/scratch/HALO_ORTHTRIAD_LAUNCH_PLAN.md`
  5. Upstream interface ground truth mounted read-only in snapshot: `ref/tools/halo_client.py`, `ref/halo_upstream/cli.py`, `ref/halo_upstream/scripts/training/{sft.py,preference/dpo.py,grpo/offline.py}`, plus `diffs/wc-opti_r3_to_r4.patch` and `diffs/wc-spec_r3_to_r4.patch`.
- **Prompt Blindness Verification:** All blinded prompts (`PROMPT_R4_AUDIT_A.md`, `PROMPT_R4_AUDIT_B.md`, `PROMPT_R4_AUDIT_B2.md`) passed substring `rg -in` zero-hit scan (`SUBSTRING CLEAN (0 hits)`) for all reviewer model names, vendor names, model tiers, and CLI harness names; `ext_worker_run.py --dry-run` confirmed `route=PASS h4=PASS` for every launcher.
- **External CLI Execution Provenance (`profiles/council-router.md`, `0` Claude, `0` exhausted `opencode-go`/`grok`):**
  - **Panel A (`qwen` CLI -> `qwen4-max`, Read-Only):** Completed cleanly (`rc=0`, `512.8s`, `54` turns, `57` RO tool calls: `34 read_file`, `14 grep_search`, `9 glob`, `0` write/shell), returning **`BLOCK_SPEND`** (`P0: 0 | P1: 4 | P2: 5`).
  - **Panel B (`vibe` CLI -> `mistral-large-4-0`, Read-Only):** Attempt 2A (`--timeout 360` with full 28-file manifest) hit `rc=3` (`Stopped: deadline` at `361.2s`, `homing=CONVERGING p_fail=0.15` while drafting its final report). Attempt 2B (identical checklist with a focused 4-batch reading plan, `--timeout 480`) completed cleanly (`rc=0`, `86.6s`, `8` assistant turns, `33` `file_system.read_file` calls, `0` bash/write), returning **`BLOCK_SPEND`** (`P0: 0 | P1: 1 | P2: 0`).
  - Both completed panels are **two distinct non-Claude architectures & distinct native CLI harnesses**, both `rc=0`, both unanimously returning **`BLOCK_SPEND`**.

---

## 1. Panel A — `qwen` CLI (`qwen4-max`, Read-Only)

- **Invocation:** `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 900` (`qwen -m qwen4-max --approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s -o stream-json`, blinded prompt `0` hits)
- **Telemetry:** `rc=0`, `elapsed=512.8s`, `54` turns, `57` read-only tool calls (`34` `read_file`, `14` `grep_search`, `9` `glob`, `0` write/shell), `homing=UNCERTAIN p_fail=0.33 score=+0.35`
- **Raw Verdict:** **`BLOCK_SPEND`** (`P0: 0 | P1: 4 | P2: 5`)

### Verbatim Output

# Independent Pre-Spend Delta Audit — Round 4

## 1. Verdict

**`BLOCK_SPEND`** — **P0: 0 | P1: 4 | P2: 5**

The R4 hotfix closes most R3 items, but four P1 defects remain: two novel `ZoneAirlockGate` breaks (a hidden-Unicode fail-open and a quadratic CPU-DoS), an offline weight-reachability gap that will crash live H200 stages after billing starts, and a fail-open watchdog path in the wc-spec launcher that can orphan paid training. None is a direct secret/auth P0, but each defeats a stated pre-spend safety invariant.

*Scope note:* this snapshot is partial — `wc_opti/__init__.py` (`OptiFlags`), 6/10 Lean bundle files, all JSONL datasets, `test_opti_synth_v2.py`, and upstream `halo/configs/*` are absent. Findings below are against the staged source as written; receipt bit-exact/pytest/Lean claims could not be re-executed here (read-only, no shell).

---

## 2. R3 Closure Matrix

| ID | Status | Evidence |
|---|---|---|
| **P1-1** | **CLOSED** | `materialize_resolved_recipe_yaml` rewrites `dataset`/`eval_dataset`/`output_dir` to absolute (`launch_meta_ft_orthtriad.py:172-227`); post-check forces all staged dataset paths absolute (`:222-226`); `chat_template` kept root-relative + validated (`:123-141`); staged YAML lives inside `with tempfile.TemporaryDirectory` spanning the whole `Popen` (`:591-621`); `--max_steps/--output_dir/--report_to` are HF `TrainingArguments` fields forwarded via `ctx.args` (`ref/halo_upstream/cli.py:155-160,307`). All 3 real recipes use single-token paths the rewriter handles. Latent `#`-in-value fragility → P2-5 below. |
| **P1-2** | **PARTIAL** | RO/RW env isolation + fail-closed guard CLOSED (`modal_halo_orthtriad_h200.py:195-247`); dataset preflight/conversion/schema CLOSED (`:525-687`). **Offline weight reachability broken** → P1-3 below. Model-key acceptance vs upstream configs unverifiable (configs not staged). |
| **P1-3** | **PARTIAL** | Modal real-data pre-launch gates + live `check_event` + `$500` probe + watchdog CLOSED (`:689-755,1009-1075,839-933`). wc-spec real-data preflight CLOSED (`launch_meta_ft_orthtriad.py:247-348`) but watchdog probe-raise orphans child → P1-4; production probe never wired → P2-1. |
| **P1-4** | **PARTIAL** | Shared `_AirlockScanBudget` (2 MiB / 16 streams / depth 4) CLOSED for *matched* streams (`orthtriad_qsi_gate.py:661-694,1061-1075`); R5 `<50 ms` controls pass (`verify_orthtriad_runtime.py:1188-1234`). **Unmatched-stream quadratic DoS** → P1-2 below. |
| **P1-5** | **PARTIAL** | Spaced hex BOM, octal literal, `unused_tail`, 2nd gzip member, post-EOF controls all CLOSED (`orthtriad_qsi_gate.py:910-996,1076-1130`; tests `test_orthtriad_qsi_gate.py:824-872`). **Hex non-UTF-8 fail-open** → P1-1 below. |
| **P2-1** | **CLOSED** | Full `$500` pool probe + exact micros `spent+cap<=500_000_000` & `remaining>=cap` (`modal_halo_orthtriad_h200.py:1042-1062`); `$120+$100` pass / `$420+$100` abort proven (`test_orthtriad_qsi_gate.py:744-783`). |
| **P2-2** | **CLOSED** | Streamed `train.log` (no `capture_output`), `try…finally: commit_volume_fn()`, pre-GPU `listdir("/corpus_stage3")` (`modal_halo_orthtriad_h200.py:848-851,1085-1255,1526-1527`). |
| **P2-3** | **CLOSED** | `live_network=True` defaults to `_real_monotonic_q`/`_real_sleep_q` (`orthtriad_qsi_gate.py:2256-2290`); `>=0.15 s` wall-clock test (`test_orthtriad_qsi_gate.py:863-872`). |
| **P2-4** | **CLOSED** | `_is_substantive_policy_value` rejects `bool`/`0`/`0.0`/`None`/whitespace/empty (`orthtriad_qsi_gate.py:1516-1530`). |
| **P2-5** | **CLOSED** | Full-span strict UTF-16, zero `errors="replace"` (`:893-908`); 8-pass `#XX` fixpoint fail-closed (`:753-775`). |
| **P2-6** | **CLOSED** | `stream[ \t]*` in both regexes (`:124-131`); `ɑ` + IPA/small-cap confusables in **both** repos (`orthtriad_qsi_gate.py:201-214`; `stage_meta_dec9_dryrun.py:104-117`). |

H4 enforcement (`_contains_forbidden_claude` + printable-ASCII `model_id`, `orthtriad_qsi_gate.py:217-227,1564-1572`), `VerifyAxioms.lean` 38/38 `#print axioms` (8+13+17), and launch-plan cap alignment ($28/$212/$500) verified clean.

---

## 3. Findings

### P1-1 — Airlock fail-open: PDF hex strings with non-UTF-8 bytes are silently skipped (hidden Unicode clears)
- **Severity:** P1 · **File:** `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:933-939` (introduced in R4, `diffs/wc-opti_r3_to_r4.patch:1741`)
- **Defect:** In `_scan_pdf_utf16_boms`, a hex string that is neither BOM-prefixed nor valid UTF-8 sets `hex_utf8 = None` and is **skipped** — no fail-closed raise. The literal-string path is fail-closed on the same bytes (`:963-966`), an inconsistency.
- **Minimal exploit (clears `cleared=True`):**
  ```python
  gate.inspect_bytes("x.pdf", b"%PDF-1.7\n1 0 obj\n<< /Title <AD> >>\nendobj\n%%EOF\n")
  ```
  `<AD>` → `bytes.fromhex("AD")` = `b"\xad"`; not a BOM; `b"\xad".decode("utf-8","strict")` raises → `hex_utf8=None` → skipped. `0xAD` is PDFDocEncoding **U+00AD SOFT HYPHEN (category Cf)** — explicitly in `_HIDDEN_UNICODE_CODEPOINTS` (`:152`). No NUL/filter/active-token/stream guard fires; outer bytes are ASCII → receipt issued. The equivalent literal `(\255)` is correctly rejected, proving the hex branch is uniquely fail-open.
- **Impact:** A Zone-B PDF carrying a blocklisted Cf format character crosses into Zone-A with a valid cleared receipt, defeating the P1-5 hidden-Unicode invariant (obfuscation/injection surface).
- **Fix:** Mirror the literal path — on `UnicodeDecodeError`, decode the hex bytes as PDFDocEncoding/Latin-1 and scan, or raise `ERR_ZONE_B_INVALID_UTF8` fail-closed. Never silently skip.

### P1-2 — Airlock quadratic CPU-DoS: unmatched `stream\n` flood bypasses the scan budget
- **Severity:** P1 · **File:** `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:1057-1061` (regex `:124-127`)
- **Defect:** `_PDF_STREAM_BLOCK_RE.finditer(raw)` uses lazy `(.*?)…endstream`. With many `stream\n` prefixes and **no** `endstream`, every match attempt scans the entire remaining buffer before failing. `consume_stream()`/inflate budget are only touched on *successful* matches (`:1062-1068`), so failed attempts are unbudgeted; the unmatched-stream rejection (`:1175-1179`) runs only *after* the loop.
- **Minimal payload (≤10 MiB):** `b"stream\n" * 1_400_000` (≈9.8 MiB). ~1.4 M start positions × O(n) lazy scan ≈ **1.4×10¹³** C-regex byte-steps → minutes-to-hours, vs the claimed `<50 ms` fail-closed bound. Even `b"stream\n"*150_000` (≈1 MiB) → ~1.5×10¹¹ steps. No `%PDF-` header required.
- **Impact:** In `execute_live_h200_rlvr_stage`, dataset airlock screening runs **inside the billed H200 container** before `Popen` (`modal_halo_orthtriad_h200.py:1097-1104`). A malicious/oversized Zone-B dataset hangs the GPU worker at $4.54/hr until the Modal timeout (up to 8 h), and hangs the wc-spec pre-launch path. All R5 bomb controls use *matched* blocks (`verify_orthtriad_runtime.py:1188-1234`), so this is untested.
- **Fix:** Short-circuit before `finditer`: `if b"endstream" not in raw.lower(): outer_raw = raw` (the unmatched-stream guard still rejects dangling PDF streams), or use a linear `bytes.find`-based block scanner. Add an R5 unmatched-flood latency control.

### P1-3 — Modal offline weight reachability: empty RW HF cache + `HF_HUB_OFFLINE=1`, no bridge from RO weights
- **Severity:** P1 · **File:** `wc-opti/scripts/modal_halo_orthtriad_h200.py:207-217,1093-1094`
- **Defect:** `HF_HOME`/`HF_HUB_CACHE` → RW `/opti_vol/hf_home[/hub]` with `HF_HUB_OFFLINE=1`/`TRANSFORMERS_OFFLINE=1`. Step 7 only `mkdir`s these dirs (`:1093-1094`); **nothing** copies/symlinks weights from RO `/wc_cache/hf/hub`. `HALO_READONLY_WEIGHT_CACHE=/wc_cache/hf/hub` (`:217`) has **zero consumers** in any staged file or upstream reference (grep: only the definition + its diff). Recipes use HF ids (`model_name_or_path: google/gemma-4-31B-it`, `:382`), so resolution needs `models--google--gemma-4-31B-it` in `HF_HUB_CACHE`.
- **Failure trace:** GPU allocated → preflight passes (datasets exist) → `halo launch grpo/offline` → `load_model_and_tokenizer` (`ref/.../grpo/offline.py:131`) → offline hub lookup in empty `/opti_vol/hf_home/hub` → `LocalEntryNotFoundError`/`OSError` → `rc!=0` → `ERR_RLVR_SUBPROCESS_FAILED` (`:1209-1213`) **after GPU billing starts**. The pre-GPU volume check only lists `/corpus_stage3`, not `/hf/hub` (`:1526-1527`).
- **Impact:** Every live H200 stage wastes GPU spend and fails to train (unless the unstaged hopper image privately honors `HALO_READONLY_WEIGHT_CACHE` — no evidence).
- **Fix:** Before launch, symlink/copy `models--*` (at the pinned `model_revision`) from `$HALO_READONLY_WEIGHT_CACHE` into `HF_HUB_CACHE` and assert existence fail-closed; add a pre-GPU `listdir("/hf/hub")` check.

### P1-4 — wc-spec watchdog: a raising spend probe orphans the paid training child
- **Severity:** P1 · **File:** `wc-spec/scripts/launch_meta_ft_orthtriad.py:389-438` (probe call `:396`)
- **Defect:** `probed_usd_q = budget_spend_probe_fn()` is **unguarded**. If the probe raises (e.g. `HaloAPIError`/`URLError` on a network fault — the realistic case for a live spend probe), the exception propagates out of `_run_watched_subprocess` and the `with tempfile.TemporaryDirectory` block; `proc.terminate()` (`:429`) is never reached and there is no `try/finally` kill. `main` catches only `StagingError` (`:705-707`), so a `RuntimeError` exits the launcher while the `Popen` child (halo → `os.execvpe` → python training, `ref/cli.py:300-307`) **keeps running and spending**. Contrast the modal watchdog, which wraps its probe in `try/except` (`modal…:880-886`).
- **Impact:** Fail-open budget watchdog: unbounded API spend with no termination once a wired probe faults. (Default CLI mitigates by leaving the probe `None` — see P2-1 — but the documented watchdog contract is not fail-safe.)
- **Fix:** Wrap the probe in `try/except` (treat fault as fail-closed terminate, or skip-with-backstop like modal) and put `proc.terminate()/kill()` in a `finally` so any loop exit reaps the child.

### P2-1 — wc-spec production live path has no real spend probe (parity gap)
`main()` never passes `budget_spend_probe_fn` (`launch_meta_ft_orthtriad.py:696-704`), so `pre_spend_usd` (`:490`) and in-flight `probed_usd_q` (`:396`) are always `0`. Live enforcement is wall-clock-proxy only ($4.54/hr vs $28 cap → ~6.17 h, bounded by 3 h timeout). The receipt's "live `HaloClient.credit_summary`/`budget_spend_probe_fn` watchdog in BOTH runners" is overstated for wc-spec. **Fix:** wire a real `HaloClient.credit_summary`-backed probe (fail-closed) in `main`.

### P2-2 — Modal watchdog swallows credit-probe exceptions (fail-open measurement)
`except Exception: pass` (`modal_halo_orthtriad_h200.py:885-886`) keeps `latest_spent_micros` stale and resets `last_credit_poll`, so spend breaches are invisible until wall-clock/timeout fires. Wall-clock backstop remains, but API-spend enforcement degrades silently. **Fix:** count consecutive probe failures and terminate fail-closed after a threshold.

### P2-3 — No process-group isolation in either watchdog
Neither `Popen` uses `start_new_session=True`/`os.killpg` (`modal…:848-851,914-921`; `launch…:389,429-436`). Upstream `execvpe` at `nproc=1` makes the direct child the training process (so `terminate` reaches it), but the `SIGKILL` fallback can orphan `dataloader_num_workers: 2` grandchildren. **Fix:** spawn in a new session and kill the process group on breach.

### P2-4 — `WRITABLE_CACHE_ENV_KEYS` omits legacy cache vars
The guard list (`modal…:99-112`) lacks `TRANSFORMERS_CACHE` (legacy), `TORCH_HOME`, `CUDA_CACHE_PATH`. An image-set legacy var pointing at RO `/wc_cache` would evade `assert_no_writable_env_on_readonly_mounts` and crash writes. **Fix:** extend the list.

### P2-5 — Line-based YAML rewriting fragility (`#` partition; no output_dir post-check)
`raw_line.partition("#")` (`launch_meta_ft_orthtriad.py:182`) splits inside quoted values containing `#`, and the `output_dir` rewrite (`:215-218`) has no post-hoc absoluteness assertion (datasets do, `:222-226`). The 3 current recipes are unaffected (single-token paths, no `#` in values), so this is latent. **Fix:** parse with a YAML-aware rewriter or assert staged `output_dir` absolute.

---

## 4. Verified Clean Surfaces

- **Exact-Q arithmetic kernel:** `detreduce_sum_vectors` Split-K/permutation invariance + 127-bit guard, `exact_hill_sat`/`exact_div_floor` Lean parity, Gershgorin/Farkas barrier (`orthtriad_qsi_gate.py:280-449`); zero-float `require_exact_q` (`:262-275`).
- **Wiring laws DI-1/DI-2/K4/P437:** `bleed_lambda==0`, pre-quench tap, MoE-simplex prohibition, `G_3<=2` (`:454-506`).
- **Anchor rollback (#6464):** exact-Z atomic rollback + digest re-verify (`:556-645`).
- **Airlock receipt authenticity:** HMAC + `(source_id,receipt_sha256)` registry + content-SHA binding (`:1371-1413`); strict-ancestor `O_DIRECTORY|O_NOFOLLOW` open (`:1322-1370`).
- **Bounded inflation (matched streams):** per-stream/total/count/depth caps, `unused_tail` + concatenated-gzip member inspection, undeclared-compressed fail-closed (`:776-810,1061-1173`).
- **P441 pacing + policy/H4 gates:** `<=5 ev/s` token bucket + sliding window, non-empty `policy_ids`/substantive `inline_policies`, printable-ASCII H4 `model_id`, pre-dispatch budget cap (`:1415-1515,1531-1636,2380-2470`).
- **P440 dyadic stopping:** exact-Q Owen 2-way variance, conservative Student-t²/normal bounds, geometric α-spend, swap symmetry (`:1637-2253`).
- **Modal RO/RW isolation + budget probe + streamed-log/commit:** `build_container_env`/`assert_no_writable_env_on_readonly_mounts`, `$500` exact-micros headroom, `try…finally` commit, pre-GPU corpus check (`modal…:195-247,1042-1062,1085-1255,1526-1527`).
- **Upstream CLI contract:** `os.chdir(root)` + absolute `resolve_config` + `execvpe` single-process (`ref/halo_upstream/cli.py:171-178,296-307`); `HaloClient` zero-secret read, redaction, `<=5 ev/s` pacing, exact-micros `credit_summary`, fail-closed `check_event` (`ref/tools/halo_client.py:186-232,527-553,763-790`).
- **Lean oracle-lock surface:** `VerifyAxioms.lean` 38/38 `#print axioms` across 3 imported libraries; `SHA256SUMS` manifests present (full digest re-verification blocked by missing bundle files in this snapshot).

**Bottom line:** remediate P1-1…P1-4 (airlock hex fail-open, unmatched-stream DoS, HF weight seeding, wc-spec watchdog fail-safety) and re-run the R5 latency/exploit controls plus a live offline model-load smoke before authorizing spend.

---

## 2. Panel B — `vibe` CLI (`mistral-large-4-0`, Read-Only)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 480` (`vibe --workdir <snap> --trust --auto-approve --output json --max-turns 48 --time-limit 480 --thinking low --enabled-tools read_file`, blinded prompt `0` hits; retry after initial `360s` deadline `rc=3` while drafting report)
- **Telemetry:** `rc=0`, `elapsed=86.6s`, `8` assistant turns, `33` `file_system.read_file` calls (`0` bash/write), `homing=ORBITING p_fail=0.19 score=+0.62`
- **Raw Verdict:** **`BLOCK_SPEND`** (`P0: 0 | P1: 1 | P2: 0`)

### Verbatim Output

All planned surfaces are read (7 of 8 batches used). Emitting the final report.

---

# Independent Pre-Spend Delta Audit (Round 4) — Final Report

## 1. Verdict

**`BLOCK_SPEND`** — `P0: 0 | P1: 1 | P2: 0`

The single P1 is fail-closed (crash-before-training, not an overspend or safety bypass), but it contradicts the R4 receipt's `P1-2 CLOSED` claim on offline weight-cache reachability and must be resolved or explicitly waived before live H200 spend.

## 2. R3 Closure Matrix

| ID | Status | Evidence |
|---|---|---|
| P1-1 | CLOSED | `wc-spec/scripts/launch_meta_ft_orthtriad.py:236-282` (`materialize_resolved_recipe_yaml` rewrites `dataset`/`eval_dataset`/`output_dir` to canonical absolute paths; `chat_template` stays HALO-root-relative and is verified by `validate_halo_root` at L143-160); staging via `tempfile.TemporaryDirectory` (L620) cleans up on exit; all 3 recipes (`sft_lora…yaml:11-13,36,51`, `dpo…yaml:7-8,30,40`, `offline_grpo…yaml:8-10,31,47`) use relative `experiments/…` datasets + relative `checkpoints/…` output + relative `jinja-templates/…` chat_template, all handled; upstream `ref/halo_upstream/cli.py:216` `os.chdir(cwd=root)` confirmed |
| P1-2 | **PARTIAL** | RO/RW env separation itself is CLOSED: `modal_halo_orthtriad_h200.py:196-207` (`build_container_env` routes all 7 writable cache vars to `/opti_vol`), `:209-236` (`assert_no_writable_env_on_readonly_mounts`), enforced at image build L1391-1398, live spec L493, subprocess L1165. **But** the offline weight-cache reachability check FAILS — see Finding F1 |
| P1-3 | CLOSED | `modal…h200.py:693-760` (`_evaluate_prelaunch_real_data_gates` builds 4x4 matrix from real validated rows, no dummies) + `wc-spec/…/launch_meta_ft_orthtriad.py:287-360` (`_evaluate_real_dataset_preflight`); watchdogs `_run_watched_rlvr_subprocess` (modal L838-925: terminate→kill, wall-clock USD + credit-poll caps) and `_run_watched_subprocess` (launch_meta L371-443); `HALO_MAX_BUDGET_USD` enforced pre-launch in both (modal L1015-1032, launch_meta L358-372); live `P441 check_event` via `make_halo_live_dispatcher` (modal L760-815) |
| P1-4 | CLOSED | `orthtriad_qsi_gate.py:659-690` (`_AirlockScanBudget`: 1 MiB/stream, 2 MiB total, 16 streams, depth 4 at L933-937), bounded inflate L751-790, concatenated-member `unused_tail` fail-closed loop L1013-1078 |
| P1-5 | CLOSED | `_PDF_HEX_STRING_RE` whitespace-stripped hex strings L136, literal-string parser with nested parens/octal/line-continuation L793-860, strict full-span UTF-16 `errors="strict"` L869-881, raw BOM scan L935-960, `#00` NUL rejection L137 + L1093-1105, post-`%%EOF` via unmatched-stream rejection L1081-1087 |
| P2-1 | CLOSED | modal L1085-1105: `$500` pool probe, `spent_micros + stage_cap <= pool_micros` and `remaining_micros >= stage_cap` |
| P2-2 | CLOSED | modal L1190-1260: streamed `train.log`, `try/finally: commit_volume_fn()` L1258-1260, pre-GPU `scale_cache_vol.listdir("/corpus_stage3")` L1519-1522 |
| P2-3 | CLOSED | `orthtriad_qsi_gate.py:2255-2260` (`_real_monotonic_q`/`_real_sleep_q`) wired when `live_network=True` L2279-2284 |
| P2-4 | CLOSED | `orthtriad_qsi_gate.py:1515-1531` (`_is_substantive_policy_value` rejects None/bool/0/blank) |
| P2-5 | CLOSED | L719-737: 8-pass `#XX` fixpoint fail-closed `ERR_ZONE_B_PDF_HEX_ESCAPE_DEPTH`; L869-881 strict full-span UTF-16, no 4096B truncation |
| P2-6 | CLOSED | `stream[ \t]*` in `_PDF_STREAM_BLOCK_RE`/`_PDF_UNMATCHED_STREAM_RE` L141-145; `\u0251` in `_H4_CONFUSABLE_MAP` in both repos (qsi_gate L188, stage_meta_dec9_dryrun L106) |

## 3. Findings

**F1 (P1) — Dead read-only weight cache: offline model load will crash on empty RW `HF_HOME`.**
- `path:line`: `wc-opti/scripts/modal_halo_orthtriad_h200.py:205` sets `HALO_READONLY_WEIGHT_CACHE=/wc_cache/hf/hub`, but the variable is **never read anywhere** in the launcher (verified across L1-1588) — no symlink/copy into `/opti_vol/hf_home/hub`, no `HF_HUB_CACHE` fallback. With `HF_HUB_OFFLINE=1`/`TRANSFORMERS_OFFLINE=1` (L193-194) and `HF_HUB_CACHE=/opti_vol/hf_home/hub` (L198, empty RW volume), `load_model_and_tokenizer` in `ref/halo_upstream/scripts/training/grpo/offline.py:112` cannot resolve `google/gemma-4-31B-it` or `meta-models/Muse-Glimmer-30B` from the RO `/wc_cache` unless the Hopper image entrypoint (outside this snapshot) consumes the var.
- Failure trace: live stage → Lean/GPU/preflight all pass → `halo launch grpo/offline` → `from_pretrained` raises `OSError: ... not found in cache … HF_HUB_OFFLINE=1` → `ERR_RLVR_SUBPROCESS_FAILED` (modal L1218) → container billed for startup time, run aborts.
- Impact: fail-closed (no unsafe spend; watchdog caps wall-clock), but blocks the flagship/coentry stages and falsifies the receipt's full P1-2 closure.
- Minimal fix: at container start (or in `execute_live_h200_rlvr_stage` step 7), symlink/copy `HALO_READONLY_WEIGHT_CACHE` contents into `HF_HUB_CACHE`, or set `HF_HUB_CACHE` to include the RO path via `HF_HUB_CACHE` fallback logic verified against `huggingface_hub` offline resolution.

No P0 findings. No P2 findings.

## 4. Verified Clean Surfaces

- Zone-B Airlock core: `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:115-200` (token/filter regexes, confusable map incl. `\u0251`, H4 detector), `:659-690` (scan budget), `:719-1105` (hex/literal/UTF-16/stream/NUL fail-closed paths), `:1400-1412` (HMAC receipt forgery check).
- P441/P440 runtime: `orthtriad_qsi_gate.py:2255-2326` (wall-clock pacing), `:2374-2470` (`evaluate_rollout` budget cap before dispatch, live `STAGE3_PACED_HALO_LIVE`), `:1415-1513` (token bucket ≤5 ev/s, stall fail-closed).
- Container launcher: `modal_halo_orthtriad_h200.py:117-158` (STAGE_SPECS), `:493-545` (live spec), `:547-690` (dataset preflight + teacher-pack conversion + real-data gates), `:838-1260` (watched subprocess + live stage with `finally: commit_volume_fn()`), `:1381-1535` (Modal app wiring, `--confirm-live-spend` guard).
- FT launcher: `wc-spec/scripts/launch_meta_ft_orthtriad.py:143-443` (halo-root validation, output_dir confinement, watched subprocess), `:446-713` (full staging + dry-run plan).
- Dataset confinement & H4 parity: `wc-spec/scripts/stage_meta_dec9_dryrun.py:65-160,161-186`.
- Contracts/receipts: `ref/halo_upstream/cli.py:216` (`os.chdir`), `ref/tools/halo_client.py:610-740` (`probe_readonly`/`check_event` fail-closed), `docs/HALO_TRIAD_HOTFIX_R4_RECEIPT.md` and `docs/HALO_ORTHTRIAD_LAUNCH_PLAN.md` consistent with implementation (recipe names, $ caps, stage caps all match).
