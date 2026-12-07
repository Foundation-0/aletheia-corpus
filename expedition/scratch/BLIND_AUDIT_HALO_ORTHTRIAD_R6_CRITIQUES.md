# Blinded 2-Architecture Tier-P1 Non-Claude Audit Critiques: HALO `OrthTriad` Pre-Spend R6 (`2026-12-05`)

- **Audit Scope:** Pre-spend R6 delta & closure blinded 2-architecture Tier-P1 non-Claude audit (`SOP-11` / `SOP-11b` / `SOP-20` / `profiles/council-router.md`, **`H4` STRICT ZERO CLAUDE**, `0` `opencode-go`/`grok`, `0` Tier-P2 frontier burn, `$0.00` CPU-only, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/halo_triad_r6_audit/snap`, `16` staged files, `0` `.git`/`chabi/*`/`__pycache__` files in snapshot, `PYTHONDONTWRITEBYTECODE=1`, deleted post-verdict `SNAP_GONE=1`).
- **Pareto Model DB Selection (`select_pareto_model.py --task delta_audit --domain rl_ml --count 2 --json`):**
  - Slot 1: `hermes` / `deepseek/deepseek-v4.1-flash-1017` (`P1_high_pareto_workhorse`, eastern, `h4_rl_allowed=true`, `zdr_private_ok=true`; bare `deepseek-v4.1-flash-1017` returned HTTP 404 on Nous Portal in `3.0s`, canonical provider-prefixed `deepseek/deepseek-v4.1-flash-1017` completed cleanly `rc=0` in `246.3s`).
  - Slot 2: `vibe` / `mistral-large-4-0` (`P1_high_pareto_workhorse`, western, `h4_rl_allowed=true`, `zdr_private_ok=true`; completed cleanly `rc=0` in `82.2s`).
- **Audited Targets (R6 Delta vs R5 `1b47eb9f` / `933cfab0`):**
  1. `Foundation-0/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ 8d25020bc64500dbb36b47966b73f497e9164245`)
  2. `Foundation-0/wc-spec` (`feat/orthtriad-oracle-lock-38thm @ d3b9e217d9fba4c797492b6e604fed70993ede76`)
  3. `$HOME/Projects/expedition/tools/halo_client.py` (`sha256:b96d1d0055fcb444b4bf30366f81fc2b2710efaa9ec31e015a59e63e823f2b7d`)
  4. `$HOME/Projects/expedition/scratch/HALO_TRIAD_HOTFIX_R6_RECEIPT.md` (`sha256:350753ecd388b4fcac53bd146a100910eeca9db15d1e4beff940b0d7ce789f4d`)
  5. `$HOME/Projects/expedition/scratch/HALO_ORTHTRIAD_LAUNCH_PLAN.md` (`sha256:260ef44526e825fdd9972d96baa5a6d259ce5193f230d5d15280eb318c7872a9`)
  6. Upstream interface ground truth mounted read-only in snapshot: `ref/halo_private_model_source.py`, `patches/wc_opti_r5_to_r6.diff` (`861 L`), `patches/wc_spec_r5_to_r6.diff` (`714 L`), and neutral `docs/R5_OPEN_ITEMS.md`.
- **Prompt Blindness Verification:** Unified blinded prompt `PROMPT_R6.md` (`9,033 B`, `sha256:c88e82f4e87196e20bf9a719b9b787a8f816c040ee8af6678d429a123465e740`) passed `grep -inE` zero-hit scan (`CLEAN: 0 hits`) for all reviewer model names, vendor names, model tiers, and CLI harness names; `ext_worker_run.py --dry-run` confirmed `route=PASS h4=PASS` on both launchers.

---

## 1. Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, RO Snapshot)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480` (`hermes chat --query-file PROMPT_R6.md --oneshot -Q --max-turns 48 --run-budget 480 --in <snap> -m deepseek/deepseek-v4.1-flash-1017`, `chmod -R a-w` RO snapshot, `route=PASS h4=PASS`, blinded prompt `0` hits)
- **Telemetry:** `rc=0`, `elapsed=246.3s`, `homing=ORBITING p_fail=0.20 score=+0.59`, output `9,947 B` (`sha256:dabe04524d907f4263a6a8d85088445ca4de7086c09488bd7545e10d18e53100`), `POST_RUN_SNAP_PYCACHE=0`
- **Raw Verdict:** **`BLOCK_SPEND`** (`P0: 0 | P1: 2 | P2: 2`)

### Verbatim Final Report

1. Verdict: BLOCK_SPEND

2. Severity Counts: P0: 0 | P1: 2 | P2: 2

3. R5 Closure Table

  P1-1  PARTIAL  wc_opti/src/wc_opti/orthtriad_qsi_gate.py:1029-1035, :1037-1060, :1359-1360
         The 7 R5 `% stream` repros + CR variant + `(50% off)` case are closed, but the
         stream-header detector still treats `stream` inside an open literal string as a
         real header (only `in_comment` is checked, never `paren_depth > 0`). New bypass below.

  P1-2  PARTIAL  wc_opti.../launch_meta_ft_orthtriad.py:477-479, :487-488, :518-540, :679-740, :827-831
         30 s throttle, fault-time throttle update, 3-strike tolerance/reset, delta-vs-$28 vs
         cumulative-vs-$500 split, pre-launch pool check, and "never read halo.txt first" are all
         implemented and real (non-mock) tests exercise them. Two defects remain: META_API_KEY /
         meta.txt is used as a White Circle credential (below), and the final `rc is not None`
         probe failure is swallowed (below).

  P2-1  CLOSED   wc_opti/scripts/modal_halo_orthtriad_h200.py:682-708
         `is_local_model_dir` omits `model_revision` for any absolute resolved snapshot path and
         for existing relative dirs; Hub IDs still get the pinned rev.

  P2-2  CLOSED   wc_opti/scripts/modal_halo_orthtriad_h200.py:268-369, :388-423
         `..`/absolute/NUL rejected; `candidate.parent.resolve()` + resolved-target confinement
         accepts real `snapshots/<rev>/x -> ../../blobs/<hash>` (blobs_root derived at :335-339)
         and rejects `/etc/passwd`-style escapes; `refs/main` and pinned rev pass
         `_is_safe_snapshot_revision` + `is_relative_to(snaps_root)`.

  P2-3  CLOSED   wc_opti/scripts/modal_halo_orthtriad_h200.py:453-459, :539-541, :1836-1843
         Token precedence HF_TOKEN > HUGGING_FACE_HUB_TOKEN, propagated only on cold-cache online
         path; `hf_token_present` boolean-only telemetry, token absent from `weight_res`/receipt.

  P2-4  CLOSED   tools/halo_client.py:535-570, :913-934
         Missing `total_micros`, None, bool, float/str, negative, non-dict, and empty-body/204
         all raise HaloAPIError; `credit_summary` returns `spent_micros` which the launcher reads.

4. Findings

  P1-A (P1) — Zone-B PDF airlock still bypassable: `stream` inside an open literal string
  File:line: wc_opti/src/wc_opti/orthtriad_qsi_gate.py:1029-1035 (skip test), :1037-1060
  (false block), :1359-1360 (`b"\n".join` excision), :1331-1358 (body-only rescan)

  Trace: `_advance_lex_to(s_idx)` correctly leaves `paren_depth == 1`, but the guard is
      if in_comment: ... continue
  so a `stream` keyword occurring inside `(...)` is accepted as a real stream header. The
  scanner then excises from that token to the next `endstream`, and the excised slice is
  re-scanned only as a *stream body*. Because the literal string's opening `(` lies before
  `body_start`, the body no longer looks like a literal string, so octal escapes in it are
  never unescaped; the outer join leaves a shorter, benign literal `(benign \n)`.
  Minimal repro (valid ISO 32000-1 PDF; returns a cleared receipt):

      b"%PDF-1.7\n"
      b"1 0 obj << /A (benign stream\n\\342\\200\\256EVIL endstream) >> endobj\n"
      b"%%EOF\n"

  A renderer sees the literal string `benign stream\n<U+202E>EVIL endstream`; the airlock
  returns `cleared=True`. Same primitive hides `\033` (ANSI) and `\000` (NUL), since those
  are plain ASCII backslash-digits in the body and never reach `_FORBIDDEN_ASCII_CC_RE`.
  (`(\stream\n...endstream)` with the `\` immediately before `stream` also works: `\` is not
  in `_ASCII_WORD_BYTES`, and the backslash-newline becomes a line continuation.)
  This is the same class as R5 P1-1 (payload removed from the outer view by a false stream
  excision). The new unit test (`wc_opti/tests/test_orthtriad_qsi_gate.py:1184-1256`) and
  R5 controls (`verify_orthtriad_runtime.py:1431-1486`) never place `stream` inside `(...)`,
  so 103/103 and the receipt's "P1-1 CLOSED" (`docs/HALO_TRIAD_HOTFIX_R6_RECEIPT.md:20`)
  overstate the closure.

  Minimal fix (at :1029-1035): require the PDF lexical state to be neutral before treating a
  candidate as a stream, i.e. `if in_comment or paren_depth > 0:` skip the candidate
  (`pos = s_idx + 6`) without excising and without resetting `paren_depth`. Only reset
  `lex_pos/paren_depth/in_comment` after a block that began at `paren_depth == 0 and not in_comment`.
  Add the repro above as a negative control.

  P1-B (P1) — Meta credential is sent to White Circle as a Bearer token
  File:line: wc_spec/scripts/launch_meta_ft_orthtriad.py:477-479 (META first), :518-528
  (non-`wc` key forces `region="us"`), :487-488 + :529-540 (meta.txt read and passed),
  :827-831 (auto mode enabled by META_API_KEY);
  tools/halo_client.py:143-157 (no prefix validation), :394-415 (base URL), :452 (Bearer), :532 (GET /api/usage);
  test enshrining it: wc_spec/tests/test_orthtriad_oracle_lock.py:857-863

  Trace: with `META_API_KEY=*** and `WHITECIRCLE_API_KEY=*** both exported,
  `has_env_spend_key` is true, `_resolve_live_spend_probe_key_spec` returns
  `("api_key", sk-meta-..., "env:META_API_KEY")`, `_build_live_halo_credit_client` sees the
  key does not start with `wc-`/`wceu-` and forces `region="us"`, and `HaloClient` sends
  `Authorization: Bearer *** to `https://us.whitecircle.com/api/usage`. Result:
  (a) the Meta API credential is disclosed to a third-party endpoint, (b) the pre-launch
  probe 401s and `validate_and_stage_ft_meta_launch` fails with ERR_BUDGET_PROBE_FAILED,
  so a valid `WHITECIRCLE_API_KEY` is ignored and the paid run cannot start. The
  `--spend-probe-mode halo_credit_summary` fallback also reads `chabi/meta.txt` (the Meta
  key file, DEFAULT_META_KEY = `chabi/meta.txt`) at :529-531 and passes it the same way.
  The R6 test asserts META wins over WHITECIRCLE, so it locks the defect in rather than
  catching it.

  Minimal fix: the White Circle client must resolve *only* from `WHITECIRCLE_API_KEY` /
  `WHITECIRCLE_KEY_FILE` (or an explicit `--spend-probe-key-file` pointing at halo.txt).
  Remove `META_API_KEY`, `META_KEY_FILE`, and `meta_key_path` from this resolver; reject any
  key not matching `^(wc-|wceu-|wc_ag_|wceu_ag_)` before constructing `HaloClient`; keep
  META_API_KEY/meta.txt exclusively for the Meta API path.

  P2-A (P2) — Final (rc != None) probe error is swallowed, so exit spend is unverified
  File:line: wc_spec/scripts/launch_meta_ft_orthtriad.py:679-697, :705-740;
  same defect in wc_opti/scripts/modal_halo_orthtriad_h200.py:1270-1317

  Trace: a run exits rc=0 at t=10 s. The `rc is not None` branch probes once; the probe
  raises (HTTP 429/timeout). `consecutive_probe_errors` becomes 1, `probe_error_breached`
  needs 3, `delta_spend_usd_q` stays at the baseline delta (0). The function returns rc=0 with
  `probe_errors=1`, and `validate_and_stage_ft_meta_launch` reports `overall_pass=True`.
  A short run that spent over the $28 delta during its only interval is therefore reported
  successful. (For long runs the 30 s in-flight probes cover all but the final interval, so
  the exposure is bounded, hence P2.)

  Minimal fix: track whether the final-attempt probe raised; in the `rc is not None` branch,
  raise ERR_BUDGET_PROBE_FAILED if the last probe failed (or retry with a short bounded
  backoff and require one successful post-exit read before returning success).

  P2-B (P2) — Named HF secret path rejects a secret that provides only HUGGING_FACE_HUB_TOKEN
  File:line: wc_opti/scripts/modal_halo_orthtriad_h200.py:1837-1839

  Trace: `HALO_MODAL_HF_SECRET_NAME=*** where `myhf` contains only
  `HUGGING_FACE_HUB_TOKEN` (both names are advertised at :433 and :1841) ->
  `Secret.from_name(hf_secret_name, required_keys=["HF_TOKEN"])` raises at app build time,
  so `modal run` aborts before launch. Fail-closed, but the documented alias is not
  supported on this path.

  Minimal fix: drop `required_keys` for the named secret (and let
  `resolve_model_weights_and_offline_env` accept either name), or attach two secrets /
  document that the named secret must contain `HF_TOKEN`.

5. Confidence & Scope Notes

  Static, read-only review only (no execution, no writes). Files inspected:
  - docs/R5_OPEN_ITEMS.md, docs/HALO_TRIAD_HOTFIX_R6_RECEIPT.md, docs/HALO_ORTHTRIAD_LAUNCH_PLAN.md
  - patches/wc_opti_r5_to_r6.diff, patches/wc_spec_r5_to_r6.diff
  - wc_opti/src/wc_opti/orthtriad_qsi_gate.py (budget 644-742, scanner 908-1063, UTF-16/literal
    scan 1065-1173, `_scan_raw_pdf_threats` 1174-1407, inspect_bytes 1455-1557)
  - wc_spec/scripts/launch_meta_ft_orthtriad.py (1-120, 420-800, 820-1077)
  - tools/halo_client.py (1-260, 370-575, 716-727, 890-1036)
  - wc_opti/scripts/modal_halo_orthtriad_h200.py (250-554, 666-756, 1145-1216, 1219-1405,
    1490-1704, 1810-1945)
  - ref/halo_private_model_source.py (full)
  - wc_opti/tests/test_orthtriad_qsi_gate.py:1184-1269,
    wc_opti/experiments/dec05_orthtriad_qsi_runtime/verify_orthtriad_runtime.py:1425-1494,
    wc_spec/tests/test_orthtriad_oracle_lock.py:623-891

  Notes:
  - P1-1 proof is a static state-desync trace; the construct is a valid PDF and follows
    directly from `_advance_lex_to` leaving `paren_depth == 1` while the guard only checks
    `in_comment`. Recommend confirming with `inspect_bytes` before spend.
  - `_load_live_halo_client` (modal:1154) comments that `load_key_in_memory(None)` reads
    `WHITECIRCLE_API_KEY` in-memory, but that function checks `HALO_KEY_FILE`/
    `WHITECIRCLE_KEY_FILE` and `chabi/halo.txt` *before* env. Benign in the container (no
    chabi mount) but the comment is inaccurate.
  - `verify_orthtriad_runtime.py` 103/103 and the receipt's closure matrix match the code's
    own tests, but the test corpus omits the literal-string-`stream` case, so "CLOSED" is
    not supported for P1-1.

session_id: local-ed61d19f60f546e80ec1b7ee0f22756ea21ed3e773c9f07b819c29c31175b4d2

---

## 2. Panel B — `vibe` CLI (`mistral-large-4-0`, RO Snapshot)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`vibe --workdir <snap> --trust --auto-approve --output json --max-turns 48 --time-limit 360 --thinking low --enabled-tools read_file --prompt-file PROMPT_R6.md --model mistral-large-4-0`, `chmod -R a-w` RO snapshot, `route=PASS h4=PASS`, blinded prompt `0` hits)
- **Telemetry:** `rc=0`, `elapsed=82.2s`, `6` assistant turns (`21` read-only effects, `0` shell/write), `homing=ORBITING p_fail=0.23 score=+0.55`, raw log `351,579 B`, extracted text `sha256:016d8bffffc7c0874abf05b3d8139cac3a6b124aa06b07c9dca8b4e13a2f0341`, `POST_RUN_SNAP_PYCACHE=0`
- **Raw Verdict:** **`CLEAR_FOR_LIVE_SPEND`** (`P0: 0 | P1: 0 | P2: 0`)

### Verbatim Final Report

All probes complete. Here is the final audit.

1. **Verdict:** `CLEAR_FOR_LIVE_SPEND`
2. **Severity Counts:** `P0: 0 | P1: 0 | P2: 0`
3. **R5 Closure Table:**

| R5 ID | Status | Evidence |
|---|---|---|
| `P1-1` | CLOSED | `wc_opti/src/wc_opti/orthtriad_qsi_gate.py:1357-1360` (`b"\n".join(outer_chunks)` — inserted `\n` can only *terminate* a `%` comment, never extend it, and whitespace cannot merge PDF tokens); `:908-1090` `_scan_pdf_stream_blocks_linear` with `skip_pdf_comments=eff_in_pdf` (`:1240`) — `_advance_lex_to` is monotonic in `lex_pos` (strict O(N)), resets `lex_pos=block_end, paren_depth=0, in_comment=False` after each matched block (`:1057-1060`) so binary stream bodies never desync the lexer, handles `\r\n` at `target-1` boundary, `\\`/`(`/`)` escape pairing, and CRLF comments; `stream`-inside-literal and `%`-inside-hex-string false headers only cause *more* excision whose excised body is still fully scanned (fail-closed direction); `_bounded_inflate_zlib` `<2B` guard (`:778-779`) falls through to the full raw scan path; 9 new `R5_R6_P1_1_*` controls (103/103) + unit test `test_r6_p1_1_...` (`wc_opti/tests/test_orthtriad_qsi_gate.py:1184`). |
| `P1-2` | CLOSED | `wc_spec/scripts/launch_meta_ft_orthtriad.py:88-89` (30s/3-strike defaults), `:665-760` `_run_watched_subprocess` — throttle `(elapsed_s - last_probe_elapsed_s) >= probe_interval_s` with `last_probe_elapsed_s` updated on faults too (no retry storm), final poll on `rc is not None`, 3-strike → `killpg` reap via `_terminate_and_reap_process_group`, delta-vs-$28-cap (`max(0, probed-baseline) > cap`, `:703-706`) AND cumulative-vs-$500-pool both pre-launch (`:886-895`) and in-flight; key resolution `:463-560` `META_API_KEY → WHITECIRCLE_API_KEY → META_KEY_FILE → meta_key_path` (opt-in only), `HaloClient(api_key=...)` never touches `chabi/halo.txt` (`tools/halo_client.py:393-401`). Note: a Meta-endpoint key sent to White Circle `/api/usage` simply 401s → 3 strikes → fail-closed kill; no spend hazard. |
| `P2-1` | CLOSED | `modal_halo_orthtriad_h200.py:682-687,706-708` — `model_revision` emitted only when not a local dir; consistent with `ref/halo_private_model_source.py:158-160` (local dir wins via `isdir` first). |
| `P2-2` | CLOSED | `modal_halo_orthtriad_h200.py:266-417` — `_is_safe_snapshot_revision`, `_is_within_snapshot_or_hub_blobs` allowing `snapshots/<rev> -> ../../blobs/<hash>` via explicit `blobs_root` while rejecting all escapes, unified across both index files; `refs/main` traversal guarded. |
| `P2-3` | CLOSED | `modal_halo_orthtriad_h200.py:449-456,539-541,1835-1844` — `HF_TOKEN` > `HUGGING_FACE_HUB_TOKEN` precedence, named Modal secret or `from_local_environ`, boolean-only `hf_token_present` telemetry. |
| `P2-4` | CLOSED | `tools/halo_client.py:530-560` — `credit_summary` raises `HaloAPIError` on non-dict, missing/`None`/`bool`/negative/non-int `total_micros`; selftest check #9 (`:910-928`) covers 6 malformed payloads; probe wrapper additionally requires status==200 (`launch_meta_ft_orthtriad.py:446-460`). |

4. **Findings:** None.

5. **Confidence & Scope Notes:** Inspected both full diffs, `R5_OPEN_ITEMS.md`, both docs, `orthtriad_qsi_gate.py` L760-1410 (all four P1-1 helpers), `launch_meta_ft_orthtriad.py` L70-110 & L425-930 (constants, key resolution, watchdog, staging), `halo_client.py` L200-590 & L900-960, `modal_halo_orthtriad_h200.py` L265-555, 660-770, 1490-1570, 1825-1955, `ref/halo_private_model_source.py` (full), and the R6 test blocks in all three test files. Tests assert real behavior (real `subprocess.Popen` killpg reap, real temp-dir symlink layouts, mocked HTTP only at the `usage` boundary). Docs match code. No new bypass, fail-open, DoS, or credential-leak path found.
