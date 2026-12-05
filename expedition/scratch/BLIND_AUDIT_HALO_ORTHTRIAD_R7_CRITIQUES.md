# Blinded 2-Architecture Tier-P1 Non-Claude Audit Critiques: HALO `OrthTriad` Pre-Spend R7 (`2026-12-05`)

- **Audit Scope:** Pre-spend R7 final delta blinded 2-architecture Tier-P1 non-Claude audit (`SOP-11` / `SOP-11b` / `SOP-20` / `profiles/council-router.md`, **`H4` STRICT ZERO CLAUDE**, `0` `opencode-go`/`grok`, `0` Tier-P2 frontier burn, `$0.00` CPU-only, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/halo_triad_r7_audit/snap`, `14` staged files, `0` `.git`/`chabi/*`/`__pycache__` files in snapshot, `PYTHONDONTWRITEBYTECODE=1`, deleted post-verdict `SNAP_GONE=1`).
- **Pareto Model DB Selection (`select_pareto_model.py --task delta_audit --domain rl_ml --count 2 --json`):**
  - Slot 1: `hermes` / `deepseek/deepseek-v4.1-flash-1017` (`P1_high_pareto_workhorse`, eastern, `h4_rl_allowed=true`, `zdr_private_ok=true`, canonical provider-prefixed ID).
  - Slot 2: `vibe` / `mistral-large-4-0` (`P1_high_pareto_workhorse`, western, `h4_rl_allowed=true`, `zdr_private_ok=true`).
- **Audited Targets (R7 Delta vs R6 `8d25020b` / `d3b9e217`):**
  1. `Foundation-0/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ b584848eadc6ea3a02f64f797787c8ecf9f68253`, `7` files `+448/-39`)
  2. `Foundation-0/wc-spec` (`feat/orthtriad-oracle-lock-38thm @ 9d4545ec73c72c1c857d6196fffc82a9e7ecf6a7`, `2` files `+356/-103`)
  3. `$HOME/Projects/expedition/tools/halo_client.py` (`sha256:ac91efbaa34d0b8b7dbe8f6ba165643ddaece87afcb0dfd94d9da6484f94bf37`)
  4. `$HOME/Projects/expedition/scratch/HALO_TRIAD_HOTFIX_R7_RECEIPT.md` (`sha256:1b7c542d86016c40df53fb5194e8f5c472dbdf8e09d040ce512db30990dc18d2`)
  5. Neutral blinded docs & diffs staged in snapshot: `patches/wc_opti_r6_to_r7.diff` (`670 L`), `patches/wc_spec_r6_to_r7.diff` (`593 L`), `docs/R6_OPEN_ITEMS.md`, `docs/R7_CLAIMED_FIXES.md`.
- **Prompt Blindness Verification:**
  - `PROMPT_R7_A.md` (`6347 B`, `sha256:45baa85c6c97fd2d37c2e5cb398930227ce27d7ced387eff52db125c18c97f8d`) and `PROMPT_R7_B.md` (`6367 B`, `sha256:f5dd6560b3a9fbb02614bd48f0e2b7a7305be2fc0a0c7255f97ae0152e7ac08a`) plus `docs/R6_OPEN_ITEMS.md` and `docs/R7_CLAIMED_FIXES.md` passed strict `grep -inE` zero-hit scan (`BLINDNESS_SCAN=CLEAN (0 hits)`); `ext_worker_run.py --dry-run` confirmed `route=PASS h4=PASS` on both launchers.

---

## 1. Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, RO Snapshot)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480` (`chmod -R a-w` RO snapshot, `PYTHONDONTWRITEBYTECODE=1`, `route=PASS h4=PASS`, blinded prompt `0` hits)
- **Telemetry:** `elapsed=307.5s`, `homing=ORBITING p_fail=0.20 score=+0.60`, raw log `28,227 B` (`sha256:954eefad21d0819d1341e4031da91177606ca94af5c6056c5624e2d9b08fcfe3`), `session_id=local-f1734608732bce9b38310119f245a7de1a29828701dc8cfdc322e14d0f775d4d`, `POST_RUN_SNAP_PYCACHE=0` *(completed full audit and live snapshot probes cleanly and printed complete 4-section verdict; CLI exited `rc=1` post-output)*
- **Raw Verdict:** **`CLEAR_FOR_LIVE_SPEND`** (`P0: 0 | P1: 0 | P2: 6`)

### Verbatim Final Report

1. Verdict: CLEAR_FOR_LIVE_SPEND

2. Severity Counts: P0: 0 | P1: 0 | P2: 6

3. R6 Closure Table:

P1-1 CLOSED — wc_opti/src/wc_opti/orthtriad_qsi_gate.py:1036-1039 (`if paren_depth > 0:` skip before `consume_stream`), lexer 927-984, excision 1254-1256/1363-1367. Proof: `_advance_lex_to` tracks `%`-comments, `(...)` depth, `\`-escapes (`\\`, `\(`, `\)`, `\\)`, `\r`/`\r\n`) and only `ok_zlib` bodies are removed from `outer_raw`; anything else stays in `raw` and is re-scanned (1392-1412). Executed all 8 R6 repros + benign `(check the stream\nof consciousness)`: 8/8 `BLOCKED`, benign `CLEARED`; 114/114 verify controls `all_caught=True`; my extra variants (CRLF/CR-only, nested parens, `%` in paren, `( ` in comment, unclosed `(` before real stream, `endstream` in literal + later payload, mixed zlib+plain, `#XX` NUL, NFKC fullwidth solidus, combining marks, hex/raw UTF-16 BOM) all `BLOCKED`.

P1-2 CLOSED — tools/halo_client.py:136-139 enforced at 164 (`_parse_key_text`), 249 (`load_key_in_memory`), 411 (`__init__`), 462 (`_headers`); wc_spec/scripts/launch_meta_ft_orthtriad.py:467-493 (only `WHITECIRCLE_API_KEY|HALO_API_KEY|WHITECIRCLE_KEY_FILE|HALO_KEY_FILE`), 517-520 (LLM| + non-WC-prefix rejection), 841-859 (`has_env_spend_key`/mode). Proof: no `META_API_KEY`/`META_KEY_FILE`/`meta.txt` read (grep: only `check_secret_metadata_only(key_path)` lstat at 835); META-only ⇒ `wall_clock_only`/`none`; forced `halo_credit_summary` with META-only ⇒ `ERR_BUDGET_PROBE_FAILED`; both set ⇒ `env:WHITECIRCLE_API_KEY`, `region="us"`, 0 `LLM|` in `Authorization`. Residual prefix-normalisation gap logged as P2 below.

P2-1 CLOSED — launcher 678-707/720-725, modal 1303-1334/1348-1352. Proof (executed): persistent post-exit probe fail ⇒ `ERR_HALO_CREDIT_PROBE_FAILED` after exactly 3 calls; single blip ⇒ rc=0 with exact delta (`1_500_000`); launcher post-exit fail ⇒ `ERR_BUDGET_PROBE_FAILED` after 1 pre + 3 retries. `attempts=max(1,max-consecutive)` guarantees `consecutive` reaches `max`, so `final_*_probe_failed` and `*_breached` always agree.

P2-2 CLOSED — modal_halo_orthtriad_h200.py:1901 `Secret.from_name(hf_secret_name)` (no `required_keys`); alias path 1903-1905 exports only present keys, and 469-474 accepts either `HF_TOKEN` or `HUGGING_FACE_HUB_TOKEN`.

P2-3 CLOSED — launcher 637-652, 827-834 (`probe_interval_s`,`poll_interval_s`); modal 1261-1276, 1430-1442 (`credit_poll_interval_s`,`watchdog_poll_s`). Proof (executed): `inf/nan/0.0/-1.0/True/"30"` all ⇒ `ERR_INVALID_WATCHDOG_CONFIG` on both launchers; `rem_timeout_s` gap logged as P2.

P2-4 CLOSED — modal 336-352 (`blobs` symlink + `is_relative_to`), 394-402 (`repo_dir`/`snapshots` symlink + containment), 404-414/429-438 (`cand.resolve().is_relative_to(snaps_root)`). Proof (executed): symlinked `blobs`, symlinked `snapshots`, symlinked `<rev>` all ⇒ `(None, [])`; legitimate snapshot resolves. Direct-call leniency noted as P2.

P2-5 CLOSED — modal 1161-1176 passes `api_key=*** key_source="env:WHITECIRCLE_API_KEY"` with no `key_file`, so `load_key_in_memory` (410) is never reached and `HALO_KEY_FILE`/`chabi/halo.txt` cannot load; `require_ok(bool(api_key), ERR_MISSING_REMOTE_HALO_KEY)` at 1163.

4. Findings:

P2 — `_assert_not_meta_key` bypassable by a prefix that `.strip()` does not remove. tools/halo_client.py:136-139.
Trace: `HaloClient(api_key=*** \ufeffLLM|secret", region="us")` → `_parse_key_text` (153 `lstrip("\ufeff")` is a no-op because the first char is a space; 155 `line.strip()` leaves `"\ufeffLLM|secret"`) → 164 miss → 411 miss → `_headers` 462 miss → `Authorization: Bearer \ufeff...et`. Verified: `ws_then_bom`, `eq_bom_form`, `quoted_eq_bom`, `nul_prefix` all ACCEPTED with the secret in the header (0 HTTP in the probe because `urlopen` was stubbed). Not reachable from either audited launcher (both `.strip()` first, and the second `_parse_key_text` inside `HaloClient` lstrips a now-leading BOM), so defense-in-depth only, not a live cross-domain leak.
Impact: the "LLM| ⇒ fail-closed, 0 HTTP" contract can be defeated by exotic leading bytes if any future caller passes an unstripped value.
Fix: normalise before testing, e.g. `if re.match(r"^[\s\u200b\ufeff\x00]*LLM\|", api_key, re.I):` and likewise `^[\s\u200b\ufeff\x00]*` in the launcher's 517/519 prefix checks.

P2 — loose `spent_micros` coercion. wc_spec/scripts/launch_meta_ft_orthtriad.py:457 and wc_opti/scripts/modal_halo_orthtriad_h200.py:1312, 1524.
Trace: `int(summary["spent_micros"])` accepts `True → 1`, `"999999999" → 999999999`, floats truncated. Verified: bool payload ⇒ rc=0, `latest_spent_micros=1`, `delta=1` (silently under-reports); str payload was coerced and did trip the pool cap.
Impact: a malformed/corrupt `/api/usage` payload could under-report spend and weaken the delta cap. Bounded: the real `HaloClient.credit_summary` already enforces `isinstance(int) and not bool and >= 0` (halo_client.py:562), so the live path cannot produce these types.
Fix: mirror the strict check (`isinstance(v,int) and not isinstance(v,bool) and v>=0`) instead of `int(...)`.

P2 — `_is_complete_model_snapshot_dir` accepts a symlinked snapshot/`snapshots` directory when called directly. modal_halo_orthtriad_h200.py:328-352.
Trace: `snap_root = snap_dir.resolve()` makes containment tautological for the resolved target; verified `_is_complete_model_snapshot_dir(symlinked_rev)` and `(symlinked_snapshots/rev)` both return `(True, [...])`. All hub call sites are pre-guarded (394, 409, 432), so no hub escape; residual applies only to the explicit-local-dir branch (480) and future direct callers.
Fix: reject `snap_dir.is_symlink()` and `snap_dir.parent.is_symlink()` inside the function itself.

P2 — `rem_timeout_s` is not validated in `_run_watched_rlvr_subprocess`. modal_halo_orthtriad_h200.py:1242, 1340.
Trace: `timeout_breached = elapsed_sub_s >= float(rem_timeout_s)`; `nan`/`inf` would disable the timeout. Only caller computes it as an int ≥1 (1648-1651) from `int(spec["timeout_s"])`, so not currently reachable. Fix: add the same `isinstance/isfinite/>0` guard used for the intervals.

P2 — verifier hardcodes `"pass": True` independent of the controls. wc_opti/experiments/dec05_orthtriad_qsi_runtime/verify_orthtriad_runtime.py:1569.
Trace: `run_all` (1586) computes `all_pass` from `bool(r5["pass"])`, which is the literal `True`; only `all_caught` reflects reality (correct today: 114/114 verified). A future control that regresses to `caught=False` without a wrong-code raise would not fail `overall_pass`. The unittest at tests/test_orthtriad_qsi_gate.py:47 does assert `all_caught`, so this is redundancy-only. Fix: `"pass": all(c["caught"] for c in controls)`.

P2 — lexer state desynchronisation across a skipped stream token, plus double budget charging. orthtriad_qsi_gate.py:1031-1039, 1485.
Trace: the comment branch (1031-1035) resets `in_comment` but not `paren_depth`, and the paren branch (1036-1039) resets neither; a `%`-comment that contains `(` and straddles a `stream` keyword leaves later text lexed with a stale `in_comment=False`, so a following real stream can be skipped instead of excised. No bypass: skipped bytes remain in `outer_raw` and are still text-scanned for active tokens/NUL/BOM/hidden Unicode (1392-1412), and every `ok_zlib` body triggers `ERR_ZONE_B_UNINSPECTED_PDF_STREAM` in-PDF (1384-1388). Secondary: for non-ASCII `outer_raw` the top-level `_scan_text_hidden_unicode` re-enters `_scan_raw_pdf_threats` (1485), re-charging `consume_stream()` and risking a spurious `ERR_ZONE_B_PDF_STREAM_BOMB` on a PDF with 9-16 streams (fail-closed false positive, not a bypass). Fix: preserve/restore `in_comment` and `paren_depth` at the skip sites, or pass a `_budget_already_counted` flag for the re-entrant scan.

No P0/P1 defects found. Live paid compute may proceed subject to the six hardening residuals above.

---

## 2. Panel B — `vibe` CLI (`mistral-large-4-0`, RO Snapshot)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--enabled-tools read_file`, `chmod -R a-w` RO snapshot, `PYTHONDONTWRITEBYTECODE=1`, `route=PASS h4=PASS`, blinded prompt `0` hits)
- **Telemetry:** `rc=0`, `elapsed=280.3s`, `7` assistant turns, `21/21` RO `file_system.read_file` effects (`0` shell/write), `homing=ORBITING p_fail=0.22 score=+0.55`, raw log `283,448 B` (`sha256:00d3722e9ff3a0623895e023350b65ba68e240fb13704db23607fe6ed67227dc`), `POST_RUN_SNAP_PYCACHE=0`
- **Raw Verdict:** **`CLEAR_FOR_LIVE_SPEND`** (`P0: 0 | P1: 0 | P2: 0`)

### Verbatim Final Report

All targeted code paths verified line-by-line against the claimed fixes. The scanner's `paren_depth > 0` guard, the compressed-only `outer_raw` excision with `if not outer_chunks: outer_raw = raw` fallback, `_assert_not_meta_key` in all four `HaloClient` entry points, White-Circle-only key resolution in the launcher, bounded post-exit retries with fail-closed flags, finite-interval validation, symlink/containment checks on all snapshot path components, explicit in-memory key passing, and the `required_keys` removal are all present and correct in the actual snapshot code.

1. `Verdict:` CLEAR_FOR_LIVE_SPEND
2. `Severity Counts:` P0: 0 | P1: 0 | P2: 0
3. `R6 Closure Table:`
   - `P1-1`: CLOSED — `wc_opti/src/wc_opti/orthtriad_qsi_gate.py:1036-1039` skips `stream` when `paren_depth > 0` (escaped `\`/`(`/`)` handled at 961-985); `outer_raw` excises only zlib blocks and falls back to full `raw` when no compressed blocks (1363-1367); all 8 R6 repros + escaped-paren/early-endstream variants blocked via literal-string unescape scan (`_scan_pdf_utf16_boms`, 1108-1152); benign `(check the stream\nof consciousness)` clears (no blocks, ASCII literal).
   - `P1-2`: CLOSED — `tools/halo_client.py:141-144` (`_assert_not_meta_key`, case-insensitive `LLM|`) enforced in `_parse_key_text` (170), `load_key_in_memory` (247), `__init__` (410), `_headers` (465) with selftest check #10 (948-993); `wc_spec/scripts/launch_meta_ft_orthtriad.py:466-540` resolves only `WHITECIRCLE_API_KEY`/`HALO_API_KEY`/`WHITECIRCLE_KEY_FILE`/`HALO_KEY_FILE`, rejects `LLM|` and non-WC prefixes fail-closed before any HTTP; `has_env_spend_key` (837-842) excludes all Meta vars.
   - `P2-1`: CLOSED — bounded post-exit retries + `final_probe_failed`/`final_credit_probe_failed` fail-closed at `launch_meta_ft_orthtriad.py:684-724` and `modal_halo_orthtriad_h200.py:1302-1352`; cap-breach checked before probe-failure at exit; `spent_micros` bool/negative rejected in `credit_summary` (`halo_client.py:553-560`).
   - `P2-2`: CLOSED — `modal_halo_orthtriad_h200.py:1899` `Secret.from_name(hf_secret_name)` with no `required_keys`; local env alias path (1901-1904) intact.
   - `P2-3`: CLOSED — `math.isfinite` + non-bool + `> 0.0` enforced on `probe_interval_s`/`poll_interval_s` (`launch_meta_ft_orthtriad.py:636-654`, `828-835`) and `credit_poll_interval_s`/`watchdog_poll_s` (`modal_halo_orthtriad_h200.py:1261-1276`, `1432-1447`).
   - `P2-4`: CLOSED — `modal_halo_orthtriad_h200.py:336-352` rejects symlinked `snapshots`/`blobs` with `is_relative_to` containment; `391-403` rejects symlinked `repo_dir`/`snaps_dir` and asserts `snaps_root.is_relative_to(hub_resolved)`; per-file confinement via `_is_within_snapshot_or_hub_blobs` (278-296) and shard `..`/absolute rejection (315-323).
   - `P2-5`: CLOSED — `_load_live_halo_client` (`modal_halo_orthtriad_h200.py:1160-1173`) passes `api_key=api_key, key_source="env:WHITECIRCLE_API_KEY"` explicitly; no disk fallback.
4. `Findings:` None
