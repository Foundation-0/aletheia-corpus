# Pre-Spend Blinded 2-Arch Tier-P1 Non-Claude Audit R5 (`SOP-11` / `SOP-11b` / `SOP-20`): HALO `OrthTriad` + Meta Dec-9 Launch (`wc-opti` + `wc-spec`)

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-halo-triad-r5` (`#6560`) per `SOP-11` / `SOP-11b` / `SOP-20` / `profiles/council-router.md` (**`H4` STRICT ZERO CLAUDE**, `0` `opencode-go`/`grok`, Tier-P1 Pareto panel — `0` heavy Tier-P2 frontier burn, `$0.00` CPU-only local verification, `0` `chabi/*` secrets read/copied/printed, `wc-showcase#1` untouched, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/halo_triad_r5_audit/` deleted post-verdict `SNAP_GONE=1`).
- **Final Pre-Spend Verdict:** **`BLOCK_SPEND`** — **`P0: 0 | P1: 2 | P2: 4`** *(Both completed Tier-P1 non-Claude cross-family external auditors — `commandcode` `zai-org/glm-5.3` [`0|0|1`] and `vibe` `mistral-large-4-0` [`0|0|0`] — confirmed all `5/5` R4 `P1`s and `6/6` R4 `P2`s genuinely closed and returned `CLEAR_FOR_LIVE_SPEND`; however, independent Council red-team cross-checking live-reproduced **two concrete `P1` defects** — a `7/7` `cleared=True` valid ISO 32000-1 PDF comment-splice Airlock bypass and a `4 Hz` unthrottled 1-strike-kill watchdog bug in the newly wired R5 `wc-spec` credit probe — blocking live spend until a tiny ~15-line R6 hotfix closes both.)*
  - **Bottom Line:** **ALL `5/5` R4 `P1`s AND ALL `6/6` R4 `P2`s ARE GENUINELY CLOSED** with **100% green deterministic, Lean `4.36.0`, CLI, and hygiene verification** (`38/38 []` Lean `4.36.0` + `4/4` `leanchecker --fresh RC=0`, `10/10` bare `/usr/bin/python3` `3x -I` bit-exact matching R5 receipt & disk JSONs, `19/19` + `9/9` bare unittest, `24/24` + `9/9` venv pytest, `6/6` real `halo.cli --dry_run RC=0`, Modal `1.7.0` SDK offline import PASS, `halo_client` selftest/check-perms PASS, `firewall_bench --offline --smoke-stratified` PASS, `aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors` `13/13 PASS`, clean git status across `wc-opti`/`wc-spec`/`wc-showcase`, `PYCACHE=0`, `.lake=0`, `WEIGHTS=0`, `8/8` R4 `P1-2` uncompressed stream payloads BLOCKED, `7/7` R4 `P1-3` non-UTF-8 hex payloads BLOCKED, `112 KB` stream flood `0.194 ms` / `9.8 MB` `15.29 ms`). **HOWEVER, two live-reproduced `P1` defects remain before `CLEAR_FOR_LIVE_SPEND`:**
    1. **`P1-1` (Council Live Repro — `7/7` `cleared=True` Bypasses on a 100% Valid ISO 32000-1 PDF):** `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:818-830,1170-1172,1282-1283` strips matched `stream...endstream` blocks into `outer_raw` via `b"".join(outer_chunks)` **without inserting a `\n` separator**, while `_scan_pdf_stream_blocks_linear` matches `stream\n` inside a valid `% stream\n` PDF comment (ISO 32000-1 §7.2.3). Splicing `raw[:blk_start]` (`... % `) directly to `raw[blk_end:]` (` 3 0 obj << /Title (PAYLOAD) >> endobj`) merges `% ` onto the post-`endstream` line, causing `_extract_and_unescape_pdf_literal_strings`'s `%`-comment skipper (`:818-830`) to silently drop the entire object! Live-reproduced **`7/7` `cleared=True`** (`139–155 B` valid ISO 32000-1 PDF): `(\342\200\256EVIL)` (`U+202E` RLO), `(\033[31mFAKE_OK)` (ANSI ESC), `(\376\377\040\056\000a\000b)` (UTF-16BE BOM+RLO), `(SAFE\000EVIL)` (NUL), `(\057JavaScript)` (octal `/JavaScript` active payload), `(\255HIDDEN)` (`U+00AD` soft hyphen), and `(\377\342\200\256EVIL)` (non-UTF-8+RLO).
    2. **`P1-2` (Council Live Simulation — Newly Wired R5 `wc-spec` Watchdog Hammers `credit_summary` at Unthrottled `4 Hz` + 1-Strike Instant Kill + `$500`-Pool / `$28`-Cap Conflation):** `wc-spec/scripts/launch_meta_ft_orthtriad.py:87,461-482,553,570-595,614-618,634,711-732` calls `budget_spend_probe_fn()` (`HaloClient.credit_summary()` -> live HTTPS `GET /api/usage`) on **every `0.25s` poll tick** with ZERO throttle interval (live 60s simulation: **`241` calls = `4.0 Hz`**, scaling to **`43,201` requests** over a 3h run) AND kills the live paid fine-tuning job on the **first** HTTP 429 or transient network error (`DEFAULT_MAX_CONSECUTIVE_PROBE_ERRORS = 1`), burning sunk compute with no checkpoint. Additionally, raw 30-day cumulative White Circle `$500` pool `total_micros` is compared directly against the `$28.00` Meta IC cap without baseline delta subtraction (`probed - pre_spend`), and `HaloClient(key_file=None)` reads `chabi/halo.txt` first on host instead of strictly using `env_map["WHITECIRCLE_API_KEY"]`.
- **Audited Targets (R5 Delta vs R4 `34d6fc57` / `50d73e81`):**
  1. **`Foundation-0/wc-opti`** (`isPrivate=true`, untouched, clean `git status`, `PYCACHE=0`, `.lake=0`, `WEIGHTS=0`): branch `feat/orthtriad-qsi-gate-p441` @ `1b47eb9f350eb9c13412f139bf7a8f44a5aaf0a0` (`7` files changed, `+1022/-184`)
  2. **`Foundation-0/wc-spec`** (`isPrivate=true`, untouched, clean `git status`, `PYCACHE=0`, `.lake=0`, `WEIGHTS=0`): branch `feat/orthtriad-oracle-lock-38thm` @ `933cfab0bcf999ff89f13d6fedbe87600c27bd2c` (`2` files changed, `+517/-79`)
  3. **`Foundation-0/wc-showcase`** (`main @ c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f`, untouched, clean `git status`)
  4. **R5 Hotfix Receipt:** `$HOME/Projects/expedition/scratch/HALO_TRIAD_HOTFIX_R5_RECEIPT.md` (`sha256:6da9855e5b086548e7dc165c60d27ae085a4fea0ea00c68a72bab3330d3d3f2e`)
  5. **Launch Plan:** `$HOME/Projects/expedition/scratch/HALO_ORTHTRIAD_LAUNCH_PLAN.md` (`sha256:8f0a5dd8ad489f7c049b20f406eac49fbd844b3c2042993af556adf20068a406`)

---

## 1. External Cross-Family Tier-P1 Auditor Panel (`H4` Zero-Claude Enforced)

| Reviewer CLI | Model | Isolation & Flags | Runtime / Calls | Raw Verdict | Cross-Checked Disposition |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `commandcode` **(Panel A, Retry)** | `zai-org/glm-5.3` | `ext_worker_run.py --cli commandcode --model zai-org/glm-5.3 --timeout 480` (`chmod -R a-w` RO snapshot, `route=PASS h4=PASS`, blinded prompt `0` hits; Attempt 1 `deepseek/deepseek-v4.1-flash` hit `rc=124` at `540.0s` `homing=CONVERGING p_fail=0.14` after `31` RO calls while analyzing outer-region stream excision) | `330.4s`, `rc=0`, `16` turns (`38` RO tool calls: `29 read_file`, `4 read_directory`, `3 grep`, `2 glob`, `0` write/bash) | **`CLEAR_FOR_LIVE_SPEND`** (`0\|0\|1`) | Verified `5/5` R4 `P1`s and `6/6` R4 `P2`s closed; surfaced conditional `P2-7` (local dir × `model_revision` for Muse-Glimmer), which Council independently verified safe in upstream `halo-private/halo/model_loading/parallel/model_source.py:133-134,186-187` (`P2-1` below) + informational `halo_client.py:536` (`P2-4`). |
| `vibe` **(Panel B)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--enabled-tools read_file`, `route=PASS h4=PASS`, blinded prompt `0` hits) | `73.3s`, `rc=0`, `7` assistant turns (`18` `file_system.read_file` + `1` policy-denied `bash`, `0` shell/write) | **`CLEAR_FOR_LIVE_SPEND`** (`0\|0\|0`) | Independently verified `5/5` R4 `P1`s and `6/6` R4 `P2`s closed across patches, full sources, upstream refs, and tests. |
| Council Cross-Check | Host deterministic, real `halo.cli --dry_run`, Lean `4.36.0` replay, upstream `model_source.py` check & live red-team harness | Locked RO snapshot (`chmod -R a-w`, `24` files, `0` `.git`/`chabi/*`/`__pycache__`), live Lean `4.36.0` `--check`, `10/10` bare `3x -I`, `19/19` + `9/9` unittest, `24/24` + `9/9` pytest, `6/6` `halo.cli --dry_run`, Modal `1.7.0` import, `audit-check` `13/13 PASS`, live exploit & watchdog sims | Local CPU `$0.00` | **`BLOCK_SPEND`** (`0\|2\|4`) | Confirmed `5/5` R4 `P1`s & `6/6` R4 `P2`s closed, verified `8/8` R4 `P1-2` + `7/7` R4 `P1-3` + `9/9` novel probes blocked and `112 KB -> 0.194 ms` / `9.8 MB -> 15.29 ms` linear scan, verified `glm-5.3` `P2-7` safe in real `halo-private` `model_source.py`; **discovered & live-reproduced `P1-1` (`7/7` valid ISO 32000-1 PDF `% stream` comment-splice Airlock bypass) and `P1-2` (`4 Hz` unthrottled 1-strike-kill `wc-spec` credit probe + pool/cap conflation)**. |

Full blinded external critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_ORTHTRIAD_R5_CRITIQUES.md` (`aletheia audit-check PASS`).

---

## 2. Independent Deterministic Verification Matrix (`$0.00` CPU / Lean `4.36.0`)

| Target | Check | Result / Verified Digest |
| :--- | :--- | :--- |
| **`wc-spec`** | `experiments/dec05_orthtriad_oracle_lock/SHA256SUMS` (`sha256sum -c`) | **PASS** (`10/10 OK`) |
| **`wc-spec`** | Live Lean `4.36.0` `verify_orthtriad_oracle_lock.py --check` (isolated `lake build` + `4/4` `leanchecker --fresh RC=0` + `38/38 []` + `30/30` R5, `.lake=0` in repo) | **Bit-exact** `0d7edb078785e681a2410e72abd41c3988ecbd3e40cca3334bb193cc21a17f14` == disk `STAGE1_VERDICT.json` (`match=1`) |
| **`wc-spec`** | `verify_orthtriad_oracle_lock.py --static-only` (`3x -I`: `-I -B`, `-I -O -B`, `-I -B -W error`) | **Bit-exact** `6f47b831ca235e36d10f836d7f19a1530fa1a71f43367fe517c2f2538c3c0c0d` |
| **`wc-spec`** | `scripts/stage_meta_dec9_dryrun.py --dry-run` (`3x -I`) | **Bit-exact** `801333571a8a5c0c618f06df3631ac96eaf46dcd4389f4d56b022ffddfa52c4c` == disk `STAGE_DRYRUN_META_DEC9.json` |
| **`wc-spec`** | `scripts/launch_meta_ft_orthtriad.py --dry-run` (`3x -I` across `3/3` YAMLs) + live `halo.cli --dry_run` | **Bit-exact:** SFT `98d6c5eedd22b57f...`, DPO `03b13cb5f5b83876...`, Offline-GRPO `e51ab30370ff3643...`; real `halo.cli --dry_run` **`3/3 RC=0`** (`yaml.safe_load OK`) |
| **`wc-spec`** | Bare `/usr/bin/python3 -I -B` unittest & venv `pytest -p no:cacheprovider` | **PASS** (`9/9 OK` in `2.95s`, `9/9 passed` pytest in `10.38s`) |
| **`wc-opti`** | `experiments/dec05_orthtriad_qsi_runtime/SHA256SUMS` (`sha256sum -c`) | **PASS** (`3/3 OK`) |
| **`wc-opti`** | Pure-stdlib isolation (`/usr/bin/python3 -I -B` importing `wc_opti`, `wc_opti.orthtriad_qsi_gate`) | **PASS** (`torch_loaded=False`, `numpy_loaded=False`) |
| **`wc-opti`** | `verify_orthtriad_runtime.py` (`3x -I` on bare `/usr/bin/python3`) | **Bit-exact** `de5ec7eb4f00691f89dac882a7af3c66812c81fa08fc5a946c3479cdd2c0e943` == disk `STAGE1_VERDICT.json` (`9/9` suites, `94/94` R5) |
| **`wc-opti`** | `scripts/stage_halo_dec13_dryrun.py --dry-run` (`3x -I`) | **Bit-exact** `fdc3080dbaca190490e21c5ff8fa0cef355a6e2e6cbfefdb8658116103288740` == disk `STAGE_DRYRUN_HALO_DEC13.json` |
| **`wc-opti`** | `scripts/modal_halo_orthtriad_h200.py --dry-run` (`3x -I` across `3/3` stages) + live `halo.cli --dry_run` | **Bit-exact:** `smoke-1h` `8ccd128f0db12589...`, `flagship1-8h` `74bb699ad696a5b9...`, `coentry2-3h` `bb517550ddb348e3...`; real `halo.cli --dry_run` **`3/3 RC=0`** (incl. local snapshot override) |
| **`wc-opti`** | Modal `1.7.0` offline SDK import (`$HOME/.local/bin/modal` Python, `$0`) | **PASS** (`App('halo-orthtriad-qsi-h200')`, `3/3` remote fns, `has_listdir=True`, `HF_HOME`/`TRITON_CACHE_DIR`/`TORCH_HOME`/`CUDA_CACHE_PATH` on `/opti_vol`, `HALO_READONLY_WEIGHT_CACHE=/wc_cache/hf/hub`) |
| **`wc-opti`** | Bare unittest (`19/19`) & venv pytest (`24/24`: `19` `test_orthtriad_qsi_gate` + `5` `test_opti_synth_v2`) | **PASS** (`19/19 OK` in `6.02s`, `24/24 passed` in `11.53s`) |
| **Airlock Red-Team** | Live replay of R4 `P1-2` (`8/8`), R4 `P1-3` (`7/7`), novel UTF-16/stream (`9/9`), clean PDF (`1/1`), R4 `P1-4` linear bench (`5/5`), plus new R5 `% stream` splice (`7/7`) | R4 `P1-2` **`8/8 BLOCKED`**, R4 `P1-3` **`7/7 BLOCKED`**, novel **`9/9 BLOCKED`**, clean PDF **`CLEARED`**, `112 KB` flood **`0.194 ms`**, `9.8 MB` flood **`15.292 ms`**, **NEW R5 `% stream` splice: `7/7 BYPASSED` (`-> P1-1`)** |
| **Offline Tools & Hygiene** | `halo_client.py selftest` (`8/8`), `halo_client.py check-perms` (`0o600`), `wc-spec` `firewall_bench.py --offline --smoke-stratified --max-budget-usd 28.0`, `aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors` (`13/13` targets incl. `--lean-audit`), `git status`, `stat` on `chabi/*` | **PASS** (`0` leaks/asserts/CRLF/pycache/`.lake`, `WEIGHTS=0`, `0` dirty files across `wc-opti`/`wc-spec`/`wc-showcase`; `chabi/` `0755`, `meta.txt` `0600` `52 B`, `halo.txt` `0600` `39 B`, `0` reads) |

---

## 3. R4 -> R5 Closure Matrix (`5/5` R4 P1 Closed | `6/6` R4 P2 Closed; `2` New P1s Found)

| R4 ID | Status | Evidence & Regression Notes |
| :--- | :---: | :--- |
| **`P1-1`** | **CLOSED** | `modal_halo_orthtriad_h200.py:262-461,586-596,1416-1457,1870-1882` actively resolves local RO/RW snapshots (strict offline mode + local snapshot path, verified compatible with upstream `halo-private/halo/model_loading/parallel/model_source.py:133-134,186-187`) vs cold-cache RW Hub download (`HF_HUB_OFFLINE=0` after RW writability check) vs `HALO_REQUIRE_LOCAL_WEIGHTS=1` fail-closed + pre-GPU `scale_cache_vol.listdir("/hf/hub")`. |
| **`P1-2`** | **CLOSED** | `orthtriad_qsi_gate.py:1262-1281,1308-1311` propagates `_in_pdf=eff_in_pdf` into uncompressed PDF streams; all `8/8` R4 uncompressed-stream payloads live-verified **BLOCKED**, clean uncompressed PDF **CLEARED**. |
| **`P1-3`** | **CLOSED** | `orthtriad_qsi_gate.py:997-1038` removes `except UnicodeDecodeError: hex_utf8 = None` fail-open; all `7/7` R4 non-UTF-8 hex payloads + odd-length/embedded-BOM/UTF-16 `/JavaScript` live-verified **BLOCKED**. |
| **`P1-4`** | **CLOSED** | `orthtriad_qsi_gate.py:906-986` replaces regex backtracking with strict linear $O(N)$ memoized two-pointer `bytes.find` scanner charging `budget.consume_stream()` on every header (`112 KB` flood **`0.194 ms`**, `9.8 MB` flood **`15.292 ms`**, `100 KB` `endstreamX` **`3.043 ms`**). *(Note: stream excision without `\n` in `:1170-1172,1282-1283` interacts with `:818-830` -> new `P1-1` below.)* |
| **`P1-5`** | **CLOSED** | `launch_meta_ft_orthtriad.py:484-637` wraps entire post-`Popen` lifecycle in `try ... finally: _terminate_and_reap_process_group(proc)` with `start_new_session=True` & guarded pre-launch/in-flight probe calls; real-OS child+grandchild reap proven in `test_orthtriad_oracle_lock.py:422-522`. |
| **`P2-1`** | **CLOSED (with new R5 `P1-2`)** | `launch_meta_ft_orthtriad.py:439-482,674-690,929-935` wires `HaloClient.credit_summary` and `--spend-probe-mode` with honest telemetry, **but** live loop calls it unthrottled at `4 Hz` with 1-strike kill & pool/cap conflation -> `P1-2` below. |
| **`P2-2`** | **CLOSED** | `modal_halo_orthtriad_h200.py:96,1136-1236` tracks consecutive `credit_summary` errors (`DEFAULT_MAX_CONSECUTIVE_CREDIT_POLL_ERRORS = 3`), resets on valid `200`, and fail-closed terminates/reaps with `ERR_HALO_CREDIT_PROBE_FAILED`. |
| **`P2-3`** | **CLOSED** | Both watchdogs (`modal:1060-1115,1157`, `launch_meta:484-539,564`) enforce `start_new_session=True` and `os.getpgid`/`os.killpg` `SIGTERM -> wait -> SIGKILL -> wait` process-group teardown; grandchild termination proven in both repos. |
| **`P2-4`** | **CLOSED** | `modal_halo_orthtriad_h200.py:101-116,220-222,1400-1411` adds `TRANSFORMERS_CACHE`, `TORCH_HOME`, `CUDA_CACHE_PATH` to `WRITABLE_CACHE_ENV_KEYS`, routes them to RW `/opti_vol`, and asserts RO-mount isolation. |
| **`P2-5`** | **CLOSED** | `launch_meta_ft_orthtriad.py:156-295` adds quote-aware `_split_yaml_inline_comment`/`_unquote_yaml_scalar`/`_format_yaml_path_scalar` and post-rewrite `ERR_STAGED_YAML_RELATIVE_OUTPUT_DIR` canonical absoluteness check. |
| **`P2-6`** | **CLOSED** | `HALO_ORTHTRIAD_LAUNCH_PLAN.md:1-19,140` accurately synced to R5 SHAs (`1b47eb9f`/`933cfab0`), R5 bit-exact digests, R5 counts (`94/94` R5, `19/19`+`9/9` unittest, `24/24`+`9/9` pytest), and honest `[PRE-AUDIT R5]` status. |

---

## 4. Blocking Findings (`P0 = 0`, `P1 = 2`) — Must Close Before `CLEAR_FOR_LIVE_SPEND`

1. **`P1-1` — Valid ISO 32000-1 PDF `% stream` Comment-Splice Bypass Defeats Zone-B Airlock (`7/7` Live `cleared=True`, Including Octal `/JavaScript`, `U+202E` RLO, ANSI ESC, UTF-16BE BOM, and NUL)** *(Council Live Red-Team Repro)*
   - **Location:** `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:818-830, 1170-1172, 1282-1283`.
   - **Root Cause & Exploit Trace:**
     - `_scan_pdf_stream_blocks_linear` (`:944-985`) searches for `b"stream"` without skipping `% ...` PDF comments (ISO 32000-1 §7.2.3). When a valid PDF has a comment line ending with `% stream\n` before a valid empty stream `2 0 obj << /Length 0 >>\nstream\nendstream`, the scanner pairs `% stream\n` (`blk_start`) with the real `endstream` (`blk_end`).
     - `_scan_raw_pdf_threats` (`:1170-1172, 1282-1283`) then excises `[blk_start:blk_end]` into `outer_raw` via `b"".join(outer_chunks)` **without inserting a newline `b"\n"`**!
     - As a result, `raw[:blk_start]` (`...1 0 obj << /A (x) % `) is spliced directly onto the same line as `raw[blk_end:]` (` 3 0 obj << /Title (PAYLOAD) >> endobj\n`), producing:
       `1 0 obj << /A (x) %  3 0 obj << /Title (PAYLOAD) >> endobj\n`.
     - Step 5 (`_scan_pdf_utf16_boms(outer_raw)`) invokes `_extract_and_unescape_pdf_literal_strings(outer_raw)` (`:818-830`), where `next_pct = raw.find(b"%", i, next_lparen)` matches the spliced `%` and skips to `\n` — **completely discarding every real PDF literal string on the post-`endstream` line**!
   - **Minimal Valid ISO 32000-1 PDF Live Reproduction (`7/7` returned `cleared=True`):**
     ```
     %PDF-1.7
     1 0 obj << /A (x) % stream
     /B 1 >> endobj
     2 0 obj << /Length 0 >>
     stream
     endstream 3 0 obj << /Title (PAYLOAD) >> endobj
     %%EOF
     ```
     - `PAYLOAD = \342\200\256EVIL` (`U+202E` RLO, `145 B`): **`cleared=True` (`sha=739d111f8e00`)**
     - `PAYLOAD = \033[31mFAKE_OK` (ANSI ESC `0x1B`, `144 B`): **`cleared=True` (`sha=19a05ff5806f`)**
     - `PAYLOAD = \376\377\040\056\000a\000b` (UTF-16BE BOM+RLO, `155 B`): **`cleared=True` (`sha=d0f031186d78`)**
     - `PAYLOAD = SAFE\000EVIL` (embedded NUL `0x00`, `141 B`): **`cleared=True` (`sha=d863c27b9fd5`)**
     - `PAYLOAD = \057JavaScript` (octal `/JavaScript` active payload!, `143 B`): **`cleared=True` (`sha=da4845a02364`)**
     - `PAYLOAD = \255HIDDEN` (`U+00AD` soft hyphen, `139 B`): **`cleared=True` (`sha=ea3843e2dc51`)**
     - `PAYLOAD = \377\342\200\256EVIL` (non-UTF-8 + RLO, `149 B`): **`cleared=True` (`sha=eb23fd532a16`)**
   - **Impact on Live Spend / Safety:** Defeats the Zone-B PDF Airlock with a 143-byte valid ISO 32000-1 PDF smuggling hidden Unicode, ANSI ESC, NUL, non-UTF-8, or octal-escaped `/JavaScript` into Zone-A with a valid cleared receipt.
   - **Minimal Fix:** Append `b"\n"` after each excised block in `_scan_raw_pdf_threats` (`outer_chunks.append(raw[last_end:blk_start]); outer_chunks.append(b"\n")`) AND ignore `% ... \n` comment tokens when finding `stream` headers in `_scan_pdf_stream_blocks_linear` (or also scan literal strings across `outer_raw` without allowing comment-skipping to cross stream boundaries); lock `valid_pdf_percent_stream_splice_rlo` and `valid_pdf_percent_stream_splice_js` as R5 negative controls + unit tests.

2. **`P1-2` — Newly Wired R5 `wc-spec` Watchdog Hammers `HaloClient.credit_summary` at Unthrottled `4 Hz` (`43,201` req / 3h) with 1-Strike Kill & `$500`-Pool / `$28`-Cap Conflation** *(Council Live Simulation)*
   - **Location:** `wc-spec/scripts/launch_meta_ft_orthtriad.py:87, 461-482, 553, 570-595, 614-618, 634, 711-732`.
   - **Failure Trace & Live Reproduction:**
     - Under default `--spend-probe-mode auto` (when `WHITECIRCLE_API_KEY` is in env) or `--spend-probe-mode halo_credit_summary`, `_run_watched_subprocess` polls every `poll_interval_s = 0.25s` (`:553, 634`) and invokes `budget_spend_probe_fn()` -> `client.credit_summary()` -> live HTTPS `GET /api/usage` on **every single iteration** (`:575-577`), with **ZERO throttle interval** (unlike `modal_halo_orthtriad_h200.py:1168`, which throttles at `credit_poll_interval_s = 30.0s`).
     - Live mocked-clock simulation of a `60s` training run confirmed **`probe_calls = 241` (`4.0 Hz`)**, scaling to **`43,201` live HTTPS requests** over the 3h `DEFAULT_LIVE_TIMEOUT_SEC = 10800s` run!
     - Because `DEFAULT_MAX_CONSECUTIVE_PROBE_ERRORS = 1` (`:87`), the **first** HTTP 429 rate-limit response or transient 1s network error immediately executes `_terminate_and_reap_process_group(proc)` and raises `ERR_BUDGET_PROBE_FAILED` (`:588-593`), aborting a paid fine-tuning run mid-flight with wasted compute and no checkpoint.
     - Additionally: (a) `credit_summary()` returns 30-day cumulative White Circle `$500` account `total_micros`, yet `:729` and `:614` compare raw `probed_usd_q` directly against the `$28.00` Meta IC cap (`pre_spend_usd + est_recipe_usd <= 28.00` and `probed_usd_q > 28.00`) without subtracting `pre_spend_usd` as a baseline (blocking launch or aborting immediately whenever prior White Circle account spend exceeds `$20.80`); and (b) `_load_live_halo_credit_spend_probe` (`:480`) calls `hc.HaloClient(key_file=None)` which in `halo_client.py:229-235` reads `$HOME/Documents/aletheia/setup/chabi/halo.txt` first on host rather than strictly reading `env_map["WHITECIRCLE_API_KEY"]`.
   - **Impact on Live Spend:** High risk of self-inflicted HTTP 429 termination burning paid Meta fine-tuning compute mid-run whenever `WHITECIRCLE_API_KEY` is present in the container environment, or spurious pre-launch refusal once White Circle account spend exceeds `$20.80`.
   - **Minimal Fix:** Add `probe_interval_s: float = 30.0` throttle in `_run_watched_subprocess` (polling on `rc is not None` or `(elapsed_s - last_probe_elapsed_s) >= probe_interval_s`, matching `modal_halo_orthtriad_h200.py:1168`), raise `DEFAULT_MAX_CONSECUTIVE_PROBE_ERRORS = 3` (matching Modal `:96`), track `delta_usd = max(Fraction(0, 1), probed_usd_q - pre_spend_usd)` against `effective_budget_usd` while checking cumulative `probed_usd_q <= $500` pool, and add a unit test asserting `<= 3` probe calls in a simulated `60s` run + `2` transient errors tolerated / `3rd` consecutive error terminates fail-closed.

---

## 5. Non-Blocking Hardening Residuals (`P2 = 4`)

1. **`P2-1` (`modal_halo_orthtriad_h200.py:608-615` — `glm-5.3` `P2-7`, verified safe in real `halo-private` by Council):** Emits `model_revision: 1297fd7dfeac4598948a5d15886968435c81c2b7` for Muse-Glimmer even when `resolved_model_path` is a local directory. Council verified upstream `halo-private/halo/model_loading/parallel/model_source.py:133-134,186-187` checks `os.path.isdir(model_name_or_path)` before `snapshot_download` and handles local dirs safely; omitting `model_revision` when `resolved_model_path` is a local directory is clean hygiene.
2. **`P2-2` (`modal_halo_orthtriad_h200.py:288,307,338` — Council verified):** `_is_complete_model_snapshot_dir` checks `".."`/absolute shard names for `model.safetensors.index.json` (`:286`) but omits that guard for `pytorch_model.bin.index.json` (`:307`), does not assert `shard_p.is_relative_to(snap_dir.resolve())`, and `_find_verified_hub_snapshot` (`:338`) does not reject `".."` in `refs/main`.
3. **`P2-3` (`modal_halo_orthtriad_h200.py:1803-1825` — Council verified):** Cold-cache online Hub download (`HF_HUB_OFFLINE=0`) attaches only `secrets=[halo_api_secret]` (`WHITECIRCLE_API_KEY`) without an optional `HF_TOKEN` secret; if a gated repo (e.g. `google/gemma-4-31B-it`) is absent from RO `/wc_cache/hf/hub`, unauthenticated download fails `401` (fail-closed; mitigated when RO volume holds pre-staged weights).
4. **`P2-4` (`ref/tools/halo_client.py:536` — `glm-5.3` informational, pre-existing upstream):** `credit_summary` defaults `spent_micros = int(data.get("total_micros", 0))` if a malformed `200` JSON lacks `total_micros` (mitigated by independent wall-clock watchdogs).

---

## 6. Recommended R6 Fast-Track Closure Path (`~15` Lines Total!)

1. **Close `P1-1` (`wc-opti/src/wc_opti/orthtriad_qsi_gate.py` + `verify_orthtriad_runtime.py` + `test_orthtriad_qsi_gate.py`):** Insert `outer_chunks.append(b"\n")` after each excised stream block (`:1171`) and skip `% ...` comment lines when locating `stream` headers in `_scan_pdf_stream_blocks_linear`; lock the valid ISO 32000-1 `% stream` splice payloads (`(\342\200\256EVIL)` and `(\057JavaScript)`) as R5 controls + unit tests.
2. **Close `P1-2` (`wc-spec/scripts/launch_meta_ft_orthtriad.py` + `test_orthtriad_oracle_lock.py`):** Add `probe_interval_s: float = 30.0` throttle + `DEFAULT_MAX_CONSECUTIVE_PROBE_ERRORS = 3` + delta-vs-cap / total-vs-`$500`-pool check in `_run_watched_subprocess` & `validate_and_stage_ft_meta_launch` (plus unit test asserting `<= 3` probe calls in a 60s simulated run & 3-strike fail-closed reap).
3. **Optional `P2-1`/`P2-2` cleanup** (`modal_halo_orthtriad_h200.py`: omit `model_revision` on local snapshot path, add `is_relative_to` + `pytorch_model.bin.index.json` / `refs/main` traversal guards), re-verify `3x -I`, sync `HALO_ORTHTRIAD_LAUNCH_PLAN.md`, and run a fast R6 delta check -> **`CLEAR_FOR_LIVE_SPEND`**!
