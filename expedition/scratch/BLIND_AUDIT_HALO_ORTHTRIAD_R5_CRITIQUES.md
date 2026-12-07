# Blinded 2-Architecture Tier-P1 Non-Claude Audit Critiques: HALO `OrthTriad` Pre-Spend R5 (`2026-12-05`)

- **Audit Scope:** Pre-spend R5 delta & closure blinded 2-architecture Tier-P1 non-Claude audit (`SOP-11` / `SOP-11b` / `SOP-20` / `profiles/council-router.md`, **`H4` STRICT ZERO CLAUDE**, `0` `opencode-go`/`grok`, `0` heavy Tier-P2 frontier burn, `$0.00` CPU-only, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/halo_triad_r5_audit/snap`, `24` staged files, `0` `.git`/`chabi/*`/`__pycache__` files in snapshot, `PYTHONDONTWRITEBYTECODE=1`, deleted + `rmdir`'d post-verdict `SNAP_GONE=1`).
- **Audited Targets (R5 Delta vs R4 `34d6fc57` / `50d73e81`):**
  1. `Foundation-0/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ 1b47eb9f350eb9c13412f139bf7a8f44a5aaf0a0`)
  2. `Foundation-0/wc-spec` (`feat/orthtriad-oracle-lock-38thm @ 933cfab0bcf999ff89f13d6fedbe87600c27bd2c`)
  3. `$HOME/Projects/expedition/scratch/HALO_TRIAD_HOTFIX_R5_RECEIPT.md` (`sha256:6da9855e5b086548e7dc165c60d27ae085a4fea0ea00c68a72bab3330d3d3f2e`)
  4. `$HOME/Projects/expedition/scratch/HALO_ORTHTRIAD_LAUNCH_PLAN.md` (`sha256:8f0a5dd8ad489f7c049b20f406eac49fbd844b3c2042993af556adf20068a406`)
  5. Upstream interface ground truth mounted read-only in snapshot: `ref/tools/halo_client.py`, `ref/halo_upstream/cli.py`, `ref/halo_upstream/scripts/training/{sft.py,preference/dpo.py,grpo/offline.py}`, plus `diffs/wc-opti_r4_to_r5.patch` (`1,588 L`) and `diffs/wc-spec_r4_to_r5.patch` (`750 L`).
- **Prompt Blindness Verification:** Unified blinded prompt `PROMPT_R5_AUDIT.md` (`6,665 B`, `sha256:f8bb2888fe1082122ec78e831b234e1e1c55ad6efed20cc64aec101c90303ff2`) passed `rg -in` zero-hit scan (`CLEAN_PROMPT_PASS (0 hits)`) for all reviewer model names, vendor names, model tiers, and CLI harness names; snapshot `docs/` also verified `DOCS_CLEAN=0_HITS`; `ext_worker_run.py --dry-run` confirmed `route=PASS h4=PASS` for every launcher.
- **External CLI Execution Provenance (`profiles/council-router.md`, Tier-P1 Pareto panel, `0` Claude, `0` `opencode-go`/`grok`):**
  - **Panel A Attempt 1 (`commandcode` CLI -> `deepseek/deepseek-v4.1-flash`, off-peak Sat `10:16 UTC`, RO snapshot):** Completed `31` read-only tool calls and generated `3,450,883 B` stream (`homing=CONVERGING p_fail=0.14 score=+0.73`), hitting `rc=124` (`540.0s` wall timeout) while synthesizing its final outer-region PDF stream-scanner check (which sparked Council's live reproduction of the `% stream` comment-splice bypass `P1-1`).
  - **Panel A Completed (`commandcode` CLI -> `zai-org/glm-5.3`, RO snapshot):** Completed cleanly (`rc=0`, `330.4s`, `16` turns, `38` read-only tool calls: `29 read_file`, `4 read_directory`, `3 grep`, `2 glob`, `0` write/bash; raw log `34,555,697 B`, extracted text `sha256:fdea77aeaaaf153c81b30f36dc8be71fd152d2d3d0f290e887fe389bc5912ff7`), returning **`CLEAR_FOR_LIVE_SPEND`** (`P0: 0 | P1: 0 | P2: 1`).
  - **Panel B Completed (`vibe` CLI -> `mistral-large-4-0`, Read-Only `--enabled-tools read_file --thinking low`):** Completed cleanly (`rc=0`, `73.3s`, `7` assistant turns, `18` `file_system.read_file` calls + `1` policy-denied `bash`, `0` shell/write; `homing=ORBITING p_fail=0.20 score=+0.60`, raw log `387,023 B`, extracted text `sha256:25da2ff70f31065cfceaa62147067873b012fe6958d1cee7e54905e54dfee416`), returning **`CLEAR_FOR_LIVE_SPEND`** (`P0: 0 | P1: 0 | P2: 0`).
  - Both completed external panels are **two distinct Tier-P1 non-Claude architectures & distinct native CLI harnesses** (`commandcode`/`zai-org/glm-5.3` vs `vibe`/`mistral-large-4-0`), both `rc=0`, both confirming `5/5` R4 P1s and `6/6` R4 P2s closed. Council host red-teaming subsequently live-reproduced `2` concrete new `P1` defects (`P1-1` `7/7` valid ISO 32000-1 PDF `% stream` comment-splice airlock bypass; `P1-2` unthrottled `4 Hz` `wc-spec` credit-probe polling with 1-strike kill & pool/cap conflation), overriding final verdict to **`BLOCK_SPEND`** (`P0: 0 | P1: 2 | P2: 4`).

---

## 1. Panel A — `commandcode` CLI (`zai-org/glm-5.3`, RO Snapshot)

- **Invocation:** `ext_worker_run.py --cli commandcode --model zai-org/glm-5.3 --timeout 480` (`commandcode --permission-mode accept-edits --trust --no-session --max-turns 48 --output-format json -m zai-org/glm-5.3 -p <prompt:6665B sha=f8bb2888fe10>`, `chmod -R a-w` RO snapshot, `route=PASS h4=PASS`, blinded prompt `0` hits)
- **Telemetry:** `rc=0`, `elapsed=330.4s`, `16` turns, `38` read-only tool calls (`29` `read_file`, `4` `read_directory`, `3` `grep`, `2` `glob`, `0` write/bash), `POST_RUN_SNAP_PYCACHE=0`
- **Raw Verdict:** **`CLEAR_FOR_LIVE_SPEND`** (`P0: 0 | P1: 0 | P2: 1`)

### Verbatim Final Report

# Round 5 Pre-Spend Delta Audit — Verdict

## 1. Verdict

**`CLEAR_FOR_LIVE_SPEND`** — `P0: 0 | P1: 0 | P2: 1` (one new non-blocking evidentiary finding, `P2-7` below; all 5 R4 P1s and all 6 R4 P2s genuinely closed, zero regressions found despite adversarial bypass attempts).

## 2. R4 → R5 Closure Table

| ID | Status | Proof (`file:line`) |
| :--- | :---: | :--- |
| **P1-1** | **CLOSED** | `wc-opti/scripts/modal_halo_orthtriad_h200.py:350-461` (`resolve_model_weights_and_offline_env`: explicit-dir/RO/RW → offline + verified snapshot path; cold cache → `HF_HUB_OFFLINE=0`+RW-writability `:442-450` or `ERR_MODEL_WEIGHTS_MISSING_OFFLINE` `:436-441`); completeness+traversal guard `:267-347`; wired pre-Popen at `:1397-1440`, env override order `:1489-1493`; pre-GPU `listdir("/hf/hub")` `:1873-1882`; upstream `offline.py:77,111,123` consumes path opaquely |
| **P1-2** | **CLOSED** | `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:1262-1281` (`_in_pdf=eff_in_pdf` propagation → step-5 `_scan_pdf_utf16_boms` `:1308-1311`); all 8 payloads fail closed (`verify:1376-1393`, `test:874-894`); clean-PDF positive control clears (`test:891-894`) |
| **P1-3** | **CLOSED** | `orthtriad_qsi_gate.py:997-1038` — fail-open `UnicodeDecodeError` deleted; embedded-BOM scan `:1014-1019`, raw-threat scan `:1020`, NUL `:1021-1025`, strict UTF-8 raise `:1026-1032`; all 7 payloads caught (`verify:1395-1411`, `test:896-910`); odd-length hex padded per ISO s7.3.4.3 then fail-closed scanned `:1002-1003` |
| **P1-4** | **CLOSED** | `orthtriad_qsi_gate.py:906-986` — linear two-pointer `bytes.find`, memoized forward-only `endstream` cursor `:921-942`, `consume_stream()` on every header `:965` (cap raise `:666-672`); regexes deleted (patch `:801-805`); `stream\r`/`\t\n`/` \n` `:952-962`; `endstream`-lookbehind `:948,935`; unmatched flood → 16 find-scans then `ERR_ZONE_B_PDF_STREAM_BOMB`/`UNINSPECTED` (`test:912-924` <50 ms; R4 bombs retained `verify:1186-1226`); no payload skip — every byte in `outer_raw` or a scanned body `:1168-1283` |
| **P1-5** | **CLOSED** | `wc-spec/scripts/launch_meta_ft_orthtriad.py:564,569,635-636` — `start_new_session=True`, whole loop in `try/finally: _terminate_and_reap_process_group`; pre-launch probe runs pre-Popen `:711-727`; reaper `:245-299` (getpgid==pid → SIGTERM→wait→SIGKILL→wait); real-OS child+grandchild tests `test_orthtriad_oracle_lock.py:437-493` + unexpected-fault variant `:495-522` |
| **P2-1** | **CLOSED** | Probe `launch_meta_ft_orthtriad.py:446-487`; exact contract match with `ref/tools/halo_client.py:527-551` (`credit_summary(*, budget_usd, period=30) -> (int, dict, float)`, integer `spent_micros`); `HaloClient(key_file=None, …)` valid (`halo_client.py:381-390`, env fallback `:211-229`); `--spend-probe-mode` `:929-935`, honest telemetry `:674-689,900,609`; tests `test:658-698` |
| **P2-2** | **CLOSED** | `modal_halo_orthtriad_h200.py:1136-1236` — bounded consecutive errors (default 3, `:96`), reset on valid 200 `:1174`, fail-closed `:1188,1198-1202,1224-1228` + terminate/reap `:1217-1218`; real-OS Popen test `test_orthtriad_qsi_gate.py:1519-1579` |
| **P2-3** | **CLOSED** | `start_new_session=True` both launchers (`modal:1157`, `wc-spec:564`); reapers `modal:1060-1114`, `wc-spec:245-299`; grandchild-kill proven in both test suites (`opti test:1566-1579`, `spec test:483-493`) |
| **P2-4** | **CLOSED** | `modal:101-116` (`TRANSFORMERS_CACHE`,`TORCH_HOME`,`CUDA_CACHE_PATH` in guard), routed `:220-222`, mkdirs in patch `:671-683`, fail-closed `:231-250` tested `test:942-950` |
| **P2-5** | **CLOSED** | `launch_meta_ft_orthtriad.py:173-200` (quote-aware split/unquote/format) + rewriter `:237-295` incl. post-check `:286-294` (`ERR_STAGED_YAML_RELATIVE_OUTPUT_DIR`); positive/negative tests `test:700-746` |
| **P2-6** | **CLOSED** | `docs/HALO_ORTHTRIAD_LAUNCH_PLAN.md:1-5` (R5 SHAs/branch), `:16-19` (R5 digests/counts 94-94, 19/19+9/9, 24/24+9/9), `:3,140` honest `[PRE-AUDIT R5]` status — matches receipt `HALO_TRIAD_HOTFIX_R5_RECEIPT.md` exactly |

## 3. Findings

**P2-7 (new, non-blocking): upstream local-path × `model_revision` loader contract unverifiable in this snapshot.**
- **Where:** `modal_halo_orthtriad_h200.py:608-615` emits `model_revision: 1297fd7dfeac4598948a5d15886968435c81c2b7` for Muse-Glimmer recipes *unconditionally*, including when `resolve_model_weights_and_offline_env` rewrites `model_name_or_path` to a local snapshot dir (RO/RW hit). Upstream consumption flows through `halo.entrypoints.model_setup.load_model_and_tokenizer` (`ref/halo_upstream/scripts/training/grpo/offline.py:123`) and `load_frozen_reference_model` (`offline.py:72-81`) — **neither module is present in `ref/halo_upstream/`** (only `cli.py`, `scripts/training/`). The only visible revision consumer is `sft.py:318-322` (`probe_checkpoint(..., revision=...)`, hub-pinning idiom).
- **Concrete trace (conditional):** IF an operator pre-seeds the RO cache with the pinned Muse snapshot AND the container loader passes a local dir through a Hub call (`snapshot_download(path, revision=…)`) instead of the standard `os.path.isdir`/`from_pretrained(dir, revision=…)` branch (which ignores revision for local dirs), coentry2-3h would crash post-billing.
- **Why NOT P1:** No concrete failing code path is constructible from the provided ref surface (the instruction forbids speculative defects); the current plan never pre-seeds Muse into RO cache (coentry2 defaults to cold-cache hub-ID mode, unaffected); Gemma stages emit **no** `model_revision` and run **first** (smoke-1h at $4.54 would expose any local-dir load incompatibility before flagship/coentry2); blast radius bounded at $13.62 stage cap + watchdog.
- **Minimal fix (pre-launch, $0):** before the first coentry2-3h live run, either confirm `load_model_and_tokenizer`'s local-dir branch inside the Hopper 1.3.0 image, or launch coentry2 without pre-seeded Muse RO weights so resolution stays in `cold_cache_online_hub_download` mode, or drop the `model_revision` line when `resolved_model_path` is a local directory.

Informational (upstream pre-existing, not R5 scope): `halo_client.py:536` defaults `spent_micros = int(data.get("total_micros", 0))` — a malformed-but-200 usage payload would read as $0; both watchdogs still enforce independent wall-clock caps, and the API is the spend source of truth.

## 4. Verified Clean Surfaces

- **Linear stream scanner** (`orthtriad_qsi_gate.py:906-986`): strictly O(N) — `pos` and `end_search_from` monotonically advance; memoized `_find_valid_endstream` total cost O(N); empty-buffer no-op; 10 MiB input cap at `inspect_bytes:1383`; word-byte lookbehind/lookahead matches old regex semantics exactly.
- **Stream-body coverage invariant**: every input byte lands in `outer_raw` or exactly one fully-scanned block body — compressed → bounded inflate + recursive `_in_pdf=True` scan + concat-member/tail fail-closed loop (`:1174-1253`); non-decodable + filter/NUL → reject (`:1255-1259`); uncompressed → strict UTF-8 + hidden-unicode + token scans (`:1262-1281`). No skip path found.
- **Hex/literal fail-closed battery** (`:997-1072`): BOM-prefixed strict UTF-16 (`:1008-1013`), embedded BOM at any offset (`:1014-1019`), active tokens ungated (`:1130-1139`), NUL ungated (`:1314`), `#XX` fixpoint cap (`:749-769`), `#00` name-NUL (`:1324`), full-file strict UTF-8 for PDFs incl. post-`%%EOF` (`inspect_bytes:1394-1403`).
- **Weight resolution** (`modal:262-461`): H4 pre-check, RO-isolation assert on every branch, shard-index completeness with `..`/absolute rejection (`:286-287`), pinned-rev exactness (no silent fallback to wrong rev), cold-cache RW writability + re-assert; per-mode receipt telemetry (`weight_resolution` in receipt).
- **Both watchdogs**: probe-exception bounded termination, rc-branch fail-closed checks, try/finally reap, `commit_volume_fn()` in stage-level finally (`modal:1598-1600`); `HALO_MAX_BUDGET_USD` env-cap monotonicity (`modal:1304-1321`); pre-launch `pre_spend + est <= cap` (`wc-spec:728-732`); budget-derived timeout (`wc-spec:733-739`, `modal:1482-1487`).
- **YAML staging**: dataset confinement to `experiments/` under repo root (`wc-spec:746-752`), staged-YAML Airlock re-screen (`:771-772`), `halo/cli.py:164-169,216-226` confirms absolute-path requirement under `os.chdir(root)` — the P2-5 post-check closes the loop.
- **Live-modal gates**: `--confirm-live-spend` + preflight + corpus listdir before `.remote()` (`modal:1835-1884`); stdlib `main()` refuses live dispatch (`:1901-1926`); image-level RO/RW guard re-asserted (`:1738-1744`).
- **Docs/tests integrity**: on-disk tests match patches exactly; 94-control count consistent across `verify:1431-1432`, `test:1262-1263` (patch), README, receipt; `credit_summary` call-signature parity verified against `ref/tools/halo_client.py:527-551`.

**Bottom line:** all five P1s are genuinely, verifiably closed at source level with real-OS regression tests; no new P0/P1 could be constructed. Authorizing live spend is justified; I recommend the one-line P2-7 mitigation (keep coentry2 in cold-cache mode or verify the loader's isdir branch) before that specific stage's launch.

---

## 2. Panel B — `vibe` CLI (`mistral-large-4-0`, Read-Only)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`vibe --workdir <snap> --trust --auto-approve --output json --max-turns 48 --time-limit 360 --thinking low --enabled-tools read_file --prompt-file <PROMPT_R5_AUDIT.md> --model mistral-large-4-0`, `route=PASS h4=PASS`, blinded prompt `0` hits)
- **Telemetry:** `rc=0`, `elapsed=73.3s`, `7` assistant turns, `18` `file_system.read_file` calls (`1` policy-denied `file_system.bash`, `0` shell/write executed), `homing=ORBITING p_fail=0.20 score=+0.60`
- **Raw Verdict:** **`CLEAR_FOR_LIVE_SPEND`** (`P0: 0 | P1: 0 | P2: 0`)

### Verbatim Output

All batches read and cross-verified against source. Here is the audit verdict.

## 1. Verdict

**`CLEAR_FOR_LIVE_SPEND`** — `P0: 0 | P1: 0 | P2: 0`

## 2. R4 → R5 Closure Table

| ID | Status | Proof (file:line) |
|---|---|---|
| P1-1 | CLOSED | `wc-opti/scripts/modal_halo_orthtriad_h200.py:262-465` (`resolve_model_weights_and_offline_env`, `_find_verified_hub_snapshot`, `_is_complete_model_snapshot_dir` with path-traversal guard on shard names); cold-cache sets `HF_HUB_OFFLINE=0` only after RW-writability check, `HALO_REQUIRE_LOCAL_WEIGHTS=1` → `ERR_MODEL_WEIGHTS_MISSING_OFFLINE`; pre-GPU `scale_cache_vol.listdir("/hf/hub")` at `modal_halo_orthtriad_h200.py:1868-1880`; recipe writes resolved local dir as `model_name_or_path` (`:594-596`), compatible with `ref/halo_upstream/scripts/training/grpo/offline.py:117-123` (local dir passed to `load_model_and_tokenizer`/`load_frozen_reference_model`; HF ignores `model_revision` for local dirs) |
| P1-2 | CLOSED | `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:1246-1267` — uncompressed stream body recursed with `_in_pdf=eff_in_pdf`, so inner call runs active-token + `_scan_pdf_utf16_boms` (hex/spaced-hex/octal/literal/raw BOM) + `#XX` + NUL + hidden-Unicode at steps 1/5/6; all 8 payloads locked in `verify_orthtriad_runtime.py:1374-1390` with clean-PDF positive control in test |
| P1-3 | CLOSED | `orthtriad_qsi_gate.py:992-1036` — `except UnicodeDecodeError` fail-open removed; non-UTF-8 hex → `ERR_ZONE_B_INVALID_UTF8`, embedded BOM scan, NUL → `ERR_ZONE_B_NUL_BYTE`, active tokens scanned pre-decode; 7/7 payloads locked in `verify_orthtriad_runtime.py:1392-1407` |
| P1-4 | CLOSED | `orthtriad_qsi_gate.py:905-985` — `_scan_pdf_stream_blocks_linear` is a memoized two-pointer `bytes.find` scanner (no regex), `budget.consume_stream()` charged on every stream header (`:644-651` raises `ERR_ZONE_B_PDF_STREAM_BOMB` at cap 16); unmatched-in-PDF fails closed via `fail_on_unmatched=eff_in_pdf` (`:1269-1274`); matched blocks still fully scanned (body slice `raw[body_start:body_end]`); 112 KB flood controls `<50 ms` at `verify_orthtriad_runtime.py:1432-1451` |
| P1-5 | CLOSED | `wc-spec/scripts/launch_meta_ft_orthtriad.py` `_run_watched_subprocess` wraps entire post-`Popen` loop in `try: ... finally: _terminate_and_reap_process_group(proc)` with `start_new_session=True` passed to `popen_factory`; probe exceptions counted and fail-closed at `DEFAULT_MAX_CONSECUTIVE_PROBE_ERRORS=1`; real-child+grandchild reap test in `wc-spec/tests/test_orthtriad_oracle_lock.py:422-500` |
| P2-1 | CLOSED | `launch_meta_ft_orthtriad.py:439-490` — `make_halo_credit_spend_probe` matches `ref/tools/halo_client.py:528-556` signature `credit_summary(*, budget_usd, period) -> (status, summary-with-spent_micros, elapsed)`, exact `Fraction(spent_micros, 1_000_000)`, fail-closed on non-200; `--spend-probe-mode {auto,halo_credit_summary,wall_clock_only}` wired at `:929-936`, mode disclosed in telemetry |
| P2-2 | CLOSED | `modal_halo_orthtriad_h200.py:96` + `:1131-1230` — `DEFAULT_MAX_CONSECUTIVE_CREDIT_POLL_ERRORS = 3`, reset on valid 200, fail-closed terminate+raise `ERR_HALO_CREDIT_PROBE_FAILED` |
| P2-3 | CLOSED | Both launchers: `start_new_session=True` + `_terminate_and_reap_process_group` using `getpgid(pid)==pid` → `killpg` SIGTERM→wait→SIGKILL→wait with `terminate()/kill()` fallback (`modal_...py:1060-1110`, `launch_meta_ft_orthtriad.py:503-553`) |
| P2-4 | CLOSED | `modal_...py:101-115` `WRITABLE_CACHE_ENV_KEYS` includes `TRANSFORMERS_CACHE`, `TORCH_HOME`, `CUDA_CACHE_PATH`; `build_container_env` routes them to RW `/opti_vol` (`:217-222`); Step-7 mkdirs include them; RO-mount guard raises `ERR_WRITABLE_ENV_ON_RO_MOUNT` |
| P2-5 | CLOSED | `launch_meta_ft_orthtriad.py:156-231` — `_split_yaml_inline_comment`/`_unquote_yaml_scalar`/`_format_yaml_path_scalar` quote-aware; post-rewrite `ERR_STAGED_YAML_RELATIVE_OUTPUT_DIR` absoluteness check at `:283-291` |
| P2-6 | CLOSED | `docs/HALO_ORTHTRIAD_LAUNCH_PLAN.md` synced to R5 SHAs `1b47eb9f…`/`933cfab0…`, R5 digests, 94/94 controls, honest PRE-AUDIT status |

## 3. Findings

None. No P0/P1/P2 defects found. Adversarial probes considered and rejected: nested/overlapping `stream` tokens in the linear scanner (memoized endstream search keeps it O(N) and matched bodies are always scanned); hex string with embedded BOM mid-string (scanned via `decoded_b.find(bom)` before UTF-8 gate); cold-cache path cannot fail open because RW-writability is asserted before `HF_HUB_OFFLINE=0` and strict mode fails closed first.

## 4. Verified Clean Surfaces

- Linear stream scanner + stream-count budget: `orthtriad_qsi_gate.py:905-985`, `:644-651`
- Fail-closed hex/literal PDF strings: `orthtriad_qsi_gate.py:992-1076`
- `_in_pdf` propagation into uncompressed streams: `orthtriad_qsi_gate.py:1246-1267`
- Weight resolution (RO hit / RW hit / cold download / strict fail-closed): `modal_halo_orthtriad_h200.py:318-465`
- Watchdog try/finally process-group reap (both repos), bounded credit/probe errors, `start_new_session`: `modal_...py:1060-1110, 1131-1230`; `launch_meta_ft_orthtriad.py:503-553, 556-640`
- Credit probe schema match: `launch_meta_ft_orthtriad.py:439-490` vs `ref/tools/halo_client.py:528-556`
- Quote-aware YAML rewrite + absoluteness post-check: `launch_meta_ft_orthtriad.py:156-231, 283-291`
- R5 regression controls (17 new, 94 total) and docs sync: `verify_orthtriad_runtime.py:1374-1451`; `docs/HALO_TRIAD_HOTFIX_R5_RECEIPT.md`; `docs/HALO_ORTHTRIAD_LAUNCH_PLAN.md`
