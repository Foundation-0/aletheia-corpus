# Pre-Spend Blinded 2-Arch Non-Claude Audit R4 (`SOP-11` / `SOP-11b` / `SOP-20`): HALO `OrthTriad` + Meta Dec-9 Launch (`wc-opti` + `wc-spec`)

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-halo-triad-r4` (`#6542`) per `SOP-11` / `SOP-11b` / `SOP-20` / `profiles/council-router.md` (**`H4` STRICT ZERO CLAUDE**, `0` Gemini external auditors, `0` exhausted `opencode-go`/`grok`, `$0.00` CPU-only local verification, `0` `chabi/*` secrets read/copied/printed, `wc-showcase#1` untouched, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/halo_triad_r4_audit/` deleted post-verdict `SNAP_GONE=1`).
- **Final Pre-Spend Verdict:** **`BLOCK_SPEND`** — **`P0: 0 | P1: 5 | P2: 6`** *(Unanimous `BLOCK_SPEND` across both completed non-Claude cross-family external auditors — `qwen` `qwen4-max` [`0|4|5`] and `vibe` `mistral-large-4-0` [`0|1|0`] — plus Council live reproduction across every single `P1`)*
  - **Bottom Line:** **DO NOT AUTHORIZE LIVE GPU OR PAID API SPEND YET.** R4 made huge, real progress: it cleanly closed R3 **`P1-1`** (`launch_meta_ft_orthtriad.py` staged absolute YAML + `validate_halo_root` verified live `RC=0` across `3/3` recipes against `halo.cli --dry_run`), closed all **`6/6` R3 `P2`s** (`$500` pool probe, streamed `train.log` + `finally: commit_volume_fn()`, live wall-clock P441 pacing, `0`/`False`/`True` policy rejection, strict full-span UTF-16 + 8-pass `#XX` fail-closed, `stream[ \t]*` + IPA `\u0251`), eliminated writable env vars from `.read_only()` `/wc_cache`, moved real-data OrthTriad/Dyadic/P441 gating pre-launch, and kept every deterministic/Lean/test/hygiene gate 100% green (`38/38 []` Lean `4.36.0`, `4/4` `leanchecker --fresh RC=0`, `10/10` bare `/usr/bin/python3` `3x -I` bit-exact, `17/17` + `8/8` bare unittest, `22/22` + `8/8` pytest, `0` Student-$t^2$ violations vs `scipy`, Modal `1.7.0` import PASS, `audit-check --safety-scan --include-host-hygiene PASS`, `0` secrets/host-path leaks). **HOWEVER, five live-reproduced `P1` blockers** remain before `CLEAR_FOR_LIVE_SPEND`:
    1. **`P1-1` (UNANIMOUS 3-Way Consensus: `qwen4-max` P1-3 + `mistral-large-4-0` F1 + Council cross-check vs `modal_round4_h200.py`):** `wc-opti/scripts/modal_halo_orthtriad_h200.py:207-217,383,1093-1094,1525-1527` sets `HF_HUB_OFFLINE=1`, `TRANSFORMERS_OFFLINE=1`, `HF_HOME=/opti_vol/hf_home`, `HF_HUB_CACHE=/opti_vol/hf_home/hub`, and defines dead env var `HALO_READONLY_WEIGHT_CACHE=/wc_cache/hf/hub` (**0 consumers** across `wc-opti`, `wc-spec`, and `halo-private`). Unlike working `modal_round4_h200.py:6,93-94,1782-1788,2392`, nothing bridges or resolves weights from RO `/wc_cache/hf/hub` into RW `/opti_vol/hf_home/hub` or passes a local snapshot path — every live H200 stage (`smoke-1h`, `flagship1-8h`, `coentry2-3h`) crashes in `load_model_and_tokenizer` (`LocalEntryNotFoundError`) *after* GPU billing starts.
    2. **`P1-2` (Council Live Repro — `8/8` `cleared=True` Bypasses):** `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:1063,1147-1172,1198-1200` skips `_scan_pdf_utf16_boms` completely on **uncompressed PDF `stream...endstream` blocks** (where standard PDF page content `BT ... Tj ET` lives). Every R3 `P1-5` payload (`<FEFF202E00610062>`, spaced `<F E F F ...>`, octal UTF-16 `(\376\377\040\056\000a\000b)`, octal ANSI ESC `(\033[31mFAKE_OK)`, octal UTF-8 RLO `(\342\200\256EVIL)`, octal NUL `(SAFE\000EVIL)`, hex UTF-8 RLO `<E2 80 AE ...>`, hex ESC `<1B 5B 33 31 6D ...>`) **8/8 live-reproduce returning `cleared=True`**.
    3. **`P1-3` (Consensus: `qwen4-max` P1-1 + Council Live Repro — `7/7` `cleared=True` Bypasses):** `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:929-940` fails **OPEN** on non-UTF-8 PDF hex strings (`except UnicodeDecodeError: hex_utf8 = None`, unlike literal strings at `:949-966` which fail closed). Live-reproduced **`7/7` `cleared=True`**: `<AD>` (`U+00AD SOFT HYPHEN` `Cf`, `48 B`, `sha=dfcf5a0fa156`), `<FF E2 80 AE ...>` (UTF-8 RLO), `<FF 1B 5B 33 31 6D ...>` (ANSI ESC), `<FF 00 41 42>` (NUL), `<00 FE FF 20 2E 00 61>` / `<41 FE FF 20 2E 00 61>` (embedded UTF-16BE BOM), and `<80 2F 4A 61 76 61 53 63 72 69 70 74>` (`/JavaScript`).
    4. **`P1-4` (Consensus: `qwen4-max` P1-2 + Council Live Quadratic Benchmark):** `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:113-116,1056-1061,1175-1179` runs lazy `_PDF_STREAM_BLOCK_RE.finditer(raw)` (`stream...(.*?)...endstream`) whenever `b"stream" in raw_low` without verifying `b"endstream" in raw_low` or using linear scanning; `_AirlockScanBudget.consume_stream()` is never reached on unmatched prefixes. Live-benchmarked exact $O(N^2)$ ReDoS (`cleared=True`, no `%PDF-` required): `2k` `stream\n` (`14 KB`) = `573.07 ms`, `4k` (`28 KB`) = `2,050.47 ms`, `8k` (`56 KB`) = `8,594.38 ms`, `16k` (`112 KB`) = **`33,255.56 ms`** (`665x` over `<50 ms` bound; `10 MiB` scales to `~81 hours` of CPU hang inside the billed H200 / pre-launch airlock gate).
    5. **`P1-5` (Consensus: `qwen4-max` P1-4 + Council Live Mock-`Popen` Repro):** `wc-spec/scripts/launch_meta_ft_orthtriad.py:389-439` invokes `budget_spend_probe_fn()` (`:396`) with zero `try/except` and zero `try/finally` child cleanup. Live-reproduced: when `budget_spend_probe_fn()` raises `RuntimeError`, `_run_watched_subprocess` unwinds out of `with tempfile.TemporaryDirectory` and exits `main()` (`:705` catches only `StagingError`) with **`proc.running=True, terminated=False, killed=False`**, orphaning the paid `halo launch` subprocess uncapped.
- **Audited Targets (R4 Delta vs R3 `d18c3e71` / `1cc83218`):**
  1. **`Foundation-0/wc-opti`** (`isPrivate=true`, untouched, clean `git status`, `PYCACHE=0`, `.lake=0`, `WEIGHTS=0`): branch `feat/orthtriad-qsi-gate-p441` @ `34d6fc576c54539d4aade3f9bf81dd33f2d3fc40` (`8` files changed, `+1962/-344`)
  2. **`Foundation-0/wc-spec`** (`isPrivate=true`, untouched, clean `git status`, `PYCACHE=0`, `.lake=0`, `WEIGHTS=0`): branch `feat/orthtriad-oracle-lock-38thm` @ `50d73e81ae72385cdbd37d71bc8a91e7da8b7c5e` (`3` files changed, `+641/-50`)
  3. **`Foundation-0/wc-showcase`** (`main @ c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f`, untouched, clean `git status`)
  4. **R4 Hotfix Receipt:** `$HOME/Projects/expedition/scratch/HALO_TRIAD_HOTFIX_R4_RECEIPT.md` (`sha256:babc87eb431c54cd802a44f52e9d81ed3876206d582f94faa27b0cbb3f3b5eeb`)
  5. **Launch Plan:** `$HOME/Projects/expedition/scratch/HALO_ORTHTRIAD_LAUNCH_PLAN.md`

---

## 1. External Cross-Family Auditor Panel (`H4` Zero-Claude Enforced)

| Reviewer CLI | Model | Isolation & Flags | Runtime / Calls | Raw Verdict | Cross-Checked Disposition |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `qwen` **(Panel A)** | `qwen4-max` | `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 900` (`route=PASS h4=PASS`, blinded prompt `0` hits) | `512.8s`, `rc=0`, `54` turns (`57` RO tool calls: `34 read_file`, `14 grep_search`, `9 glob`, `0` write/shell) | **`BLOCK_SPEND`** (`0\|4\|5`) | **All `4/4` `P1`s independently live-reproduced** (`<AD>` hex fail-open `cleared=True`, unmatched `stream\n` `112 KB -> 33.26s` quadratic ReDoS, dead `HALO_READONLY_WEIGHT_CACHE` offline HF crash, `wc-spec` watchdog probe-raise child orphan). **All `5/5` `P2`s verified** directly in source. |
| `vibe` **(Panel B)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 480` (`--enabled-tools read_file`, blinded prompt `0` hits; retry after initial `360s` deadline `rc=3` `homing=CONVERGING`) | `86.6s`, `rc=0`, `8` assistant turns (`33` `file_system.read_file`, `0` bash/write) | **`BLOCK_SPEND`** (`0\|1\|0`) | **Independently converged on `P1-1`** (dead `HALO_READONLY_WEIGHT_CACHE` + empty RW `HF_HOME` under `HF_HUB_OFFLINE=1` crashing live H200 `from_pretrained`); verified R3 `P1-1`, `P2-1..P2-6`, and upstream CLI/client contracts. |
| Council Cross-Check | Host deterministic, real `halo.cli --dry_run`, Lean `4.36.0` replay, `scipy` proof & live exploit harness | Locked RO snapshot (`chmod -R a-w`, `30` files, `0` `.git`/`chabi/*`/`__pycache__`), isolated `lake build` + `4/4` `leanchecker --fresh` + `38/38 []`, `10/10` bare `3x -I`, `17/17` + `8/8` unittest, `22/22` + `8/8` pytest, Modal `1.7.0` import, `audit-check PASS`, live Python exploit repros | Local CPU `$0.00` | **`BLOCK_SPEND`** (`0\|5\|6`) | Live-reproduced every Panel A & B `P1`/`P2`; discovered & live-reproduced **`P1-2`** (`8/8` uncompressed PDF `stream...endstream` `cleared=True` bypasses skipping `_scan_pdf_utf16_boms`), expanded `P1-3` to `7/7` hex-string bypasses, verified `3/3` `wc-spec` + `3/3` Modal recipes against `halo.cli --dry_run RC=0`, and caught stale R3 digests in `HALO_ORTHTRIAD_LAUNCH_PLAN.md` (`P2-6`). |

Full blinded external critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_ORTHTRIAD_R4_CRITIQUES.md` (`aletheia audit-check PASS`).

---

## 2. Independent Deterministic Verification Matrix (`$0.00` CPU / Lean `4.36.0`)

| Target | Check | Result / Verified Digest |
| :--- | :--- | :--- |
| **`wc-spec`** | Isolated `lake build` (`Lean 4.36.0`, commit `611c117bfa`, built under `$TRACK/lean_build`, `.lake=0` in repo) | **PASS** (`13` jobs, `0` warnings) |
| **`wc-spec`** | `lake env leanchecker --fresh` (`QuorumQuenchingSafety`, `MultiChannelQSIContraction`, `CausalEndocrineGate`, `VerifyAxioms`) | **PASS** (`4/4` modules `RC=0`) |
| **`wc-spec`** | `lake env lean -DwarningAsError=true VerifyAxioms.lean` | **PASS** (`38/38` literal `does not depend on any axioms`, `0` non-empty) |
| **`wc-spec`** | `experiments/dec05_orthtriad_oracle_lock/SHA256SUMS` (`sha256sum -c`) | **PASS** (`10/10 OK`) |
| **`wc-spec`** | `verify_orthtriad_oracle_lock.py --check` (bare `/usr/bin/python3 -I -B`) | **Bit-exact** `0d7edb078785e681a2410e72abd41c3988ecbd3e40cca3334bb193cc21a17f14` == disk `STAGE1_VERDICT.json` (`match=1`) |
| **`wc-spec`** | `verify_orthtriad_oracle_lock.py --static-only` (`3x -I`: `-I -B`, `-I -O -B`, `-I -B -W error`) | **Bit-exact** `6f47b831ca235e36d10f836d7f19a1530fa1a71f43367fe517c2f2538c3c0c0d` |
| **`wc-spec`** | `scripts/stage_meta_dec9_dryrun.py --dry-run` (`3x -I`) | **Bit-exact** `801333571a8a5c0c618f06df3631ac96eaf46dcd4389f4d56b022ffddfa52c4c` == disk `STAGE_DRYRUN_META_DEC9.json` |
| **`wc-spec`** | `scripts/launch_meta_ft_orthtriad.py --dry-run` (`3x -I` across `3/3` YAMLs) + live `halo.cli --dry_run` | **Bit-exact:** SFT `7216049d3dac534c...`, DPO `af175b63ede442ef...`, Offline-GRPO `93373da3cfb8ebc9...`; real `halo.cli --dry_run` **`3/3 RC=0`** |
| **`wc-spec`** | Bare `/usr/bin/python3 -I -B` unittest & venv `pytest -p no:cacheprovider` | **PASS** (`8/8` in `2.61s`, `8/8` pytest in `10.94s`) |
| **`wc-opti`** | `experiments/dec05_orthtriad_qsi_runtime/SHA256SUMS` (`sha256sum -c`) | **PASS** (`3/3 OK`) |
| **`wc-opti`** | Pure-stdlib isolation (`/usr/bin/python3 -I -B` importing `wc_opti`, `wc_opti.orthtriad_qsi_gate`) | **PASS** (`torch_loaded=False`, `numpy_loaded=False`) |
| **`wc-opti`** | `verify_orthtriad_runtime.py` (`3x -I` on bare `/usr/bin/python3`) | **Bit-exact** `ef308213e4f375f59e87280ae5a7cec155d9ffe73a454dfa7a14eb9389492d3b` == disk `STAGE1_VERDICT.json` (`9/9` suites, `77/77` R5) |
| **`wc-opti`** | `scripts/stage_halo_dec13_dryrun.py --dry-run` (`3x -I`) | **Bit-exact** `fdc3080dbaca190490e21c5ff8fa0cef355a6e2e6cbfefdb8658116103288740` == disk `STAGE_DRYRUN_HALO_DEC13.json` |
| **`wc-opti`** | `scripts/modal_halo_orthtriad_h200.py --dry-run` (`3x -I` across `3/3` stages) + live `halo.cli --dry_run` | **Bit-exact:** `smoke-1h` `a5c6e2758b525ecf...`, `flagship1-8h` `f421bbd9d9604627...`, `coentry2-3h` `8b702e90a3a7ea96...`; real `halo.cli --dry_run` **`3/3 RC=0`** (`jinja-templates/*` verified present) |
| **`wc-opti`** | Modal `1.7.0` offline SDK import (`$HOME/.local/bin/modal` Python, `$0`) + `Volume.read_only().listdir` check | **PASS** (`App('halo-orthtriad-qsi-h200')`, `3/3` remote fns, `HF_HOME=/opti_vol/hf_home`, `TRITON_CACHE_DIR=/opti_vol/triton`, `has_listdir=True`) |
| **`wc-opti`** | Bare unittest (`17/17`) & venv pytest (`22/22`: `17` `test_orthtriad_qsi_gate` + `5` `test_opti_synth_v2`) | **PASS** (`17/17` in `6.34s`, `22/22` in `11.17s`) |
| **Student-$t^2$ Proof** | Independent `scipy.stats.t.isf` audit (`df=3..500`, `7` alphas) | **PASS (`0` violations):** `min bound/true = 1.000000176` |
| **Offline Dry-Runs** | `firewall_bench.py --offline --smoke-stratified --max-budget-usd 28.0`, `halo_client.py selftest`, `halo_client.py check-perms`, real `coentry2` JSONL `validate_offline_grpo_jsonl` (`491` train / `113` eval rows, `100%` nonzero variance) | **PASS** (`4/4` `RC=0`, `$0.00`, `0` network calls) |
| **Hygiene & Secrets** | `aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors` (all changed repo targets + `--lean-audit` + R4 receipt + R4 report/critiques), `git status`, `stat` on `chabi/*` | **PASS** (`0` leaks/asserts/CRLF/pycache/`.lake`, `WEIGHTS=0`, `0` dirty files across `wc-opti`/`wc-spec`/`wc-showcase`; `chabi/` `0755`, `meta.txt` `0600` `52 B`, `halo.txt` `0600` `39 B`, `0` reads) |

---

## 3. R3 -> R4 Closure Matrix (`1/5` R3 P1 Fully Closed, `4/5` Partial | `6/6` R3 P2 Closed)

| R3 ID | Status | Evidence & Remaining Gap |
| :--- | :---: | :--- |
| **`P1-1`** | **CLOSED** | `launch_meta_ft_orthtriad.py:123-230,520-622` validates `--halo-root` fail-closed and materializes a temporary canonical-absolute-path YAML (`dataset`, `eval_dataset`, `output_dir`) while keeping HALO-root-relative `chat_template`; verified live `3/3 RC=0` against real `halo.cli launch ... --root <halo-private> --dry_run` from `cwd=wc-spec`. |
| **`P1-2`** | **PARTIAL (`-> R4 P1-1`)** | Writable env isolation onto RW `/opti_vol` (`modal_halo_orthtriad_h200.py:195-244`), dataset preflight/converter/coentry2 mount (`:525-687,1429-1435`), and Gemma-4/Muse-Glimmer YAML keys (`:255-281,385-445`) are CLOSED, **but** offline model weight reachability is broken (`HF_HUB_OFFLINE=1` + empty RW `/opti_vol/hf_home/hub` + dead unused `HALO_READONLY_WEIGHT_CACHE`). |
| **`P1-3`** | **PARTIAL (`-> R4 P1-5`)** | Pre-launch real-data OrthTriad/Dyadic/P441 gating (`modal:689-755`, `launch_meta:247-348`), `HALO_MAX_BUDGET_USD` pre-launch enforcement, synthetic-dummy removal, and Modal `Popen` watchdog (`modal:839-933`) are CLOSED, **but** `launch_meta_ft_orthtriad.py:389-439` orphans its paid `Popen` child if `budget_spend_probe_fn()` raises. |
| **`P1-4`** | **PARTIAL (`-> R4 P1-4`)** | Shared `_AirlockScanBudget` (`1 MiB`/stream, `2 MiB` cumulative, `16` streams, depth `4`, `orthtriad_qsi_gate.py:661-694`) cleanly blocks matched multi-stream & depth-4 zip bombs in `<20 ms`, **but** unmatched `stream\n` floods trigger $O(N^2)$ backtracking before `consume_stream()` is ever reached (`112 KB -> 33.26 s`). |
| **`P1-5`** | **PARTIAL (`-> R4 P1-2, P1-3`)** | Outer spaced UTF-16 hex strings, outer octal-escaped literals, `unused_tail` + concatenated gzip members, and post-`%%EOF` controls are CLOSED (`orthtriad_qsi_gate.py:811-996,1091-1146`), **but** uncompressed PDF `stream...endstream` blocks skip `_scan_pdf_utf16_boms` completely (`8/8` bypasses) and outer PDF hex strings fail open on non-UTF-8 bytes (`7/7` bypasses). |
| **`P2-1`** | **CLOSED** | `modal_halo_orthtriad_h200.py:1038-1062` probes `$500` pool and checks exact integer micros `spent_micros + stage_halo_cap_micros <= 500_000_000` and `remaining_micros >= stage_halo_cap_micros`. |
| **`P2-2`** | **CLOSED** | `modal_halo_orthtriad_h200.py:864-870,1096-1255,1525-1527` streams `train.log` directly to RW `/opti_vol`, commits RW volume in `finally`, and pre-checks `scale_cache_vol.listdir("/corpus_stage3")` before GPU launch. |
| **`P2-3`** | **CLOSED** | `orthtriad_qsi_gate.py:2256-2290` defaults `live_network=True` to real wall-clock `_real_monotonic_q`/`_real_sleep_q` (`pacing_clock_mode == "wall_clock"` verified live). |
| **`P2-4`** | **CLOSED** | `orthtriad_qsi_gate.py:1516-1530` rejects `bool` (`True`/`False`) and numeric `0`/`0.0` placeholder scalars (`4/4` live probes raised `ERR_HALO_INVALID_INLINE_POLICY`). |
| **`P2-5`** | **CLOSED** | `orthtriad_qsi_gate.py:753-773,893-908` enforces strict full-span UTF-16 (zero `errors="replace"`, zero `4096 B` cap) and 8-pass `#XX` fixpoint fail-closed (9-deep `#2323...` live-verified raising `ERR_ZONE_B_PDF_HEX_ESCAPE_DEPTH`). |
| **`P2-6`** | **CLOSED** | `stream[ \t]*` added to both regexes (`orthtriad_qsi_gate.py:113-118`, `stream\t\r` live-blocked); `\u0251` + IPA/small-cap confusables added in both repos (`"cl\u0251ude"` live-verified `True` in both). |

---

## 4. Blocking Findings (`P0 = 0`, `P1 = 5`) — Must Close Before `CLEAR_FOR_LIVE_SPEND`

1. **`P1-1` — Modal Offline Weight Unreachability: Dead `HALO_READONLY_WEIGHT_CACHE` + Empty RW `/opti_vol/hf_home` Under `HF_HUB_OFFLINE=1`** *(UNANIMOUS 3-Way Consensus: `qwen4-max` P1-3 + `mistral-large-4-0` F1 + Council cross-check vs `modal_round4_h200.py`)*
   - **Location:** `wc-opti/scripts/modal_halo_orthtriad_h200.py:207-218,383,1093-1094,1525-1527`.
   - **Failure Trace:**
     - `build_container_env()` (`:207-218`) sets `HF_HUB_OFFLINE="1"`, `TRANSFORMERS_OFFLINE="1"`, `HF_HOME="/opti_vol/hf_home"`, `HF_HUB_CACHE="/opti_vol/hf_home/hub"`, and `HALO_READONLY_WEIGHT_CACHE="/wc_cache/hf/hub"`.
     - Cross-repo grep across `wc-opti`, `wc-spec`, and `halo-private` confirms **`HALO_READONLY_WEIGHT_CACHE` has ZERO consumers anywhere** outside line `217`.
     - Step 7 (`:1093-1094`) merely `mkdir`s `/opti_vol/hf_home/hub`, while `build_stage_rlvr_recipe_yaml` (`:383`) writes Hub repo IDs (`google/gemma-4-31B-it`, `meta-models/Muse-Glimmer-30B`). Contrast working `wc-opti/infra/modal_round4_h200.py:6,93-94,1782-1788,2392`, where `google/gemma-4-31B-it` resides on RO `wc-spec-scale-cache` (`/wc_cache/hf/hub/models--google--gemma-4-31B-it/snapshots/<rev>`) and is explicitly resolved via `_find_snapshot_dir`.
     - Result: every live H200 stage (`smoke-1h`, `flagship1-8h`, `coentry2-3h`) passes preflight inside a billed H200 container, launches `halo launch grpo/offline`, and immediately crashes in `load_model_and_tokenizer` with `LocalEntryNotFoundError` / `OSError` because `/opti_vol/hf_home/hub` lacks the model weights and offline mode forbids downloading.
   - **Impact on Live Spend:** Guaranteed crash-after-billing on first live H200 run for all 3 stages (`smoke-1h`, `flagship1-8h`, `coentry2-3h`).
   - **Minimal Fix:** Before `halo launch`, resolve the exact local snapshot directory from `$HALO_READONLY_WEIGHT_CACHE/models--<org>--<repo>/snapshots/<rev>` (falling back to RW `HF_HUB_CACHE`, or symlinking read-only `models--*` dirs into `HF_HUB_CACHE` and passing the verified local snapshot path as `model_name_or_path` — and for `coentry2-3h`, either pre-stage `meta-models/Muse-Glimmer-30B` onto `/wc_cache/hf/hub` or allow controlled online download to RW `/opti_vol/hf_home` if absent, verified via pre-GPU `scale_cache_vol.listdir("/hf/hub")`).

2. **`P1-2` — Uncompressed PDF `stream...endstream` Completely Skips `_scan_pdf_utf16_boms` (`8/8` Live `cleared=True` Bypasses)** *(Council Live Repro)*
   - **Location:** `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:1063,1147-1172,1198-1200`.
   - **Exploit & Live Reproduction:**
     - In `_scan_raw_pdf_threats`, matched compressed streams call `_scan_pdf_utf16_boms(inflated_outer, ...)` at `:1077`, **but** the uncompressed `else:` branch (`:1147-1172`) omits `_scan_pdf_utf16_boms(stream_body, ...)` completely. Its recursive `_scan_raw_pdf_threats(stream_body, ...)` (`:1160`) sees `has_pdf_header == False`, so `:1198 if has_pdf_header:` skips `_scan_pdf_utf16_boms`, and depth-0 `outer_raw` already excised the stream block at `:1063`.
     - Every standard PDF page text stream (`BT ... Tj ET`) lives inside `stream...endstream`. Live-reproduced **`8/8` `cleared=True`**:
       - `b"%PDF-1.7\n1 0 obj << /Length 40 >>\nstream\nBT <FEFF202E00610062> Tj ET\nendstream\nendobj\n"` (`86 B`) -> **`cleared=True` (`sha=c5b65e328324`)**
       - `BT <F E F F 2 0 2 E 0 0 6 1> Tj ET` (`93 B`) -> **`cleared=True` (`sha=3da699c2191a`)**
       - `BT (\376\377\040\056\000a\000b) Tj ET` (`96 B`) -> **`cleared=True` (`sha=79347fdc1707`)**
       - `BT (\033[31mFAKE_OK) Tj ET` (`85 B`) -> **`cleared=True` (`sha=130053270023`)**
       - `BT (\342\200\256EVIL) Tj ET` (`86 B`) -> **`cleared=True` (`sha=d45a4d356bab`)**
       - `BT (SAFE\000EVIL) Tj ET` (`82 B`) -> **`cleared=True` (`sha=a87c6ab81693`)**
       - `BT <E2 80 AE 45 56 49 4C> Tj ET` (`90 B`) -> **`cleared=True` (`sha=4de0f0d0625b`)**
       - `BT <1B 5B 33 31 6D 4F 4B> Tj ET` (`90 B`) -> **`cleared=True` (`sha=4a2d81a691d6`)**
   - **Impact on Live Spend:** Any hostile Zone-B PDF passes the airlock with a valid cleared receipt by placing hidden Unicode, ANSI ESC, or NUL escapes inside an ordinary uncompressed PDF content stream.
   - **Minimal Fix:** Call `ZoneAirlockGate._scan_pdf_utf16_boms(plain_outer, budget=eff_budget, _depth=_depth + 1)` (and on `ZoneAirlockGate._decode_pdf_hex_escapes(plain_outer)`) inside the uncompressed stream branch at `:1165` whenever `has_pdf_header or _depth > 0`, and add R5 negative controls covering uncompressed PDF content streams.

3. **`P1-3` — Zone-B PDF Hex String Non-UTF-8 Fail-Open (`7/7` Live `cleared=True` Bypasses)** *(Consensus: `qwen4-max` P1-1 + Council Live Repro)*
   - **Location:** `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:929-940`.
   - **Exploit & Live Reproduction:**
     - In `_scan_pdf_utf16_boms`, any PDF hex string `<...>` that does not start with `FEFF`/`FFFE` tries `decoded_b.decode("utf-8", errors="strict")`, catches `UnicodeDecodeError`, sets `hex_utf8 = None`, and **silently skips all scanning** (unlike literal strings at `:949-966` which check embedded BOMs, block NULs, and raise `ERR_ZONE_B_INVALID_UTF8` fail-closed).
     - Live-reproduced **`7/7` `cleared=True`**:
       - `b"%PDF-1.7\n1 0 obj\n<< /Title <AD> >>\nendobj\n%%EOF\n"` (`48 B`, PDFDocEncoding `U+00AD SOFT HYPHEN`, category `Cf`, in `_HIDDEN_UNICODE_CODEPOINTS`) -> **`cleared=True` (`sha=dfcf5a0fa156`)**
       - `<FF E2 80 AE 45 56 49 4C>` (invalid lead byte + UTF-8 `U+202E` RLO, `61 B`) -> **`cleared=True` (`sha=909e98215b42`)**
       - `<FF 1B 5B 33 31 6D 4F 4B>` (ANSI ESC, `61 B`) -> **`cleared=True` (`sha=2cd82e81f2d3`)**
       - `<FF 00 41 42>` (embedded NUL, `49 B`) -> **`cleared=True` (`sha=bcfbd3f114c7`)**
       - `<00 FE FF 20 2E 00 61>` & `<41 FE FF 20 2E 00 61>` (non-zero-offset UTF-16BE BOM, `58 B`) -> **`cleared=True` (`sha=79aeade0cf7e`, `sha=20db10472033`)**
       - `<80 2F 4A 61 76 61 53 63 72 69 70 74>` (`/JavaScript`, `73 B`) -> **`cleared=True` (`sha=25ede4b30720`)**
   - **Impact on Live Spend:** Defeats the R3 `P1-5` Zone-B hidden-Unicode / control / active-token airlock invariant with a single non-UTF-8 hex byte.
   - **Minimal Fix:** Mirror the literal-string path (`:949-966`): scan for embedded UTF-16BE/LE BOMs, reject `b"\x00"` with `ERR_ZONE_B_NUL_BYTE`, scan decoded bytes for active PDF tokens, and reject non-UTF-8 hex strings fail-closed with `ERR_ZONE_B_INVALID_UTF8` (never `hex_utf8 = None` skip); add `<AD>` and `<FF E2 80 AE>` as R5 negative controls.

4. **`P1-4` — Zone-B Airlock Unmatched `stream\n` Flood Quadratic $O(N^2)$ ReDoS Bypassing `_AirlockScanBudget`** *(Consensus: `qwen4-max` P1-2 + Council Live Benchmark)*
   - **Location:** `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:113-116,1056-1061,1175-1179`.
   - **Exploit & Live Reproduction:**
     - `_scan_raw_pdf_threats` enters `_PDF_STREAM_BLOCK_RE.finditer(raw)` (`stream[ \t]*\r?\n(.*?)\r?\n?endstream`) whenever `b"stream" in raw_low`, even when `b"endstream"` is absent. Every unmatched `stream\n` forces `re` to scan to EOF before failing, never invoking `eff_budget.consume_stream()` (`:1062`), and `_PDF_UNMATCHED_STREAM_RE` runs only *after* `finditer`.
     - **Live-Benchmarked Exact $O(N^2)$ Scaling (No `%PDF-` Required, Returns `cleared=True`!):**
       - `b"stream\n" * 2_000` (`14,000 B`): **`573.07 ms`** (`cleared=True` `sha=8240969e`)
       - `b"stream\n" * 4_000` (`28,000 B`): **`2,050.47 ms`** (`3.58x`, `cleared=True` `sha=6ae987d4`)
       - `b"stream\n" * 8_000` (`56,000 B`): **`8,594.38 ms`** (`4.19x`, `cleared=True` `sha=31ced7fa`)
       - `b"stream\n" * 16_000` (`112,000 B`): **`33,255.56 ms`** (`3.87x`, `665x` over `<50 ms` bound, `cleared=True` `sha=e232ce0b`)
       - Extrapolated to the allowed `10 MiB` Zone-B ceiling (`1,497,965` repetitions): `~291,500 s` (**`~81 hours`**) of single-core CPU hang inside the billed H200 / pre-launch airlock gate.
   - **Impact on Live Spend:** Any crafted `<= 10 MiB` Zone-B dataset/artifact hangs `execute_live_h200_rlvr_stage` (`:1098`) on a billed H200 until the 8 h Modal timeout (or stalls `launch_meta_ft_orthtriad.py`).
   - **Minimal Fix:** Replace `_PDF_STREAM_BLOCK_RE.finditer(raw)` with a linear $O(N)$ `bytes.find`-based stream block parser (and short-circuit `if b"endstream" not in raw_low:` before scanning); enforce `eff_budget.consume_stream()` on every `stream` occurrence; add a `b"stream\n" * 16_000` (`<50 ms`) R5 latency control.

5. **`P1-5` — `wc-spec` Watchdog Unguarded `budget_spend_probe_fn()` Orphans Paid `halo launch` Child** *(Consensus: `qwen4-max` P1-4 + Council Live Mock-`Popen` Repro)*
   - **Location:** `wc-spec/scripts/launch_meta_ft_orthtriad.py:389-439,579-621,705-707`.
   - **Failure Trace & Live Reproduction:**
     - `_run_watched_subprocess` calls `probed_usd_q = budget_spend_probe_fn()` (`:396`) with **no `try/except`** and **no `try/finally`** process teardown around the `while True:` loop (`:391-439`).
     - Live mock-`Popen` repro: injecting `failing_probe()` raising `RuntimeError("transient API connection reset")` unwinds `_run_watched_subprocess` immediately, deletes the staged YAML (`TemporaryDirectory.__exit__`), bypasses `main()`'s `except StagingError` (`:705`), and exits with **`proc.running=True, terminated=False, killed=False`**.
   - **Impact on Live Spend:** Any transient error in a wired spend probe (or interrupt in the watchdog loop) orphans the paid `halo launch` process with no active budget cap.
   - **Minimal Fix:** Wrap the `while True:` body after `popen_factory(...)` in `try: ... finally:` that unconditionally terminates/kills `proc` if `proc.poll() is None`, and handle probe exceptions explicitly (fail-closed terminate after `N` consecutive faults or immediately).

---

## 5. Non-Blocking Hardening Residuals (`P2 = 6`, All Verified)

1. **`P2-1` (`launch_meta_ft_orthtriad.py:696-704` — `qwen4-max` P2-1 + Council verified):** `main()` never wires a real `budget_spend_probe_fn`, so live CLI enforcement is wall-clock-proxy only (`$4.54/hr` vs `$28` cap), overstating receipt parity with Modal's `HaloClient.credit_summary` watchdog. *Fix:* wire a real spend probe or document wall-clock-only CLI enforcement explicitly.
2. **`P2-2` (`modal_halo_orthtriad_h200.py:880-887` — `qwen4-max` P2-2 + Council verified):** `except Exception: pass` silently ignores `client.credit_summary` errors indefinitely while resetting `last_credit_poll`. *Fix:* fail-closed terminate after `K` consecutive credit-poll errors (e.g. `3`).
3. **`P2-3` (`modal_halo_orthtriad_h200.py:865,914`, `launch_meta_ft_orthtriad.py:389,429` — `qwen4-max` P2-3 + Council verified):** Neither watchdog spawns `Popen` with `start_new_session=True` / `os.killpg`, so `SIGKILL` fallback can orphan `dataloader_num_workers: 2` grandchildren. *Fix:* spawn in a new session and signal `-proc.pid` on termination.
4. **`P2-4` (`modal_halo_orthtriad_h200.py:99-111` — `qwen4-max` P2-4 + Council verified):** `WRITABLE_CACHE_ENV_KEYS` omits `TRANSFORMERS_CACHE`, `TORCH_HOME`, and `CUDA_CACHE_PATH`. *Fix:* extend `WRITABLE_CACHE_ENV_KEYS`.
5. **`P2-5` (`launch_meta_ft_orthtriad.py:182,214-228` — `qwen4-max` P2-5 + Council verified):** `raw_line.partition("#")` splits inside quoted values containing `#`, and `output_dir` lacks a post-rewrite absoluteness assertion (all 3 current recipes unaffected). *Fix:* guard quoted `#` and assert staged `output_dir` is absolute.
6. **`P2-6` (`HALO_ORTHTRIAD_LAUNCH_PLAN.md:17-19,140` — Council verified):** Launch plan retains stale R3 digests/counts (`82a2a14b...`, `261896bb...`, `a310cc60...`, `c81161ff...`, `57/57` R5, `15/15` pytest, "await explicit blinded R3 audit PASS") instead of R4 digests (`ef308213...`, `fdc3080d...`, `a5c6e275...`, `7216049d...`, `77/77` R5, `17/17` unittest). *Fix:* sync launch plan digests and round labels in R5.

---

## 6. Recommended R5 Fast-Track Closure Path (Very Small Delta!)

1. **Close `P1-1` (`wc-opti/scripts/modal_halo_orthtriad_h200.py`):** In `execute_live_h200_rlvr_stage` (Step 7), resolve local snapshot dirs from `HALO_READONLY_WEIGHT_CACHE` (`models--<org>--<repo>/snapshots/<rev>`, matching `modal_round4_h200.py:1782-1788`) or symlink RO model cache entries into RW `HF_HUB_CACHE` and fail-closed verify weights exist before launching `halo launch`; add pre-GPU `scale_cache_vol.listdir("/hf/hub")` check and unit test proving offline snapshot resolution.
2. **Close `P1-2`, `P1-3`, `P1-4` (`wc-opti/src/wc_opti/orthtriad_qsi_gate.py` + `verify_orthtriad_runtime.py`):**
   - Call `_scan_pdf_utf16_boms` on uncompressed `stream...endstream` bodies (`:1165`) when `has_pdf_header or _depth > 0`.
   - Remove the `except UnicodeDecodeError: hex_utf8 = None` fail-open at `:936-937`: mirror literal-string fail-closed BOM/NUL/UTF-8/active-token scanning on PDF hex strings.
   - Replace `_PDF_STREAM_BLOCK_RE.finditer(raw)` with a linear $O(N)$ `bytes.find` block scanner (plus `if b"endstream" not in raw_low:` fast path) so `b"stream\n" * 16_000` finishes in `<5 ms`.
   - Lock all three as new R5 negative controls (`plain_stream_utf16_rlo`, `hex_soft_hyphen_ad`, `unmatched_stream_flood_16k < 50 ms`).
3. **Close `P1-5` (+ `P2-1..6`) (`wc-spec/scripts/launch_meta_ft_orthtriad.py`, `modal_halo_orthtriad_h200.py`, `HALO_ORTHTRIAD_LAUNCH_PLAN.md`):** Wrap `_run_watched_subprocess` in `try ... finally` process-group teardown (`start_new_session=True` / `os.killpg`), bound consecutive credit-probe errors in Modal watchdog, extend `WRITABLE_CACHE_ENV_KEYS`, sync launch-plan digests, and run R5 delta audit -> `CLEAR_FOR_LIVE_SPEND`.
