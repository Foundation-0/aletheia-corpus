# SOP-11 / SOP-20 R2 External 2-CLI Adversarial Re-Audit Report — Track S201 (`EXP-Q102a` + `BACKFILL-L3` Guard Fusion)

- **Audit Target:** `$HOME/Projects/expedition/track-s201-research-dag/` (`7` files, `4,964` lines) + read-only upstream integration reference `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine` (`HEAD = 81542364f6ad66bb464bf2e8a06186f0e2060094`, `dirty_count = 0`).
- **Prior Baseline:** `AUDIT-S201-RESEARCH-DAG-R1.md` (`25d7ee4a63be46a987e273e245c59f1968c629ba8ad9be5e1f67282b902c03e5`, `7H + 8M + 6L = 21` findings).
- **Upstream Claimed Verdict:** `STAGE1_VERDICT.json` (`80f887bcf8c8aa5d21cb77d8d424972aeeca5daba445cd748d34970f8b38f3f5`): `overall_verdict = PASS`, `r5_exact_pass_ratio = 1` (`22/22` must-fail caught, `1/1` positive passed, `0` false positives), `13/13` `unittest`, `4/4` kill gates `PASS`, `r1_closure_summary = 7/7 H, 8/8 M, 6/6 L`, `294/294` (`100.0%`) `aletheia mutate --max-mutants 0` claimed in `PATCH_READINESS_REPORT.md:5`.
- **CPU-Only & Anti-Monoculture Compliance:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` GPU/PyTorch/Claude invocations, `aletheia-s168-velocity-engine` untouched `dirty_count=0`), blind prompts (`BLIND_PROMPT_OK=1`, zero model/vendor/tier/CLI/internal-ID/home-path strings), isolated read-only snapshot `$HOME/.cache/aletheia-snaps/s201_r2_audit/` (`PYTHONDONTWRITEBYTECODE=1`, `0444`/`0555`, `TARGET_PARITY_OK=1`, `SNAP_MANIFEST_OK=19/19`), deleted cleanly post-verdict (**`SNAP_DELETED=1`**).
- **Joint Adjudicated R2 Disposition:** **`NEEDS-FIX / HOLD UPSTREAM PR PENDING R3 REMEDIATION`** — **`HIGH=3, MED=7, LOW=6`**
  - **R1 Closure Scorecard:** **`17/21 CLOSED` (`6/7 HIGH`, `5/8 MED`, `6/6 LOW`)**, **`4/21 PARTIAL`** (`S201-H3`, `S201-M4`, `S201-M5`, `S201-M8`), **`0 OPEN`**.
  - **Raw External Verdicts:** `muse` (`1.4.25-R9361.1`, `muse-wonder-full-1.0`): **`NEEDS-FIX | HIGH=3 | MED=7 | LOW=6`**; `vibe` (`3.1.4`, `mistral-large-4-0`): **`PASS | HIGH=0 | MED=0 | LOW=4`**.
  - **Adjudication Summary:** All deterministic Stage-1 gates (`3x -I` `--check` bit-identical `64e4ee36...`, `13/13` `unittest`, `22/22 + 1/1` R5 controls, `294/294` `aletheia mutate`, `aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors`, and read-only upstream `HEAD`/`status`) pass cleanly, and **`17/21` R1 findings are verified closed** (`S201-H1`, `H2`, `H4`, `H5`, `H6`, `H7`, `M1`, `M2`, `M3`, `M6`, `M7`, `L1..L6`). However, **`3` blocking `HIGH` bypasses** remain and are directly reproduced live on `research_dag.py`: (`R2-H1`) whole-doc factual/summary citations (`primary_start_byte=None`) skip content/word binding (`"treatment cures disease"` passes against `b"weather is sunny today."`); (`R2-H2`) numeric/code token binding uses raw substring containment and sign-stripped / stopword-overlap matching (`"94"` in `"1945"`, `"-5"` vs `"+5"`, ``"`cat` test"`` in `"category test"`); (`R2-H3`) 40-hex commit pins skip `git ls-files` and `_open_contained_nofollow` when `_canonicalize_rel_parts(key)` is `False` or `key` lacks `"/"` and `"."` (`"../evil.lean"`, `"HEAD"`, `"speclean"` return `passed=True`), alongside **`7` `MED`** (including uncaught `TypeError` on mixed-type pin keys and Lean `custom!"{sorry}"` / `Grind.BVDecide` / `decide (config := { native := true })` gaps) and **`6` `LOW`** findings. Vibe's `L1` claim of off-by-one anchors in `PATCH_READINESS_REPORT.md` is **refuted** on disk (`installer.py:23`, `cli.py:106,231`, `audit_check.py:1480,1772,1883,2131,2165`, `claim_witness.py:359` match verbatim), and Muse's standalone ``"`cat`"`` test is refined (`"`cat`"` alone fails `:556` on word overlap, whereas ``"`cat` test"`` or whole-doc ``"`cat`"`` reproduces the substring bypass).

---

## 1. CLI Provenance & Snapshot Isolation Log

| Verifier CLI | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`19` files) | Usage / Exit | Raw External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** | `muse-wonder-full-1.0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 420 muse exec --model muse-wonder-full-1.0 --prompt-file <BLIND_PROMPT_R2_MUSE> --workspace <RO_SNAP_DIR> --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `5abe69bd3d47d56cd5bc819720256c954e270ab51dd39888d1818b8e6dfaddd1` (`target` `7` + `upstream_refs/aletheia` `6` + `upstream_refs/adapters` `6`, `0444`) | `RC=0` (`9` model calls, `0` failed/cancelled, `0` delegation; `26` `tool.read_file` + `3` `tool.search` = `29` tools; `815,688` in / `676,512` cached / `15,728` out / `8,996` reasoning tok; JSONL `1,458,771 B` `d7b0cfee...` / text `187 L`, `17,081 B` `05719c3a...`) | **`NEEDS-FIX \| HIGH=3 \| MED=7 \| LOW=6`** |
| **`vibe` (`3.1.4`)** | `mistral-large-4-0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 380 $HOME/.local/bin/vibe --workdir <RO_SNAP_DIR> --model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text --prompt-file <BLIND_PROMPT_R2_VIBE>` | `5abe69bd3d47d56cd5bc819720256c954e270ab51dd39888d1818b8e6dfaddd1` (`19` files, `0444`) | `RC=0` (`read_file`-only, bash/write/delegation disabled; `38 L`, `5,308 B` text `14c258ea...`) | **`PASS \| HIGH=0 \| MED=0 \| LOW=4`** |

### Audited `Track S201` File Manifest (`TARGET_PARITY_OK=1`, `SNAP_DELETED=1`)
- `PATCH_READINESS_REPORT.md` (`e6c2eff6bdb297e43698c147bc7abd6c4a8e6e7d0398e675c6e1a1025e85b75e`, `25 L`)
- `PREREG_W23_S201_RESEARCH_DAG.json` (`89cb6bdaec37994e23baccc44636ccc64ccea5affc41c0190724c0519513ca35`, `30 L`)
- `STAGE1_REPORT.md` (`549f4c195dbb1db9c30c603a5e55d0e5404cd02eafd35dfe776bd51885703e9f`, `62 L`)
- `STAGE1_VERDICT.json` (`80f887bcf8c8aa5d21cb77d8d424972aeeca5daba445cd748d34970f8b38f3f5`, `339 L`)
- `research_dag.py` (`41029a563b0027385e852d01a5f5ffce8bb4f52a160fca24288cc0b9621ed636`, `2,177 L`)
- `run_s201_check.py` (`eb450e81b4cfe00ed4b7815aa2ba40b5ea83ee383696ab83aeff85a1669473fd`, `772 L`)
- `test_research_dag.py` (`776bd3f2063512a1f7462850e6fa909131e7bbb51c974a78ffd66f2524103b89`, `1,559 L`)
- Upstream references (`12` files in `upstream_refs/`): `aletheia/{audit_check.py,claim_witness.py,cli.py,installer.py,lean_r13b.py,safety.py}` and `adapters/{README.md,claude-code/.claude-plugin/plugin.json,codex/AGENTS.md,codex/README.md,cursor/README.md,cursor/.cursor/rules/aletheia-research.mdc}`.

---

## 2. R1 -> R2 Closure Verification Matrix (`17/21 CLOSED`, `4/21 PARTIAL`, `0 OPEN`)

| R1 ID | R1 Sev | R2 Closure Adjudication & Verified `file:line` Evidence | R2 Status |
| :--- | :--- | :--- | :--- |
| **`S201-H1`** | `HIGH` | `verify_proof_harness_integrity` (`research_dag.py:1516-1527`) emits `RUNNER_DID_NOT_PASS` when `not runner_claimed_pass` and unconditionally emits `RUNNER_STRIPPED_CORE_CHECKS` on `missing or stripped_req` (`test_research_dag.py:1045-1053`). | **CLOSED** |
| **`S201-H2`** | `HIGH` | `check_rtl_bidi_safety` (`research_dag.py:72-76, 923-967`) unconditionally rejects all 12 directional controls (`U+061C`, `U+200E`, `U+200F`, `U+202A..202E`, balanced & unbalanced `U+2066..2069`) (`test_research_dag.py:485-503`; scope vs full `CYA-GAP-01` logged as `R2-L2`). | **CLOSED** |
| **`S201-H3`** | `HIGH` | Whole-doc `primary_excerpt_sha256` (`research_dag.py:506, 516-521`) and `_validate_url_or_path` (`:384-401`) are enforced; **however**, whole-doc factual claims skip content binding (`:552`, `R2-H1`) and numeric/code binding uses raw substring containment (`:531, 545`, `R2-H2`). | **PARTIAL** |
| **`S201-H4`** | `HIGH` | `verify_research_dag` (`research_dag.py:1686-1988`) fails closed on missing/empty `report_text`, `planned_track_ids`, `tracks`, `status`, `dag_nodes`/`dag_edges`, `citations`, `required_claim_ids`, `sources_gathered`, `conflicts`, `unresolved_section`, `reflection` fields, and `harness_integrity` (`test_research_dag.py:1154-1201`). | **CLOSED** |
| **`S201-H5`** | `HIGH` | `_has_unicode_numeric` (`research_dag.py:351`) and `_has_code_syntax` (`:96-108, 380, 479-489`) reject Unicode digits and code patterns on `search_snippet` regardless of `claim_kind` (`test_research_dag.py:1203-1229`; residual forms in `R2-M7`). | **CLOSED** |
| **`S201-H6`** | `HIGH` | `verify_research_dag` (`research_dag.py:1899-1910`) requires `evidence_a/b_doc_id in primary_docs`, `proof_citation_id in verified_spans_by_id`, and `primary_code_or_paper` tier (`test_research_dag.py:1232-1261`; semantic link logged as `R2-M3`). | **CLOSED** |
| **`S201-H7`** | `HIGH` | `_open_dir_nofollow` & `_open_contained_nofollow` (`research_dag.py:1291-1388`) walk every ancestor component from `/` with `O_DIRECTORY \| O_NOFOLLOW` rejecting ancestor & leaf symlinks (`test_research_dag.py:1262-1291`). | **CLOSED** |
| **`S201-M1`** | `MED` | Duplicate IDs rejected across `tracks`, `planned_track_ids`, `dag_nodes`, `dag_edges`, `gap_handoffs`, `citations`, `required_claim_ids`, `sources_gathered`, `conflicts`, `unresolved_section` (`research_dag.py:1636..1897`, `test_research_dag.py:1310-1330`). | **CLOSED** |
| **`S201-M2`** | `MED` | `SubTrackBudget` (`research_dag.py:312-329`) enforces `3..5` default fan-out (unless `narrow_mode <= 2` or `slow_thinking_cap <= 3`), and DAG mode consistency (`:1722-1728`, `test_research_dag.py:669-676, 1332-1341`). | **CLOSED** |
| **`S201-M3`** | `MED` | `verify_research_dag` enforces `NO_COMPLETED_TRACKS` (`:1992`), `NO_PRIMARY_SOURCES` (`:2012`), `UNKNOWN_HANDOFF_TRACK` / `COMPLETED_TRACK_HANDOFF_FORBIDDEN` (`:1758-1762`), `SILENT_DROPPED_TRACK` / `UNPLANNED_TRACK_ID` (`:1784-1790`), and `is_sufficient` (`:1941-1947`). | **CLOSED** |
| **`S201-M4`** | `MED` | `REJUDGE_MISSING_REPO_ROOT` (`research_dag.py:1559`), `REJUDGE_EMPTY_PINS` (`:1555`), and `_verify_git_commit_pin` (`:1421-1466`) work on standard `path/file.lean`; **however**, `:1449-1450` skips noncanonical (`../evil.lean`) and dot/slash-free (`HEAD`, `speclean`) 40-hex keys (`R2-H3`). | **PARTIAL** |
| **`S201-M5`** | `MED` | `strip_comments_and_cr` (`research_dag.py:1029-1268`) handles Lean 4 Char/raw/`s!"..."`/#command/guillemets & 18 trust-escape tokens, and `PATCH_READINESS_REPORT.md:13` delegates upstream auditing to `audit_lean4_source`; **however**, custom `ident!"{sorry}"`, `Grind.BVDecide`, and `decide (config := { native := true })` are missed (`R2-M2`). | **PARTIAL** |
| **`S201-M6`** | `MED` | `_require_nofollow_flags` (`research_dag.py:1271-1279`) fails closed when `O_NOFOLLOW`/`O_DIRECTORY` are missing, and `_read_regular_file_nofollow` (`:2108-2139`) walks all ancestors from `/` (`test_research_dag.py:1510-1521`). | **CLOSED** |
| **`S201-M7`** | `MED` | `PATCH_READINESS_REPORT.md` upstream anchors verified verbatim (`cli.py:106,231`, `safety.py:45-48,1071`, `audit_check.py:1480-1534,1772-1876,1883-1980,2131-2143,2165-2227`, `claim_witness.py:359-384`, `installer.py:23`), and adapters exist; minor anchor polish logged as `R2-L5`. | **CLOSED** |
| **`S201-M8`** | `MED` | `verify_research_dag` (`research_dag.py:1970-1988`) catches `ResearchDagError` on harness subfields (`test_research_dag.py:1524-1556`); **however**, `:1561` sorts `baseline_pins` keys before string validation, crashing with uncaught `TypeError` (`R2-M1`). | **PARTIAL** |
| **`S201-L1..L6`** | `LOW` | All 6 `LOW` items fixed: `insert_reverse_citation_markers` UTF-8 & `claim_id` guards (`:424,605`), lone `\r` (`:226`), `compute_dag_coverage_fractions` bounds/`bool` (`:1614-1623`), scoped RTL HTML/CSS units/inline (`:753-1017`), `_strict_json_equal` bool/int (`run_s201_check.py:69-81`), missing vs out-of-tree & cache normalization (`:1383,1512`, `test_research_dag.py:579-585`). | **CLOSED** |

---

## 3. Adjudicated R2 Findings (`HIGH=3, MED=7, LOW=6`)

### `HIGH` Severity (Blocking PR to `Foundation-0/aletheia`)

1. **`R2-H1` [Muse `H1` + Vibe `L4`, Live-Reproduced] (`S201-H3` PARTIAL) — Whole-document factual/summary claims skip content/word binding.**
   - **Location:** `research_dag.py:552-560` (`CitationSpan.verify_against_bytes`).
   - **Evidence:** When `primary_start_byte` and `primary_end_byte` are omitted (`None`), the word-overlap check at `:552` is skipped. Live reproduction with `claim_kind="factual"`, `claim_text="treatment cures disease"`, `primary_docs={"doc_w": b"weather is sunny today."}`, and both hashes equal to `sha256(doc_w)` returned **`passed=True, gate_reasons=[]`**.
   - **Fix:** Bind content tokens for whole-doc excerpts too, or require explicit `primary_start_byte`/`primary_end_byte` on every `primary_code_or_paper` factual/summary claim.

2. **`R2-H2` [Muse `H2`, Live-Reproduced] (`S201-H3` PARTIAL) — Numeric and code token binding relies on raw substring containment and stopword overlap.**
   - **Location:** `research_dag.py:365-377, 531-560`.
   - **Evidence:** `:533` checks `num_tok in norm_excerpt` (ignoring sign/boundaries) and `:547` checks `ct in excerpt_text` while `:557` passes on any 2-char alphanumeric word overlap. Live reproduction confirmed `claim="94"` (`numeric`) passes against `"Year 1945 category test."`, `claim="-5"` passes against `"+5"`, `claim="`cat` test"` (`code`) passes against `"Year 1945 category test."`, and `claim="result is failure"` (`factual`) passes against `"result is success"`. *(Note: Muse's standalone ``"`cat`"`` example fails `:556` when no other word overlaps; adding `"test"` or omitting offsets reproduces the bypass.)*
   - **Fix:** Tokenize both sides with explicit boundaries, preserve sign/decimal/percent context on numeric tokens, require exact multiset/set containment on code tokens, and ignore stopwords in non-exact factual overlap checks.

3. **`R2-H3` [Muse `H3` + Independently Reproduced] (`S201-M4` PARTIAL) — 40-hex commit pins skip tracked-file and Lean checks for noncanonical or dot/slash-free keys.**
   - **Location:** `research_dag.py:1449-1466` (`_verify_git_commit_pin`).
   - **Evidence:** Line `:1450` gates `git ls-files` and `_open_contained_nofollow` behind `if ok_p and ("/" in key or "." in key):`. Live reproduction on a clean git repository whose `HEAD` matched the pin with `baseline_pins=main_baseline_pins={"../evil.lean": HEAD}`, `{"HEAD": HEAD}`, and `{"speclean": HEAD}` returned **`passed=True, gate_reasons=[]`** in all 3 cases (contrasting with 64-hex pins at `:1574`, which reject `"../x"` as `OUTSIDE_GUARD_PATH_TRAVERSAL`).
   - **Fix:** Require `_canonicalize_rel_parts(key)` to succeed for every pin key (failing closed with `p_code` otherwise), always run `git ls-files --error-unmatch`, and enforce `_open_contained_nofollow` + Lean scanning on regular tracked files.

### `MED` Severity

1. **`R2-M1` [Muse `M1`, Live-Reproduced] (`S201-M8` PARTIAL) — Mixed-type `baseline_pins` keys raise uncaught `TypeError`.**
   - `research_dag.py:1561` evaluates `sorted(set(baseline_pins.keys()) & set(main_baseline_pins.keys()))` before `_require_str(key, ...)`; live test with `{1: "a"*64, "a": "a"*64}` raised uncaught `TypeError: '<' not supported between instances of 'str' and 'int'` out of `verify_research_dag` and `main()`. Validate keys as `str` before sorting.
2. **`R2-M2` [Muse `M2` + Independently Reproduced] (`S201-M5` PARTIAL) — Custom Lean `ident!"{sorry}"`, `Grind.BVDecide`, and `decide (config := { native := true })` evade standalone Lean scanner.**
   - `research_dag.py:132, 1189` only enter interpolation mode for `_LEAN_INTERP_WORDS`; live tests confirmed `def x := custom!"{sorry}"`, `import Std.Internal.Grind.BVDecide`, and `by decide (config := { native := true })` (plus multiline `decide\n +native`) all return `passed=True` (compare `audit_check.py:1420-1445, 1491`). Treat unknown `ident!"..."` with dual-projection scanning and align patterns with `audit_check.py`.
3. **`R2-M3` [Muse `M3` + Independently Reproduced] — `ConflictNode` proof citation need not reference disputed evidence docs or topic.**
   - `research_dag.py:1899-1910`: live test with `evidence_a_doc_id="doc_x"` (`b""`), `evidence_b_doc_id="doc_y"` (`b""`) uncited in `citations`/`sources_gathered` and `proof_citation_id="c1"` (`doc_a`) returned `passed=True`. Require `proof_citation_id` or explicit adjudication binding to disputed evidence/topic.
4. **`R2-M4` [Muse `M4`, Live-Reproduced] — `spec_sources` skips disk parity on missing or noncanonical labels.**
   - `research_dag.py:1536-1547`: live test with `repo_root=Path(td)` and `spec_sources={"specs\\clean.lean": ..., "missing.lean": ...}` returned `passed=True, gate_reasons=[]`. Distinguish explicit virtual labels or fail closed on noncanonical/missing path labels when `repo_root` is set.
5. **`R2-M5` [Muse `M5`, Live-Reproduced] — Unknown keys and silent defaults in `from_dict` / `harness_integrity`.**
   - `research_dag.py:336, 565, 678, 729` silently ignore unknown keys (`primary_start_bye` typo passes `verify_research_dag` in whole-doc mode) and default `claim_kind="factual"` / `fan_out_min=3`; `harness_integrity` also passes `executed_checks=["outside_guard", "rejudge_from_main"]` with empty `referenced_paths` and `baseline_pins=None`. Reject unknown keys and require explicit trust fields.
6. **`R2-M6` [Muse `M6`, Live-Reproduced] — Uncited numeric/code assertions in `report_text` are unchecked.**
   - `research_dag.py:1832`: appending `" Uncited claim: 99.9% accuracy."` to `report_text` without updating `required_claim_ids` passed `verify_research_dag`. Document trusted external extractor assumption or scan uncovered numeric/code assertions in `report_text`.
7. **`R2-M7` [Muse `M7` + Independently Reproduced] — Non-decimal fractions, spelled numbers, and `import sys` / `return val` evade binding/snippet checks.**
   - `research_dag.py:106, 355, 365`: live tests passed `claim="Gain is ½"` and `"Gain is ninety-four"` (`factual`) against `b"Score improved."`, and passed `search_snippet` claims `"import sys"` and `"return val"`. Normalize unambiguous Unicode numerics / reject unsupported numeric forms and tighten `_CODE_SYNTAX_PATTERNS` (`import`/`return` without punctuation).

### `LOW` Severity

1. **`R2-L1` [Muse `L1` + Vibe `L2`, Live-Reproduced] — RTL HTML/CSS coverage gaps.** `<label>النتيجة 123</label>`, `<div dir="rtl" style="unicode-bidi: isolate">النتيجة 123</div>`, single-digit `<div dir="rtl">النتيجة 7</div>`, `[dir="rtl"] { margin: 0 0 0 8px; }`, and `line-height: calc(1)` all return `passed=True` (`research_dag.py:78-94, 753-863`).
2. **`R2-L2` [Muse `L2`, Live-Reproduced] — Narrower hidden-Unicode scope than `CYA-GAP-01`.** `check_rtl_bidi_safety("x = \u200b1\ufeff")` passes; `research_dag.py:72-76` checks only the 12 directional controls vs `safety.py:45-48, 1071` (`U+200B`, variation selectors, tags). Narrow docs or expand sets.
3. **`R2-L3` [Muse `L3`] — Unbounded file reads & git calls without timeouts.** `research_dag.py:1375, 2134` read unbounded bytes and `:1428-1457` invoke `git` without `timeout=`.
4. **`R2-L4` [Muse `L4`] — Predictable `.tmp` open in `_write_lf_atomic`.** `run_s201_check.py:91-97` uses `tmp_path.open("wb")` without `O_CREAT | O_EXCL | O_NOFOLLOW`.
5. **`R2-L5` [Muse `L5`] — Hardcoded `r1_closure_summary` & lakefile anchor phrasing.** `run_s201_check.py:612-619` hardcodes `7/7, 8/8, 6/6` rather than computing from named controls; `PATCH_READINESS_REPORT.md:13` cites `lean_r13b._tokenize_lakefile_lean` alongside `audit_lean4_source` for general Lean lexing. *(Vibe `L1` off-by-one anchor claim refuted on disk: lines `23`, `106`, `231`, `1480`, `1772`, `1883`, `2131`, `2165`, `359` are exact.)*
6. **`R2-L6` [Muse `L6` + Vibe `L3`, Live-Reproduced] — Git FD TOCTOU & permissive local `url_or_path`.** `research_dag.py:1585-1590` closes the FD from `_open_dir_nofollow` before invoking `git -C` by pathname and `:1440-1466` runs `git status` prior to reading `.lean` bytes; `_validate_url_or_path` (`:384-401`) accepts `tel:123` and `C:/x`.

---

## 4. Deterministic CPU-Only Verification & Reproduction Ledger

1. **`3x -I` Parity (`run_s201_check.py --check STAGE1_VERDICT.json` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — `RC=0`, bit-identical stdout (`581 B`, `sha256 = 64e4ee36e795487b4970801187ffe60124afb8f1d2521de988ab3f10cb5358e4`): `overall_verdict="PASS"`, `rederived_eq_verdict=true`, `report_eq_rendered=true`, `r5_must_fail_caught=22/22`, `r5_positive_passed=1/1`, `unittest_tests_run=13`, `prereg_sha256=89cb6bda...`, `verdict_sha256=80f887bc...`, `report_sha256=549f4c19...`, `deterministic_payload_sha256=dfffc15e...`.
2. **`research_dag.py --self-test` & `unittest` (`test_research_dag.py`):**
   - **`PASS`** — `research_dag.py --self-test`: `RC=0`, `payload_sha256=511087df1e8fd13a0c4f6abb2aa933ae96c4ca96c3ad57d809d4b8d4956a71f3` (stdout `243e5f53...`); `test_research_dag.py`: `Ran 13 tests in 0.065s — OK` (`0` skipped).
3. **`aletheia 2.1.0 audit-check` (`--scripts run_s201_check.py test_research_dag.py --safety-scan --include-host-hygiene --strict-ancestors --json`):**
   - **`PASS`** — `RC=0`, `7/7` files scanned, `2/2` R4 scripts `PASS` (`test_research_dag.py` stdout `778365d2...`), `0` bare asserts, `0` CRLF, `0` `__pycache__`, `0` path/host leaks, `0` safety findings, `0` ancestor permission findings, `0` symlinks.
4. **`aletheia 2.1.0 mutate` (`research_dag.py --work-root ... --add-cwd --guards require_dag --test-cmd "python3 -B test_research_dag.py" --max-mutants 0 --workers 4 --json`):**
   - **`PASS`** — `294/294` mutants discovered & killed (`kill_rate_pct = 100.0`, `0` survivors, `null_mutant = passed`).
5. **Upstream Anchors, Read-Only Repo, & R2 Reproductions:**
   - `git -C $HOME/Projects/expedition/publish/aletheia-s168-velocity-engine status --short` empty (`HEAD = 81542364f6ad66bb464bf2e8a06186f0e2060094`); `19/19` upstream anchor lines verified exact (`ok=True`).
   - Live Python `-B` reproductions confirmed `R2-H1` (`whole_doc` factual `"treatment cures disease"` vs `b"weather is sunny today."` -> `True`), `R2-H2` (`"94"` vs `"1945"`, `"-5"` vs `"+5"`, ``"`cat` test"`` vs `"category test"`, `"result is failure"` vs `"result is success"` -> all `True`; standalone ``"`cat`"`` -> `CLAIM_EXCERPT_MISMATCH`), `R2-H3` (`40`-hex `"../evil.lean"`, `"HEAD"`, `"speclean"` -> `True`), `R2-M1` (`{1:..., "a":...}` -> `TypeError`), `R2-M2` (`custom!"{sorry}"`, `Grind.BVDecide`, `decide (config := { native := true })` -> `True`), `R2-M3..M7`, and `R2-L1..L6`.
   - Snapshot deleted post-audit (`SNAP_DELETED=1`, `TARGET_PARITY_OK=1`).
