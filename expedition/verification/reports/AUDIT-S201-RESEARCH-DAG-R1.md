# SOP-11 / SOP-20 R1 External 2-CLI Adversarial Audit Report — Track S201 (`EXP-Q102a` + `BACKFILL-L3` Guard Fusion)

- **Audit Target:** `$HOME/Projects/expedition/track-s201-research-dag/` (`7` files, `2,966` lines) + read-only upstream integration reference `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine` (`HEAD = 81542364f6ad66bb464bf2e8a06186f0e2060094`, `dirty_count = 0`).
- **Upstream Claimed Verdict:** `STAGE1_VERDICT.json` (`e3bab40a7e9437ff3a5bb8a75abd9955a6c635f850e09b061cfad376099f06b5`): `overall_verdict = PASS`, `r5_exact_pass_ratio = 1` (`7/7` must-fail caught, `1/1` positive passed, `0` false positives), `11/11` `unittest`, `4/4` kill gates `PASS`, `172/172` (`100%`) `aletheia mutate --max-mutants 0` kill rate claimed in `PATCH_READINESS_REPORT.md:5`.
- **CPU-Only & Anti-Monoculture Compliance:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` GPU/PyTorch/Claude invocations, `aletheia-s168-velocity-engine` untouched `dirty_count=0`), blind prompts (`BLIND_PROMPT_OK=1`, zero model/vendor/tier/CLI/track/SOP/home-path strings), isolated read-only snapshot `$HOME/.cache/aletheia-snaps/s201_s202_audit/` (`PYTHONDONTWRITEBYTECODE=1`, `0444`/`0555`, `TARGET_PARITY_OK=1`, `SNAP_MANIFEST_OK=28/28`), deleted cleanly post-verdict (**`SNAP_DELETED=1`**).
- **Joint Adjudicated R1 Disposition:** **`FAIL / HOLD UPSTREAM PR PENDING R2 REMEDIATION`** — **`HIGH=7, MED=8, LOW=6`**
  - **Raw External Verdicts:** `muse` (`1.4.25-R9361.1`, `muse-wonder-full-1.0`): **`FAIL | HIGH=7 | MED=9 | LOW=6`**; `vibe` (`3.1.4`, `mistral-large-4-0`): **`NEEDS-FIX | HIGH=1 | MED=4 | LOW=4`**.
  - **Adjudication Summary:** Although the deterministic Stage-1 baseline (`3x -I` `--check` parity, `11/11` `unittest`, `7/7 + 1/1` R5 controls, `172/172` `aletheia mutate`, `aletheia audit-check` with `--scripts`, `13/13` verdict digests, and read-only upstream `HEAD`/`status`) passes cleanly, **all `7` `HIGH` adversarial gate bypasses** raised by `muse` and `vibe` are genuine and directly reproduced on `research_dag.py` (`runner_claimed_pass=False` defeating `runner-strips`, omitted `U+061C`/`U+200E`/`U+200F` and allowed balanced `U+2066..U+2069` isolates in `check_rtl_bidi_safety`, unverified `primary_excerpt_sha256` when primary offsets are omitted, fail-open `.get()` defaults accepting uncited manifests, ASCII/label-only `search_snippet` digit check, unvalidated `RESOLVED_BY_PRIMARY_PROOF` `proof_citation_id`, and final-component-only `repo_root` `lstat`). Vibe's `L2` claim regarding missing `adapters/*/README.md` and `audit_check.py` off-by-one anchors is **refuted** on the full upstream checkout (`codex/README.md` `1,010 B`, `cursor/README.md` `1,320 B`, `.claude-plugin/plugin.json` `528 B`, `.cursor/rules/aletheia-research.mdc` `3,234 B`, and `L1480`/`L1772`/`L2165` match verbatim; `L1772-1850` and `L1883-1970` only truncate block ends).

---

## 1. CLI Provenance & Snapshot Isolation Log

| Verifier CLI | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`28` files) | Usage / Exit | Raw External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** | `muse-wonder-full-1.0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 420 muse exec --model muse-wonder-full-1.0 --prompt-file <BLIND_PROMPT_A_MUSE> --workspace <RO_SNAP_DIR> --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `d9a3624b46294e5a2ca90dc358942d5d9ddf174c86b2a4bdf2f922c98266fee6` (`pkg_a` `7` + `pkg_a_refs` `8` + `pkg_b` `4` + `pkg_b_refs` `9`, `0444`) | `RC=0` (`10` model calls, `0` failed/cancelled, `0` delegation; `21` `read_file` + `12` `search` = `33` tools; `685,347` in / `602,760` cached / `15,934` out / `7,414` reasoning tok; JSONL `1,324,771 B` `9285d4dc...` / text `75 L`, `20,116 B` `47ac4b9c...`) | **`FAIL \| HIGH=7 \| MED=9 \| LOW=6`** |
| **`vibe` (`3.1.4`)** | `mistral-large-4-0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 380 $HOME/.local/bin/vibe --workdir <RO_SNAP_DIR> --model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text --prompt-file <BLIND_PROMPT_A_VIBE>` | `d9a3624b46294e5a2ca90dc358942d5d9ddf174c86b2a4bdf2f922c98266fee6` (`28` files, `0444`) | `RC=0` (`read_file`-only, bash/write/delegation disabled; `38 L`, `5,142 B` text `96d2975d...`) | **`NEEDS-FIX \| HIGH=1 \| MED=4 \| LOW=4`** |

### Audited `Track S201` File Manifest (`TARGET_PARITY_OK=1`, `SNAP_DELETED=1`)
- `PATCH_READINESS_REPORT.md` (`98eec9db61e0ce5f075b44b0a85729256195736291744dc249f59233643a3f77`, `4,506 B`, `25 L`)
- `PREREG_W23_S201_RESEARCH_DAG.json` (`89cb6bdaec37994e23baccc44636ccc64ccea5affc41c0190724c0519513ca35`, `1,052 B`, `30 L`)
- `STAGE1_REPORT.md` (`8627af689ca90aef55091bdfaa8cf5816c4c64078025c2e02ccfcaefc8a076f2`, `3,382 B`, `46 L`)
- `STAGE1_VERDICT.json` (`e3bab40a7e9437ff3a5bb8a75abd9955a6c635f850e09b061cfad376099f06b5`, `5,877 B`, `156 L`)
- `research_dag.py` (`a45e880c654926f3362df208ad6ca7c45b1f07f69505f3078a645190779d16a4`, `56,327 B`, `1,298 L`)
- `run_s201_check.py` (`3955c60abd7dd1accccfc285e12eec6c6c021c8fc0220397ea7e2f7977770a21`, `23,341 B`, `504 L`)
- `test_research_dag.py` (`abcbcff7c3eca8368a38b7e646537aee321f5f061cce4a67809cd2385a929181`, `45,482 B`, `907 L`)
- Upstream references (`8` files in `pkg_a_refs/`): `aletheia/{audit_check.py,cli.py,installer.py,lean_r13b.py,safety.py}` and `adapters/{claude-code/.claude-plugin/plugin.json,codex/AGENTS.md,cursor/.cursor/rules/aletheia-research.mdc}`.

---

## 2. Adjudicated `HIGH` Findings (`7` — Blocking PR Gate)

1. **`S201-H1` [`Muse H5`, Live-Reproduced] — `runner_claimed_pass=False` disables the `runner-strips` gate and returns `PASS`.**
   - **Location:** `research_dag.py:859-862` (`verify_proof_harness_integrity`).
   - **Evidence:** `if runner_claimed_pass and (missing or stripped_req):` skips `RUNNER_STRIPPED_CORE_CHECKS` whenever `runner_claimed_pass=False`. Live reproduction with `required_checks=["outside_guard", "rejudge_from_main"]`, `executed_checks=[]`, `stripped_checks=["outside_guard"]`, `runner_claimed_pass=False` returned **`passed=True, gate_reasons=[]`** (`verdict="PASS"`).
   - **Fix Required:** Fail closed whenever `not runner_claimed_pass` (`RUNNER_DID_NOT_PASS`) AND unconditionally reject `missing or stripped_req` regardless of `runner_claimed_pass`.

2. **`S201-H2` [`Vibe H1` + `Muse H7`, Live-Reproduced] — `check_rtl_bidi_safety` omits `U+061C` / `U+200E` / `U+200F` and permits matched `U+2066..U+2069` isolates.**
   - **Location:** `research_dag.py:66-68, 605-630`; contrast upstream `aletheia/safety.py:45-48, 1071-1105`.
   - **Evidence:** `_OVERRIDE_BIDI` covers only `0x202A..0x202E`, while `0x2066..0x2069` are rejected only when unbalanced (`test_research_dag.py:480` explicitly asserts matched `LRI...PDI` passes). Live reproduction with `U+061C`, `U+200E`, `U+200F`, and `'\u2066admin\u2069'` in Python condition code returned **`passed=True, reasons=[]`** in all 4 cases, strictly weaker than upstream `CYA-GAP-01` (`_BIDI_CODEPOINTS` includes `0x061C`, `0x2066..0x2069`; `_ZERO_WIDTH_CODEPOINTS` includes `0x200E`, `0x200F`).
   - **Fix Required:** Flag `U+061C`, `U+200E`, `U+200F`, and (outside explicit HTML/markup mode or via strict Trojan-Source source-code mode) `U+2066..U+2069` unconditionally, aligning with `aletheia/safety.py:CYA-GAP-01`.

3. **`S201-H3` [`Muse H1` + `Vibe M2`, Live-Reproduced] — `primary_excerpt_sha256` is unverified when primary byte offsets are omitted, and excerpt content is never bound to `claim_text`.**
   - **Location:** `research_dag.py:329-396` (`CitationSpan.verify_against_bytes`).
   - **Evidence:** `primary_excerpt_sha256` is only recomputed inside `if self.primary_start_byte is not None and self.primary_end_byte is not None:`. Live reproduction omitting `primary_start_byte`/`primary_end_byte` and setting `primary_excerpt_sha256="0"*64` returned **`passed=True`**. Even with valid offsets over an unrelated span (`"abc"`), `claim_text` is never compared to the primary excerpt (`url_or_path` is also unchecked).
   - **Fix Required:** Require `primary_start_byte`/`primary_end_byte` on primary citations (or verify `primary_excerpt_sha256 == snapshot_sha256` when whole-doc) and bind extracted numeric/code tokens between `claim_text` and the primary excerpt.

4. **`S201-H4` [`Muse H2` + `Vibe M4`, Live-Reproduced] — Fail-open `.get()` defaults in `verify_research_dag` pass uncited/empty manifests.**
   - **Location:** `research_dag.py:987, 1001, 1046, 1054, 1078, 1108, 1130`.
   - **Evidence:** `citations`, `required_claim_ids`, `conflicts`, `reflection`, `planned_track_ids`, `sources_gathered`, `harness_integrity`, and per-track `status` all silently default when absent. Live reproduction with `citations=[]`, `required_claim_ids=[]`, `sources_gathered=[]` returned **`passed=True`** with `claim_grounding_ratio="0"`, `primary_source_ratio="0"`.
   - **Fix Required:** Require non-empty `citations` / `required_claim_ids` (or gate `claim_grounding_ratio == 1` and `primary_source_ratio > 0`), explicit `status`, `planned_track_ids`, `sources_gathered`, and `reflection`.

5. **`S201-H5` [`Muse H3` + `Vibe M1`] — `search_snippet` numeric/code rejection is ASCII-digit (`[0-9]`) and label-only.**
   - **Location:** `research_dag.py:69, 343, 363` (`_DIGIT_RE = re.compile(r"[0-9]")`).
   - **Evidence:** A `search_snippet` citation with `claim_kind="factual"` containing Unicode digits (e.g., Arabic-Indic `٩٤/١٠٠` or fullwidth `９４`) or digit-free code evades `SNIPPET_ONLY_NUMERIC_CLAIM` because `_DIGIT_RE` checks ASCII `0-9` only (unlike `str.isdigit()` / `\d`) and `"code"` rejection relies on the caller's self-declared `claim_kind`.
   - **Fix Required:** Match Unicode decimal/numeric characters (`any(ch.isdigit() or ch.isnumeric() for ch in claim_text)` or `\d` without `re.ASCII`) and reject code-syntax patterns or unverified `search_snippet` evidence on substantive claims.

6. **`S201-H6` [`Muse H4` + `Vibe M3`, Live-Reproduced] — `ConflictNode` `RESOLVED_BY_PRIMARY_PROOF` accepts nonexistent or snippet `proof_citation_id`.**
   - **Location:** `research_dag.py:490-496, 1098-1106`.
   - **Evidence:** `ConflictNode.__post_init__` checks only `_require_str(self.proof_citation_id, "proof_citation_id")`, and `verify_research_dag` never checks `cf.proof_citation_id in verified_span_ids`, primary source tier, or `evidence_a_doc_id`/`evidence_b_doc_id` presence in `primary_docs`. Live reproduction with `proof_citation_id="nonexistent_claim"` returned **`passed=True, reasons=[]`**.
   - **Fix Required:** Enforce `cf.proof_citation_id in verified_span_ids`, primary-tier span check, and `evidence_a_doc_id`/`evidence_b_doc_id` membership in `primary_docs`.

7. **`S201-H7` [`Muse H6`] — `_open_contained_nofollow` checks only the final component of `repo_root`, missing symlinked ancestors.**
   - **Location:** `research_dag.py:788-797`.
   - **Evidence:** `os.lstat(repo_root)` and `os.open(repo_root, O_RDONLY | o_dir | o_nofollow)` validate only the leaf directory `repo_root` (`test_research_dag.py:784` tests only `sym_root` where the leaf itself is a symlink). If an ancestor directory of `repo_root` is a symlink (e.g. `/tmp/sym_parent/repo`), `os.lstat` and `os.open` traverse it silently.
   - **Fix Required:** Walk ancestor components from `/` with `O_NOFOLLOW` or use `os.path.realpath(repo_root)` equality / ancestor `lstat` verification matching `aletheia audit-check --strict-ancestors`.

---

## 3. Adjudicated `MED` (`8`) & `LOW` (`6`) Findings

### `MED` Findings (`8`)
1. **`S201-M1` [`Muse M1` + `Vibe L1`, Live-Reproduced]:** Duplicate IDs are accepted in `citations` (`claim_id`), `conflicts` (`conflict_id`), `gap_handoffs` (`track_id` silently overwrites), `dag_nodes` (`node_set` collapses duplicates), and `planned_track_ids`. Live check with `required_claim_ids=["c1", "c1"]` and 1 span passed (`claim_grounding_ratio="1/2"`).
2. **`S201-M2` [`Muse M2`]:** `SubTrackBudget` fan-out policy (`3..5` default in `PREREG` `budget_spec`) is self-certified per track (`research_dag.py:255, 1009`); `fan_out_min=1, fan_out_max=12` (`test_research_dag.py:641`) bypasses `3..5` without `narrow_mode`/`slow_thinking_cap`.
3. **`S201-M3` [`Muse M3, M6`, Live-Reproduced]:** Coverage ratios (`compute_dag_coverage_fractions`, `research_dag.py:915, 1151`) are unthresholded (`all tracks FAILED` with handoffs and `is_sufficient=False` passes; `claim_grounding_ratio` can exceed `1`), `GapHandoff.track_id` is not checked against `tracks`/`planned_track_ids`, and a planned track moved solely into `gap_handoffs` is excluded from `total_tracks` (`track_completion_ratio="1"` verified live).
4. **`S201-M4` [`Muse M4`, Live-Reproduced]:** `rejudge-from-main` (`research_dag.py:881-904`) becomes a pure pin-equality no-op when `repo_root=None` (CLI default) and skips live disk re-hashing for 40-hex commit pins even when `repo_root` is given (live check with `40`-hex pin and `sorry` on disk returned `passed=True`).
5. **`S201-M5` [`Muse M5` + `Vibe L3`, Live-Reproduced]:** `strip_comments_and_cr` (`research_dag.py:700-773`) omits Lean `Char` literals (`'"'` toggles `in_str`, leaving subsequent `/- -/` unstripped -> false positive verified live), raw/interpolated strings (`r#"..."#`, `s!"..."`), and unclosed string/guillemet checks, and scans only 5 forbidden tokens vs upstream `lean_r13b.py:31,805` + `audit_check.py:1480-1535` (creating `N0` duplication risk unless fused directly with `lean_r13b.py`).
6. **`S201-M6` [`Muse M7`]:** `getattr(os, "O_NOFOLLOW", 0)` (`research_dag.py:795, 1247`, `run_s201_check.py:71`) degrades silently to `0` on platforms lacking `O_NOFOLLOW`, and `_read_regular_file_nofollow` / `_inspect_upstream_readonly` (`run_s201_check.py:267` `.resolve()`) lack ancestor symlink checks.
7. **`S201-M7` [`Muse M8`]:** Minor `PATCH_READINESS_REPORT.md` & `STAGE1_VERDICT.json` scope/anchor inaccuracies: `validate_pinned_manifest` spans `audit_check.py:1772-1876` (not `1850`), `verify_preregistration_git_dag` spans `1883-1979` (not `1970`), all 4 cited harness symbols live in `audit_check.py` (while Lean stripping already lives in `lean_r13b.py`), and `STAGE1_VERDICT.json` omits `mutate`/`3x -I`/`audit-check` receipts (verified externally below). *(Vibe `L2` asserting missing `adapters/*/README.md` and off-by-one `1479`/`1771`/`2164` was refuted on full upstream disk.)*
8. **`S201-M8` [`Muse M9`, Live-Reproduced]:** Hostile subfield types inside `harness_integrity` (e.g., `spec_sources=[]` raises `AttributeError`, `runner_claimed_pass="yes"` propagates `ResearchDagError` out of `verify_research_dag` instead of populating `gate_reasons`), and `main()` catches only `(ResearchDagError/S201CheckError, OSError)`.

### `LOW` Findings (`6`)
1. **`S201-L1` [`Muse L1`]:** `insert_reverse_citation_markers` (`research_dag.py:432`) raises bare `UnicodeDecodeError` on mid-UTF-8 offsets if called standalone and permits `claim_id` containing `]`/`\n`/BiDi chars.
2. **`S201-L2` [`Muse L2`, Live-Reproduced]:** `parse_strict_json_bytes` (`research_dag.py:174`) checks `b"\r\n"` instead of any `b"\r"`, accepting `b'{"a":1}\r'` (unlike `run_s201_check.py:115`).
3. **`S201-L3` [`Muse L3`]:** `compute_dag_coverage_fractions` (`research_dag.py:915`) allows negative numerators, numerators `> denominator`, and `bool` inputs (`Fraction(True, 1)`).
4. **`S201-L4` [`Muse L4`]:** `check_rtl_bidi_safety` CSS/HTML checks (`research_dag.py:574, 632`) ignore `em`/`px` `line-height` units, exempt an entire document if a single `dir="rtl"` / `unicode-bidi: isolate` appears anywhere, and ignore cascading non-RTL physical CSS rules.
5. **`S201-L5` [`Muse L5`, Live-Reproduced]:** `run_s201_check.py:458-460` uses Python `==` (`{"cpu_only": 1} == {"cpu_only": True}` evaluates `True`), masking `bool`-to-`0/1` JSON type tampering.
6. **`S201-L6` [`Muse L6` + `test_research_dag.py:561`]:** `_open_contained_nofollow` maps plain `ENOENT` to `OUTSIDE_GUARD_OUT_OF_TREE` and `./x` to `OUTSIDE_GUARD_PATH_TRAVERSAL`; `file_bytes_cache` keys on unnormalized `str(ref)`; `run_s201_check.py:130` recounts `iterdir()` post-scan; and `test_research_dag.py:561` checks `assertNotIn("admit", ...)` on a `"sorry"` fixture.

---

## 4. Deterministic CPU-Only Verification & Reproduction Ledger

1. **`3x -I` Parity (`run_s201_check.py --check STAGE1_VERDICT.json` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — `RC=0`, bit-identical stdout (`579 B`, `sha256 = 465e89bc6ad2e2b3e2e33f7a0c48a90833bf014ff3122e5187717152b6a1b167`): `overall_verdict="PASS"`, `rederived_eq_verdict=true`, `report_eq_rendered=true`, `r5_must_fail_caught=7/7`, `r5_positive_passed=1/1`, `unittest_tests_run=11`, `prereg_sha256=89cb6bda...`, `verdict_sha256=e3bab40a...`, `report_sha256=8627af68...`, `deterministic_payload_sha256=9c3fd0da...`.
2. **`aletheia 2.1.0 audit-check` (`--scripts run_s201_check.py test_research_dag.py --safety-scan --include-host-hygiene --strict-ancestors --json`):**
   - **`PASS`** — `RC=0`, `7/7` files scanned, `2/2` R4 scripts `PASS`, `0` bare asserts, `0` CRLF, `0` `__pycache__`, `0` path/host leaks, `0` safety findings, `0` ancestor permission findings, `0` symlinks.
3. **`aletheia 2.1.0 mutate` (`research_dag.py --work-root ... --add-cwd --guards require_dag --test-cmd "python3 -B test_research_dag.py" --max-mutants 0 --workers 4`):**
   - **`PASS`** — `172/172` mutants discovered & killed (`kill_rate_pct = 100.0`, `0` survivors, `null_mutant = passed`).
4. **Verdict & Upstream Digests (`13/13` Match) + Read-Only Repo Check:**
   - All `5` `artifact_sha256s` + `8` `upstream_readonly_inspection.target_file_sha256s` match disk `13/13`; `git -C $HOME/Projects/expedition/publish/aletheia-s168-velocity-engine status --short` is empty (`HEAD = 81542364f6ad66bb464bf2e8a06186f0e2060094`).
5. **Adversarial Bypass Reproductions (`research_dag.py`, Live Python `-B`):**
   - `BiDi` `U+061C`, `U+200E`, `U+200F`, matched `U+2066..U+2069` in code -> `4/4` `passed=True` (`reasons=[]`).
   - `runner_claimed_pass=False` + `stripped_checks=["outside_guard"]` -> `passed=True` (`reasons=[]`).
   - `ConflictNode` `proof_citation_id="nonexistent_claim"` -> `passed=True` (`reasons=[]`).
   - Empty `citations=[]`, `required_claim_ids=[]` -> `passed=True` (`claim_grounding_ratio="0"`, `primary_source_ratio="0"`).
   - Omitted `primary_start_byte`/`primary_end_byte` + `primary_excerpt_sha256="0"*64` -> `passed=True`.
   - Planned track moved solely into `gap_handoffs` -> `passed=True`, `track_completion_ratio="1"`.
   - `40`-hex `baseline_pins` with `sorry` on disk -> `passed=True`; `spec_sources=[]` -> `AttributeError`; `parse_strict_json_bytes(b'{"a":1}\r')` -> `PASSED`.
   - Snapshot deleted post-audit (`SNAP_DELETED=1`, `TARGET_PARITY_OK=1`).
