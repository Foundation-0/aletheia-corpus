# R3 Final Security & Correctness Hardening Receipt — Wave B P0 `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit`)

- **Target Repository:** `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit`
- **Branch:** `feat/cs33-cs34-cite-audit` (base `main @ 5fd1a241a83ad3c151265bd2039a204055e71f4b`)
- **Prior Staged Commit (R2):** `cd4b4c955eeaa716c143c6f575e55a0986f02efb`
- **New Hardened Commit (R3):** `dc66c7bdc1ca66effbd3e8e3d1e883c3e2d64d4f` (`13` files changed, `+1614/-363`; `30` total branch diff files vs `main`)
- **Clean Merge-Tree (`git merge-tree --write-tree main HEAD`):** `8204898b519d8f5b174d694a536781ef1a40557c`
- **Remote Posture:** **STRICT ZERO REMOTE PUSHES / ZERO PRs** (`origin/feat/cs33-cs34-cite-audit` absent; `git status --porcelain --ignored` clean; `0` `__pycache__`, `0` `.pyc`, `0` `.lake`).
- **Execution Posture:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, `$0.00` cloud/GPU spend.
- **Audit Baseline Closed:** `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_R2_DEC04.md` (`3/3` `P0`, `5/5` `P1`, and `6/6` `P2`).

---

## 1. Blocking `P0` Remediation Matrix (`3/3` Closed)

| ID | Finding | Exact Fix Location (`@ dc66c7bd`) | Adversarial Regression Test |
|---|---|---|---|
| **`P0-1`** | Zone-B PDF airlock silent-`CLEAN` via `>>` inside stream-dict literal string `(...)`, hex string `<...>`, or `%...` comment | `aletheia/cite_witness.py`: `_find_preceding_dict` (L514) scans forward `O(span)` skipping balanced `(...)` with `\` escapes, `<...>` hex strings, & `%...` comments; `_find_top_level_dict_value_pos` resolves top-level `/Filter` & `/Length` outside strings/comments/nested dicts; `_extract_pdf_streams_detailed` (L642) fails closed (`ZONE_B_PDF_STREAM_DECODE_ERROR`) whenever a stream lacks a valid preceding dict or has tokens between `>>` and `stream` | `tests/test_cite_witness.py:test_19_p0_1_preceding_dict_strings_hex_comments_and_missing_dict` |
| **`P0-2`** | Zone-B PDF airlock silent-`CLEAN` via embedded `endstream` truncation & unchecked `zlib.decompressobj().eof` | `aletheia/cite_witness.py`: `_parse_stream_length` (L417, direct + indirect `N G R` via `_extract_indirect_int_objects`) & `_locate_stream_end` (L592) honor exact `/Length`, scan past spurious embedded `endstream` / `endstream\nendobj` tokens to the real object-closing `endstream`, and flag `/Length` mismatch/anomalies fail-closed; `_decode_stream_with_filters` (L444) rejects `not decomp.eof` or trailing non-WS `decomp.unused_data` fail-closed | `tests/test_cite_witness.py:test_20_p0_2_stream_length_embedded_endstream_zlib_eof_and_p2_3_a85_bomb` |
| **`P0-3`** | Zone-B PDF airlock silent-`CLEAN` via adjacent `Tj` / small-kern `TJ` word-gluing (`(ET) Tj (Ignore...) Tj`, `[(Paper) -50 (Ignore...)] TJ`) | `aletheia/cite_witness.py`: `_analyze_pdf_content_stream` (L1102) emits three synchronized text views (`spaced_blocks` spacing every distinct `Tj`/`'`/`"`/`TJ` emit & `TJ` string item, `kern_blocks` spacing motion & `<= -120` kerns for split-letter `TJ`, `compact_blocks` raw-concatenated for per-letter `Td` runs); `scan_pdf_zone_b_airlock` scans all distinct surfaces across all 3 views | `tests/test_cite_witness.py:test_21_p0_3_adjacent_tj_and_small_kern_tj_word_gluing_and_splitting` |

---

## 2. Material `P1` Remediation Matrix (`5/5` Closed)

| ID | Finding | Exact Fix Location (`@ dc66c7bd`) | Adversarial Regression Test |
|---|---|---|---|
| **`P1-1`** | Uncaught `ValueError` crash on multi-hyphen citation range `[1-2-3]` | `aletheia/cite_witness.py`: `audit_reference_identifiers` (L2153) safely splits hyphen/en-dash segments, emits structured `MALFORMED_CITATION_RANGE` finding on multi-hyphen ranges, records numeric components for dangling-key checks, and sorts keys without bare `int()` | `tests/test_cite_witness.py:test_22_p1_1_multi_hyphen_citation_range_no_valueerror` |
| **`P1-2`** | CS-34 intra-sentence rule-doc framing smuggling (`CS-34 detects premature closure; strong promising signal, verdict FALSIFIED...`) | `aletheia/law2b_rescue_guard.py`: expanded `_CLAUSE_SPLIT_RE` (L67) for `;`, `:`, `--`/`—`/`\|`, comma/conjunction boundaries + added `_EXPLICIT_STUDY_VERDICT_RE` (L77) so clauses containing explicit study/verdict declarations are never dropped as rule-doc framing | `tests/test_law2b_rescue_guard_r5.py:test_08_r3_p1_2_intrasentence_rule_doc_smuggling_and_p2_5_p2_6` |
| **`P1-3`** | `diagnose.py` legacy directory `rglob` + `Path.read_text()` FIFO hang & symlink escape | `aletheia/_strict_zone_b.py`: added `walk_regular_files_nofollow` (L490) using `O_RDONLY\|O_DIRECTORY\|O_NOFOLLOW\|O_CLOEXEC` + `O_RDONLY\|O_NOFOLLOW\|O_NONBLOCK\|O_CLOEXEC` + `lstat`/`fstat` `(st_dev, st_ino)` & `S_ISREG` checks; `aletheia/diagnose.py`: replaced all `rglob`/`.read_text()`/`.is_file()` scans with `_safe_walk_texts` (L261) + `os.path.lexists`/`open_regular_file` | `tests/test_sop12_guard_r5.py:test_08_r3_p1_3_diagnose_fifo_nonblocking_and_symlink_escape_rejected` |
| **`P1-4`** | PDF visual-stealth `q`/`Q` stack omissions, zero-axis/singular `Tm`/`cm`, `1 Tr` stroke-only `RG`/`G`, `cs`/`sc`/`scn`, & near-matching background fill | `aletheia/cite_witness.py`: `_analyze_pdf_content_stream` (L1102) tracks full PDF graphics state stack (`fill_color`, `stroke_color`, `fill_cs`, `stroke_cs`, `fill_alpha`, `stroke_alpha`, `ctm`, `font_size`, `tr_mode`, `text_horiz_scale`, `text_leading`, `bg_fill_rgb`), exact `Decimal` affine matrix composition `R = Tm * CTM` checking X/Y axis norms & determinant `|ad-bc|` + `Tz`, `RG`/`G`/`K`/`CS`/`cs`/`SC`/`sc`/`SCN`/`scn` operators, `Tr` mode-aware fill/stroke visibility (`1`/`5 Tr` stroke-only, `2`/`6 Tr` dual), and L-infinity RGB distance `< 0.08` against `bg_fill_rgb` | `tests/test_cite_witness.py:test_23_p1_4_and_p2_1_p2_2_p2_4_p2_6_pdf_visual_stealth_hardening` |
| **`P1-5`** | `run_cite_audit` vacuous `PASS` on partial/empty manifests (`axiom_log`-only, `{}` , missing paired fields) | `aletheia/cite_witness.py`: `audit_lean_citation_claim` (L2683) executes `scan_lean_citation_source` on `axiom_log`-only inputs; `run_cite_audit` (L2986) enforces `_ALLOWED_MANIFEST_KEYS`, paired key dependencies (`body_text`->`references`, `coordinate_claims`/`citation_queries`/`index_mode`<->`document_text`), non-empty targets, `axiom_log` wiring, and `manifest_pillars > 0` (`INVALID_MANIFEST` fail-closed `rc=2`) | `tests/test_cite_witness.py:test_24_p1_5_partial_and_empty_manifests_fail_closed` |

---

## 3. Hardening `P2` Closures (`6/6` Closed)

- **`P2-1`:** `cm` multiplies cumulatively into 2D affine `ctm` via `_mat_mul` (`30x` `0.9 0 0 0.9 0 0 cm` + `12 Tf` triggers `ZONE_B_PDF_MICRO_FONT_TEXT`).
- **`P2-2`:** `Td`/`TD`/`T*`/`'`/`"`/`TL` and `cm` translations update effective text position `(R[4], R[5])` (`1 0 0 1 100 100 Tm 0 20000 Td`, `cm` translation, and `TL T*` trigger `ZONE_B_PDF_OFFPAGE_TEXT`).
- **`P2-3`:** `ASCII85Decode` computes exact decoded output byte budget (`z` = 4 B, 5-tuple = 4 B, trailing `k>=2` = `k-1` B) BEFORE calling `base64.a85decode`, rejecting `z`-expansion bombs pre-allocation.
- **`P2-4`:** `_extract_low_alpha_gstates` (L1520) parses inflated `/ObjStm` objects via `_extract_objstm_objects` and scans `/ObjStm` `/ExtGState` dictionaries & `/ca`/`/CA <= 0.05` entries.
- **`P2-5`:** Tightened `_FENCE_EXAMPLE_FRAMING_RE` in both `sop12_guard.py` (L56) and `law2b_rescue_guard.py` (L63) so bare `"example"`/`"demo"`/`"template"` no longer suppress fenced stalls or premature closures.
- **`P2-6`:** Replaced inert `store_true, default=True` pairs with argparse `add_mutually_exclusive_group()` + `set_defaults(...)` in `cli.py`, `sop12_guard.py`, `law2b_rescue_guard.py`, `verify_sop12_formal.py`, and `verify_law2b_formal.py`; set `"fixedToolchain": true` in both Lean `lake-manifest.json` files and enforced `mf["fixedToolchain"] is True` (with self-test controls); added fail-closed `ZONE_B_PDF_OBJECT_LIMIT_EXCEEDED` on `> MAX_PDF_OBJECTS` truncation in `_extract_pdf_indirect_objects_detailed` (L745).

---

## 4. Full Deterministic Verification Gate Receipts (`@ dc66c7bd`)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **`3x -I` `tests/run_all.py`** | `python3 {-I -B, -I -O -B, -I -B -W error} tests/run_all.py` | **PASS — `436/436` OK**, `mutation_self_check_r5=13/13 (100.0%)`, `bare_asserts=0/0`, 3x bit-identical SHA-256 `69ce25e13bf556dc04caf52e3bcdbccbb77548e9eef2030479bab59afe0037b3` |
| **`3x -I` Regression Suites & Demo** | `test_cite_witness` (`24`), `test_sop12_guard_r5` (`8`), `test_law2b_rescue_guard_r5` (`8`), `worked_resonance_cycle/run_demo.py` | **PASS** in all 3 `-I` modes (`0` failures, `0` warnings); demo 3x SHA-256 `0d34af2f39fb19fea39fc3c2b01b980141428bec404118cb75febe944bc1c3be` |
| **`aletheia mutate` (`--max-mutants 0`)** | `cite_witness.py` (`--guards require_cite`), `sop12_guard.py`, `law2b_rescue_guard.py` (`--guards law2b_require`) | **PASS — `100.0%` KILL RATE, `0` SURVIVORS:** `cite_witness` **`143/143`**, `sop12_guard` **`8/8`**, `law2b_rescue_guard` **`22/22`** (`null_mutant="passed"` on all 3) |
| **`3x -I` Live Lean `4.36.0` (`Sop12ZeroDrop`)** | `verify_sop12_formal.py --live-lean`, `--live-lean --self-test`, `--static-only` | **PASS** — `passed=true`, `kernel_verified=true`, `lake_build_rc=0`, `leanchecker_fresh_rc=0`, `11/11 []` axioms, 3x SHA-256 `3562bd90e199f41edd6a4b2ab9069db10db46bbdcb06646b0f838858c17d87cd`; `--live-lean --self-test` `20/20` PASS; `--static-only` `rc=1` |
| **`3x -I` Live Lean `4.36.0` (`Law2bTransformRescue`)** | `verify_law2b_formal.py --live-lean`, `--live-lean --self-test`, `--static-only` | **PASS** — `passed=true`, `kernel_verified=true`, `lake_build_rc=0`, `leanchecker_fresh_rc=0`, `11/11 []` axioms, 3x SHA-256 `adb494908f5a4b35c8a801a08f38bdd0cb836803fb514b139ad02a344a46b396`; `--live-lean --self-test` `21/21` PASS; `--static-only` `rc=1` |
| **CLI Self-Tests & `audit-check`** | `sop12-check`/`law2b-check`/`cite-audit --self-test`; `30/30` diff files `--safety-scan --include-host-hygiene`; both Lean studies `--lean-audit --safety-scan --include-host-hygiene`; full `836`-file repo `audit-check .` | **PASS** — all 3 CLI self-tests `self_test_passed=true`; `30/30` diff files `PASS` (`0` fails); both Lean studies `PASS` (`0` findings); full repo `PASS` (`0` CRLF, `0` pycache, `0` `.lake`, `0` leaks, `0` bare asserts, `0` JSON errors) |
