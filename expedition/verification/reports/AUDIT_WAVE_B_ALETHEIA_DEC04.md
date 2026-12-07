# Blinded Multi-Architecture External Audit Report — Wave B P0 `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit`)

- **Audit Target:** Staged local public-repo branch `feat/cs33-cs34-cite-audit @ 304de16ea6bfb1f185fe36a378d90d1cc8960161` in `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit` (base `main @ 5fd1a241a83ad3c151265bd2039a204055e71f4b`, `27` changed/added files, `+7719/-88`; receipt `$HOME/Projects/expedition/scratch/WAVE_B_ALETHEIA_STAGE_RECEIPT.md`).
- **Repository Posture:** Strictly read-only (`0` repo edits, `0` remote pushes, `0` PRs; working tree clean post-audit). CPU-only (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, `$0.00` cloud/GPU spend, strict `H4` zero-Claude compliance.
- **Timestamp (UTC):** `2026-12-04T20:26Z`
- **Blinded Prompt Provenance:** `PROMPT_R1.md` (`100` lines, `12,004 B`, `sha256:081a15235af3acdf426b480c17add650e96b5ad71911375563a999d4250f39ac`; `0` model/vendor/tier/CLI names, `0` hints to pass, `aletheia audit-check --safety-scan --include-host-hygiene` `PASS` with `0` findings).
- **Snapshot Isolation & Cleanup Receipt:** Isolated read-only (`chmod -R a-w`) copy of all `27` changed/added files + `3` context files (`README.md`, `aletheia/_strict_zone_b.py`, `aletheia/strict_io.py`) + `MODIFIED_FILES_DIFF.patch` (`1,157` lines) staged at `$HOME/.cache/aletheia-snaps/wave_b_aletheia_audit/r1/` (`0` `__pycache__`/`.pyc`). Post-audit parity verified `30/30` files (`mismatches=0`) against commit `304de16ea6bfb1f185fe36a378d90d1cc8960161`. Snapshot tree and parent `$HOME/.cache/aletheia-snaps/wave_b_aletheia_audit/` unwrite-protected, deleted, and `rmdir`'d cleanly post-verdict.

---

## 1. External Multi-Architecture Auditor Summary & Final Adjudicated Verdict

**All three independent non-Gemini architectures returned `VERDICT: FAIL`**, and host deterministic reproduction confirmed the release blockers and material defects in the newly introduced `cite_witness.py` engine, `_strict_zone_b.py`, `sop12_guard.py`, `law2b_rescue_guard.py`, `verify_*_formal.py`, and `cli.py` wiring — while independently confirming that the **Lean `4.36.0` formal proofs (`Sop12ZeroDrop.lean`, `Law2bTransformRescue.lean`), the 4 patched `_step_dir_nofollow` / `_open_dir_chain` TOCTOU modules, and public-repo leak hygiene are sound**.

| Auditor # | CLI / Model | Mode & Flags | Outcome | Reported Verdict & Counts | Raw Log Size & SHA-256 |
|---:|---|---|---|---|---|
| 1 | `vibe` / `mistral-large-4-0` | `ext_worker_run.py --read-only --thinking low --scope systems --timeout 360` (`48` `read_file` responses, `6` turns) | `rc=0`, `172.7s`, `homing=ORBITING p_fail=0.22 score=+0.56` | **`FAIL`** (`P0=1 \| P1=5 \| P2=7`) | `671,768 B` (`2,695L`), `20c9f2cc0f4ec2b95b7c7df161bcd0a984c245803e0d63e82cb7c58006eccb9c` |
| 2 | `hermes` / `tencent/hy4` | `ext_worker_run.py --scope systems --timeout 1200` (`read_file`-only per RO snapshot + prompt constraint) | `rc=0`, `713.3s`, `homing=ORBITING p_fail=0.17 score=+0.66` | **`FAIL`** (`P0=4 \| P1=14 \| P2=9`) | `43,135 B` (`582L`), `f90af27896c84df3b03a283fe5da429b27040ddcc5233230de638ffdb89363ea` |
| 3 | `qwen` / `qwen4-max` | `ext_worker_run.py --read-only --scope systems --timeout 1200` (`64` `read_file` calls, `41` turns) | `rc=0`, `1037.1s`, `homing=CONVERGING p_fail=0.10 score=+0.80` | **`FAIL`** (`P0=2 \| P1=14 \| P2=8`) | `546,168 B` (`108L`), `3e85406faa6d8e8aaa6c3957ce84932c4379f27be4e8304b60a5c599f226f0af` |

- **Final Adjudicated Verdict:** **`FAIL`** (**HOLD PUSH / HOLD PR**) — **`P0: 4 | P1: 13 | P2: 7`** (every `P0` and `P1` defect below was directly reproduced on host after external audit extraction).

---

## 2. Independent Host Deterministic Verification Receipts (`0` Repo Edits, `0` GPU)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **Git Tree & Merge-Tree** | `git status --porcelain --ignored`; `git merge-tree --write-tree main HEAD` | Clean tree (`0` untracked/ignored); clean merge tree `9e1a9f0b5d8f0c772658a150d6ae275fbd495f1d` |
| **`3x -I` `tests/run_all.py`** | `python3 {-I -B, -I -O -B, -I -B -W error} tests/run_all.py` | **PASS — `420/420` OK** in all 3 modes (`66.091s`/`60.849s`/`61.801s`), bit-identical SHA-256 `2ec24b8d992b1f6237d434e428d381eb40f7dca17ca413f995405f39b526305e`, `aletheia_pkg_bare_asserts=0`, `tests_bare_asserts=0` |
| **`3x -I` `test_cite_witness.py` & R5 Suites** | `python3 {-I -B, -I -O -B, -I -B -W error}` on `test_cite_witness.py` + `6` suites (`-I -B -W error`) | **PASS** — `cite_witness` `13/13` (`0.033-0.035s`), `sop12_guard_r5` `5/5`, `law2b_rescue_guard_r5` `6/6`, `continual_toroid_flow_r5` `6/6`, `v21_claim_witness` `14/14`, `v21_magnetic_field` `8/8`, `v21_zone_b_fuzzer` `19/19` |
| **`3x -I` Worked Demo** | `examples/worked_resonance_cycle/run_demo.py` (`3x -I`) | **PASS** — 3x bit-identical SHA-256 `98355c2e84a7b030bf2b132c76159ff18ce34ff6da691dd8e70194e0ee75bfdb` |
| **`aletheia mutate`** | `cite_witness.py` (`--guards require_cite`), `sop12_guard.py`, `law2b_rescue_guard.py` (`--guards law2b_require`), `--max-mutants 0` | **PASS** — `73/73` (`cite_witness`), `12/12` (`sop12_guard`), `25/25` (`law2b_rescue_guard`), `0` survivors, `null_mutant="passed"` |
| **Isolated Lean `4.36.0` (`3x -I --live-lean`)** | Temp copies of `studies/aletheia_{sop12,law2b}_formal` (`lake build` + `leanchecker --fresh` + `#print axioms`) | **PASS** — `SOP-12` `11/11` literal `[]` (`d9b784e5d65107ab80ee4c26a886328436226ccaeb8f2ca85cbe65d7b652ca2a`, `--self-test 9/9`); `Law 2b` `11/11` literal `[]` (`bdc8d3bf06c132acd2265431fe7b52571b356d2b3ed50f95b7cdc094b2d7e9f8`, `--self-test 10/10`); both `lake_build_rc=0`, `leanchecker_fresh_rc=0` |
| **CLI Self-Tests, `diagnose` & Plugin** | `sop12-check`/`law2b-check`/`cite-audit --self-test`; `diagnose --check-sop12 --check-law2b`; `agy plugin validate --strict` | **PASS** — self-tests (`8/9`, `4/4`, `7/7`) `True`; `diagnose` `CS-12/33/34 CLEAR (risk=0)`; plugin validation `PASS` |
| **`audit-check` Hygiene & Leak Gate** | `aletheia-s168` `audit-check` on `27/27` files (`--safety-scan --include-host-hygiene`), `836`-file repo CI, `--lean-audit` on both studies | **PASS** — `27/27` files `True`, `836`-file repo `0` leaks/CRLF/pycache/asserts, both Lean studies `clean=True` |

---

## 3. Adjudicated Blocking `P0` Findings (`4` — Host-Reproduced)

### `P0-1`: Quadratic `O(N^2)` Regex Backtracking DoS in `cite_witness.py` PDF Scanners
- **Sources:** `vibe P0-1`, `qwen P0-1`, `hermes P2-5` (**Confirmed; Host-Reproduced**).
- **Location:** `aletheia/cite_witness.py:154` (`_PDF_STREAM_RE`), `:163` (`_PDF_BT_ET_RE`), `:213` (`_extract_pdf_streams`), `:245` (`_extract_pdf_text_blocks`).
- **Defect:** Both regexes use unbounded lazy `.*?` with `re.DOTALL` across up to `MAX_CITE_FILE_BYTES` (`16 MiB`) or `MAX_DECOMPRESSED_STREAM_BYTES` (`8 MiB`). When an input repeats opening tokens (`b"<< "` without `>> stream`, or `b"BT "` without `ET`), `finditer` rescans to EOF per start token in `O(N^2)` time. (Host also tested `_PDF_FILESPEC_RE` at `:158-161` on `<< ` and `<< /Type /Filespec << ` and verified it remained linear `~0.00036s` at `n=4000`, so the verified quadratic DoS resides in `_PDF_STREAM_RE` and `_PDF_BT_ET_RE`.)
- **Host Reproduction:**
  - `cw._extract_pdf_streams(b"%PDF-1.7\n" + b"<< " * n)`: `n=500 -> 0.002409s`, `n=1000 -> 0.010034s`, `n=2000 -> 0.040778s`, `n=4000 -> 0.161977s` (`4.0x` per `2x` length); `cw.audit_pdf_supplements` on `30 KB` (`n=10000`) took **`1.1039s`**, extrapolating to hours at `16 MiB`.
  - `cw.scan_pdf_zone_b_airlock` on a `FlateDecode`-compressed stream of `10,000` `"BT "` tokens (`30 KB` inflated) took **`1.2398s`** (`_PDF_BT_ET_RE`: `n=1000 -> 0.012933s`, `n=8000 -> 0.842735s`).
- **Required Fix:** Replace `_PDF_STREAM_RE` and `_PDF_BT_ET_RE` with deterministic single-pass `bytes.find` / state-machine tokenizers bounded by strict linear byte/object budgets.

### `P0-2`: Missing `O_NONBLOCK` FIFO Hang DoS + Leaf-Only `O_NOFOLLOW` Ancestor Symlink Escape in Guards & Verifiers
- **Sources:** `qwen P0-2`, `qwen P1-13`, `hermes P0-2`, `vibe P2-1` (**Confirmed; Host-Reproduced**).
- **Location:** `aletheia/sop12_guard.py:451-475` (`_read_regular_utf8`), `aletheia/law2b_rescue_guard.py:395-420` (`_read_regular_utf8`), `studies/aletheia_sop12_formal/verify_sop12_formal.py:118-140` (`read_regular_bytes`), `studies/aletheia_law2b_formal/verify_law2b_formal.py:127-148` (`read_regular_bytes`).
- **Defect:** All four readers invoke `os.open(str(path), os.O_RDONLY | O_NOFOLLOW | ...)` directly on the full path without `O_NONBLOCK` and without ancestor `O_DIRECTORY | O_NOFOLLOW` `dir_fd` traversal (`lstat` + `fstat` `(st_dev, st_ino)` parity). Consequently: (1) a FIFO at the target path blocks `os.open` indefinitely before `os.fstat(fd)` executes; (2) any symlinked parent directory is silently traversed even on a standard Linux kernel.
- **Host Reproduction:**
  - `os.mkfifo(fifo)` passed to `sop12_guard.diagnose_sop12_board(fifo)` hung until subprocess timeout (`TimeoutExpired` at `1.0s` -> `sop12_fifo_hangs=True`).
  - `sym_dir -> real_dir` followed silently by both `sop12_guard.diagnose_sop12_board(sym_dir / "board.jsonl")` (returned `ALERT` reading target) and `law2b_rescue_guard.diagnose_law2b_report(sym_dir / "board.jsonl")`.
- **Required Fix:** Add `O_NONBLOCK | O_CLOEXEC` and use the branch's hardened ancestor `dir_fd` walker (`lstat` + `O_DIRECTORY | O_NOFOLLOW` + `fstat` `(st_dev, st_ino)` parity) across all four readers.

### `P0-3`: `_strict_zone_b.open_regular_file` Lacks `lstat`/`fstat` Parity & `O_CLOEXEC` Under Branch gVisor Threat Model
- **Sources:** `hermes P0-3` (**Confirmed; Host-Reproduced**).
- **Location:** `aletheia/_strict_zone_b.py:175-188` (`dir_flags`, `file_flags`, `_read_fd_or_resolve`), inherited by all 6 inputs in `aletheia/cite_witness.py:112-147, 1353-1400`.
- **Defect:** While this branch explicitly hardened `claim_witness.py`, `flow_audit.py`, `magnetic_field_v21.py`, and `zone_b_fuzzer.py` against VFS implementations where `O_DIRECTORY | O_NOFOLLOW` silently follows symlinks (tested via mocked `os.open` stripping `O_NOFOLLOW`), `_strict_zone_b.py` still relies solely on `O_NOFOLLOW` without `lstat` pre-checks, `fstat` `(st_dev, st_ino)` identity verification, or `O_CLOEXEC`.
- **Host Reproduction:** Under the exact simulated gVisor mock from `tests/test_v21_zone_b_fuzzer.py:1601` (`os.open` stripping `O_NOFOLLOW`), `cite_witness.read_regular_bytes_nofollow(sym_dir / "paper.pdf")` and `read_regular_bytes_nofollow(sym_f)` both returned raw file bytes instead of raising a symlink error.
- **Required Fix:** Mirror `_step_dir_nofollow` / `_open_dir_chain` (`lstat` pre-check + `O_CLOEXEC` + `fstat` `S_ISLNK`/`st_dev`/`st_ino` parity on every ancestor and leaf) inside `aletheia/_strict_zone_b.py`.

### `P0-4`: Zone-B PDF Airlock (`cite_witness.py`) Multiple Concrete Silent-`CLEAN` `QUARANTINE` Bypasses
- **Sources:** `hermes P0-4`, `vibe P1-1..3`, `qwen P1-1..4` (**Confirmed; Host-Reproduced**).
- **Location:** `aletheia/cite_witness.py:154-250, 1079-1086, 1173-1203, 1223-1324`.
- **Verified Silent-`CLEAN` (`passed=True`, `airlock_verdict="CLEAN"`) Evasion Payloads (All Host-Reproduced):**
  1. **Silent `zlib.error` stream drop (`:229-230`):** Multi-filter stream `/Filter [/ASCII85Decode /FlateDecode]` or corrupted zlib stream raises `zlib.error` -> `continue` drops the entire stream from `streams` without quarantining or scanning its text (`passed=True`).
  2. **Hex-escaped `/FlateDecode` (`:216`):** `/Filter /F#6cateDecode` fails literal `b"/FlateDecode" in sdict`; compressed injection is appended uninflated and missed (`passed=True`).
  3. **CR-only `stream\r...\rendstream` (`:154`):** `_PDF_STREAM_RE` requires `\r\n|\n`, ignoring CR-only delimiters (`passed=True`).
  4. **Hex & octal PDF strings (`:164, 168-199, 246`):** `<6967...> Tj` hex strings and `(\151\147...) Tj` octal escapes are unparsed/mis-decoded (`passed=True`).
  5. **Early `\bET\b` termination & word-joined `Tj` (`:163, 247`):** Literal `(ET) Tj` inside `BT ... ET` stops text extraction before subsequent `( ... ) Tj` blocks; per-word `(Token1) Tj 40 0 Td (Token2) Tj` joins as `"Token1Token2"` without whitespace (`passed=True`).
  6. **Compressed `/ObjStm` & hex-escaped active actions (`:1086, 1231`):** `_PDF_ACTIVE_SCRIPT_RE` scans only raw `data` (missing `/ObjStm`-compressed `/JS`), skips hex PDF names (`/Open#41ction << /S /J#53 >>`), and omits `/SubmitForm`, `/ImportData`, `/GoToR`, `/RichMedia` (`passed=True`).
  7. **Visual stealth gaps (`:1079, 1173-1203`):** `7 Tr` (invisible clip mode), `0.01 0 0 0.01 ... Tm` + `12 Tf` scaled micro-font, `'`/`"` text-showing operators (`(Hidden) '`), `ca 0`/`CA 0` ExtGState opacity, and non-white matching fill (`0 g`) all pass (`passed=True`).
- **Required Fix:** Replace regex stream/text parsing with a linear PDF lexer supporting `#XX` PDF names, `<...>` hex and `\ddd` octal strings, `'`/`"`/`TJ` operators with token separation, `Tm`-scaled font size, `7 Tr`, `ca`/`CA`, active-action scanning across inflated streams/object streams, and fail-closed `QUARANTINE` on malformed/unsupported `/Filter` streams.

---

## 4. Adjudicated Material `P1` Findings (`13` — All Host-Verified)

1. **`P1-1` — Lean 4 Static Scanner (`cite_witness.py:817-896`) Soundness Bypasses Confirmed Against Live Lean `4.36.0` (`hermes P1-3`, `qwen P1-11`, `vibe P1-4`):**
   - `strip_lean_comments_and_literals` fails to parse Lean raw strings (`def s : String := r#"\"#\naxiom backdoor : False` **compiles `rc=0` in live Lean `4.36.0`** while `\"` keeps the fake string open, yielding `scan_lean_citation_source` `passed=True`!), omits `s!"{...}"` interpolations (`def s : String := s!"hello {(sorry : Nat)}"` **compiles `rc=0`, `passed=True`**), blanks the remainder of the file silently on unclosed `/-` or `"` (`/- \n axiom forged : False` -> `passed=True`), and `_LEAN_AXIOM_DECL_RE` requires line start (`def ok : Nat := 1 axiom backdoor : False` **compiles `rc=0`, `passed=True`**).
2. **`P1-2` — `verify_sop12_formal.py` & `verify_law2b_formal.py` Statement Non-Binding, Static-Pass & `lakefile.lean` Gaps (`hermes P0-1, P1-14`, `qwen P1-12` — Adjudicated `P1` since the staged `.lean` proofs themselves are verified non-vacuous and `leanchecker --fresh RC=0`):**
   - `audit_lean_source` validates only theorem names and a token set (the self-test's `clean_dummy` replaces all 11 theorems with `: True := True.intro` — host verified `verify_sop12_formal.py --live-lean` returns `passed=True` on 11 `True := True.intro` stubs!).
   - Default `live_lean=False` returns `"passed": True` without running Lean (`axiom_verification_mode: "not_run_static_mode"`); `FORBIDDEN_LEAN_KEYWORDS` omits `sorryAx`, `ofReduceBool`, `trustCompiler`, `bv_decide`, `partial`, `macro`; `audit_project_config` ignores `lakefile.lean` (which takes Lake precedence over `lakefile.toml` — host confirmed planted `lakefile.lean` passes); `lake-manifest.json` uses plain `json.loads`; `SOP12_LEAN_BIN`/`LAW2B_LEAN_BIN` env vars allow toolchain binary spoofing; malformed TOML/JSON/UTF-8 raises uncaught exceptions.
3. **`P1-3` — Phantom-Supplement Gate Forgeable (`cite_witness.py:273-372`, `hermes P1-2`, `vibe P1-5`):**
   - Fake `/Type /Filespec /F (proof.zip) /EF << /F 999 0 R >>` with no backing object 999 returns `passed=True` (`phantom_supplement=False`); hex-escaped `/T#79pe /Filespec` evades `ORPHAN_FILESPEC` (`passed=True`); `/Subtype /EmbeddedFile` regex counts raw tokens anywhere.
4. **`P1-4` — Repo Metadata Gate Type & Omission Bypasses (`cite_witness.py:973-1035`, `hermes P1-4`, `qwen P1-9`):**
   - `{"repo":"org/x","private":1,"license":false,"ci_conclusion":"success"}` returns `passed=True` (`0` findings); omitting both `cited_commit` and `head_commit` skips pin verification cleanly.
5. **`P1-5` — Untrusted Manifest Weakens `--require-zero-axioms` & Crashes Uncaught (`cite_witness.py:592-612, 1434-1436`, `cli.py:542-568`, `hermes P1-1`, `qwen P1-10`):**
   - `"require_zero_axioms": false` inside an audited manifest overrides CLI `--require-zero-axioms=True` (`passed=True` on `[propext]`). Non-string `"axiom_log": 123`, `"expected_quote": 123`, or non-iterable `"claimed_numbers": 123` raise uncaught `TypeError`/`AttributeError` crashing `cli.main`.
6. **`P1-6` — Numeric/Sign Conservation Gaps (`cite_witness.py:382, 604-612`, `qwen P1-14`):**
   - `_NUMERIC_TOKEN_RE` splits `1.5e-3` into `['1.5', '3']`, strips Unicode minus `−12.5%` (`U+2212`) to `'12.5%'`, and extracts `'5'` from `'foo-5'`.
7. **`P1-7` — Homoglyph, Combining-Mark & Split-Word Evasion Across Airlock & Guards (`cite_witness.py:1132-1170`, `sop12_guard.py:264-277`, `law2b_rescue_guard.py:352-358`; `hermes P1-7`, `qwen P1-5`, `vibe P2-3`):**
   - Cyrillic/Greek homoglyphs (`\u0456gn\u043ere...`, `\u0405hould I di\u0455patch...`), non-stripped `Mn`/`Me` marks in guards, and exotic apostrophes bypass detection (`CLEAN`/`CLEAR`).
8. **`P1-8` — CS-33 Fenced-Code, Mixed-Clause & Quoted-Rule-Doc Bypasses (`sop12_guard.py:56-57, 288-301, 359, 390-415`; `hermes P1-5, P1-6`, `qwen P1-6`, `vibe P2-4`):**
   - Fenced-only stalls (` ```Should I proceed...``` `), mixed single-sentence stalls (`"Should I dispatch ... and also merge PR #42 into main?"`), and mixed quoted-doc + unquoted stalls (`'CS-33 detects "Want me to queue this" — anyway want me to queue this?'`) all return `CLEAR`.
9. **`P1-9` — CS-33 Spoofed Tool-Call Suppression, Unnormalized Board Agent & Structured Transcript Skip (`sop12_guard.py:304-342, 416, 489-494, 531-559`; `hermes P1-8, P2-7`):**
   - An unverified `tool_calls` entry clears `_PASSIVE_DROP_RE` (`CLEAR`); `agent: "coord\u200binator"` is skipped (`scanned_messages=0`); structured block `content` in transcripts is ignored.
10. **`P1-10` — CS-34 Global `_RULE_DOC_RE` Early-Return & Fenced-Code Strip (`law2b_rescue_guard.py:73, 83-90, 432-449`; `hermes P1-5, P1-9`, `qwen P1-7`):**
    - Mentioning `"CS-34 detects premature closure..."` anywhere in a document triggers an immediate whole-text `return` (`CLEAR`, `risk_score=0`), masking real premature `FALSIFIED` closures elsewhere in the report.
11. **`P1-11` — CS-34 Negation-Window Spoofing & Post-Match Negation Blindness (`law2b_rescue_guard.py:361-392, 451-459`; `hermes P1-10`, `qwen P1-7`):**
    - `"No, verdict: FALSIFIED..."` negates `_FALSIFIED_RE` (`CLEAR`); post-match `"coordinate transform was not attempted"` counts `"coordinate transform"` as an active rescue (`CLEAR`).
12. **`P1-12` — CS-34 Verdict-JSON & `AUDIT_LOG.md` Bypasses + `"NOT FALSIFIED"` FP (`law2b_rescue_guard.py:509-656`; `hermes P1-11, P1-12`, `qwen P1-8`, `vibe P2-5`):**
    - `"verdict": "FALSIFIED_OR_HELD_HONEST"` (with `PromisingOrPartial`, `[]` rescues), lowercase `"signal_strength": "promising"`, omitted `verdict`, or forged `transform_rescues` (skipping `summary` scan) all return `CLEAR`; `"verdict": "NOT FALSIFIED"` false-positives `ALERT`; `AUDIT_LOG.md` skips rows containing `"OBSTRUCTION FOUND"`/`"PASS_AUDITED"` (`FALSIFIED OBSTRUCTION FOUND` -> `CLEAR`) and only scans the last `max_rows=200`.
13. **`P1-13` — `sop12-check` & `law2b-check` Exit `0` on `WARNING` Violations (`cli.py:503, 513, 526, 539`, `sop12_guard.py:739,753`, `law2b_rescue_guard.py:836,850`; `hermes P1-13`, `qwen P2-4`):**
    - Confirmed violations at `WARNING` (`premature_closure=True` risk `40`, `stall_detected=True` risk `35`) exit `0` with no `--fail-on-warning` flag.

---

## 5. Adjudicated Minor / Hardening `P2` Items (`7`)

1. **`P2-1` (Path Normalization Consistency):** `cite_witness.py:93-109`, `claim_witness.py:313-383`, `magnetic_field_v21.py:318-388`, and `zone_b_fuzzer.py:242-317` silently skip `_check_pwd_no_symlinks` when `$PWD` is unset/stale and allow intermediate `..` components, whereas `flow_audit.py:190-223` rejects `..` (`PARENT_TRAVERSAL_FORBIDDEN`) and anchors on physical `os.getcwd()`.
2. **`P2-2` (`cite_witness.py` CLI/Parser Edges):** `match_citations_linear` is not wired into `run_cite_audit` and caps buckets at `MAX_TRIGRAM_BUCKET=64`; `folio` mode increments `folio` before reading lines when starting with `--- FOLIO` (yielding `[2, 1]`); `doc_path` decodes with `errors="replace"` while `tex_path` is strict UTF-8; `--tex` alone without `--pdf` self-triggers `PHANTOM_SUPPLEMENT`; `_TEX_EMBED_DIRECTIVE_RE` scans `%` TeX comments; `_INTEXT_CITE_NUM_RE` omits citation ranges `[1-3]`; `_URL_STRICT_RE` accepts TCP ports `> 65535`.
3. **`P2-3` (`cite_witness.py:1158-1168` Normalizer Calibration):** `_strip_hidden_unicode_and_normalize` drops every `Mn`/`Me` mark (even single accents) while omitting `Mc` marks and index-0 `U+FEFF`.
4. **`P2-4` (`cite_witness.py:142, 877-885`):** `read_regular_utf8_nofollow` docstring claims NUL-byte rejection on file contents (only path NULs are rejected); `strip_lean_comments_and_literals` omits escaped `\uXXXX` char literals.
5. **`P2-5` (`strict_io.py`, `diagnose.py`, `sop12_guard.py`):** `strict_io.load_strict_{json,jsonl}_file` (`strict_io.py:153-200`) and `diagnose.py:130-144` use `Path.read_bytes()`/`Path.read_text()`/`.resolve()` without `O_NOFOLLOW`/byte caps; `diagnose --board` without `--check-sop12` omits CS-33; `sop12_guard.py:488,527` passes `allow_float=True`.
6. **`P2-6` (`verify_*.py` Hardening):** BFS docstring states depth `4` while loop checks `depth >= 5`; static check counts `private theorem` without checking `lemma`/`def` or `--live-lean` enforcement in CLI/CI; `lake-manifest.json` `"fixedToolchain": false` unchecked.
7. **`P2-7` (Documentation Drift):** `README.md` and `cli.py:9` still describe `diagnose` as "12-pattern" (`CS-01..CS-12`), and `README.md` repository map omits `sop12-check`, `law2b-check`, and `cite-audit`.

---

## 6. Cross-Check Adjudication Notes (Claims Narrowed / Verified)
- **`hermes P0-1` (Downgraded to `P1-2`):** The formal `.lean` files (`Sop12ZeroDrop.lean`, `Law2bTransformRescue.lean`) are **genuinely sound, non-vacuous, and kernel-verified (`leanchecker --fresh RC=0`, `11/11` `[]` axioms)**; the defect lies in `verify_*_formal.py` failing to bind theorem statements and returning `"passed": True` in static mode.
- **`vibe P0-1` (`_PDF_FILESPEC_RE` narrowed):** Host benchmark confirmed `_PDF_STREAM_RE` and `_PDF_BT_ET_RE` are `O(N^2)` DoS traps (`>1.1s` on `30 KB`), whereas `_PDF_FILESPEC_RE` ran in `<0.4 ms` on `n=4000` (`<< ` and `<< /Type /Filespec << `).
- **`vibe P1-4` / `hermes P1-3` (`axiom` regex payloads):** In live Lean `4.36.0`, `@[irreducible] axiom` and `def ok := 1; axiom` are syntax errors (`lean_rc != 0`), whereas `def ok : Nat := 1 axiom backdoor : False`, `r#"\"#\naxiom backdoor : False`, and `s!"hello {(sorry : Nat)}"` compile cleanly (`lean_rc=0`) and bypass `scan_lean_citation_source`.
- **`hermes P2-9` (`parse_max_file_bytes_arg` verified clean):** Direct inspection of `aletheia/safety.py:1425-1433` confirmed strict ASCII regex `[1-9][0-9]{0,15}` + `validate_max_bytes` (rejecting signs, leading zeros, underscores, bools).
