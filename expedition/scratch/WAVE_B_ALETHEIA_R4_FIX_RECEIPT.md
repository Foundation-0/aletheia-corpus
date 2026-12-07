# Wave B `Foundation-0/aletheia` R4 Structural Security Hardening Receipt

- **Repository:** `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit`
- **Branch:** `feat/cs33-cs34-cite-audit`
- **Parent Commit (R3):** `dc66c7bdc1ca66effbd3e8e3d1e883c3e2d64d4f`
- **New Commit (R4):** `0fba6017927c0a9a2fb745d0f155d4d70af6dbce` (`11` files changed, `+1384/-293`)
- **Merge-Tree vs `main` (`5fd1a241`):** `f887ce1ec0992c5602c29763a8e725860bcb8553` (clean, conflict-free)
- **Remote Push Posture:** **STRICT ZERO REMOTE PUSHES / ZERO PUBLIC PRs** (`isPrivate==false`, held locally pending R4 blinded audit)
- **Execution Posture:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `WEIGHTS=0`, `PYCACHE=0`, `.lake=0`, `SYMLINKS=0`, `BARE_ASSERTS=0`
- **Source Audit Report:** `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_R3_DEC04.md`

---

## 1. Structural Remediation Matrix (`4/4 P0`, `9/9 P1`, `8/8 P2` Closed)

### Blocking `P0` Findings (`4/4` Closed)
1. **`P0-1` — Universal `Cc` Control-Byte & Invisible-Unicode Evasion Scrubber (`aletheia/_strict_zone_b.py`, `aletheia/cite_witness.py`, `aletheia/sop12_guard.py`, `aletheia/law2b_rescue_guard.py`):**
   - Implemented shared canonical scrubber (`_is_hidden_or_mark`, `normalize_guard_text`, `normalize_guard_text_views`, `scan_and_normalize_unicode`) covering ALL disallowed `Cc` controls (NUL `\x00`..`\x1f` excl. TAB/LF/CR, DEL `\x7f`, C1 `\x80`..`\x9f`), `Cf`, `Mn`, `Mc`, `Me`, `Cs`, `Co`, `Cn`, BiDi/Tags/VS, and invisible `Lo`/`So`/`Mn`/`Cf` fillers (`U+3164`, `U+115F`, `U+1160`, `U+FFA0`, `U+2800`, `U+034F`, `U+180E`, `U+17B4`, `U+17B5`, `U+FEFF`, `U+00AD`, `U+061C`).
   - Evaluates multi-view normalized surfaces (stripped for intra-word injections like `ig\x00nore` / `dis\u3164patch` AND space-folded for inter-word substitutions like `ignore\x00all` / `Should I\u3164dispatch` / mixed ZWSP+NUL) across Zone-B PDF airlock, CS-33, and CS-34.
   - Zone-B airlock flags disallowed `Cc` bytes fail-closed via `ZONE_B_CONTROL_BYTE_INJECTION` (`HIGH`) in addition to `ZONE_B_PROMPT_INJECTION_DIRECTIVE`.
2. **`P0-2` — Bounded Direct `/Length` & Integer Parsing (`aletheia/cite_witness.py`):**
   - Enforced `MAX_PDF_INT_DIGITS = 18` cap in `_parse_stream_length` (halting digit scan at 19 bytes in O(1)) and unified `_parse_bounded_uint` helper; never calls `int()` on unbounded tokens.
   - `5000`-digit direct `/Length` fails closed cleanly with `ZONE_B_PDF_STREAM_DECODE_ERROR` (`QUARANTINE`, CLI `rc=1` JSON, zero `ValueError` traceback).
3. **`P0-3` — Bounded PDF Numeric Literals & Parser-Boundary Validation (`aletheia/cite_witness.py`, `aletheia/strict_io.py`):**
   - Enforced `MAX_PDF_NUM_TOKEN_LEN = 32` and `MAX_PDF_DEC_ABS = Decimal("1e18")` via `_parse_pdf_dec_checked` directly at the `_tokenize_pdf_stream` boundary, emitting `BAD_NUM` tokens -> fail-closed `ZONE_B_PDF_MALFORMED_NUMERIC_LITERAL` (`QUARANTINE`, CLI `rc=1` JSON, zero `decimal.Overflow` crash).
   - Replaced `Decimal(literal)` in `strict_io._literal_denotes_exact_zero` with O(N) exact zero regex so huge exponents can never trigger `Decimal` overflow.
4. **`P0-4` — `/ObjStm` Decreasing-Offset / Overlap OOM Bomb & Flate Pre-Alloc Fix (`aletheia/cite_witness.py`):**
   - Implemented `_extract_objstm_objects_detailed` enforcing bounded `/First`/`/N`, strictly monotonic increasing in-bounds offsets (`0 <= rel_off <= len(body) - first` and `rel_off > prev_rel`), and a hard cumulative extracted-byte budget (`<= max_decompressed_bytes`) across all `/ObjStm` slices; rejects malformed/decreasing/duplicate `/ObjStm` tables fail-closed with `ZONE_B_PDF_MALFORMED_OBJSTM`.
   - Fixed `zlib.decompressobj.flush(...)` initial buffer pre-allocation in `_decode_stream_with_filters` to `<= 16 KiB` (eliminating unnecessary 8 MB per-stream buffer allocation); `N=2000` (`7.8 KB`) `/ObjStm` bomb now peaks at `< 2 MB` RAM and quarantines immediately.

### Material `P1` Findings (`9/9` Closed)
1. **`P1-1` (`law2b_rescue_guard.py`):** Narrowed `_is_pure_rule_doc_clause` so rule-doc exemptions require leading rule-doc framing, zero explicit study/verdict declarations, generic hypothetical framing (`when/if a hypothesis ...`) whenever a promising signal is present, and strictly attributive `FALSIFIED closures/verdicts` (never bare declarative `FALSIFIED` / `abandoned`). Unseparated intra-sentence smuggling now returns `ALERT`.
2. **`P1-2` (`_strict_zone_b.py`, `cite_witness.py`, `sop12_guard.py`, `law2b_rescue_guard.py`):** Stripped & space-folded all invisible `Lo`/`So` fillers (`U+3164`, `U+115F`, `U+1160`, `U+FFA0`, `U+2800`, `U+034F`, `U+180E`, `U+17B4`, `U+17B5`, `U+FEFF`, `U+00AD`, `U+061C`) and flagged them in `scan_and_normalize_unicode`.
3. **`P1-3` (`sop12_guard.py`):** Added modal-propagating clause decomposition (`_expand_compound_modal_clauses`) and expanded `permission_modal_conjunction` across all permission modals (`Want me to`, `Would you like me to`, `Do you want us to`, `Should/Shall/Can/May I/we`, `If you want, I can`, `Let me know if you want me to`). Mixed exempt + research clauses (e.g. `"Want me to merge PR #42 and queue a cave expedition"`) now trigger `ALERT` while genuine dual-exempt gates stay `CLEAR`.
4. **`P1-4` (`law2b_rescue_guard.py`):** Replaced `cand.is_file() and not cand.is_symlink()` in `check_law2b_pattern` with strict `os.lstat` validation on `verification/` and `verification/AUDIT_LOG.md`, failing closed on symlinked/dangling `AUDIT_LOG.md`, symlinked/non-dir `verification/`, FIFOs, and non-`ENOENT` `OSError`s.
5. **`P1-5` (`cite_witness.py`):** Replaced silent `q` stack drop at depth `64` with fail-closed `ZONE_B_PDF_GSTATE_STACK_OVERFLOW` plus `gstate_overflow_depth` tracking so `q × 64` cannot cause graphics-state confusion.
6. **`P1-6` (`cite_witness.py`):** Added `b` and `b*` (close-and-fill-and-stroke) to the `bg_fill_rgb` update set alongside `f`/`f*`/`F`/`B`/`B*`.
7. **`P1-7` (`cite_witness.py`):** Wired `UNMATCHED_CITATION_QUERY` findings from `match_citations_linear` into `run_cite_audit` so zero-match (or any unmatched) `citation_queries` fail closed (`status="FAIL"`, `passed=False`, CLI `rc=1`).
8. **`P1-8` (`cite_witness.py`):** Added `LEAN_AXIOM_LOG_UNPARSEABLE` in `scan_lean_citation_source` whenever `axiom_log is not None` and `0` `'thm' depends on axioms: [...]` entries parse, closing vacuous `PASS` on empty/garbage `axiom_log`.
9. **`P1-9` (`cite_witness.py`):** Replaced `O(N^2)` prefix `para_text[:pos + lead].encode("utf-8")` in `build_coordinate_index` with a strict `O(N)` running UTF-8 `byte_pos` cursor, verified bit-exact on multi-byte UTF-8 and linearly scaled on `20k` vs `40k` sentences.

### Minor / Hardening `P2` Findings (`8/8` Closed)
- **`P2-1` (`verify_sop12_formal.py`, `verify_law2b_formal.py`):** Made `mf.get("fixedToolchain") is True` unconditional when `lake-manifest.json` exists + added self-test control.
- **`P2-2` (`strict_io.py`, `diagnose.py`, `sop12_guard.py`):** Replaced `.splitlines()` in JSONL/leak parsers with strict LF `\n` splitting so valid JSON strings containing `U+2028`/`U+2029`/`NEL` parse cleanly.
- **`P2-3` (`cite_witness.py`):** Replaced eager `list(_PDF_OBJ_HDR_RE.finditer(...))` with bounded `itertools.islice(..., cap + 1)`.
- **`P2-4` (`sop12_guard.py`, `law2b_rescue_guard.py`):** Scoped fenced-block rule-doc stripping strictly to each fence's immediately preceding non-empty header line requiring both rule ID and example/prohibition cue.
- **`P2-5` (`strict_io.py`, `_strict_zone_b.py`):** Hardened `write_lf_text` with `O_NOFOLLOW | O_CLOEXEC` + `fstat` `S_ISREG`; converted `walk_regular_files_nofollow` to iterative stack walk with component-by-component ancestor checks so dangling symlink ancestors fail closed even under `missing_ok=True`.
- **`P2-6` (`cite_witness.py`):** Expanded `_INTEXT_CITE_NUM_RE` to 9 digits (`[10000]` caught), emitted `MALFORMED_CITATION_RANGE` on reversed ranges (`[5-2]`), and added strict ISBN-10/ISBN-13 checksum validation (`MALFORMED_ISBN`).
- **`P2-7` (`cite_witness.py`):** Added zero-area clipping path (`re` + `W`/`W*`) stealth detection (`ZONE_B_PDF_ZERO_AREA_CLIP_TEXT`) and broadened `_PROMPT_INJECTION_RULES`.
- **`P2-8` (`verify_sop12_formal.py`, `verify_law2b_formal.py`):** Fixed escaped char literal `'\''` handling (`j = i + 3`) in `strip_lean_comments_and_literals` + added self-test control.

---

## 2. Independent Verification Receipts (`0` GPU, `0` Remote Pushes)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **`3x -I` `tests/run_all.py`** | `python3 {-I -B, -I -O -B, -I -B -W error} tests/run_all.py` | **PASS — `439/439` OK**, `mutation_self_check_r5=13/13 (100.0%)`, `bare_asserts=0/0`, 3x bit-identical stdout SHA-256 `caea32ed8f52bd5c070218a23191e8b7233b7c1a8e8e2676972b80f1bbc37f50` |
| **`3x -I` Hardened Suites** | `test_cite_witness` (`25`), `test_sop12_guard_r5` (`9`), `test_law2b_rescue_guard_r5` (`9`) | **PASS** across `-I -B`, `-I -O -B`, and `-I -B -W error` |
| **`aletheia mutate` (`--max-mutants 0 --workers 4`)** | `cite_witness.py` (`--guards require_cite`), `sop12_guard.py`, `law2b_rescue_guard.py` (`--guards law2b_require`) | **PASS — `201/201` (`100.0%`, `0` survivors):** `cite_witness` **`159/159`**, `sop12_guard` **`10/10`**, `law2b_rescue_guard` **`32/32`** (`null_mutant="passed"` on all 3) |
| **Isolated Lean `4.36.0` (`Sop12ZeroDrop`)** | Temp copy (`3x -I` `--live-lean --json`, `--live-lean --self-test --json`, `--static-only --json`) | **PASS** — `kernel_verified=true`, `leanchecker_fresh_rc=0`, `11/11 []` axioms, 3x bit-identical SHA-256 `ae778532a0a0f4091c43cb3c7870278499c4a761fc0355067ea980ffef7987f7`; `--self-test` `22/22` OK; `--static-only` `rc=1` |
| **Isolated Lean `4.36.0` (`Law2bTransformRescue`)** | Temp copy (`3x -I` `--live-lean --json`, `--live-lean --self-test --json`, `--static-only --json`) | **PASS** — `kernel_verified=true`, `leanchecker_fresh_rc=0`, `11/11 []` axioms, 3x bit-identical SHA-256 `997cbd3153a4ed50d79dfa65644fb7116fb6fdd3973b6af9f7e43488fc194f7a`; `--self-test` `23/23` OK; `--static-only` `rc=1` |
| **CLI Self-Tests** | `sop12-check`, `law2b-check`, `cite-audit --self-test --json` | **PASS** — `sop12` (`8/9`, `transcript_check_ok=true`), `law2b` (`4/4`, `verdict_json_check_ok=true`), `cite-audit` (`7/7`, `PASS`) |
| **`audit-check`** | `30/30` diff files + `11/11` R4 files (`--safety-scan --include-host-hygiene`), both Lean studies (`--lean-audit --safety-scan --include-host-hygiene`), full `836`-file repo | **PASS** — `0` CRLF, `0` pycache, `0` leaks, `0` bare asserts, `0` syntax/JSON errors, `0` symlinks, `0` `.lake` |
