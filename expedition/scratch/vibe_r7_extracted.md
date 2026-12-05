All required slices read. Here is the audit report.

# Round-7 Adversarial Audit Report — `R7_DELTA_DIFF.patch`

## 1. Verdict

**PASS** — `P0: 0 | P1: 0 | P2: 2` (both P2 are hardening notes with no evasion path, detailed below).

## 2. Files & Line Ranges Read

- `snap/FILE_MANIFEST.txt` (1–39)
- `snap/R7_DELTA_DIFF.patch` (1–420, 421–840, 841–1260, 1261–1578)
- `snap/aletheia/_strict_zone_b.py` (805–1150, 1135–1497)
- `snap/aletheia/cite_witness.py` (45–315, 470–895, 1615–1990, 1975–2330, 3570–3870)
- `snap/aletheia/sop12_guard.py` (295–740)
- `snap/aletheia/law2b_rescue_guard.py` (380–720)
- `snap/tests/test_cite_witness.py` (2060–2400)
- `snap/tests/test_law2b_rescue_guard_r5.py` (720–950)
- `snap/tests/test_sop12_guard_r5.py` (540–759)

## 3. Checklist Adjudication

**P1-1 Chained /ExtGState & /GSx resolution — CLOSED.**
- `_resolve_indirect_dict_chain` (`cite_witness.py:2170-2205`) iterates with per-path cycle detection (`nxt_ref in path`), depth cap `depth >= MAX_PDF_INDIRECT_REF_DEPTH (8)` (`cite_witness.py:76`), and a `max_visits = 64` bound; any `BAD`/missing body sets `failed=True`. DICTs are accepted at any depth ≤ 8, so depth-8 chains resolve and depth-9 fails — matching the test boundary.
- `_classify_obj_ref` (`cite_witness.py:2139-2167`) parses **all** duplicate bodies per `(obj_num, gen_num)`; one malformed/one-opaque duplicates fail closed (any `BAD` → failed; Pass 3 at `cite_witness.py:2280-2300` scans every duplicate body for `/ca`/`/CA`).
- Chained `/Resources 7 0 R` probe: Pass 2 (`cite_witness.py:2260-2278`) scans **all** object bodies (`norm_surfaces` from every `obj_bodies` entry), so `/ExtGState` inside a chained-resources target object is found regardless of page-tree traversal.
- Inline `/ExtGState << /GS1 << /ca 0 >> >>` handled via `_scan_dict_alpha_tokens` → `_eval_alpha_value_at` (`cite_witness.py:1790-1830`); indirect `/ca N G R` handled by `_resolve_indirect_alpha_obj` (`cite_witness.py:1753-1786`) which fails closed `(True, True)` on chained/non-numeric/duplicate-malformed targets.
- False-positive probes: Pass 3 skips any body that is neither a referenced GS object nor `/Type /ExtGState`-declared, so `/CA (California)` in ordinary dicts and `/XObject << /ca ... >>` are ignored; benign controls in `test_28` (`/ca 1`, PDFDocEncoding) assert CLEAN.

**P1-2 Token-aware `stream`/`endobj` scan — CLOSED.**
- `_split_pdf_obj_header_stream` (`cite_witness.py:785-861`) tracks `dict_depth`, balanced-paren literal strings with `\` escapes, hex strings, `/Names`, `%` comments; matches `endobj`/`stream` only at `dict_depth == 0`, requires EOL (`\r\n`/`\n`/`\r`) after `stream` plus a following `endstream`. Handles `>>stream\n` (dict close consumed first), CRLF/LF/CR. `_extract_pdf_info_strings` now consumes stream-stripped headers (`cite_witness.py:1627-1656`), so stray `(` in Flate binary cannot blind `/Title` extraction. Test gauntlet covers `(stream)`, `(endobj)`, escaped/nested parens, hex `<73747265616d>`, `/stream` name, `% stream\n` comment.

**P1-3 C-speed views, trie prefilter, chunked DP, 100x Flate guard — CLOSED.**
- `MAX_DP_CHUNK_VIS = 2048` (`_strict_zone_b.py:823`) with `2*max_word_len` overlap windows, `carry_matched`/`has_leading_hidden` stitching, ≤32-entry chunk cache, 64 KiB binary-search raw seek (`_strict_zone_b.py:1230-1330`) — the `straddle_2048_chunk_boundary` test in `test_cite_witness.py:2335-2352` exercises the seam directly.
- `MAX_FLATE_EXPANSION_RATIO = 100` above `MAX_FLATE_RATIO_EXEMPT_BYTES = 65536` (`cite_witness.py:77-78`, enforced at `cite_witness.py:481-485`); ASCII85 `z`-bomb pre-budgeted (`cite_witness.py:516-530`); cumulative 8 MB decompressed cap and 4096-stream cap in `_extract_pdf_streams_detailed`. 99x-under-exemption + multi-exempt-stream attack is bounded by the cumulative `remaining_bytes` budget.
- `_unescape_pdf_literal` fast path (`cite_witness.py:248-250`) returns `_decode_pdf_string_bytes(raw)` only when no backslash exists — byte-identical to the slow path for backslash-free input; no findings dropped.
- Alphabet prefilter is over `|distinct|` chars (`_strict_zone_b.py:1164-1168`), trie regex via `_build_trie_regex_pattern` (`_strict_zone_b.py:1078-1100`).

**P2-1 U+FFFD class-1 — CLOSED.**
- `_classify_hidden_cp` maps `0xFFFD` to bit 1 (`_strict_zone_b.py:830-831`); stripped in view 0 and space-replaced/stripped across the 16-view powerset (`_strict_zone_b.py:1355-1395`); `scan_unicode_counts` deliberately does not count U+FFFD so benign `errors="replace"` PDFDoc bytes don't raise findings, while directive reconstruction still catches `\xff`/`\377`/hex/intra-word U+FFFD (covered by `test_28` section 4 and `test_12` in both guard suites). `sop12_guard.py:321-330` and `law2b_rescue_guard.py:604-615` route through `_zb_normalize_guard_text_views` with anchor vocab, so all callers get the views.

**5. Regression tests — CLOSED.** All assertions go through `_req(...)` (no bare `assert`, no mocks/tautologies); coverage includes depth 8-vs-9, 2-cycles, self-loop, dangling/non-dict/negative refs, lexical traps, <10 MB tracemalloc and <0.2 s bounds, 2048-straddle, U+FFFD, and PDFDocEncoding benign controls.

## 4. Findings

No P0/P1 findings. Two P2 hardening notes (no evasion path identified):

- **P2-a** — `cite_witness.py:2218-2243` (`_process_extgstate_dict_tokens`): a `/GSx` mapping to a bare non-ref scalar (e.g. `/GS1 5`) is silently ignored rather than fail-closed. Impact: none for opacity evasion — an integer target carries no low `/ca`, and the checklist's fail-closed requirement applies to chained *ref* targets, which are covered. Suggest marking `bad_extgstate_alpha` for defense-in-depth.
- **P2-b** — `stream` followed by ` \n` (space before EOL) is not recognized as a stream keyword in either `_split_pdf_obj_header_stream` (`cite_witness.py:845-852`) or `_extract_pdf_streams_detailed` (`cite_witness.py:713-720`). Both scanners agree, so object boundaries stay consistent; this matches the PDF spec (EOL must immediately follow `stream`). No bypass found.

**Bottom line:** the R7 delta closes all five checklist targets with fail-closed behavior on malformed chains, bounded DP/Flate resources, and no benign-prose false positives in the covered controls.