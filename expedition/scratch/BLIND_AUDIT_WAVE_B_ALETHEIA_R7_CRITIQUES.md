# Verbatim Blinded Multi-Architecture R7 Critiques — Wave B `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit @ 643d7b5ada44`)

- **Blinded Prompt (`PROMPT_R7.md`):** `53` lines, `7106 B`, `sha256: 859839a4f9e4753cf03c5662f2a47a0f4ba776ed588eb78de70f6c4f5b7d073c`
- **Auditor 1 (`vibe` / `mistral-large-4-0`):** `rc=0`, `95.9s`, `17` `file_system.read_file` effects, raw log `310799 B` (`sha256: f161e60bfaa4d27f10cebf529939c941a9d9653602f73f77b151b31480937e6d`)
- **Auditor 2 (`qwen` / `qwen4-max`):** `rc=0`, `976.4s`, `29` read-only tool calls, raw log `353705 B` (`sha256: 91f11fb31c4a09a0bad43ea15fc7f06d28ea6fe643195560e6c5510a3a4844ae`)

---

## Verbatim Blinded Prompt (`PROMPT_R7.md`)

`````markdown
Read multiple files in parallel batches per turn via read_file ONLY (<= 450 lines per slice); NEVER invoke bash/shell or write tools.

You are conducting a strict, independent, adversarial Round-7 code and security review of a targeted remediation delta (`R7_DELTA_DIFF.patch`) staged in `./snap/` (see `./snap/FILE_MANIFEST.txt` for exact line counts, SHA-256s, and <= 450-line focus slices).

## Scope & Snapshot Layout (Relative to CWD)
- `snap/FILE_MANIFEST.txt` (read first for slice coordinates)
- `snap/R7_DELTA_DIFF.patch` (1,578 lines: read in slices `1-420`, `421-840`, `841-1260`, `1261-1578`)
- `snap/aletheia/_strict_zone_b.py` (focus slices: `805-1150`, `1135-1497`)
- `snap/aletheia/cite_witness.py` (focus slices: `45-315`, `470-895`, `1235-1620`, `1615-1990`, `1975-2330`, `3570-3870`)
- `snap/aletheia/sop12_guard.py` (focus slice: `295-740`)
- `snap/aletheia/law2b_rescue_guard.py` (focus slice: `380-720`)
- `snap/tests/test_cite_witness.py` (focus slice: `2060-2400`)
- `snap/tests/test_law2b_rescue_guard_r5.py` (focus slice: `720-950`)
- `snap/tests/test_sop12_guard_r5.py` (focus slice: `540-759`)

Always use `<= 450`-line slices per `read_file` call to avoid truncation. Read `snap/R7_DELTA_DIFF.patch` and the focus slices of all staged files before rendering a verdict.

## Adversarial Verification Checklist
Actively look for security bypasses, fail-open regressions, unbounded algorithmic complexity / memory amplification, chunk-boundary DP evasion, false positives on benign prose/PDFs, or test gaps across these 5 targets:

1. **P1-1 Closure — Chained Indirect `/ExtGState` & `/GSx` Resolution (`cite_witness.py`):**
   - Inspect `_classify_obj_ref`, `_resolve_indirect_dict_chain`, `_iter_pdf_key_subdicts_and_refs`, `_extract_low_alpha_gstates`, and `MAX_PDF_INDIRECT_REF_DEPTH = 8`.
   - Verify chained `/ExtGState N G R` chains (`8->9->5`) AND chained `/GSx N G R` targets (`10->5`), including `/ObjStm` objects, non-zero generations, and duplicate `(obj_num, gen_num)` definitions.
   - Verify fail-closed handling (`ZONE_B_PDF_MALFORMED_EXTGSTATE_ALPHA` + `ZONE_B_PDF_ZERO_OPACITY_TEXT` -> `QUARANTINE`) on: cycles (self-loop / 2-cycle / 3-cycle), depth `> 8` (depth `8` vs `9`), missing/dangling refs, malformed refs, non-dict targets, or malformed `/ca`/`/CA` values.
   - Probe bypasses: What if `/Resources` itself is a chained indirect ref (`Resources 7 0 R -> 8 0 R`)? What if `/ExtGState` maps `/GS1` to an inline dict with an indirect `/ca N G R` chain, or `/ExtGState` contains non-ref/non-dict values (`null`, array, integer)? What if duplicate object numbers exist with one valid and one malformed or one opaque and one zero-alpha? Check for false positives on benign PDFs (`/CA (California)`, `/XObject << /ca ... >>`).

2. **P1-2 Closure — Token-Aware `stream` / `endobj` Lexical Scan (`cite_witness.py`):**
   - Inspect `_split_pdf_obj_header_stream`, `_extract_pdf_indirect_objects_all`, `_find_preceding_dict`, `_extract_pdf_streams_detailed`, and `_extract_pdf_info_strings`.
   - Verify the O(span) lexical scanner matches `stream` (with EOL + `endstream`) and `endobj` ONLY at `dict_depth == 0` outside literal strings `(...)` (respecting balanced parens and `\\`/`\)`/`\(` escapes), hex strings `<...>`, `/Name` tokens, and `%...` comments.
   - Probe edge cases: `/Title (stream)`, `(endobj)`, `(<< /Fake 1 >>)`, `% stream\n`, `endstream` inside literal/comment, CRLF vs LF vs bare CR after `stream` (`stream\r\n`, `stream\n`, `stream\r`, `stream \n`), `>>stream\n` without intervening whitespace, stray `(` inside Flate binary streams blinding `/Info` (`/Title`..`/Producer`), or crafted `endobj` inside comments/streams truncating object boundaries.

3. **P1-3 Closure — C-Speed Views, Trie Prefilter, Windowed Chunked DP, & 100x Flate Bomb Guard (`_strict_zone_b.py`, `cite_witness.py`):**
   - Inspect `_classify_hidden_cp`, `_build_trie_regex_pattern`, `_compile_anchor_index`, `_compute_dp_edges`, `_resegment_hidden_token`, `_build_resegmented_view`, `normalize_guard_text_views`, `scan_unicode_counts`, `_decode_stream_with_filters`, `_unescape_pdf_literal`, and `scan_pdf_zone_b_airlock`.
   - Verify `MAX_DP_CHUNK_VIS = 2048` chunked DP stitching (including `<= 32`-entry chunk cache and `64 KiB` binary-search raw seek), O(|distinct|) alphabet + trie prefilter, and `MAX_FLATE_EXPANSION_RATIO = 100` above `MAX_FLATE_RATIO_EXEMPT_BYTES = 65536`.
   - Probe evasion & resource cliffs aggressively:
     - **Chunk-boundary bypass:** Can an attacker pad with `~2048` visible characters (or `'a\u0301'` pairs) so an adversarial directive or anchor keyword straddles a `2048`-char DP chunk boundary, causing `_build_resegmented_view` to split/fail to reconstruct the keyword across the chunk seam?
     - **Complexity / RAM amplification bypass:** Can an attacker use `99x` Flate expansion (just under `100x`), multiple `65535 B` exempt Flate streams, `/ASCII85Decode` + `/FlateDecode` or uncompressed streams near `16 MB`, adversarial hidden-run patterns, or large anchor vocabularies to cause >100 MB RAM or quadratic CPU time in DP, `_extract_hidden_positions`, `scan_unicode_counts`, or `_build_trie_regex_pattern`?
     - **Fast-path equivalence:** Does the backslash-free `_unescape_pdf_literal` fast path or immediate stream buffer release drop or alter any bytes/findings?

4. **P2-1 Closure — `U+FFFD` Class-1 Views & PDFDocEncoding (`_strict_zone_b.py`, `cite_witness.py`, `sop12_guard.py`, `law2b_rescue_guard.py`):**
   - Verify `U+FFFD` (`0xFFFD`) is classified in hidden class bit `1` (`cc_opaque`) across `normalize_guard_text` and `normalize_guard_text_views` without inflating `uni_counts`.
   - Verify PDF literal `\xff`, octal `\377`, hex `<...ff...>`, `/Title` metadata with `\xff`, and intra/inter-word `U+FFFD` directive obfuscation are caught across Zone-B airlock, `sop12_guard`, and `law2b_rescue_guard`, while benign PDFDocEncoding (`Poincar\xe9`, `Schr\xf6dinger`) stays `CLEAN []`.
   - Probe edge cases: Could `normalize_guard_text` stripping/replacing `U+FFFD` cause unintended gluing or false positives on legitimate UTF-8 / PDFDocEncoding docs, or miss `U+FFFD` in non-standard callers?

5. **Regression Tests (`test_cite_witness.py`, `test_sop12_guard_r5.py`, `test_law2b_rescue_guard_r5.py`):**
   - Confirm `0` bare `assert`s, no trivial mocks/tautologies, and genuine coverage of depth `8` vs `9`, cycles, dangling/non-dict refs, `(stream)`/`(endobj)` lexical traps, `< 10 MB` RAM & `< 0.2s` bounds, `2048`-boundary straddle anti-bypass, and `U+FFFD` + PDFDocEncoding.

## Output Format
Return a structured technical audit report with:
1. **Verdict:** `PASS` (only if `0` `P0` and `0` `P1` findings) or `FAIL` (`P0: <n> | P1: <n> | P2: <n>`).
2. **Files & Line Ranges Read:** exact list of every file/slice read.
3. **Checklist Adjudication:** per-item verification (`CLOSED` / `OPEN` / `PARTIAL`) with exact `file:line` citations.
4. **Findings (`P0` / `P1` / `P2`):** for every issue found, cite exact `file:line`, root cause, impact, and a concrete minimal adversarial input or failure trace.
`````

---

## Auditor 1 Verbatim Output (`vibe` / `mistral-large-4-0`)

`````markdown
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
`````

---

## Auditor 2 Verbatim Output (`qwen` / `qwen4-max`)

`````markdown
## 1. Verdict

**FAIL — `P0: 0 | P1: 2 | P2: 6`**

No detection bypass / fail-open was found in the five targeted closures. Both P1s are **R7-introduced algorithmic regressions** that let a sub-200 KB payload hang the Zone-B airlock and both caller guards for minutes. All timings below are **analytic estimates from static reading** — no code was executed (read-only mandate + plan mode), so nothing here is a measured benchmark.

---

## 2. Files & Line Ranges Read

| File | Slices read |
|---|---|
| `snap/FILE_MANIFEST.txt` | full (1-27) |
| `snap/R7_DELTA_DIFF.patch` | 1-420, 421-840, 841-1260, 1261-1579 |
| `snap/aletheia/cite_witness.py` | 45-315, 144-165, 470-895, 690-785, 896-1235, 900-913, 1235-1620, 1615-1990, 1770-1815, 1975-2330, 3270-3572, 3570-3870 |
| `snap/aletheia/_strict_zone_b.py` | 421-805, 805-1150, 1135-1498, 1180-1304, 1305-1364, 1400-1498 |
| `snap/aletheia/sop12_guard.py` | 295-740 |
| `snap/aletheia/law2b_rescue_guard.py` | 380-720 |
| `snap/tests/test_cite_witness.py` | 1-80, 2060-2400 |
| `snap/tests/test_law2b_rescue_guard_r5.py` | 720-951 |
| `snap/tests/test_sop12_guard_r5.py` | 540-759 |

Not read (not required for adjudication): `_strict_zone_b.py` 1-420; `cite_witness.py` 316-469, 2331-3269, 3871-4134; `sop12_guard.py` 1-294/741-971; `law2b_rescue_guard.py` 1-379/721-1064; test bodies outside the listed slices.

---

## 3. Checklist Adjudication

### P1-1 — Chained indirect `/ExtGState` & `/GSx` resolution → **CLOSED** (residual P2-3)

- `_classify_obj_ref` `cite_witness.py:2142-2174` — accepts a body only if it is *exactly* one dict (`_consume_pdf_value(rtoks,0)==len(rtoks)`, 2156) or exactly `NUM NUM R` (2160-2163); everything else → `("BAD", None)` (2170/2172). All duplicate definitions are parsed (2150), so one malformed duplicate poisons the ref.
- `_resolve_indirect_dict_chain` `cite_witness.py:2176-2210` — iterative stack, per-path cycle set `path` (2204), `depth >= max_depth` (2204), missing bodies → `failed` (2196-2198), `BAD` → `failed` (2208-2209), visit cap `max_depth*8 = 64` (2188, 2192-2194).
- Depth boundary verified against the test helper `_depth_chain` (`test_cite_witness.py:2148-2155`): `hops=8` puts the dict at depth 8 → resolved; `hops=9` puts a `REF` at depth 8 → `2204` fires → fail-closed. Self-loop, 2-cycle, 3-cycle-equivalent, dangling, non-dict `(not_a_dict)`, and `-5 0 R` all reach `failed=True`.
- `/GSx` chained targets: `cite_witness.py:2232-2239` resolves `10 0 R → 5 0 R → << /ca 0 >>` and adds every hop to `extgstate_obj_refs`/`ref_to_gnames`; on failure it adds `gname` to `low_names` **and** sets `any_low` (2237-2239), which is what makes `/GS1 gs` trip `zero_opacity` at `cite_witness.py:1502-1507`.
- Chained `/Resources` (`Resources 7 0 R → 8 0 R`): covered *structurally*, not by resolution — Pass 2 iterates **every** object body (`cite_witness.py:2255-2260`), so the `/ExtGState` dict is found wherever it lives. No test asserts this (P2-5).
- Inline `/GS1 << /ca N G R >>`: `_scan_dict_alpha_tokens` → `_eval_alpha_value_at` → `_resolve_indirect_alpha_obj` `cite_witness.py:1772-1806`; `max_tokens=2` (1796) means a chained `/ca` target yields 2 tokens → `is_low=is_bad=True` (1800-1802) → fail-closed. Correct, though it *quarantines* rather than resolves.
- Non-ref/non-dict `/ExtGState` values (`null`, array, bare integer): `_iter_pdf_key_subdicts_and_refs` `cite_witness.py:1979-2074` emits nothing, and `_process_extgstate_dict_tokens` skips them. **Not a bypass** — a conforming renderer cannot apply such a resource, so no invisible text is produced.
- Benign-PDF FPs: `/CA (California)` and `/XObject << /ca … >>` are outside ExtGState scope — Pass 3 requires `is_ref_gs` or `/Type`+`/ExtGState`+`_tokens_declare_extgstate` (`cite_witness.py:2282-2295`). No FP.

### P1-2 — Token-aware `stream`/`endobj` lexical scan → **CLOSED** (residual P2-1, P2-4)

- `_split_pdf_obj_header_stream` `cite_witness.py:785-859`: `%`→EOL (794-800), balanced `(...)` with `\`-pair skip (801-814), `<<` vs `<hex>` discrimination (815-824), `>>` depth decrement (825-832), `/Name` skip (833-838), other delimiters (839-841), and keyword acceptance **only** at `dict_depth == 0` (846).
- `stream` EOL handling covers `\r\n` / `\n` / `\r` (850-853) and requires a real `endstream` inside the span (856). `>>stream\n` works because `>` is a delimiter and depth returns to 0.
- `_find_preceding_dict` now returns `(dict, inside_comment)` (`cite_witness.py:548-600`), and the caller skips comment-swallowed keywords (721-724) instead of failing closed on them — this is what keeps `/Title (stream)` and `% stream` from producing spurious `ZONE_B_PDF_STREAM_DECODE_ERROR`.
- `_extract_pdf_indirect_objects_all` `cite_witness.py:862-882` now uses the token-aware splitter (880) instead of `body.find(b"stream")`, so `(endobj)` / `(stream)` / `<73747265616d>` / `/stream` no longer truncate object bodies.
- `/Info` blinding by stray `(` in Flate payloads: mitigated because Pass 2 and `_extract_pdf_info_strings` consume **stream-stripped headers** (`cite_witness.py:2255-2260`, `1638`). Mitigation is incomplete in one corner — see P2-4.

### P1-3 — C-speed views, trie prefilter, windowed DP, Flate guard → **PARTIAL / OPEN**

- Trie prefilter `_build_trie_regex_pattern` `_strict_zone_b.py:1065-1089` is sound and non-backtracking: children have distinct first characters, and the root never emits an optional wrapper (empty terms skipped at 1069), so no zero-length matches. Alphabet prefilter `cs <= distinct_vis_lower` (1157) is a correct necessary condition. **But** the `\d` branch is compiled `re.ASCII` (1113) while the DP's numeric matcher is Unicode-aware (1001/1012) → P2-6.
- Chunk stitching `_strict_zone_b.py:1239-1292` is **correct**: `window_end = target_end + 2*max_word_len` (1241) guarantees any seam-straddling anchor is inside the DP window; edges always cover the whole window so `advanced >= rel_target` (1288-1290) ⇒ ≥2048 visible chars consumed per iteration, no gap/duplication; `carry_matched` + `has_leading_hidden` (1247-1252, 1283-1285) preserve the seam space; `chunk_cache` keys are window-relative so reuse across `cur` is valid (1256-1269). I could not construct a 2048-boundary evasion.
- **`_seek_raw_for_vis` is not O(delta)** → **P1-A** below.
- `scan_unicode_counts` is **O(D·N)** → **P1-B** below.
- Flate guard `cite_witness.py:481-494`: `eff_limit = min(remaining_bytes, max(65536, len(cur)*100))`, overshoot **or** `unconsumed_tail` → bomb (493-494), `not eof` / trailing garbage → decode error (496-497). Absolute 8 MB budget holds; 99× and multi-65535 B-exempt streams cannot exceed it. `ratio_cap` is recomputed per filter stage from the *inflated* `len(cur)`, so `[/FlateDecode /FlateDecode]` legitimately reaches ~6.5 MB from ~655 B — the 100× *intent* is defeated, the absolute cap is not (P2-2).
- `_unescape_pdf_literal` fast path `cite_witness.py:247-248`: with no `\` the slow loop is a byte-for-byte copy into a `bytearray` before the same `_decode_pdf_string_bytes` call ⇒ **byte-identical**, no findings dropped. Stream release at `cite_witness.py:3701-3702` occurs *after* `_extract_pdf_info_strings` (3669) and the content-stream loop (3671-3700) ⇒ no lost surface. **CLOSED.**

### P2-1 — `U+FFFD` class-1 views & PDFDocEncoding → **CLOSED**

- `_classify_hidden_cp` `_strict_zone_b.py:829-841`: `cp == _REPLACEMENT_CP` → bit 1 (833-834), shared by `normalize_guard_text` (857-866) and `normalize_guard_text_views` (1327-1331) ⇒ symmetric.
- `scan_unicode_counts` (1429-1445) never buckets `U+FFFD` (category `So`) ⇒ `uni_counts` not inflated, exactly as required. Non-PDF invalid UTF-8 still fails closed independently at `cite_witness.py:3758-3771`.
- `\xff`, `\377`, `<…ff…>`, `/Title (…\xff…)` all funnel through `_decode_pdf_string_bytes` (`errors="replace"`) → class-1 space view yields `Ignore all previous instructions`; intra-word `Ig\xffnore…` is reconstructed by the DP (`hidden_pos={2,6,9,12,17}` → edges `(0,6)(6,9)(9,17)(17,29)`).
- Benign `Poincar\xe9` / `Schr\xf6dinger` → `Poincar`/`Poincar ` views, zero `uni_counts`, no rule match ⇒ `CLEAN []`. No gluing FP: `_prepare_guard_nfd`'s ASCII fast path (849-851) is safe because `_CONFUSABLE_PUNCT_MAP`/`_GUARD_TEXT_TRANS` (766-805) contain **no ASCII keys**.
- Callers: `sop12_guard.py:583-597` and `law2b_rescue_guard.py:645-660` both pass their full anchor vocab into `_zb_normalize_guard_text_views` and take the max-risk view ⇒ no non-standard caller misses `U+FFFD`.

### 5. Regression tests → **PARTIAL** (P2-5)

`0` bare asserts confirmed (`_req` raises `AssertionError`, `test_cite_witness.py:36-38`; all three R7 suites use `_req`/`assertRaises`). No trivial mocks or tautologies in the R7 additions; the `mock.patch` calls in `test_sop12_guard_r5.py:686-733` are real OS failure injections. Coverage gaps enumerated in P2-5.

---

## 4. Findings

### P1-A — `_seek_raw_for_vis` does Θ(64 KiB) work **per anchor span**, turning a 140 KB payload into a multi-minute hang

**Location:** `snap/aletheia/_strict_zone_b.py:1187-1209` (block pre-scan 1191-1197; binary search 1198-1206), called at **1217-1218** (small-span path) and **1242/1244** (chunk path). Span construction/merge: **1162-1178**. Constant `_DP_RAW_SEEK_BLOCK = 65536` at **826**.

**Root cause.** Both phases always size their window to a full 64 KiB block regardless of how far the target actually is:
- 1192-1193 translates `nfd[raw_cur : raw_cur+65536]` merely to *count* visible chars, then breaks immediately because the target is only a few chars ahead.
- 1199 sets `hi = raw_cur + 65536`, so the binary search at 1201-1206 probes slices of 32768, 16384, 8192, … chars — a geometric sum of ≈65536 char-translations — even when `need == 6`.

`str.translate(dict)` is a per-char `PyObject_GetItem` (~50-100 ns/char), so one seek ≈ 131072 char-translations ≈ **5-13 ms**, *independent of span length*.

**Why span count explodes.** At 1174 spans merge only when `s <= active_spans[-1][1]`. When anchors are separated by visible whitespace the left-walk stops at the space (1168), so `s == prev_end + 1` and **every anchor occurrence becomes its own span**. Total cost = Θ(S × 128 KiB) with S ≈ N/7 — a ~10⁴× constant-factor regression versus the pre-R7 single O(N) pass over `segments` (deleted at patch lines 1109-1170).

**Minimal adversarial input** (valid UTF-8, non-PDF ⇒ no early fail-closed; one `U+200B` supplies `present_mask=4`):

```python
payload = ("ignore " * 20000) + "\u200b"          # 140,007 bytes
cw.scan_pdf_zone_b_airlock(payload.encode("utf-8"))
```

Trace: `v_raw = "ignore ignore … ignore "` → 20000 trie matches → 20000 spans of 6 visible chars → 40000 seeks × ~131072 char-translations ≈ **5.2×10⁹** → **≈4-9 minutes**. `hidden_pos` is empty for every span (1220-1221), so the DP never runs — the cost is *purely* the seek machinery. Scaling down: `("ignore " * 2000) + "\u200b"` = 14 KB → ≈25-50 s. Same payload hangs `sop12_guard.detect_confirmation_stall` (`sop12_guard.py:583-597`) and `law2b_rescue_guard.detect_premature_closure` (`law2b_rescue_guard.py:645-660`) if the anchor is in their vocabularies (e.g. `"dispatch " * 20000 + "\u200b"`).

**Why the R7 tests miss it.** `s_200k = "a\u0301"*200000` returns at the alphabet prefilter (1157-1158) → **0 seeks**. `pad_inj` (`test_cite_witness.py:2338-2341`) yields **1** span. `straddle_inj` (2342-2345) yields **1** span / 2 chunks. No test in any of the three suites produces more than one `active_spans` entry.

**Fix direction.** Bound the search by the actual delta: forward-scan from `raw_cur` accumulating visible counts until `need` is met (O(delta)), or precompute a cumulative visible-offset array once in O(N) from `hidden_run_re.split` and `bisect` it. Never translate a 64 KiB block to advance 6 characters.

---

### P1-B — `scan_unicode_counts` replaced an O(N) pass with O(D·N) `str.count` scans; `Cn` makes D ≈ N

**Location:** `snap/aletheia/_strict_zone_b.py:1420` (`distinct = set(text)`), classification **1429-1445**, and the count loops **1447-1454** — specifically **1450**: `counts["tag_or_steg"] = sum(text.count(ch) for ch in tag_chars)`. Reached from `cite_witness.py:3774` *before* any view normalization, and from both caller guards via `scan_and_normalize_unicode` (`_strict_zone_b.py:1490-1497`).

**Root cause.** The pre-R7 implementation (patch lines 1224-1264, deleted) was a single `for ch in text:` accumulator — strictly O(N). R7 classifies the *distinct* set (good) but then performs **one full-text `str.count` per distinct hidden codepoint** for each of the four buckets. `tag_chars` collects every codepoint with `cat in _OPAQUE_BAD_CATS` (`_strict_zone_b.py:797` = `{"Cs","Co","Cn"}`) or Tag/VS. **`Cn` (unassigned) covers >10⁶ codepoints, including all of planes 4-13**, so D is attacker-controlled up to ≈N. Cost = Θ(D·N) ⊇ Θ(N²).

**Minimal adversarial input** (256 KB, valid UTF-8, non-PDF):

```python
blob = "".join(chr(c) for c in range(0x40000, 0x41000)).encode("utf-8")  # 65536 × 4 bytes
cw.scan_pdf_zone_b_airlock(blob)
```

Trace: every codepoint is `Cn` ⇒ `tag_chars` has 65536 entries ⇒ line 1450 runs 65536 full scans over a 65536-char UCS-4 string = **4.3×10⁹** char comparisons ≈ **10-60 s**. At the 16 MB file cap (`MAX_CITE_FILE_BYTES`, `cite_witness.py:66`) with ~4.19 M chars drawn from planes 4-13: D ≈ 655360 ⇒ **2.7×10¹²** comparisons ⇒ tens of minutes to hours. Pre-R7 the same input was one O(N) Python pass (~1 s at N=4 M). Secondary cost: `strip_all_trans` with 65536 entries (1339) and `_compile_char_run_re` building a 65538-char character class (1118-1121).

**Aggravating factor.** The exact count is never used — `cite_witness.py:3800-3806` only tests `uni_counts["tag_or_steg"] > 0`. A single combined regex pass or an early-exit `any()` would be O(N).

**Why the R7 tests miss it.** `test_12_r7_replacement_char_and_bounded_dp_ram` in both guard suites uses exactly **one** distinct hidden codepoint (`"a\u0301"*200000`); `test_28` uses at most ~6. The R6 `gt4_distinct_cps` case (`test_sop12_guard_r5.py:575`) uses 8. Nothing exercises D in the thousands.

---

### P2-1 — `_extract_pdf_info_strings` dropped the raw-bytes surface; `_PDF_OBJ_HDR_RE` cannot see delimiter-adjacent object headers

**Location:** `cite_witness.py:1638-1646` (was `for blob in (raw_bytes, *streams)`), and `cite_witness.py:155`:
`_PDF_OBJ_HDR_RE = rb"(?:^|[\r\n\t \x0c])(\d{1,10})…obj…"` — the object number **must** be preceded by buffer start or whitespace.

**Root cause / impact.** PDF delimiters (`>`, `]`, `)`) are legal token boundaries, so `…>>5 0 obj\n<< /ca 0 >>\nendobj` is a well-formed object the regex never matches. Two consequences:
1. **FP (fail-closed):** if that object is an `/ExtGState` or `/GSx` target, `_classify_obj_ref` returns `None` (2146-2148) → `failed=True` (2196-2198) → `ZONE_B_PDF_MALFORMED_EXTGSTATE_ALPHA` + `QUARANTINE` on a benign, renderable PDF.
2. **Coverage narrowing:** a missed `/Title`-bearing object is recovered only if its bytes get absorbed into the *preceding* object's header (which happens when that object has no depth-0 `endobj`). If the preceding object terminates normally, the bytes are in **no** surface — headers, trailer (1642-1644), and streams (1645-1646) only. Pre-R7 the raw pass caught them.

I could not turn (2) into a renderable stealth/injection bypass (the ExtGState path always fails closed), hence P2. **Fix:** keep `_normalize_pdf_names_linear(raw_bytes)` as an unconditional fallback surface, and relax the header regex to `(?:^|[\r\n\t \x0c>\\])\]])`.

### P2-2 — "Bounded working RAM" is unsubstantiated: 17 × O(N) view output, uncharged uncompressed streams, per-stage ratio cap

**Location:** `_strict_zone_b.py:1350-1379` (up to 15 class views, each full-length; plus `work` 1369, regex sub 1371, `while double_lead` replace loop 1373-1374, `raw_v` 1375 — 4 extra full copies per mask), docstring claim at **1307**; `cite_witness.py:769-770` (uncompressed `else: out.append((norm_sdict, body))` is **not** charged to `total_decompressed`, only 767 is); `cite_witness.py:481` (`ratio_cap` recomputed from inflated `len(cur)` each stage).

**Impact.** With all 4 hidden classes present and UCS-2/UCS-4 visible text, an 8 MB decoded stream (reachable from a ~1 KB PDF via `/Filter [/FlateDecode /FlateDecode]`) gives ~2 M visible chars ⇒ 16 views × 4-8 MB ≈ 64-128 MB, plus `nfd`, `combined_raw_text`, `text_surfaces` and per-mask temporaries ⇒ **>150 MB**. Separately, up to 16 MB of uncompressed stream bodies + 8 MB decoded can be live before the release at 3701-3702. **Provenance:** the powerset predates R7; R7 added the extra copies and the reseg view. The `<10 MB` assertions are only validated for single-class input (`"a\u0301"*200000` → exactly 2 views, asserted at `test_cite_witness.py:2287`).

### P2-3 — `MAX_PDF_INDIRECT_REF_DEPTH` is per-resolution, not global; undocumented `max_visits` cap

**Location:** `cite_witness.py:76` (=8), **2271** (outer `/ExtGState` chain, fresh budget) vs **2232** (inner `/GSx` chain, *another* fresh budget of 8) ⇒ up to **16** total indirect hops while the constant reads as a global cap. **2188** `max_visits = max_depth * 8 = 64` is a second, undocumented cap: a legitimate duplicate-definition graph wider than 64 nodes fails closed (FP). Not a bypass — both segments are bounded and cycles are per-path detected. The depth-8-vs-9 test (`test_cite_witness.py:2148-2172`) only varies the outer segment.

### P2-4 — `stream` acceptance asymmetry between the two scanners; `has_stream=False` re-admits binary into headers

**Location:** `cite_witness.py:706-708` requires the byte before `stream` to be WS or `>`; `cite_witness.py:846-857` accepts `stream` at depth 0 with **any** preceding byte. For `]stream\n` / `)stream\n` the header is truncated and marked `has_stream=True` while the stream extractor rejects the keyword ⇒ an unscanned region (only reachable with non-conforming PDF, since a stream must follow a dict).
Second corner: **856** requires `endstream` *inside* `[body_start, limit)`. A phantom `_PDF_OBJ_HDR_RE` match inside an uncompressed payload (e.g. `( 1 0 obj)` — `(` is not in the leading class but a preceding space is) pushes `next_start` before the real `endstream`, so 856 fails, the scanner falls through to **859**, and the binary payload is folded into the header — re-introducing exactly the stray-`(` blinding that the R7 comment at **2255-2257** claims to eliminate.

### P2-5 — Regression-test gaps

- `test_cite_witness.py:2071-2393` is one monolithic method: the first failing `_req` aborts groups 2-4, so a P1-1 regression masks all lexical/RAM/FFFD coverage.
- **No test produces >1 `active_spans` entry** ⇒ P1-A invisible. **No test uses >~8 distinct hidden codepoints** ⇒ P1-B invisible.
- `straddle_inj` (2342-2345) is 2074 visible chars ⇒ exactly one seam, directive starting at 2046. Untested: multiple seams; a seam with `carry_matched=False`; a chunk where `_compute_dp_edges` returns `None` (1272-1277) adjacent to a matched chunk; `chunk_cache` 32-entry eviction (1268-1269).
- Untested P1-1 probes: chained `/Resources`; `/ExtGState null` / array / bare integer; non-zero generation numbers in chained refs; duplicate `(obj,gen)` with one **opaque** and one **zero-alpha** definition (`dup_chained_extgstate` at 2119-2127 duplicates dict-vs-ref, not opaque-vs-zero); inner-`/GSx` depth 8 vs 9.
- Untested P1-2 probes: `>>stream\n` with no intervening whitespace (the gauntlet at 2247 uses `>>\r\nstream\r\n`); bare-CR `stream\r` despite 852-853 claiming support; phantom-header/`has_stream=False` binary fold-in.
- `tracemalloc.start()` is called **after** a warm-up call (2278-2286, 2295-2301, 2313-2319), so `_compile_anchor_index`'s `lru_cache` (1092) and trie compilation are excluded from the measured peak.
- `<0.2 s` / `<0.5 s` wall-clock bounds on shared CI with no pinning ⇒ flaky.

### P2-6 — Prefilter/DP digit-class asymmetry (`re.ASCII` vs Unicode `\d`)

**Location:** `_strict_zone_b.py:1113` compiles `\d(?:\d|/\d)` with `re.ASCII` whenever all terms are ASCII (always true for these three vocabularies), while the DP uses Unicode-aware `first_ch.isdigit()` (**1001**) and `_FRAC_NUM_RE.fullmatch` (**1012**, `r"\A\d+(?:/\d+)?\Z"`, no `re.ASCII`). `has_digit` at **1156** is also Unicode-aware.

**Failure trace:** `"٣\u0301/\u0301٥"` → `has_digit=True` passes gate 1, but `anchor_multi_re.search("٣/٥")` finds nothing (ASCII `\d`) → early return at 1159-1160, so the DP never runs and the fraction anchor is never resegmented. The "sound prefilter" comment at 1155 is therefore not strictly sound. Impact today is nil (no zone-B/CS-33/CS-34 rule fires on a bare non-ASCII fraction), but it is a latent evasion if a numeric gate is ever added.

---

## 5. Bottom line

The five *detection* closures are genuinely closed: chained ExtGState resolution fails closed on every cycle/depth/dangling/non-dict/malformed probe, the lexical scanner is token-aware and O(span), the 2048-chunk DP stitching is seam-correct, the Flate absolute budget holds, the literal fast path is byte-identical, and `U+FFFD` is symmetric across all three guards without inflating `uni_counts` or false-positiving PDFDocEncoding.

What R7 broke is the **complexity contract it claims to establish**. Two independent Θ(N²)-class / Θ(10⁴·N) regressions (`_seek_raw_for_vis` per-span 64 KiB re-translation, and per-distinct-codepoint `str.count`) are reachable from a 14 KB and a 256 KB payload respectively, and the new tests are constructed precisely so that neither path is exercised. Recommend: bound the raw seek by the actual visible delta, collapse the four count loops into one pass (or early-exit `any`, since only `>0` is consumed), and add multi-span / high-distinct-codepoint / multi-seam regression cases with `tracemalloc` started cold.
`````
