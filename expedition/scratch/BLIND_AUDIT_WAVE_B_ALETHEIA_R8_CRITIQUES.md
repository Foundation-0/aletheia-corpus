# Verbatim Blinded Multi-Architecture R8 Critiques — Wave B `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit @ ad8ea09b7bb4`)

- **Blinded Prompt (`PROMPT_R8.md`):** `50` lines, `7327 B`, `sha256: e387134edca1c096876158a330047238d3ac21aa14544a74a4f8f2e5ff5fb80f`
- **Auditor 1 (`vibe` / `mistral-large-4-0`):** `rc=0`, `74.2s`, `15` `file_system.read_file` effects, raw log `177271 B` (`sha256: 233ea794f0bd962a8408babd43726ab17b65c3913d9df6e60818eddfdf39c5bd`)
- **Auditor 2 (`qwen` / `qwen4-max`):** `rc=0`, `530.8s`, `26` read-only tool calls, raw log `191765 B` (`sha256: f6b360c49191e79dcbcca27956ea748aab7f6af70066fa2162b4d995949eb5b9`)
*(Note: Initial `qwen` attempt at `--timeout 600` aborted with `rc=55` at `600.7s` after `35` read/grep calls before emitting output; re-run at `--timeout 1200` with 4-turn parallel batching instruction succeeded cleanly at `530.8s`.)*

---

## Verbatim Blinded Prompt (`PROMPT_R8.md`)

`````markdown
IMPORTANT EXECUTION CONSTRAINT: Read multiple files in parallel batches (6-10 slices per turn) via read_file ONLY using <= 500-line slices (consult FILE_MANIFEST.txt for line offsets), complete all reads within 3-4 turns, and emit the final report concisely; NEVER invoke bash/shell, subagent, delegation, or write tools.

# Independent Adversarial Verification — Security & Complexity Delta (`643d7b5ada44 -> ad8ea09b7bb4`)

You are performing an independent, strictly read-only adversarial code audit of a delta patch (`R8_DELTA_DIFF.patch`, 592 lines) and the affected Python security/guard modules in this isolated snapshot workspace. Do NOT assume the changes are correct or complete. Actively search for correctness bugs, bypass vectors, edge-case divergences, algorithmic complexity cliffs ($O(N^2)$ / $O(D \cdot N)$), memory leaks (`>= 10 MB`), or incomplete test assertions.

## Snapshot Files (Read in Parallel `<= 500`-Line Slices)
- `FILE_MANIFEST.txt` (176 lines) — full function/line index
- `R8_DELTA_DIFF.patch` (592 lines; read `1..450` and `451..592`)
- `aletheia/_strict_zone_b.py` (1,615 lines; focus slices `810..1155`, `1155..1460`, `1460..1615`, plus `1350..1460` caller context)
- `aletheia/cite_witness.py` (4,138 lines; focus slices `145..235`, `1625..1735`, `2080..2330`, `3580..3870`)
- `aletheia/sop12_guard.py` (970 lines; focus `560..625` caller integration)
- `aletheia/law2b_rescue_guard.py` (1,063 lines; focus `625..670` caller integration)
- `tests/test_cite_witness.py` (2,551 lines; focus slices `2075..2410`, `2405..2551`)

## Required Adversarial Audit Checklist (Delta Scope Only)
Inspect every changed line and all interacting callers/helpers for P0 (critical bypass/soundness failure), P1 (high regression/DoS/false-negative/broken-fix), or P2 (medium/minor hardening gap):

1. **Monotonic Cursor & Hidden-Run Seek (`aletheia/_strict_zone_b.py` `_seek_raw_for_vis`, `_extract_hidden_positions`, `_build_resegmented_view`):**
   - Check cursor monotonicity and exact boundary alignment when `target_vis <= vis_cur`, `need == 1`, leading/trailing/interior hidden runs, `len(all_hidden_list) <= 16` vs `> 16` (`collapse_trans` + exponential `step = 64` doubling/halving probe), and `not has_ascii_hidden and chunk.isascii()`.
   - Probe edge cases:
     - Can `raw_cur` stop inside a trailing hidden run or skip past a visible char when `need == 1` vs `need > 1`, causing `raw_span = nfd[r_start:r_end]` or windowed `save_r, save_v` (`ve - vs > MAX_DP_CHUNK_VIS`) to misalign `hidden_pos` or `has_leading_hidden` (`raw_span[0] in all_hidden_chars`)?
     - Look closely at `has_leading_hidden` (lines 1293-1298) vs the non-windowed path (`ve - vs <= MAX_DP_CHUNK_VIS`, lines 1257-1279), and what happens if `_seek_raw_for_vis(vs)` lands BEFORE vs AFTER hidden characters immediately preceding `vs`!
     - Could `hidden_pos` lose interior boundaries when `collapse_trans` maps `all_hidden_list[1:]` to `h_mark = all_hidden_list[0]`? What if `h_mark` is regex-escaped or appears inside a combining/ASCII sequence?
     - Could `step = 64` doubling/halving in lines 1224-1234 degrade super-linearly or infinite-loop on alternating visible/hidden characters when `len(all_hidden_list) > 16`?
     - Could `active_spans` creation (`L1181-1195`) or `MAX_DP_CHUNK_VIS` windowing (`L1280-1344`) still exhibit super-linear CPU or `>= 10 MB` RAM on adversarial inputs (many small anchors, many `>16` distinct hidden classes, `> MAX_DP_CHUNK_VIS` glued spans)?

2. **Single-Pass `scan_unicode_counts` & Combining Collapse (`aletheia/_strict_zone_b.py` `L1460-1615`):**
   - Check `freq = Counter(text) if len(distinct) > 256 else None` and `bucket_freq = Counter(text)` when `max(...) > 16`.
   - Check exact equivalence of counts across BOTH `len(distinct) <= 256` (small vs `> 16` bucket path) and `len(distinct) > 256` (`freq is not None`) for:
     - `tag_or_steg` (`_OPAQUE_BAD_CATS` vs `_is_tag_or_vs_cp`), `bidi_rtl`, `cc_control`, `cf_hidden` (note `0xFEFF` and `0x00AD` vs `Cf` vs `_BIDI_CPS` priority!), `combining_stack`, and `homoglyph_mixed`.
   - Check the `len(comb_chars) > 64` translation branch (`L1564-1568`):
     - Does mapping `comb_chars[1:]` to `lead_c = comb_chars[0]` preserve exact `combining_stack` match boundaries (can `lead_c` collide with anything else, or can `comb_chars` fail to match if `max_combining_stack == 1`, or can `re.escape(lead_c)` fail, or does `text.translate(comb_trans)` exceed `10 MB` RAM on large inputs)?
   - Check the homoglyph skip loop (`L1575-1607`):
     - Is `_is_scan_skip(ch)` identical in predicate to `(bidi_chars | tag_chars | cc_chars | cf_chars | comb_chars)`? Verify every branch (`_OPAQUE_BAD_CATS`, `_COMBINING_CATS`, `Cf`, `_BIDI_CPS`, `_is_tag_or_vs_cp`, `Cc not in _ALLOWED_CONTROL_CPS`, `0xFEFF`, `0x00AD`).
     - Wait: check if a character can match BOTH `cp in _BIDI_CPS` AND `cat == "Cf"` (`_BIDI_CPS` are `Cf`), or `U+034F` (is `Mn` -> `_COMBINING_CATS` vs hidden class 2 in `normalize_guard_text_views` — check consistency!).
     - Check whether the `for ch in text:` loop (`L1589`) runs in strict $O(N)$ time with zero regex/quadratic blowup when `has_ascii_alpha and has_confusable` is True and `len(distinct) > 256`.

3. **Three Minor Hardening Fixes (`P2-1`, `P2-6`, `P2-7`) & Existing Regression Tests (`test_28`, `test_29`):**
   - `P2-1` (`aletheia/cite_witness.py:155,157`): `_PDF_OBJ_HDR_RE` and `_PDF_INT_OBJ_RE` added `\x00)]}>` to allowed prefix delimiters. Check if any PDF delimiter is still missing (e.g. `true5 0 obj`? `%comment\n`? `(`/`[`/`/`?) or if allowing `)]}>` creates false-positive object header splits inside non-stream tokens or literal strings (`(foo)5 0 obj`)! Wait: check how `_split_pdf_obj_header_stream` / `_extract_pdf_indirect_objects_all` handles `)]}>` inside literal strings or comments!
   - `P2-6` (`aletheia/_strict_zone_b.py:1111-1116`): Check `\d(?:\d|/\d)|(?ai:...)` when `all(t.isascii() for t in terms)` vs `else`. Does `\d` match Unicode digits everywhere needed (e.g., `\d` before `/`, or `\d/\d` vs `1-digit` Unicode fractions/superscripts)? What if `anchor_words` contains a 1-char word or non-ASCII term?
   - `P2-7` (`aletheia/cite_witness.py:2254-2257`): Inline bare non-ref/non-dict values in `/ExtGState` (e.g., `/GS1 null` or `/GS1 0.0` or `/GS1 [5 0 R]`). Check what happens if `toks[idx + 1]` is `[5 0 R]` or `5 0` (incomplete ref) or a bare `NAME` like `/GS1 /Other` (wait: if `toks[idx + 1]` is `NAME`, `_consume_pdf_value` advances by 1 — could `/Other` then be misparsed as the next `gname` or miss a later entry?). Check exact `_consume_pdf_value` behavior on every token kind!
   - `tests/test_cite_witness.py`: Review `test_28` threshold adjustments (`1.5s`/`2.0s`) and every assertion in `test_29` (`L2405-2548`) for coverage gaps or fragile assumptions.

## Output Format
Report strictly verified file:line evidence only for files and lines you actually read.
1. **Checklist Matrix (1-line terse status per item: `CLOSED` / `OPEN` / `REGRESSION` + exact file:line evidence)**
2. **Severity Counts:** `P0: X | P1: Y | P2: Z`
3. **Findings (if any):** for each finding, state `[P0/P1/P2]`, exact `file:line`, minimal concrete counterexample/trigger, and exact impact.
4. **Final Verdict:** `PASS` (only if `P0 == 0` and `P1 == 0`) or `FAIL`.
`````

---

## Auditor 1 (`vibe` / `mistral-large-4-0`) — Verbatim Output

All required slices read. Here is the adversarial audit report.

## 1. Checklist Matrix

| Item | Status | Evidence |
|---|---|---|
| Cursor monotonicity / `target_vis <= vis_cur` early return | CLOSED | `_strict_zone_b.py:1211-1214` — `raw_cur`/`vis_cur` only advance; `need == 1` path consumes exactly one visible char (hidden pre-filtered at L1216) |
| Hidden-run seek, ≤16 vs >16 collapse | CLOSED | L1199-1206 builds `hidden_run_re`/`collapse_trans`; collapse maps `all_hidden_list[1:]→h_mark` but `_extract_hidden_positions` (L1127-1150) splits on runs and counts only visible part lengths, so `hidden_pos` boundaries are identical; `re.escape(h_mark)` at L1205 |
| `step=64` doubling/halving termination & complexity | CLOSED | L1224-1234: each probe iteration either advances `raw_cur` by ≥1 or halves `step` (min 1 → break); amortized O(N) over monotonic cursor, no infinite loop on alternating vis/hidden (single hidden chars consumed at L1216-1217 before run branch) |
| `has_ascii_hidden`/`chunk.isascii()` fast path | CLOSED | L1247-1252: fast path only when no ASCII hidden char exists, so `len(chunk)` equals visible count; otherwise falls back to `translate` |
| `has_leading_hidden` vs seek landing point | CLOSED | Both old binary search and new seek land `raw_cur` ON the target visible char (old: smallest `lo` with vis-count ≥ need; new: skip hidden then consume visible), so `raw_span[0] in all_hidden_chars` (L1293-1298) behaves identically pre/post patch |
| Windowed `MAX_DP_CHUNK_VIS` RAM/CPU | CLOSED | L1280-1344: `chunk_cache` capped at 32 entries (L1310-1311); seek amortized O(N) |
| `scan_unicode_counts` freq/bucket/count equivalence | CLOSED | `_strict_zone_b.py:1460-1615`: identical branch order (opaque→bidi→tag/vs→Cc→Cf/FEFF/00AD→comb); `Counter` (L1472, L1546) ≡ `text.count` (L1556-1564); `_BIDI_CPS` (Cf) hit bidi branch before Cf in both old and new |
| `len(comb_chars) > 64` collapse branch | CLOSED | L1564-1568: translate merges only combining chars to `lead_c`; run-length pattern `lead_c{m,}` counts exactly the ≥m runs; `re.escape` applied; single O(N) translate copy |
| `_is_scan_skip` predicate ≡ old skip-set union | CLOSED | L1489-1499 covers opaque, comb, Cf (incl. bidi-Cf), bidi_cps, tag/vs, disallowed Cc, 0xFEFF/0x00AD — superset-equal to `bidi\|tag\|cc\|cf\|comb` union used at L1575-1583; homoglyph loop L1589-1607 is O(N) set lookups |
| P2-1 PDF obj-header delimiters | CLOSED | `cite_witness.py:155,157` — new prefixes `\x00)]}>` only widen match after a delimiter; literal-string FPs pre-existed via space prefix; `_split_pdf_obj_header_stream` (L785-860) remains token-aware for body splitting |
| P2-6 `(?ai:...)` anchor regex | CLOSED | `_strict_zone_b.py:1111-1116` — ASCII branch keeps bare `\d(?:\d\|/\d)` (now Unicode-digit capable, intended per test L2543-2548); non-ASCII branch unchanged semantics |
| P2-7 inline bare ExtGState values | CLOSED | `cite_witness.py:2254-2258` — non-ref/non-dict value → `bad_extgstate_alpha` (fail-closed); `_consume_pdf_value` (L1736-1770) skips arrays/refs whole, so `/GS1 [5 0 R]` or `/GS1 /Other` cannot desync the scan |
| test_28/test_29 assertions | OPEN (P2) | `tests/test_cite_witness.py:2299,2316,2333` — timing thresholds relaxed 0.2s→1.5s/2.0s; test_29 assertions (L2405-2548) otherwise match code behavior |

## 2. Severity Counts

`P0: 0 | P1: 0 | P2: 1`

## 3. Findings

- **[P2]** `tests/test_cite_witness.py:2299,2316,2333` — test_28 performance gates relaxed from 0.2s to 1.5s/2.0s (and 0.5s→2.0s for the 200K airlock). This is a test-hardening gap: a ~7x slowdown regression in the R7 P1-3 path would now pass CI. No correctness impact.
- **[P2, informational]** `aletheia/cite_witness.py:2254-2258` — the new P2-7 branch has no `idx + 1 < tn` guard, so a trailing lone `/Name` inside an `/ExtGState` subdict (previously ignored via `idx += 1`) now sets `bad_extgstate_alpha`. Direction is fail-closed (quarantine), not a bypass.

## 4. Final Verdict

**PASS** — no P0 bypass/soundness failures and no P1 regressions found in the delta scope; the new seek is amortized O(N) with exact boundary alignment, `scan_unicode_counts` count equivalence holds across all three counting paths, and all three P2 hardening fixes fail closed.

---

## Auditor 2 (`qwen` / `qwen4-max`) — Verbatim Output

# Independent Adversarial Verification — R8 Delta (`643d7b5a → ad8ea09b`)

All reads completed (4 parallel batches, ≤500-line slices, read-only). Every changed line and interacting caller/helper inspected.

## 1. Checklist Matrix

| # | Item | Status | Evidence |
|---|------|--------|----------|
| 1a | Cursor monotonicity / `need==1` vs `need>1` boundary alignment | **CLOSED** | `_strict_zone_b.py:1211-1249` — invariant verified: both exit paths stop immediately after the last consumed visible char (`need==1` break at 1236-1239; chunk path reaches `need==0` only when `v_cnt==need`, i.e. all-visible chunk, since `v_cnt ≤ len(chunk) ≤ need`). `raw_cur` never lands inside a hidden run; `target_vis <= vis_cur` early-return only fires at aligned positions (span targets strictly increase: merged `active_spans` at 1189-1193, windowed restore at 1289-1292). |
| 1b | `has_leading_hidden` windowed vs non-windowed | **CLOSED** | `_strict_zone_b.py:1293-1298` — by the 1a invariant `r_cur` is just after visible #`cur-1`, so `raw_span[0] in all_hidden_chars` ⟺ hidden glue immediately precedes `cur`; leading run correctly excluded from `hidden_pos` (acc==0 skip, 1145-1150) and handled via `carry_matched`. Non-windowed path (1261-1279) needs no offset-0 boundary (`idx>0` guard in `_resegment_hidden_token`, 1055-1058). |
| 1c | `collapse_trans` / `h_mark` interior boundaries | **CLOSED** | `_strict_zone_b.py:1199-1206, 1131-1150` — keys are hidden-only cps; visible chars unchanged, so run boundaries identical to full char-class; `h_mark` is hidden (disjoint from `v_raw`), `re.escape`d; ASCII/combining `h_mark` safe. |
| 1d | `step=64` probe loop termination / complexity | **CLOSED** (P2 note) | `_strict_zone_b.py:1224-1234` — no infinite loop: each iteration advances `raw_cur` or strictly halves `step` to 1 then breaks on a visible char. Alternating h/v never enters probe (requires 2 consecutive hidden). O(N) overall; ~127 char-translates per short (2-63) hidden run → ~40x constant on `hhv` repeats (Finding 3). |
| 1e | `active_spans` / windowing CPU & RAM | **CLOSED** | `_strict_zone_b.py:1181-1195, 1280-1344` — per-match extension bounded by `margin` (vocab constant); `chunk_cache` capped at 32 entries (1315); probe slices ≤65536 chars transient. No new ≥10 MB vector. |
| 2a | `freq`/`bucket_freq` count equivalence (both paths) | **CLOSED** | `_strict_zone_b.py:1475, 1501-1556` — identical elif-chain partitions each distinct cp into exactly one bucket; `ch_cnt` sums ≡ `text.count`/`Counter` sums. |
| 2b | Classification priority (`0xFEFF`/`0x00AD`/Cf/`_BIDI_CPS`/opaque) | **CLOSED** | `_strict_zone_b.py:764-779` constants verified: `_BIDI_CPS` all Cf, disjoint from `_OPAQUE_BAD_CATS={Cs,Co,Cn}` → opaque-first reorder (1503-1508) cannot invert any cp. U+034F ∉ `_BIDI_CPS`; routes via `_STEALTH_TAG_CPS` → `tag_or_steg` in both old/new, and `_is_scan_skip` covers it via `comb_cats`. |
| 2c | `_is_scan_skip` ≡ bucket union | **CLOSED** | `_strict_zone_b.py:1490-1499` vs 1575-1583 — bidirectional subset proof over all branches (opaque→tag, comb, Cf, bidi, tag/VS, disallowed Cc, FEFF/00AD); every skip-True cp lands in a bucket and vice versa. |
| 2d | `>64` combining collapse exactness | **CLOSED** (P2 note) | `_strict_zone_b.py:1564-1568` — all-comb→`lead_c` preserves maximal-run boundaries (non-comb unchanged, `lead_c` occurrences are themselves combining); ≡ char-class `{k,}` for any `max_combining_stack ≥ 1`. Full-text copy = Finding 2. |
| 2e | Homoglyph loop O(N) | **CLOSED** | `_strict_zone_b.py:1589-1607` — per-char frozenset/comparison only, zero regex; skip set built O(D). |
| 3a | P2-1 delimiter-adjacent headers | **OPEN** (P2 residual) | `cite_witness.py:155,157` — targeted `>>5 0 obj` bypass fixed (test 2505-2515 verified reachable). Residual: regex still not string-aware; `}` ∉ `_PDF_DELIM_BYTES` (`cite_witness.py:152`) — Finding 1. |
| 3b | P2-6 Unicode-digit anchor regex | **CLOSED** | `_strict_zone_b.py:1111-1116` — `\d` alternative unflagged (Unicode) in all 3 branches; `(?ai:…)` scoping ≡ old global ASCII|IGNORECASE for trie; DP side already Unicode (`_FRAC_NUM_RE` 880, `isdigit()` 990). Test 2536-2541 trace verified ("٣٥foo", 5 visible, span [0,5], boundary {2} → "٣٥ foo"). |
| 3c | P2-7 inline bare ExtGState values | **CLOSED** | `cite_witness.py:2254-2258` + `_consume_pdf_value` 1736-1768 — verified every token kind: `null`/NUM/NAME/OP → +1 (fail-closed flag); `[5 0 R]` → depth-matched RBRACK; `5 0` incomplete ref → +1, residual NUM skipped as non-NAME, later `/GS2` still parsed; `/GS1 /Other` consumes `/Other` as value (no key misparse); truncated `<< /GS1` → `idx+1>=tn` returns tn. No fail-open, no benign FP (spec-valid entries are dict/ref only). |
| 3d | test_28/test_29 assertions | **OPEN** (P2) | `tests/test_cite_witness.py:2302,2316,2336,2425-2432,2543-2548` — Finding 4. |

## 2. Severity Counts

**P0: 0 | P1: 0 | P2: 4**

## 3. Findings

**[P2-1] Residual: object-header regex not string-aware; `}` is not a PDF delimiter** — `cite_witness.py:155,157` (with truncation at `cite_witness.py:880-883`).
Trigger: `<< /Title (x(y)5 0 obj z) /Resources … >>` — the nested `)` inside the literal string matches the new prefix class, creating a spurious `(5,0)` header and truncating the enclosing object's `header_part` at `match.start()`. `}` likewise splits mid regular-token (`endobj}5 0 obj`), since `}` ∉ `_PDF_DELIM_BYTES` (L152). Impact: layout-dependent header corruption (can drop `/Resources` discovery or fabricate duplicate bodies). **Not a delta regression**: the old prefix class already contained space, so `(y) 5 0 obj` inside nested strings matched pre-delta; no new bypass capability is introduced, and duplicate-body handling (`_classify_obj_ref`, 2143-2170) fails closed on the common layouts. Hardening gap only.

**[P2-2] New O(N) full-text allocation in `>64`-combining branch** — `_strict_zone_b.py:1564-1568`.
Trigger: uncompressed content stream (bypasses Flate budget, `cite_witness.py:768-769`; text blocks uncapped, `_flush_bt` 1290-1305) with ~3M chars cycling 65 marks U+0300..U+0340 → `text.translate(comb_trans)` adds a ~6 MB copy atop the ~6 MB live `combined_raw_text` during `scan_unicode_counts` (called at `cite_witness.py:~3783`). Impact: redundant peak where the prior char-class regex was zero-copy. Not a new ≥10 MB cliff: `_prepare_guard_nfd` (`_strict_zone_b.py:848-855`) already makes ≥2 full copies later in the same airlock call for any such input, so overall peak is unchanged.

**[P2-3] Probe halving constant-factor on short hidden runs (>16 classes)** — `_strict_zone_b.py:1224-1234`.
Trigger: `len(all_hidden_list) > 16` + repeated 2-char hidden runs (`h h v` × N): each run pays the full 64→32→…→1 halving cascade (~127 char-translates) regardless of run length → ~40x constant vs the ≤16-class regex path. Still strict O(N), no infinite loop; can approach the 1.5 s test budget on multi-MB adversarial inputs but does not cross it super-linearly.

**[P2-4] test_29 coverage gaps / fragile assertions** — `tests/test_cite_witness.py`:
- L2425-2432: `bool(s12_res)` / `bool(l2_res)` are **vacuous** — both guards always return a non-empty dict (fallbacks at `sop12_guard.py:611-616`, `law2b_rescue_guard.py:657-660`); only timing is actually asserted, not detection.
- No test combines the **windowed path** (`ve-vs > MAX_DP_CHUNK_VIS`) with `>16` hidden classes: `seek_probe` (2435-2449) uses 2 classes; the 131K-Cn anchor test (2477-2487) is a 6-char non-windowed span. `collapse_trans` × `has_leading_hidden` × window-restore interaction is untested.
- P2-7 covers only `/GS1 null` (2517-2528); `/GS1 /Other`, `/GS1 [5 0 R]`, `/GS1 0.0`, incomplete `/GS1 5 0` untested (verified correct by inspection above).
- `high_comb` (2543-2548) is a single run; no multi-run boundary-preservation or `max_combining_stack=1` case for the collapse branch; no high-D homoglyph test containing combining marks (skip-predicate equivalence untested empirically).
- Loose scaling gates: `dt_140k/dt_14k < 25` for 10× size admits ~O(N^1.4); Cn ratio `<10` for 4× admits ~O(N^1.66); test_28 absolutes relaxed 7.5×/4× (0.2→1.5 s, 0.5→2.0 s at L2302/2316/2336) mask constant-factor regressions; `max(dt_14k,1e-3)` floor makes the ratio gate tight/flaky if the 14 KB run is very fast.

## 4. Final Verdict

**PASS** — P0 == 0, P1 == 0. The monotonic seek rewrite is boundary-sound on both `need` paths and both hidden-class regimes; `scan_unicode_counts` is count-exact across all four freq/bucket paths with a verified-equivalent skip predicate; P2-6 and P2-7 are correctly closed; P2-1's targeted bypass is fixed. Four P2 hardening/test gaps remain (none delta-introduced soundness failures). Note: verification was static/read-only per constraints — no tests were executed.
