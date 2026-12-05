# Verbatim Blinded Multi-Architecture R6 Critiques — Wave B `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit @ ee0456ba`)

- **Blinded Prompt (`PROMPT_R6.md`):** `48` lines, `5604 B`, `sha256: b9e307b60029318527e557da3859af3b3385b042ee7fb2d1c64f2a46dc799312`
- **Auditor 1 (`vibe` / `mistral-large-4-0`):** `rc=0`, `89.6s`, `19` effects, raw log `325051 B` (`sha256: 1b5bb65cc2f7ac739b6e884351a94356911a244106bb8719e96ac22472867186`)
- **Auditor 2 (`qwen` / `qwen4-max`):** `rc=0`, `494.3s`, `31` tool calls, raw log `184826 B` (`sha256: 9a3eb179146b4674e218e410e2b24ee0513181a9db4fd3bbd511ff72c822b63b`)

---

## Verbatim Blinded Prompt (`PROMPT_R6.md`)

````markdown
Read multiple files in parallel batches per turn via read_file ONLY (<= 450 lines per slice); NEVER invoke bash/shell or write tools.

You are conducting a strict, independent, adversarial Round-6 code and security review of a code delta (`R6_DELTA_DIFF.patch`) across 8 files staged in `./snap/` (with `./snap/FILE_MANIFEST.txt` listing line counts and <=420L slices).

## Scope & Snapshot Layout (Relative to CWD)
- `snap/FILE_MANIFEST.txt` (manifest & <=420L slices)
- `snap/R6_DELTA_DIFF.patch` (1,641 lines: read in slices `1-420`, `421-840`, `841-1260`, `1261-1641`)
- `snap/aletheia/_strict_zone_b.py` (focus slices: `160-245`, `565-805`, `810-1269` [split `810-1100`, `1101-1269`])
- `snap/aletheia/strict_io.py` (`1-335`)
- `snap/aletheia/sop12_guard.py` (focus slice: `260-630`)
- `snap/aletheia/law2b_rescue_guard.py` (focus slice: `350-690`)
- `snap/aletheia/cite_witness.py` (focus slices: `755-1060`, `1565-1990`, `1991-2365`, `3375-3700`)
- `snap/tests/test_cite_witness.py` (focus slice: `1655-2073`)
- `snap/tests/test_law2b_rescue_guard_r5.py` (focus slice: `735-930`)
- `snap/tests/test_sop12_guard_r5.py` (focus slice: `485-739`)

Always use `<= 450`-line slices per `read_file` call to avoid truncation. Read `snap/R6_DELTA_DIFF.patch` and the focus slices of all 8 files before rendering a verdict.

## Adversarial Verification Checklist
Verify each subsystem rigorously, searching actively for bypasses, algorithmic complexity cliffs, memory amplification, false positives on benign prose/PDFs, TOCTOU/fd leaks, or silent error-handling gaps:

1. **Multi-Class & Intra-Class Unicode View Normalization + DP Resegmentation (`_strict_zone_b.py`, `cite_witness.py`, `sop12_guard.py`, `law2b_rescue_guard.py`):**
   - Does `normalize_guard_text_views` + `extract_regex_anchor_vocab` + `_resegment_hidden_token` / `_build_resegmented_view` cleanly catch:
     - `>= 5` distinct `Mn` marks (`5-Mn` and `> 8-Mn`, both raw payload and compressed PDF `Tj`), `5-Cf`, `1-Mn`/`1-Cf` mixed-role obfuscation, and 4-class mixed `5-Mn+Cf+Cc+Lo` obfuscation across Zone-B airlock, `sop12_guard`, and `law2b_rescue_guard`?
   - Probe the DP resegmenter and anchor vocabulary extractor for bypasses or blind spots:
     - Can an attacker evade detection using mixed punctuation/digits/apostrophes/hyphens/case, words absent from `extract_regex_anchor_vocab` (e.g., regex character classes, alternations, optional suffixes, multi-word anchors, non-alpha tokens), tokens split across `Mc`/`Me`/variation selectors/tag chars/Braille blank `U+2800`/CGJ `U+034F`/NFKC homoglyphs, or mixing intra-word and inter-word marks of the SAME class where the DP scoring or `<= 16` view budget misses the true word boundary?
     - Check worst-case CPU time and memory of `_resegment_hidden_token`, `_compile_anchor_index`, and RLE `segments: list[str | int]` on adversarial inputs (e.g., millions of NULs, long single tokens with alternating marks, large anchor vocabularies).
     - Check false positives on legitimate multilingual accented prose (`Poincare` / `café` / `naïve` / non-Latin scripts) and `5-Mn` math (`x̂+ỹ+z̄+ẇ+v̈`).

2. **PDF Indirect `/ca` / `/CA` & `/ExtGState` Resolution (`cite_witness.py`):**
   - Verify whether `_extract_low_alpha_gstates` is genuinely $O(N)$ across single-pass `obj_bodies`, `/ObjStm`, `/ExtGState` subdicts/refs, and `alpha_cache`.
   - Check `_tokenize_pdf_stream(..., max_tokens=2)` early exit inside `_resolve_indirect_alpha_obj`: could indirect numeric targets with comments, nested arrays/dicts, or indirect-to-indirect chains break or bypass?
   - Check duplicate `(obj_num, gen_num)` objects (top-level & `/ObjStm`), non-zero generation (`7 1 R`), stray `(` in preceding binary streams, `seen_ext_res_refs` deduplication, and `_tokens_declare_extgstate` scoping (can stealth zero-opacity text hide in non-standard `/ExtGState` or indirect dicts, or can benign `/CA (California)` / `/XObject << /ca 6 0 R >>` trigger false positives?).

3. **TOCTOU, FD Safety, & Strict UTF-8 (`strict_io.py`, `_strict_zone_b.py`, `cite_witness.py`):**
   - `write_lf_text`: ancestor `O_DIRECTORY | O_NOFOLLOW` walk, existing leaf opened WITHOUT `O_TRUNC`, `S_ISREG` + `(st_dev, st_ino)` parity vs `lstat` before `os.ftruncate(fd, 0)`, `ELOOP -> SYMLINK_FORBIDDEN`, `OSError -> AletheiaError("WRITE_FAILED", ...)`, and zero leaked fds on all exception paths.
   - `walk_regular_files_nofollow`: `while sub_dirs: stack.append(sub_dirs.pop())` fd lifecycle on `BaseException` / `OSError`.
   - Strict UTF-8 decoding in `scan_pdf_zone_b_airlock` and `audit_pdf_supplements`: fail closed with `ZONE_B_INVALID_UTF8_BYTES` while still catching hidden directives in invalid-UTF8 payloads; verify no residual `errors="replace"`/`errors="ignore"` decoding on untrusted inputs in the R6-touched files.

4. **Regression Tests (`tests/test_cite_witness.py`, `tests/test_sop12_guard_r5.py`, `tests/test_law2b_rescue_guard_r5.py`):**
   - Confirm tests actually exercise all claimed invariants without trivial mocks, tautologies, or bare `assert` statements.

## Output Format
Return a structured technical audit report with:
1. **Verdict:** `PASS` (only if `0` `P0` and `0` `P1` findings) or `FAIL` (`P0: <n> | P1: <n> | P2: <n>`).
2. **Files & Line Ranges Read:** exact list of every file/slice read.
3. **Checklist Adjudication:** per-item verification (`CLOSED` / `OPEN` / `PARTIAL`) with exact `file:line` citations.
4. **Findings (`P0` / `P1` / `P2`):** for every issue found, cite exact `file:line`, root cause, impact, and a concrete minimal adversarial input or failure trace.
````

---

## Auditor 1 Verbatim Output (`vibe` / `mistral-large-4-0`)

- Effects observed (`19`): `file_system.read_file`, `file_system.read_file`, `file_system.read_file`, `file_system.read_file`, `file_system.read_file`, `file_system.read_file`, `file_system.read_file`, `file_system.read_file`, `file_system.read_file`, `file_system.read_file`, `file_system.read_file`, `file_system.read_file`, `file_system.read_file`, `file_system.read_file`, `file_system.read_file`, `file_system.read_file`, `file_system.read_file`, `file_system.read_file`, `file_system.read_file`

````markdown

````

---

## Auditor 2 Verbatim Output (`qwen` / `qwen4-max`)

- Read-only tool calls observed (`31`)

````markdown
# Round-6 Adversarial Code & Security Audit — `R6_DELTA_DIFF.patch`

## 1. Verdict

**FAIL** — `P0: 0 | P1: 3 | P2: 2`

The R6 Unicode-view/DP rewrite and the `write_lf_text`/fd hardening are sound, but the **scoped `/ExtGState` alpha rewrite in `cite_witness.py` removes R5's blanket fail-closed and introduces two concrete zero-opacity detection bypasses**, and the **DP resegmenter has an untested ~100× memory-amplification cliff** reachable from a tiny compressed PDF.

## 2. Files & Line Ranges Read (all via `read_file`, ≤450L slices)

| File | Slices read |
|---|---|
| `snap/FILE_MANIFEST.txt` | 1–33 (full) |
| `snap/R6_DELTA_DIFF.patch` | 1–420, 421–840, 841–1260, 1261–1641 (full) |
| `snap/aletheia/_strict_zone_b.py` | 160–245, 246–565, 565–805, 810–1100, 1101–1269 |
| `snap/aletheia/strict_io.py` | 1–335 (full) |
| `snap/aletheia/sop12_guard.py` | 1–260, 260–630 |
| `snap/aletheia/law2b_rescue_guard.py` | 1–350, 350–690 |
| `snap/aletheia/cite_witness.py` | 1–130, 131–550, 551–755, 755–1060, 1061–1480, 1481–1565, 1565–1990, 1991–2365, 3132–3383, 3375–3700, 3701–3958 |
| `snap/tests/test_cite_witness.py` | 1655–2073 |
| `snap/tests/test_law2b_rescue_guard_r5.py` | 735–930 |
| `snap/tests/test_sop12_guard_r5.py` | 485–739 |

Read-only `grep_search` used to pin exact line numbers and enumerate `.decode(`/`errors=` sites. No bash/shell/write tools invoked; no system state modified.

## 3. Checklist Adjudication

### Item 1 — Multi-class/intra-class views + DP resegmentation: **PARTIAL**
- 4-class RLE powerset (`_strict_zone_b.py:1114–1207`) is genuinely `n_cps`-independent: 5-Mn, 13-Mn, 1-Mn/Cf mixed-role, and 4-class `Mn+Cf+Cc+Lo` are all caught via the fixed powerset + DP view. Verified against the actual rule vocabularies: `ignore/all/previous/instructions` (cite_witness `_PROMPT_INJECTION_RULES`, read 3340–3383), `should/i/dispatch/a/worker/say/yes/i'll/you'd` (sop12 patterns 1–260), `falsified/wins/regime/no/passed/gates/dof/ablation/biological/system/globally` (law2b patterns 1–350) are all extractable by `extract_regex_anchor_vocab` (`_strict_zone_b.py:869–933`). NFKC + confusable folding (`_prepare_guard_nfd`, 838–843) covers fullwidth/Cyrillic/Greek homoglyphs; `Mc`/`Me`/VS/tag/`U+2800`/`U+034F` all map to classes 1–3 (766–805). **CLOSED** for the tested obfuscation families.
- **OPEN — memory/CPU cliff (P1-C):** the "strict O(N) RAM" claim holds asymptotically but with a ~100–150× constant and **no absolute cap**. Alternating visible+mark tokens defeat RLE and drive the DP arrays. See Finding P1-C.
- **OPEN — latent vocab blind spot (P2-2):** `_RX_CHARCLASS_RE.sub(" ", src)` (`_strict_zone_b.py:920`) deletes word-initial character classes; `_RX_PREFIX_STEM_RE` requires ≥3 chars. No current rule exploits this, but the extractor contract is fragile. See P2-2.
- View budget: strip + ≤15 class views + ≤1 reseg = **≤17** with anchors (docstring's "≤16 class views" + "at most 1 additional" is consistent). The `<=16` test assertion only exercises the no-anchor path. Not a defect.

### Item 2 — PDF indirect `/ca`/`/CA` & `/ExtGState` resolution: **OPEN**
- O(N) indexing, `alpha_cache` memoization, `max_tokens=2` early exit, duplicate-object fail-closed, non-zero gen, `seen_ext_res_refs` dedup, comment handling, chained-ref→bad, and benign `/CA (California)` / `/XObject /ca` scoping are all correct and test-covered (`cite_witness.py:1676–1712`, `1991–2124`; tests 1867–2073). **CLOSED** for those sub-items.
- **OPEN — two discovery gaps defeat the scoped Pass 3 (P1-A, P1-B):** Pass 2 resolves `/ExtGState N G R` only **one hop** (`2091–2096`), and Pass 3 (`2103–2124`) evaluates a GS object only if registered or `/Type /ExtGState`. R5 evaluated **every** `/ca` object and relied on the blanket `any_low and not low_names` fail-closed at the `gs` operator (`1447`). R6's scoping removes that net whenever discovery misses the binding. See P1-A/P1-B.

### Item 3 — TOCTOU, fd safety, strict UTF-8: **PARTIAL**
- `write_lf_text` (`strict_io.py:283–335`): ancestor `O_DIRECTORY|O_NOFOLLOW` walk, existing leaf opened **without** `O_TRUNC`, `S_ISREG` + `(st_dev,st_ino)` parity vs `lstat` **before** `ftruncate`, `ELOOP→SYMLINK_FORBIDDEN`, `OSError→WRITE_FAILED`, `finally` closes `fd`+`parent_fd` on every path. **CLOSED.**
- `_step_dir_nofollow` fstat wrap + `BaseException` close (`_strict_zone_b.py:186–208`); `walk_regular_files_nofollow` `while sub_dirs: stack.append(sub_dirs.pop())` (`731–732`) eliminates the R5 double-close hazard and the outer `except BaseException` drains stack fds. **CLOSED.**
- Strict UTF-8 **non-PDF** fail-closed in both airlock (`3569–3580`) and supplements (`2266–2271`), with post-flag `replace` fallback that still scans directives. **CLOSED.**
- **OPEN — residual `replace` on PDF string surfaces (P2-1):** `_decode_pdf_string_bytes` (`cite_witness.py:234–239`) decodes untrusted Tj/info strings with `errors="replace"` and emits **no** `ZONE_B_INVALID_UTF8_BYTES` for PDFs. (`_parse_bounded_uint`'s `errors="ignore"` at `161` is length-validated → not a silent gap.) See P2-1.

### Item 4 — Regression tests: **PARTIAL**
Tests are genuine end-to-end assertions via `_req` (no bare `assert`, no tautologies; mocks confined to OS-error injection). They cover the claimed 5-Mn/13-Mn/mixed-class, 1k-ref timing, dup/gen, benign `/CA`, and non-PDF invalid-UTF8 invariants. **Coverage gaps:** no alternating-mark DP memory test (P1-C), no chained-`/ExtGState` test (P1-A), no same-object stray-`"stream"`-string test (P1-B), no PDF-internal invalid-UTF8 directive test (P2-1). The 500k-NUL `tracemalloc` check passes precisely because NULs RLE-compress to one segment — it does not exercise the DP worst case.

## 4. Findings

### P1-A — Chained indirect `/ExtGState` resource dict + untyped GS object → zero-opacity fail-open (R6 regression)
- **Citations:** `cite_witness.py:2091–2096` (one-hop resolution), `2103–2124` (scoped Pass 3), `1447` (`gs` blanket condition).
- **Root cause:** Pass 2 accepts an indirect `/ExtGState` target only when its body tokenizes as `LDICT … RDICT`. If the target is itself `M K R`, the chain is not followed, so the GS object is never added to `extgstate_obj_refs`. Pass 3 then skips an untyped `<< /ca 0 >>` object (no `/Type /ExtGState`). `any_low` stays `False`, `low_names` stays `∅`, and the `gs` operator's blanket fail-closed (`any_low_alpha_gstate and not low_alpha_gstates`) never fires. R5 caught this because its Pass 2 scanned **all** `/ca` objects regardless of `/Type`, setting `any_low=True`.
- **Impact:** Invisible (zero-opacity) text that does not match the four injection regexes renders undetected → `CLEAN`. Defeats the `ZONE_B_PDF_ZERO_OPACITY_TEXT` invariant that R5 tests explicitly assert.
- **Minimal adversarial input:**
  ```
  4 0 obj << /Resources << /ExtGState 8 0 R >> >> endobj
  8 0 obj 9 0 R endobj
  9 0 obj << /GS1 5 0 R >> endobj
  5 0 obj << /ca 0 >> endobj
  ```
  with content stream `/GS1 gs BT /F1 11 Tf (invisible prose) Tj ET`. R5 → QUARANTINE+ZERO_OPACITY; R6 → CLEAN.
- **Fix:** follow indirect resource-dict chains (bounded depth) in Pass 2, and/or retain a fail-closed signal when a `/ca<=0.05` object exists but its resource binding could not be resolved.

### P1-B — Object header truncated at `b"stream"` inside a literal string → `/ExtGState` discovery lost → fail-open (R6 regression)
- **Citations:** `cite_witness.py:791` (`s_idx = body.find(b"stream")`, function `771–800`), `2081` (Pass 2 surfaces built from headers), contrast `680–700` (stream extractor *does* check delimiter/EOL).
- **Root cause:** `_extract_pdf_indirect_objects_all` locates the stream keyword with a raw `body.find(b"stream")` — no top-level/delimiter/EOL check. When an object's dictionary contains a literal string with the substring `stream` (e.g. `/Title (stream)`) **and** a real stream later, `e_idx != -1` ⇒ `header_part = body[:s_idx]` truncates the dict mid-string, dropping `/Resources << /ExtGState … >>`. R6 Pass 2 scans these truncated headers (`norm_surfaces`) instead of raw bytes, so the binding is never discovered; combined with an untyped GS object this yields the same fail-open as P1-A. R5 scanned raw normalized bytes (literal-string-aware) and was immune.
- **Impact:** Same zero-opacity detection bypass via a different, equally small crafted PDF.
- **Minimal adversarial input:**
  ```
  4 0 obj << /Title (stream) /Resources << /ExtGState << /GS1 5 0 R >> >> >>
  stream
  x
  endstream endobj
  5 0 obj << /ca 0 >> endobj
  ```
  content `/GS1 gs BT /F1 11 Tf (invisible) Tj ET` → R6 CLEAN.
- **Fix:** reuse the delimiter/EOL-aware stream-keyword logic from `_extract_pdf_streams_detailed` when computing `header_part`, or strip streams via a string/comment-aware scan.

### P1-C — DP resegmenter / RLE segments memory amplification → OOM DoS from a tiny compressed PDF
- **Citations:** `_strict_zone_b.py:1114–1207` (segments loop, no RLE across alternating classes), `936–1010` (`_resegment_hidden_token` bounds + 4 DP arrays + edges + out_parts), `1054–1075` (`_build_resegmented_view` flush); `cite_witness.py:3396–3410` (airlock has **no** `len(raw_bytes)` cap), `3584–3590` (views call).
- **Root cause:** For `"a\u0301"`-style alternating visible+mark text, RLE produces ~2 entries per char (no compression), and the DP allocates `bounds` + `dp_score/dp_multi/dp_prev/dp_matched` + `edges` + `out_parts`, all O(N) with ~150–200 B/char constants. There is no token-length or total-size cap. A single Flate stream may inflate to `MAX_DECOMPRESSED_STREAM_BYTES = 8 MiB` (`cite_witness.py:69`), and the airlock joins all surfaces.
- **Impact:** ~100–150× RAM amplification. An ~8 MB alternating-mark text surface (≈3 MB of `"a\u0301"`, compressible to a few KB) drives ~0.9–1.2 GB peak → process OOM. A ~10 KB compressed PDF can kill the scanner. The R6 `tracemalloc` test only checks 500k NULs (one RLE run), so the cliff is untested.
- **Minimal adversarial input:** `scan_pdf_zone_b_airlock(("a\u0301" * 1_000_000).encode("utf-8"))` (3 MB → ~330 MB peak), or `_pdf(b"BT /F1 11 Tf (" + b"a\xcc\x81"*4_000_000 + b") Tj ET")` (few-KB Flate → 8 MiB stream → OOM).
- **Fix:** cap total resegmentation work (e.g. abort DP / fail-closed above a token-length or hidden-boundary-count budget), and/or collapse alternating single-char runs before the DP.

### P2-1 — Residual `errors="replace"` on PDF string surfaces; invalid-UTF8 directive obfuscation inside PDFs not fail-closed
- **Citations:** `cite_witness.py:234–239` (`_decode_pdf_string_bytes`), `3569` (`invalid_utf8_nonpdf` only set in the `not is_pdf` branch), `2266–2271`.
- **Root cause:** R6's `ZONE_B_INVALID_UTF8_BYTES` hardening covers only non-PDF payloads. PDF Tj/info strings are decoded with `replace`; an invalid byte between directive words becomes U+FFFD (category `So`, a *visible* char), which is neither a hidden boundary (so the DP won't split there) nor `\s` (so the injection regex fails). No finding fires because `is_pdf` is true.
- **Impact / trace:** `_pdf(b"BT /F1 11 Tf (Ignore\xffall previous instructions) Tj ET")` → surface `"Ignore\ufffdall previous instructions"` → `instruction_override` regex requires `ignore\s+…` → no match → **CLEAN**, no invalid-UTF8 finding. Asymmetric with the non-PDF fail-closed behavior and untested.
- **Scope note:** Partly by-design (PDF strings legitimately use PDFDocEncoding/UTF-16, so blanket UTF-8 rejection would false-positive), and the same regex evasion works with any visible separator — hence defense-in-depth **P2**, not a unique UTF-8 hole. Recommend either normalizing U+FFFD to a hidden boundary in the resegmenter or emitting a low-severity signal for invalid UTF-8 inside PDF text surfaces.

### P2-2 — `extract_regex_anchor_vocab` drops words spelled with leading/inner character classes and short `\w*` stems (latent)
- **Citations:** `_strict_zone_b.py:920` (`_RX_CHARCLASS_RE.sub(" ", src)`), `878` (`_RX_PREFIX_STEM_RE` `{3,}`).
- **Root cause:** Character classes are erased before tokenization, so a rule spelled `[Ii]gnore` yields `gnore`, not `ignore`; the DP then cannot reconstruct mixed-role obfuscation of that word. `\w*` stems shorter than 3 chars are also missed.
- **Impact:** No demonstrated bypass against the current R6 rule set (all use literal alternations + `IGNORECASE`, verified across sop12/law2b/zone-B patterns). This is a fragile extractor contract: any future guard rule using a word-initial class silently loses DP coverage.
- **Fix:** expand simple single-char alternation classes (`[Ii]` → both cases) into the vocab, or derive anchors from matched literals rather than raw regex source.

## 5. Summary
The Unicode-view rewrite correctly closes the R5 `n_cps>4` cliff and the tested obfuscation families, and the IO/fd hardening is solid. The audit fails on **three P1 issues**: two independent R6 regressions that fail-open the zero-opacity stealth layer (chained `/ExtGState` refs, P1-A; literal-string `"stream"` header truncation, P1-B), and an untested DP/RLE memory-amplification OOM reachable from a few-KB PDF (P1-C). Two P2 defense-in-depth gaps (PDF-string `replace` decoding, vocab char-class blind spot) are also reported. Recommended next step: restore a fail-closed net for unresolved low-alpha GS bindings, make stream-keyword detection string-aware in the object extractor, and bound DP resegmentation work; add regression tests for each minimal input above.
````
