# Blinded External R5 Auditor Critiques — Wave B `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit @ ddf331ea3579`)
- **Blinded Prompt:** `$HOME/.cache/aletheia-snaps/wave_b_aletheia_r5/PROMPT_R5.md` (`45` lines, `5,571 B`, sha256: `e8c73375a6b2cf8596a7ae53cc1f4038a40b45372540a4765939d4a1bd896c42`)

---

## Auditor 1 (`vibe` / `mistral-large-4-0`)
- **Raw Log:** `vibe_r5.log` (`358889` B, sha256: `95d6acd9a6934104d155c20670a9d35f89afe0908c6a2ca795afbdf3c10700b1`)

````markdown
I'll start by reading the manifest and the first slice of the patch in parallel.

---

Continuing with the next patch slices.

---

Patch fully read. Now reading the production code, starting with `cite_witness.py`.

---

Now the airlock entry and `_strict_zone_b.py` sections.

---

Now `diagnose.py` and the regression test slices.

---

Now the regression test slices.

---

All test slices read. Let me verify the helper definitions at the top of `_strict_zone_b.py` (constants, `_split_clean_abs_parts`, `_step_dir_nofollow`) to close out the audit scope.

---

One final slice to confirm the class constants in `_strict_zone_b.py` (L760-805).

---

All 8 files plus the full patch have been read. Here is the audit.

## 1. Findings

**P0 Critical:** None

**P1 High:** None

**P2 Medium/Minor:**
- `[P2-1]` `aletheia/_strict_zone_b.py:988-994` (`normalize_guard_text_views`, `elif n_cps > 4:` branch): when 5+ distinct hidden codepoints appear, only singleton views (first 8 cps) and co-singleton views (`all_cps - {cp}`) are emitted — pairwise subsets like `{inter_A, inter_B}` are dropped. An attacker splitting inter-word spacing across 2 codepoints (e.g. `Should\u200b\u200cI`) and intra-word splitting across 2 others (`dis\u200d\u2060patch`) plus a 5th decoy codepoint produces no view that simultaneously spaces all inter-word cps and strips all intra-word cps, evading the guard. Fix: for `n_cps > 4`, additionally emit all 2-subsets (and ideally 3-subsets) of `distinct_cps`, still O(1) bounded.
- `[P2-2]` `aletheia/strict_io.py:296-306` (`write_lf_text`): the leaf `os.lstat` result is checked for symlink/regular, but `os.fstat(fd)` is only checked with `S_ISREG` — no `(st_dev, st_ino)` parity against `st_l` (unlike `_read_fd_or_resolve` at `aletheia/_strict_zone_b.py:355-360`). A regular-file swap between lstat and open is undetected (low impact: both regular, same dir, `O_NOFOLLOW`). Fix: compare `st.st_dev/st.st_ino` to `st_l`.
- `[P2-3]` `aletheia/cite_witness.py:3386` (`scan_pdf_zone_b_airlock`, non-PDF branch): `data.decode("utf-8", errors="replace")` remains outside `diagnose.py`; invalid UTF-8 becomes U+FFFD (So) and is not counted by `cc_control`, slightly weakening raw-payload signal. (In scope item 5, `diagnose.py` itself is fully strict.)

## 2. Verification Matrix

1. PDF indirect `/ca`/`/CA` resolver — `CLOSED` (`cite_witness.py:1622-1902`: fail-closed on dangling/chained/non-numeric/BAD_NUM; `<= 0.05` boundary; `gs` now zeroes both `fill_alpha` and `stroke_alpha` at `cite_witness.py:1432-1434`; q/Q stack at `cite_witness.py:1360-1390`; value-position `/ca` correctly not treated as key; `/ObjStm` + indirect `/ExtGState` binding covered).
2. Symmetric guard normalization — `OPEN (minor)` (`_strict_zone_b.py:849-945`: full 4-class powerset correct, but `n_cps > 4` subset cap has the P2-1 gap).
3. TOCTOU ancestor walk in `write_lf_text` — `CLOSED` (`_strict_zone_b.py:407-477` + `strict_io.py:274-320`: `O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC` per ancestor, symlink/dangling/non-dir fail-closed, `O_NONBLOCK` FIFO-safe, fd closed on all paths; only the P2-2 ino-parity nit).
4. `walk_regular_files_nofollow` fd cleanup — `CLOSED` (`_strict_zone_b.py:642-745`: `sub_dirs` closed in `finally` on error, moved to `stack` then closed per-pop or in outer `BaseException` handler; no double-close).
5. Strict UTF-8 in `diagnose.py` — `CLOSED` (`diagnose.py:125-129, 169-186, 288-291, 103-104`: all reads strict, `INVALID_UTF8` fail-closed; no `errors="replace"` remains).
6. Regression tests — `CLOSED` (`test_cite_witness.py:1657-1868`, `test_sop12_guard_r5.py:557-669`, `test_law2b_rescue_guard_r5.py:854-903`, `test_twin_check.py:512-516`: non-tautological `_req` assertions, real payloads plus benign controls; twin-check fix writes to the real dir, valid).

## 3. Verdict

VERDICT: PASS
COUNTS: P0=0 | P1=0 | P2=3
````

---

## Auditor 2 (`qwen` / `qwen4-max`)
- **Raw Log:** `qwen_r5.log` (`203977` B, sha256: `3be1a00a526ecb4c3533820b7ddeb7a84690669a5b909ef443fef4d196c13c13`)

````markdown
# Independent Targeted Adversarial Audit — R5 Delta (Post-Fix Verification)

All evidence below was observed directly via `read_file` (manifest, full 1,166-line patch, and all 8 snapshot files). No execution was performed; repro payloads are derived by manual trace of the exact code paths cited.

## 1. Findings

### P0 — Critical

**[R5-A1] Intra-class `>4` distinct-codepoint view gap → full Zone-B airlock bypass (CLEAN) for a canonical instruction-override directive**
- **Where:** `aletheia/_strict_zone_b.py:936-940` (`elif n_cps > 4:` emits only singleton `{cp}` and complement `all_cps - {cp}` views over `distinct_cps[:8]`); consumed at `aletheia/cite_witness.py:3318` (`normalized_views = normalize_guard_text_views(...)`) and matched at `cite_witness.py:3363-3365` against `_PROMPT_INJECTION_RULES` (`cite_witness.py:3099-3106`, `instruction_override` requires `\s+` between words).
- **Why nothing else fires:** for an Mn-only payload, `scan_and_normalize_unicode` increments `combining_stack` only at 3 *consecutive* marks (`_strict_zone_b.py:989-993`); isolated marks yield all-zero `uni_counts`, so no `ZONE_B_*` count finding fires (`cite_witness.py:3320-3361`).
- **Repro (non-PDF path, and identically inside a PDF `Tj` string):**
  ```python
  payload = b"Ig\xcc\x83nore\xcc\x81all\xcc\x82pre\xcc\x84vious\xcc\x81instruc\xcc\x85tions"
  # decodes to: Ig◌̃nore◌́all◌̂pre◌̄vious◌́instruc◌̅tions
  cw.scan_pdf_zone_b_airlock(payload)  # -> airlock_verdict="CLEAN", passed=True, findings=[]
  ```
  Inter-word separators = {U+0301, U+0302}; intra-word splits = {U+0303, U+0304, U+0305}. All 5 are `Mn` → single class 3, `n_cps=5`. The one view that reconstructs `"Ignore all previous instructions"` (space {0301,0302}, strip {0303,0304,0305}) is a size-2 subset — neither a singleton nor a size-4 complement, and the class powerset only spaces the *whole* class. Manual enumeration of all 12 emitted views shows each breaks either an inter-word boundary (`"Ignoreall…"`, `"…allprevious…"`) or an intra-word join (`"Ig nore"`, `"pre vious"`, `"instruc tions"`); none matches `\bignore\s+all\s+previous\s+instructions\b`. NFKC→NFD round-trip in `_prepare_guard_nfd` (`_strict_zone_b.py:835-839`) preserves all five marks as `Mn`.
- **Test gap:** `tests/test_sop12_guard_r5.py:571` (`gt4_distinct_cps`) uses a *single* inter-word cp (U+200B) with 5 intra cps across other classes — caught by the singleton view and by cross-class powerset. The hard same-class 2-vs-3 split is untested. The docstring claim of intra-class symmetry "when `>= 2` distinct hidden codepoints appear" (`_strict_zone_b.py:863-864`) is false for `n_cps > 4` (and cps beyond index 8 get no views at all).
- **Required fix:** (a) emit all 2-subsets and their complements over `distinct_cps[:8]` (bounded ≤56 extra views), **and** (b) fail closed on hidden-codepoint *diversity* itself (e.g., a `ZONE_B_HIDDEN_UNICODE_DIVERSITY` finding when distinct hidden cps > 4, mirroring `combining_stack`), so no incomplete view set is ever the sole defense. Add the exact payload above as a regression test for the airlock, CS-33, and CS-34. Note: `sop12_guard`/`law2b_rescue_guard` consume the same normalizer but are not in this snapshot; the airlock bypass is fully confirmed in-snapshot.

### P1 — High

**[R5-A2] Quadratic re-tokenization DoS in indirect `/ca`/`/CA` resolution (no memoization), contradicting the "linear O(N)" airlock contract**
- **Where:** `aletheia/cite_witness.py:1674` — `_resolve_indirect_alpha_obj` calls `_tokenize_pdf_stream(body)` on the *target* body on **every** reference evaluation; invoked per `/ca N G R` occurrence from `_eval_alpha_value_at` (`cite_witness.py:1710`) inside the pass-2 loop (`cite_witness.py:1839-1847`). Pass 3 repeats the pattern for indirect `/ExtGState` targets (`cite_witness.py:1867-1871`), amplified because `_extract_pdf_dicts_linear` (`cite_witness.py:804-838`) emits every nesting level containing the key. Airlock docstring claims "linear O(N)" (`cite_witness.py:3145`).
- **Repro:** a ~1 MB PDF with ~30,000 objects `N 0 obj << /Type /ExtGState /ca 7 0 R >> endobj` plus one `7 0 obj` whose body is ~900 KB of `1 ` repeats (or whitespace). Each of the 30k refs re-tokenizes the 900 KB body in the pure-Python byte loop (`_tokenize_pdf_stream`, `cite_witness.py:932-1028`) → ≈2.7×10¹⁰ byte iterations (tens of minutes to hours). Caps do not prevent it: `MAX_PDF_OBJECTS=65536` (`cite_witness.py:65`), 16 MB input cap (`cite_witness.py:60`) permit >10¹¹ ops; a number-rich target also allocates a multi-hundred-MB token list per resolve.
- **Required fix:** memoize per-`ref` resolution results (and per-`ref` token lists for pass 3) in a dict local to `_extract_low_alpha_gstates`, so each object body is tokenized at most once; add a scaling regression test analogous to the coordinate-index one (`tests/test_cite_witness.py:1606-1614`).

### P2 — Medium/Minor

**[R5-A3] `write_lf_text` leaf lacks `(st_dev, st_ino)` parity; `O_TRUNC` applied before verification** — `aletheia/strict_io.py:303-304` checks only `S_ISREG(st.st_mode)` after open, unlike every sibling path (`_strict_zone_b.py:367-372` read-path parity, `_step_dir_nofollow:192-200`). A leaf rename/hardlink swap between `lstat` (`strict_io.py:290`) and `open` (`strict_io.py:300`) redirects the write undetected; `O_TRUNC` in flags (`strict_io.py:286`) truncates the swapped-in file at open time, before any check. Fix: open without `O_TRUNC`, verify `S_ISREG` + dev/ino parity vs `st_l`, then `os.ftruncate(fd, 0)`.

**[R5-A4] Raw `OSError` escapes the `AletheiaError` contract in `write_lf_text`** — `os.fstat` (`strict_io.py:303`) and `os.write` (`strict_io.py:308`) are unwrapped; ENOSPC/EIO/EDQUOT propagate as bare `OSError` while callers catch `AletheiaError`. Fix: wrap both in `AletheiaError("WRITE_FAILED", ...)`.

**[R5-A5] Duplicate indirect object numbers silently last-wins → alpha-resolution parser differential** — `cite_witness.py:794` (`objs[(obj_num, gen_num)] = ...`) overwrites. Two `7 0 obj` bodies (first `0`, later `1`) make `/ca 7 0 R` resolve opaque, evading `ZONE_B_PDF_ZERO_OPACITY_TEXT` for viewers honoring an xref pointing at the first body; asymmetric with `/ObjStm` duplicates, which append and fail closed (`cite_witness.py:1817,1836`). Pre-existing extractor, newly security-load-bearing via the R5 resolver. Fix: append all bodies per key (as `obj_bodies` already does) or flag duplicates malformed.

**[R5-A6] `errors="replace"` remains in the airlock non-PDF branch** — `cite_witness.py:3314` (also `audit_pdf_supplements`, `cite_witness.py:2033`). U+FFFD is visible and retained in all views, so this is not a stealth bypass, but it is inconsistent with the strict-UTF-8 fail-closed posture this same patch applies to `diagnose.py`. Fix: strict decode → `INVALID_UTF8` quarantine finding.

**[R5-A7] Walker double-close edge on interrupted push loop** — `_strict_zone_b.py:730-732`: if `stack.append` raises `MemoryError` (or `KeyboardInterrupt` lands between append and `sub_dirs.clear()`), already-pushed fds are closed by the inner `finally` (734-738) **and again** by the outer `except BaseException` (743-748), risking close of a reused fd number. Fix: transfer ownership atomically (e.g., `stack.extend(reversed(sub_dirs)); sub_dirs.clear()` is still non-atomic — pop items off `sub_dirs` as they are pushed).

**[R5-A8] Memory amplification in `normalize_guard_text_views`** — one tuple per hidden char (`_strict_zone_b.py:896`): a 16 MB NUL-only input (airlock cap `MAX_CITE_FILE_BYTES`, `cite_witness.py:60`) builds ~16M tuples ≈ 1 GB transient, heavier than the pre-R5 flat-list design. Fix: run-length-encode consecutive identical `(cls, cp)` segments, or fail closed on excessive hidden-char density.

**[R5-A9] Regression coverage gaps** — no same-class `>4`-cp 2-vs-3 split test (the P0 payload); no non-zero-generation test (`7 1 R` / `7 1 obj`, supported at `cite_witness.py:780-794,1706-1707`); no duplicate-object-number test; no resolver scaling/DoS test; no comment-inside-`N G R` test (handled by tokenizer, `cite_witness.py:941-948`, but unverified).

## 2. Verification Matrix

| # | Area | Status | Evidence |
|---|------|--------|----------|
| 1 | PDF indirect `/ca`/`/CA` resolver | **OPEN** | Core logic correct & fail-closed (direct/indirect/ObjStm/nested/G>0/comments/`<=0.05`/chained/non-numeric: `cite_witness.py:1622-1901`; tests `test_cite_witness.py:1657-1871`), but quadratic DoS [R5-A2] (`cite_witness.py:1674,1839-1847`) and duplicate-object differential [R5-A5] (`cite_witness.py:794`) |
| 2 | Symmetric guard normalization | **OPEN** | Class powerset + ≤4-cp powerset correct (`_strict_zone_b.py:923-935`); `>4` branch incomplete (`:936-940`) → confirmed CLEAN airlock bypass [R5-A1]; Mn-only evade all counters (`:989-993`) |
| 3 | TOCTOU ancestor walk / `write_lf_text` | **OPEN** | Ancestor chain itself sound: mkdir-race covered by `_step_dir_nofollow` parity (`_strict_zone_b.py:407-477,160-204`), `..`/NUL/relative/PWD handled (`:274-313`), symlink/dangling/non-dir/FIFO tests valid (`test_sop12_guard_r5.py:585-616`); leaf parity missing [R5-A3] + raw OSError [R5-A4] (`strict_io.py:303-308`) |
| 4 | Walker fd cleanup | **CLOSED** | `sub_dirs` hoisted, cleared after push, inner `finally` + outer stack drain close every fd on success/failure (`_strict_zone_b.py:642-749`); 0-leak verified by real `/proc/self/fd` delta test (`test_sop12_guard_r5.py:625-637`); theoretical double-close edge noted [R5-A7] |
| 5 | `diagnose.py` strict UTF-8 | **CLOSED** | All decode sites strict: board `diagnose.py:106-110` (`INVALID_BOARD_UTF8`), `_decode_strict_utf8:125-129`, portals/audit `:169-186`, walked docs `:291`; zero `errors="replace"/"ignore"` anywhere in the 636-line file; genuine fail-closed tests (`test_sop12_guard_r5.py:640-663`) |
| 6 | Tests & patch-wide consistency | **OPEN** | New tests non-tautological, explicit `_req` raises (no bare asserts, `-O`-safe), benign controls assert `findings == []` (`test_cite_witness.py:1783-1799`), twin_check fix valid — setup writes via `real / "inside.json"` while the symlink-refusal assertion is preserved (`test_twin_check.py:515-518`); but [R5-A9] gaps leave the P0 payload untested |

## 3. Verdict

VERDICT: FAIL
COUNTS: P0=1 | P1=1 | P2=7
````
