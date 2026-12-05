# Wave B `Foundation-0/aletheia` R7 Surgical Fix Receipt (`feat/cs33-cs34-cite-audit`)

- **Repository:** `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit`
- **Branch:** `feat/cs33-cs34-cite-audit` (**STRICT ZERO REMOTE PUSHES / ZERO PUBLIC PRs**)
- **Commit Transition:** `ee0456ba0ed761da84ba508d9f84dce13ad90da0` (R6) -> **`643d7b5ada447853f29987f1c2a3887e4bede89f`** (R7)
- **Merge-Tree (`main HEAD`):** `f7409b6e49e5a748ff5a00baa82bfb7ec32a63c3` (`5` files changed in R7: `+997/-227`; `31` files vs `main @ 5fd1a241a83a`)
- **Environment:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `WEIGHTS=0`, `PYCACHE=0`, `.lake=0`, `0` bare `assert`s, `0` secrets, `0` host user paths, `0` symlinks.

---

## 1. Closed Audit Findings (from `AUDIT_WAVE_B_ALETHEIA_R6_DEC04.md`)

| ID | Severity | Location | Closure Summary |
|---|---|---|---|
| **`P1-1`** | High | `aletheia/cite_witness.py` (`_extract_low_alpha_gstates`, `MAX_PDF_INDIRECT_REF_DEPTH = 8`) | Added iterative, memoized `_classify_obj_ref` + `_resolve_indirect_dict_chain` following chained indirect `N G R` references up to depth `8` with cycle detection and bounded visit cap (`max_depth * 8`) for both `/ExtGState N G R` resource dicts (`8->9->5`) and `/GSx N G R` targets (`10->5`), including duplicate object definitions; fails closed (`ZONE_B_PDF_MALFORMED_EXTGSTATE_ALPHA` + `ZONE_B_PDF_ZERO_OPACITY_TEXT` -> `QUARANTINE`) on cycle, depth `> 8`, missing/unresolvable ref, malformed ref, or non-dict target. |
| **`P1-2`** | High | `aletheia/cite_witness.py` (`_split_pdf_obj_header_stream`, `_extract_pdf_indirect_objects_all`, `_find_preceding_dict`, `_extract_pdf_info_strings`) | Replaced raw `body.find(b"stream")` / `raw_bytes.find(b"endobj")` with a lexical token-aware O(span) scanner matching `stream` (with EOL + `endstream`) and `endobj` ONLY at `dict_depth == 0` outside literal strings `(...)` (respecting balanced parens and `\\`/`\)` escapes), hex strings `<...>`, `/Name` tokens, and `%...` comments; also skips commented-out `% stream\n` in `_find_preceding_dict` and scans stream-stripped headers in `_extract_pdf_info_strings` so stray `(` in binary Flate streams never blinds `/Title`..`/Producer` extraction. |
| **`P1-3`** | High | `aletheia/_strict_zone_b.py` (`normalize_guard_text_views`, `_build_resegmented_view`, `_compute_dp_edges`, `scan_unicode_counts`), `aletheia/cite_witness.py` (`_decode_stream_with_filters`, `_unescape_pdf_literal`, `scan_pdf_zone_b_airlock`) | Eliminated per-char `segments`/`strip_parts` Python list blowups via C-speed unique-char classification, `str.translate` + bounded run-collapse, O(\|distinct\|) alphabet + prefix-trie anchor prefiltering, and windowed `MAX_DP_CHUNK_VIS = 2048` chunked DP stitching (with `<= 32`-entry chunk cache and `64 KiB` binary-search raw seek), plus Flate expansion-ratio bomb guard (`MAX_FLATE_EXPANSION_RATIO = 100` above `65536 B`), backslash-free `_unescape_pdf_literal` fast path, and immediate stream buffer release before view scanning. |
| **`P2-1`** | Minor | `aletheia/_strict_zone_b.py` (`_classify_hidden_cp`, `_is_hidden_or_mark`), `aletheia/cite_witness.py` (`scan_pdf_zone_b_airlock`) | Classified replacement char `U+FFFD` (`0xFFFD`) in hidden class bit `1` (`cc_opaque`) across `normalize_guard_text` and `normalize_guard_text_views` (without inflating `uni_counts`), closing PDF literal `\xff` / octal `\377` / hex `<...ff...>` / `/Title` / intra+inter-word `U+FFFD` directive obfuscation across Zone-B, CS-33, and CS-34 while keeping benign PDFDocEncoding (`Poincar\xe9`, `Schr\xf6dinger`) `CLEAN []`. |
| **`P2-3`** | Minor | `tests/test_cite_witness.py` (`test_28`), `tests/test_sop12_guard_r5.py` (`test_12`), `tests/test_law2b_rescue_guard_r5.py` (`test_12`) | Added full R7 regression + `tracemalloc` suites covering `8->9->5`, double chains, depth `8` vs `9`, cycles, dangling/non-dict refs, `/Title (stream)` + lexical gauntlet + `(endobj)`, `200K` `'a\u0301'` & `4.6 KB` PDF `< 10 MB` RAM / `< 0.2s` bounds, `200K` padding & `2048`-boundary straddle anti-bypass, and PDF `\xff`/`\377`/hex/`/Title` + CS-33/CS-34 `U+FFFD`. |

---

## 2. `P1-3` `tracemalloc` & Latency Receipts (`@643d7b5ada44`)

| Vector | R6 `@ee0456ba` | R7 `@643d7b5a` Wall Time | R7 `@643d7b5a` `tracemalloc` Peak | Verdict |
|---|---:|---:|---:|---|
| `normalize_guard_text_views("a\u0301" * 200_000)` | `1.8416s`, `60.68 MB` | **`0.0315s`** (`< 0.2s`) | **`3.20 MB`** (`< 10 MB`) | `2` views |
| `scan_pdf_zone_b_airlock(b"a\xcc\x81" * 200_000)` | `~2.9s`, `~59 MB` | **`0.1118s`** (`< 0.2s`) | **`4.00 MB`** (`< 10 MB`) | `CLEAN []` |
| `4,623 B` PDF -> `4.5 MB` `Tj` (`1.5M` `'a\u0301'`, `1016x`) | `21.362s`, `457.05 MB` | **`0.0006s`** (`< 0.2s`) | **`0.93 MB`** (`< 10 MB`) | `QUARANTINE ['ZONE_B_PDF_DECOMPRESSION_BOMB']` |
| Uncompressed PDF `200K` `'a\u0301'` (`600 KB`) | — | `0.2475s` | **`4.60 MB`** (`< 10 MB`) | `CLEAN []` |
| `200K` `'a\u0301'` pad + glued `5-Mn` injection | — | `0.2084s` | **`4.00 MB`** (`< 10 MB`) | `QUARANTINE ['ZONE_B_PROMPT_INJECTION_DIRECTIVE']` |
| `200K` `'a\u0301'` in `sop12_guard` & `law2b_rescue_guard` | — | `< 0.55s` | **`< 10 MB`** | `CLEAR` |
| `normalize_guard_text_views("\x00" * 2_000_000)` | `5.72 MB` | **`0.0076s`** | **`2.00 MB`** (`< 10 MB`) | `2` views |

---

## 3. Independent Verification Receipts (`@643d7b5ada44`)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **`3x -I` `tests/run_all.py`** | `python3 {-I -B, -I -O -B, -I -B -W error} tests/run_all.py` | **PASS — `448/448` OK**, `aletheia_pkg_bare_asserts=0`, `tests_bare_asserts=0`, `13/13` mutation self-check, 3x bit-exact stdout SHA-256 `9b3bf27483905ddce53b9139aa33101fb69ddd2ce0f5da48ec2d0ee875ec93c7` |
| **`3x -I` Guard Suites** | `python3 {-I -B, -I -O -B, -I -B -W error}` on `test_cite_witness`, `test_sop12_guard_r5`, `test_law2b_rescue_guard_r5` | **PASS** — `test_cite_witness` (`28/28`), `test_sop12_guard_r5` (`12/12`), `test_law2b_rescue_guard_r5` (`12/12`), all 3 modes OK |
| **`aletheia mutate` (`--max-mutants 0 --workers 4`)** | `aletheia-s168` `mutate --work-root ... --add-cwd` on `cite_witness.py` (`--guards require_cite`), `sop12_guard.py`, `law2b_rescue_guard.py` (`--guards law2b_require`) | **PASS — `100.0%` (`207/207`, `0` survivors):** `cite_witness` **`165/165`**, `sop12_guard` **`10/10`**, `law2b_rescue_guard` **`32/32`** (`null_mutant="passed"` on all `3`) |
| **Isolated Lean `4.36.0` (`Sop12ZeroDrop`)** | Temp copy `3x -I` `--live-lean --json` + `--live-lean --self-test --json` | **PASS** — `11/11 []` axioms (`all_axioms_literal_empty=true`), `kernel_verified=true`, `kernel_signatures_verified=true`, `lake_build_rc=0`, `leanchecker_fresh_rc=0`, 3x bit-exact SHA-256 `ae778532a0a0f4091c43cb3c7870278499c4a761fc0355067ea980ffef7987f7` |
| **Isolated Lean `4.36.0` (`Law2bTransformRescue`)** | Temp copy `3x -I` `--live-lean --json` + `--live-lean --self-test --json` | **PASS** — `11/11 []` axioms (`all_axioms_literal_empty=true`), `kernel_verified=true`, `kernel_signatures_verified=true`, `lake_build_rc=0`, `leanchecker_fresh_rc=0`, `23/23` self-test OK, 3x bit-exact SHA-256 `997cbd3153a4ed50d79dfa65644fb7116fb6fdd3973b6af9f7e43488fc194f7a` |
| **CLI Self-Tests** | `PYTHONPATH=. python3 -B -m aletheia {sop12-check, law2b-check, cite-audit} --self-test --json` | **PASS** — `RC=0` on all `3` |
| **`audit-check`** | `31/31` diff files vs `main` (`--safety-scan --include-host-hygiene`) + both Lean studies (`--lean-audit --safety-scan --include-host-hygiene`) + full `836`-file repo (`--include-host-hygiene`) | **PASS** — `31/31` diff files `0` safety findings; both Lean studies `lean_files_checked=1, clean=true`; full `836`-file repo (`323` `.py`, `160` `.json`) `passed=true`, `0` CRLF/pycache/`.lake`/leaks/asserts/JSON errors/symlinks |
| **Git Hygiene & Zero Push** | `git status --porcelain --ignored`; local-only commit on `feat/cs33-cs34-cite-audit` | Clean working tree (`0` untracked/ignored), `0` remote pushes, `0` public PRs |
