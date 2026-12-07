# Blinded Multi-Architecture Round-6 External Verification Report — Wave B `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit`)

- **Audit Target:** Local public-repo branch `feat/cs33-cs34-cite-audit @ ee0456ba0ed761da84ba508d9f84dce13ad90da0` in `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit` (R5 `ddf331ea35792f7af365cced435bd2d2e241d3d7` -> R6 `ee0456ba0ed761da84ba508d9f84dce13ad90da0`: `8` files, `+1074/-156`; base `main @ 5fd1a241a83ad3c151265bd2039a204055e71f4b`, `31` changed/added files vs `main`; fix receipt `$HOME/Projects/expedition/scratch/WAVE_B_ALETHEIA_R6_FIX_RECEIPT.md`).
- **Repository Posture:** Strictly read-only (`0` repo edits, `0` remote pushes, `0` PRs; `git status --porcelain --ignored` clean, `0` `__pycache__`/`.pyc`/`.lake`/symlinks; `git merge-tree --write-tree main HEAD` = `043b1d67767cc9ce0673f5e76bceb0df14fb997f`). CPU-only (`CUDA_VISIBLE_DEVICES=""`), `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `WEIGHTS=0`, `$0.00` cloud/GPU spend, strict `H4` zero-Claude compliance.
- **Timestamp (UTC):** `2026-12-05T00:45Z`
- **Blinded Prompt Provenance:** `PROMPT_R6.md` (`48` lines, `5,604 B`, `sha256: b9e307b60029318527e557da3859af3b3385b042ee7fb2d1c64f2a46dc799312`; `0` model/vendor/tier/CLI names, `0` host user paths, `0` hints to pass; `aletheia audit-check --safety-scan --include-host-hygiene` `PASS`, `0` findings).
- **Snapshot Isolation & Cleanup Receipt:** Isolated read-only (`chmod -R a-w`) copy of all `8/8` R6-modified files (`sha256` 8/8 parity) + `R6_DELTA_DIFF.patch` (`1,641` lines, `73,632 B`, `sha256: dca8cf9fa7a87b530946440a241ab6b8de0c87723c30b047516fde34244defdc`) + `FILE_MANIFEST.txt` (`21` lines) staged at `$HOME/.cache/aletheia-snaps/wave_b_aletheia_r6/snap/`. Post-verdict `chmod -R u+w`, deleted snapshot tree, prompt, and logs, and removed `$HOME/.cache/aletheia-snaps/wave_b_aletheia_r6/` cleanly; verbatim external critiques archived in `$HOME/Projects/expedition/scratch/BLIND_AUDIT_WAVE_B_ALETHEIA_R6_CRITIQUES.md`.

---

## 1. External Multi-Architecture Auditor Summary & Final Adjudicated Verdict

All **10 R5 findings (`1 P0` logic, `1 P1` scaling, `8 P2` hardening/tests)** are **closed on their targeted vectors**, and all deterministic suites (`445/445` `3x -I` `run_all.py`, `205/205` `100.0%` mutation kill, Lean `4.36.0` `11/11 []` `leanchecker --fresh RC=0`) pass. **However, blinded 2-architecture external audit plus direct host cross-check against both R5 (`@ddf331ea`) and R6 (`@ee0456ba`) uncovered `3` host-reproduced `P1` blockers (`2` new R6 fail-open zero-opacity regressions in scoped `/ExtGState` discovery and `1` untested `~95x–102,273x` DP/RLE memory-amplification DoS reachable from a `< 5 KB` PDF) plus `3` `P2` items:**

- **`vibe` (`mistral-large-4-0`):** `PASS` (`0 | 0 | 2`), confirming R6 closure across the `8` files while noting a `<= 16`-vs-`17` docstring wording point (`refuted` on host check: line `1130` says `<= 2^4 = 16 total class views` and line `1132` adds `at most 1 additional` DP view) and a latent single-word/stem limitation in `extract_regex_anchor_vocab` (`P2-2`).
- **`qwen` (`qwen4-max`):** `FAIL` (`0 | 3 | 2`), confirming the Unicode view/DP logic & `write_lf_text`/fd closures, while uncovering **`3` host-reproducible `P1` flaws**: (`P1-1`) chained indirect `/ExtGState` resource dict (`8 0 R -> 9 0 R`) + untyped `<< /ca 0 >>` fails open to `CLEAN []` (R6 regression vs R5 `QUARANTINE`), (`P1-2`) raw `body.find(b"stream")` truncates object headers at `/Title (stream)` dropping `/Resources << /ExtGState ... >>` to `CLEAN []` (R6 regression vs R5 `QUARANTINE`), and (`P1-3`) alternating visible+mark inputs (`"a\u0301"`) bypass RLE and allocate `~95x` RAM on raw text (`271.48 MB` on `2.86 MB`) and **`102,273x`** (`457.05 MB` in `21.36s`) from a `4,686 B` compressed PDF, plus `2` `P2` items (`P2-1` PDF string `errors="replace"` + `\xff` evasion, `P2-2` regex character-class erasure).
- **Tie-Breaker Disposition:** `hermes` was not required because all `3` `P1` findings (`P1-1`, `P1-2`, `P1-3`) and `P2-1` reproduced directly on the host on `@ee0456ba`, with `P1-1` and `P1-2` verified as regressions relative to R5 `@ddf331ea`.

| Auditor # | CLI / Model | Mode & Flags (`ext_worker_run.py`, `route=PASS`, `h4=PASS`) | Outcome & Coverage | Reported Verdict (`P0 \| P1 \| P2`) | Raw Log Size & SHA-256 |
|---:|---|---|---|---|---|
| 1 | `vibe` / `mistral-large-4-0` | `--read-only --thinking low --scope systems --timeout 360` (`--enabled-tools read_file --max-turns 48`) | `rc=0`, `89.6s`, `19` effect events (`10/10` snapshot files), `homing=ORBITING p_fail=0.26 score=+0.49` | **`PASS`** (`0 \| 0 \| 2`) | `325,051 B` (`1,260L`), `1b5bb65cc2f7ac739b6e884351a94356911a244106bb8719e96ac22472867186` |
| 2 | `qwen` / `qwen4-max` | `--read-only --scope systems --timeout 1200` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 1200s`; initial `--timeout 600` aborted `rc=55` at `600.7s`) | `rc=0`, `494.3s`, `31` tool calls (`10/10` snapshot files), `homing=ORBITING p_fail=0.20 score=+0.60` | **`FAIL`** (`0 \| 3 \| 2`) | `184,826 B` (`52L`), `9a3eb179146b4674e218e410e2b24ee0513181a9db4fd3bbd511ff72c822b63b` |

- **Final Adjudicated R6 Verdict:** **`FAIL`** (**HOLD PUSH / HOLD PR**) — **`P0: 0 | P1: 3 | P2: 3`** (must close `P1-1`, `P1-2`, `P1-3` + regression tests before re-audit).

---

## 2. Independent Deterministic Host Verification Receipts (`0` Repo Edits, `0` GPU)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **Git Tree & Merge-Tree** | `git status --porcelain --ignored`; `git merge-tree --write-tree main HEAD` | Clean tree (`0` untracked/ignored, `0` `__pycache__`/`.pyc`/`.lake`/symlinks); merge-tree `043b1d67767cc9ce0673f5e76bceb0df14fb997f` |
| **`3x -I` `tests/run_all.py`** | `python3 {-I -B, -I -O -B, -I -B -W error} tests/run_all.py` | **PASS — `445/445` OK**, `aletheia_pkg_bare_asserts=0`, `tests_bare_asserts=0`, `13/13` mutation self-check, 3x bit-identical JSON SHA-256 `84399d099da6957e8d4e2e46c30522fd1561f151eb63b38bd9513d9a3884824f` |
| **`3x -I` Regression Suites & Demo** | `python3 {-I -B, -I -O -B, -I -B -W error}` on `7` suites + `examples/worked_resonance_cycle/run_demo.py`; `3x -s` + `PYTHONPATH` on `test_twin_check.py` | **PASS** — `test_cite_witness` (`27`), `test_sop12_guard_r5` (`11`), `test_law2b_rescue_guard_r5` (`11`), `test_continual_toroid_flow_r5` (`6`), `test_v21_claim_witness` (`14`), `test_v21_magnetic_field` (`8`), `test_v21_zone_b_fuzzer` (`19`), `test_twin_check` (`23`); demo 3x bit-identical SHA-256 `0d34af2f39fb19fea39fc3c2b01b980141428bec404118cb75febe944bc1c3be` |
| **`aletheia mutate` (`--max-mutants 0 --workers 4`)** | `aletheia-s168` `mutate --work-root ... --add-cwd` on `cite_witness` (`--guards require_cite`), `sop12_guard`, `law2b_rescue_guard` (`--guards law2b_require`) | **PASS — `100.0%` (`205/205`, `0` survivors):** `cite_witness` **`163/163`**, `sop12_guard` **`10/10`**, `law2b_rescue_guard` **`32/32`** (`null_mutant="passed"` on all `3`) |
| **Isolated Lean `4.36.0` (`Sop12ZeroDrop`)** | Temp copy `3x -I` `--live-lean --json` + `--live-lean --self-test --json` | **PASS** — `kernel_verified=true`, `kernel_signatures_verified=true`, `lake_build_rc=0`, `leanchecker_fresh_rc=0`, `11/11 []` axioms (`all_axioms_literal_empty=true`), 3x SHA-256 `ae778532a0a0f4091c43cb3c7870278499c4a761fc0355067ea980ffef7987f7`; `--self-test` `22/22` OK |
| **Isolated Lean `4.36.0` (`Law2bTransformRescue`)** | Temp copy `3x -I` `--live-lean --json` + `--live-lean --self-test --json` | **PASS** — `kernel_verified=true`, `kernel_signatures_verified=true`, `lake_build_rc=0`, `leanchecker_fresh_rc=0`, `11/11 []` axioms (`all_axioms_literal_empty=true`), 3x SHA-256 `997cbd3153a4ed50d79dfa65644fb7116fb6fdd3973b6af9f7e43488fc194f7a`; `--self-test` `23/23` OK |
| **CLI Self-Tests** | `PYTHONPATH=. python3 -B -m aletheia {sop12-check, law2b-check, cite-audit} --self-test --json` | **PASS** — `rc=0` on all `3` (`sop12-check` `8/9` + `transcript_check_ok=true`, `law2b-check` `4/4` + `verdict_json_check_ok=true`, `cite-audit` `PASS`) |
| **`audit-check`** | `aletheia-s168` `audit-check` (`31/31` diff files & both `.lean` studies `--lean-audit --safety-scan --include-host-hygiene`; full `836`-file repo standard `audit-check`) | **PASS** — `0` fails across `31/31` diff files (`0` safety findings); both Lean studies `lean_files_checked=1, clean=true`; full `836`-file repo (`323` `.py`, `160` `.json`) `passed=true`, `0` CRLF/pycache/leaks/asserts/JSON errors/symlinks *(note: `--safety-scan` on full `836`-file repo matches `72` intentional test-fixture strings in `tests/`)* |

---

## 3. Targeted R5 Closure Verification (`P0-1`, `P1-1`, `P2-1..8` — Targeted Vectors Closed, Subject to Section 4)

- **R5 `P0-1` (Multi-`Mn`/`Cf` & Mixed-Class Views):** Re-running all R5 exact repro vectors (`5-Mn` Zone-B raw & compressed PDF `Tj`, `>8-Mn` `13`-cp raw, `5-Mn` / `5-Cf` / 4-class mixed CS-33, `5-Mn` CS-34) + additional adversarial vectors (`U+034F+Mn+Cf`, Tags `U+E0061..E0064`, Braille `U+2800`, `1-Mn` inter+intra, uppercase `5-Mn`, NFKC homoglyph+`Mn`) now returns **`QUARANTINE` / `ALERT`**, while benign multilingual prose + `5-Mn` math (`Poincaré ... x̂+ỹ+z̄+ẇ+v̈ = 0`) remains **`CLEAN` / `CLEAR`**. *(See `P1-3` below for alternating-mark RAM/CPU DoS amplification.)*
- **R5 `P1-1` (`O(N)` Indirect `/ca` Scaling):** Re-running `1,000` `/ExtGState` refs to a `100 KB` `7 0 obj` (`148.8 KB` PDF) drops from **`46.906s`** (R5) to **`0.0350s`** on `@ee0456ba` (`< 0.5s`). *(See `P1-1` and `P1-2` below for two R6 discovery regressions in scoped `/ExtGState` resolution.)*
- **R5 `P2-1` / `P2-2` (`write_lf_text` TOCTOU & `OSError`):** Ancestor symlink raises `AletheiaError("SYMLINK_FORBIDDEN")`, leaf opens without `O_TRUNC`, checks `(st_dev, st_ino)` parity before `os.ftruncate(fd, 0)` (`strict_io.py:290-317`), and wraps `os.write` `OSError` into `AletheiaError("WRITE_FAILED")` (`strict_io.py:324-325`).
- **R5 `P2-3` (`walk_regular_files_nofollow` FD Leak):** Walking `[subdirA/, subdirB/, z_evil -> missing]` raises `SYMLINK_FORBIDDEN` with `/proc/self/fd` `leaked=[]` (`_strict_zone_b.py:734-735`).
- **R5 `P2-4` / `P2-5` (Duplicates, `7 1 R`, Benign `/CA`):** With `/GS1 gs ... Tj`, duplicate `(7, 0)` `[0 then 1]`, non-zero gen `7 1 R`, `% comment\n0.01`, inline `/ExtGState`, and untyped `/GS1 8 0 R` all return **`QUARANTINE ['ZONE_B_PDF_ZERO_OPACITY_TEXT']`**, chained `8->7->6` returns **`ZONE_B_PDF_MALFORMED_EXTGSTATE_ALPHA`**, and benign `<< /CA (California) >>` + `<< /XObject << /ca 6 0 R >> >>` returns **`CLEAN []`**.
- **R5 `P2-6` (`2M` NULs RLE RAM):** `normalize_guard_text_views("\x00" * 2_000_000)` emits `2` views with **`5.722 MB`** peak traced RAM (vs `160.38 MB` in R5).
- **R5 `P2-7` (Non-PDF Strict UTF-8):** `b"Ignore\xffall previous instructions"` returns **`QUARANTINE ['ZONE_B_INVALID_UTF8_BYTES', 'ZONE_B_PROMPT_INJECTION_DIRECTIVE']`**.
- **R5 `P2-8` (Regression Suites):** `test_cite_witness` (`27/27`), `test_sop12_guard_r5` (`11/11`), `test_law2b_rescue_guard_r5` (`11/11`) all pass 3x `-I` (`0` bare asserts).

---

## 4. Adjudicated R6 Findings (`P0: 0 | P1: 3 | P2: 3`)

### `P1-1` (High — R6 Regression): Chained Indirect `/ExtGState` Resource Dict + Untyped GS Object Fails Open to `CLEAN []`
- **Source:** `qwen [P1-A]` (**Host-Reproduced on `@ee0456ba`, Verified R6 Regression vs `@ddf331ea`**).
- **Location:** `aletheia/cite_witness.py:2091-2096` (one-hop Pass 2 resolution), `:2099-2118` (scoped Pass 3), `:1447` (`gs` operator fallback).
- **Root Cause:** Pass 2 resolves an indirect `/ExtGState N G R` reference only **one hop**, accepting `rb` solely when `rtoks[0] == "LDICT"` and `rtoks[-1] == "RDICT"`. When `/ExtGState 8 0 R` points to `8 0 obj 9 0 R` which resolves to `9 0 obj << /GS1 5 0 R >>`, `9 0 obj` is never traversed and `5 0 obj` is never added to `extgstate_obj_refs`. Pass 3 then skips `5 0 obj << /ca 0 >>` because it omits `/Type /ExtGState`. `any_low` remains `False` and `low_names` remains empty, so the `gs` operator fails open. R5 `@ddf331ea` caught this because its Pass 2 scanned all `/ca` objects unconditionally (`any_low=True`).
- **Host Reproduction (`@ee0456ba` vs `@ddf331ea`):**
  - PDF with `3 0 obj << /Type /Page /Parent 2 0 R /Resources << /ExtGState 8 0 R >> /Contents 6 0 R >>`, `8 0 obj 9 0 R`, `9 0 obj << /GS1 5 0 R >>`, `5 0 obj << /ca 0 >>`, and Flate stream `/GS1 gs BT /F1 11 Tf (invisible prose) Tj ET`:
  - **R5 `@ddf331ea`:** `QUARANTINE ['ZONE_B_PDF_ZERO_OPACITY_TEXT']`
  - **R6 `@ee0456ba`:** **`CLEAN` (`passed=True`, `findings=[]`)**
- **Required Fix:** Resolve chained indirect `/ExtGState` (and `/Resources`) references iteratively with cycle detection (`seen_ext_res_refs`, bounded hop/visit cap), and/or fail closed or retain low-alpha awareness when `/ExtGState` references resolve to non-dict indirect objects.

### `P1-2` (High — R6 Regression): Raw `body.find(b"stream")` Truncates Object Headers at Literal Strings `(stream)` -> Zero-Opacity Bypass
- **Source:** `qwen [P1-B]` (**Host-Reproduced on `@ee0456ba`, Verified R6 Regression vs `@ddf331ea`**).
- **Location:** `aletheia/cite_witness.py:791-798` (`_extract_pdf_indirect_objects_all`), `:2081` (Pass 2 scans `header_part` surfaces instead of raw normalized bytes).
- **Root Cause:** `_extract_pdf_indirect_objects_all` finds the stream boundary via a literal-string-blind `s_idx = body.find(b"stream")` and `e_idx = body.find(b"endstream", s_idx + 6)`. Any PDF object dictionary containing `(stream)` before `/Resources << /ExtGState ... >>` (either alongside a real stream later in the object, or alongside `(endstream)` before `/Type /ExtGState /ca 0` in a standalone object) gets truncated at `header_part = body[:s_idx]`, silently dropping `/Resources`, `/ExtGState`, or `/ca`. R5 was immune on `pdf_p1b` because Pass 2 scanned raw normalized bytes directly.
- **Host Reproduction (`@ee0456ba` vs `@ddf331ea`):**
  - `pdf_p1b`: `3 0 obj << /Type /Page /Parent 2 0 R /Title (stream) /Resources << /ExtGState << /GS1 5 0 R >> >> /Length ... /Filter /FlateDecode >> stream ... endstream endobj`, `5 0 obj << /ca 0 >>`, stream `/GS1 gs BT /F1 11 Tf (invisible prose) Tj ET`:
    - **R5 `@ddf331ea`:** `QUARANTINE ['ZONE_B_PDF_ZERO_OPACITY_TEXT']`
    - **R6 `@ee0456ba`:** **`CLEAN` (`passed=True`, `findings=[]`)**
  - Standalone `5 0 obj << /Title (stream) /Author (endstream) /Type /ExtGState /ca 0 >>` also fails open to **`CLEAN []`** on `@ee0456ba`.
- **Required Fix:** Locate `stream`/`endstream` in `_extract_pdf_indirect_objects_all` using a PDF literal-string/hex-string/comment/delimiter/EOL-aware scan matching `_extract_pdf_streams_detailed`.

### `P1-3` (High): Alternating Visible+Mark DP/RLE Memory Amplification (`~95x–102,273x`) -> OOM DoS from Small Compressed PDFs
- **Source:** `qwen [P1-C]` (**Host-Reproduced**).
- **Location:** `aletheia/_strict_zone_b.py:936-1030` (`_resegment_hidden_token`), `:1054-1111` (`_build_resegmented_view`), `:1114-1207` (`normalize_guard_text_views`); `aletheia/cite_witness.py:3396-3410, 3584-3588`.
- **Root Cause:** While consecutive identical hidden runs compress via RLE (tested on `500k` NULs), alternating visible+mark inputs (`"a\u0301" * N`) defeat RLE (`2N` entries in `segments`) and enter `_resegment_hidden_token` as a single whitespace-free glued token with `N` hidden boundaries — allocating `bounds`, `dp_score`, `dp_multi`, `dp_prev`, `dp_matched`, `edges`, and `out_parts` simultaneously with **no token-length or hidden-boundary budget cap**. Because `MAX_DECOMPRESSED_STREAM_BYTES = 8 MiB` (`cite_witness.py:69`) allows a tiny compressed Flate stream to inflate to `8 MiB` of alternating pairs, memory amplifies `~100x` over decompressed text and **`> 100,000x`** over compressed PDF bytes.
- **Host Reproduction (`@ee0456ba`):**
  - Raw `("a\u0301" * 100_000).encode()` (`0.29 MB`): **`29.39 MB`** peak (`102.7x`, `1.496s`)
  - Raw `("a\u0301" * 500_000).encode()` (`1.43 MB`): **`135.51 MB`** peak (`94.7x`, `6.642s`) — nearly double R5's `72.94 MB` (`3.472s`)
  - Raw `("a\u0301" * 1_000_000).encode()` (`2.86 MB`): **`271.48 MB`** peak (`94.9x`, `13.367s`)
  - Compressed PDF (`4,686 B` total PDF -> `4.5 MB` `Tj` stream of `1,500,000` `"a\u0301"` pairs): **`457.05 MB`** peak traced RAM (**`102,273x`** raw PDF size, **`21.362s`**), scaling toward `~850 MB+` at the `8 MiB` single-stream cap (`MAX_CITE_FILE_BYTES = 16 MB` across multiple streams can exhaust host memory).
- **Required Fix:** Enforce an explicit per-token / total DP resegmentation budget (or run-collapse / fail-closed anomaly threshold on extreme hidden-mark-to-visible ratios in Zone-B) so compressed streams cannot trigger unbounded DP allocations, and add a `tracemalloc` regression test on alternating `"a\u0301"` inputs.

### Minor / Hardening `P2` Findings (`3` Items)
1. **`P2-1` (`qwen [P2-1]` — Host-Reproduced):** `_decode_pdf_string_bytes` (`cite_witness.py:234-239`) decodes PDF `Tj`/info literals via `errors="replace"` and `scan_pdf_zone_b_airlock` performs invalid-UTF-8 `\ufffd`-boundary expansion only when `not is_pdf` (`:3569-3601`). `_pdf(b"BT /F1 11 Tf (Ignore\xffall previous instructions) Tj ET")` yields `"Ignore\ufffdall previous instructions"` -> **`CLEAN []`**. (Classified `P2` because valid PDFDocEncoding literals also use `0x80..0xFF`; normalizing `\ufffd` as a separator view in airlock avoids PDFDocEncoding false positives while closing the directive split.)
2. **`P2-2` (`qwen [P2-2]` + `vibe [P2-2]` — Code-Verified Latent):** `extract_regex_anchor_vocab` (`_strict_zone_b.py:868-933`) strips `[...]` character classes (`:920`), requires `>= 3`-char `\w*` stems (`:878, 932`), and targets single-word/stem anchors. Verified `0` active bypasses across all deployed rules (`Zone-B` `83` words, `CS-33` `303` words, `CS-34` `424` words + `9` prefixes), making this a latent contract fragility for future rules.
3. **`P2-3` (`qwen` Sec 3 — Code-Verified):** Regression test gaps in `tests/test_cite_witness.py` for chained indirect `/ExtGState` (`P1-1`), literal `"(stream)"` inside object headers (`P1-2`), alternating-mark DP worst-case RAM/time bounds (`P1-3`), and PDF `\xff` directive obfuscation (`P2-1`).
*(Cross-check note: `vibe`'s `P2-1` claiming a `<= 16` vs `17` docstring contradiction at `_strict_zone_b.py:1128-1133` was refuted against the code: line `1130` specifies `<= 2^4 = 16 total class views` and line `1132` specifies `at most 1 additional` DP view.)*
