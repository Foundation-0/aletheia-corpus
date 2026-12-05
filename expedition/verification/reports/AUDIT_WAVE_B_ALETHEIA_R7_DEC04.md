# Blinded Multi-Architecture Round-7 External Verification Report — Wave B `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit`)

- **Audit Target:** Local public-repo branch `feat/cs33-cs34-cite-audit @ 643d7b5ada447853f29987f1c2a3887e4bede89f` in `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit` (R6 `ee0456ba0ed761da84ba508d9f84dce13ad90da0` -> R7 `643d7b5ada447853f29987f1c2a3887e4bede89f`: `5` files, `+997/-227`; base `main @ 5fd1a241a83ad3c151265bd2039a204055e71f4b`, `31` changed/added files vs `main`; fix receipt `$HOME/Projects/expedition/scratch/WAVE_B_ALETHEIA_R7_FIX_RECEIPT.md`).
- **Repository Posture:** Strictly read-only (`0` repo edits, `0` remote pushes, `0` PRs; `git status --porcelain --ignored` clean, `0` `__pycache__`/`.pyc`/`.lake`/symlinks; `git merge-tree --write-tree main HEAD` = `f7409b6e49e5a748ff5a00baa82bfb7ec32a63c3`). CPU-only (`CUDA_VISIBLE_DEVICES=""`), `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `WEIGHTS=0`, `$0.00` cloud/GPU spend, strict `H4` zero-Claude compliance.
- **Timestamp (UTC):** `2026-12-05T02:05Z`
- **Blinded Prompt Provenance:** `PROMPT_R7.md` (`53` lines, `7,106 B`, `sha256: 859839a4f9e4753cf03c5662f2a47a0f4ba776ed588eb78de70f6c4f5b7d073c`; `0` model/vendor/tier/CLI names, `0` host user paths, `0` hints to pass; `aletheia audit-check --safety-scan --include-host-hygiene` `PASS`, `0` findings).
- **Snapshot Isolation & Cleanup Receipt:** Isolated read-only (`chmod -R a-w`) copy of all `5/5` R7-modified files plus caller guards `sop12_guard.py` and `law2b_rescue_guard.py` (`7/7` `cmp -s` SHA-256 parity) + `R7_DELTA_DIFF.patch` (`1,578` lines, `68,782 B`, `sha256: 77c92ffe64fdacacd16497ce35899e98e7ccbef623d4e13af083879a97e438b1`) + `FILE_MANIFEST.txt` (`39` lines, `2,819 B`, `sha256: 737b56d23b5997db23c765890e1d3ac744e90997fd65b6b9aa4178f00824760f`) staged at `$HOME/.cache/aletheia-snaps/aletheia_r7_audit/snap/`. Post-verdict `chmod -R u+w`, deleted snapshot tree, prompt, and raw logs, and removed `$HOME/.cache/aletheia-snaps/aletheia_r7_audit/` cleanly; verbatim external critiques archived in `$HOME/Projects/expedition/scratch/BLIND_AUDIT_WAVE_B_ALETHEIA_R7_CRITIQUES.md` (`sha256: d6bf4a7eb2d97a76f477020d159c80b56528e9bc8ec45eee55d9c23daecb8447`).

---

## 1. External Multi-Architecture Auditor Summary & Final Adjudicated Verdict

All **4 R6 security/memory targets (`P1-1` chained `/ExtGState` & `/GSx`, `P1-2` token-aware `stream`/`endobj` lexical scan, `P1-3` alternating `'a\u0301'` DP RAM `< 10 MB` + `100x` Flate guard, `P2-1` `U+FFFD` PDF/CS-33/CS-34 + benign PDFDocEncoding) and `P2-3` tests** are **closed on their detection and RAM-bound vectors**, and all deterministic suites (`448/448` `3x -I` `run_all.py`, `207/207` `100.0%` `aletheia mutate`, Lean `4.36.0` `11/11 []` `leanchecker --fresh RC=0`, `audit-check` `PASS`) pass. **However, blinded 2-architecture external verification plus direct host scaling benchmarks comparing R7 (`@643d7b5a`) against R6 (`@ee0456ba`) confirmed `2` host-reproduced `P1` R7-introduced algorithmic CPU-DoS regressions in `aletheia/_strict_zone_b.py` (`P1-A` `_seek_raw_for_vis` and `P1-B` `scan_unicode_counts`) plus `7` `P2` items:**

- **`vibe` (`mistral-large-4-0`):** `PASS` (`0 | 0 | 2`), confirming R7 closure across all `5` checklist items while flagging inline bare non-ref `/GSx` values (`P2-7`) and `stream \n` space-before-EOL handling (`P2-4` overlap).
- **`qwen` (`qwen4-max`):** `FAIL` (`0 | 2 | 6`), confirming all `5` detection closures (no fail-open bypasses in chained `/ExtGState`, lexical `stream`/`endobj`, `2048`-chunk DP stitching, Flate absolute budget, or `U+FFFD` views), while uncovering **`2` host-reproduced `P1` R7 algorithmic complexity regressions**: (`P1-1`) `_seek_raw_for_vis` (`_strict_zone_b.py:1187-1209`) translates/binary-searches up to `64 KiB` **per `active_spans` boundary**, turning `14 KB` (`"ignore " * 2000 + "\u200b"`) into `0.3170s` vs `0.0055s` in R6 (`57.6x` slower) and `140 KB` (`20,000` spans) into **`9.7335s`**; and (`P1-2`) `scan_unicode_counts` (`_strict_zone_b.py:1420-1454`) runs `D` full-string `text.count(ch)` scans per distinct hidden codepoint, turning `512 KB` of distinct `Cn` codepoints (`D=131,072`) into **`3.7392s` / `4.0281s` airlock** with exact $\Theta(D \cdot N)$ quadratic scaling (`~10.2x` slower at `D=32,768` vs R6 `0.0236s`), plus `6` `P2` items (`P2-1..P2-6`).

| Auditor # | CLI / Model | Mode & Flags (`ext_worker_run.py`, `route=PASS`, `h4=PASS`) | Outcome & Coverage | Reported Verdict (`P0 \| P1 \| P2`) | Raw Log Size & SHA-256 |
|---:|---|---|---|---|---|
| 1 | `vibe` / `mistral-large-4-0` | `--read-only --thinking low --scope systems --timeout 360` (`--enabled-tools read_file --max-turns 48`) | `rc=0`, `95.9s`, `17` `file_system.read_file` effects, `homing=ORBITING p_fail=0.30 score=+0.40` | **`PASS`** (`0 \| 0 \| 2`) | `310,799 B` (`1,144L`), `f161e60bfaa4d27f10cebf529939c941a9d9653602f73f77b151b31480937e6d` |
| 2 | `qwen` / `qwen4-max` | `--read-only --scope systems --timeout 1200` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 1200s`) | `rc=0`, `976.4s`, `29` read-only tool calls, `homing=CONVERGING p_fail=0.10 score=+0.79` | **`FAIL`** (`0 \| 2 \| 6`) | `353,705 B` (`58L`), `91f11fb31c4a09a0bad43ea15fc7f06d28ea6fe643195560e6c5510a3a4844ae` |

- **Final Adjudicated R7 Verdict:** **`FAIL`** (**HOLD PUSH / HOLD PR**) — **`P0: 0 | P1: 2 | P2: 7`** (all 4 R6 detection/RAM items closed; must fix the 2 R7-introduced $\Theta(N^2)$ / $\Theta(10^4 \cdot N)$ complexity regressions in `aletheia/_strict_zone_b.py` + add multi-span & high-`D` `Cn` regression tests before R8 re-check).

---

## 2. Independent Deterministic Host Verification Receipts (`0` Repo Edits, `0` GPU)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **Git Tree & Merge-Tree** | `git status --porcelain --ignored`; `git merge-tree --write-tree main HEAD` | Clean tree (`0` untracked/ignored, `0` `__pycache__`/`.pyc`/`.lake`/symlinks); merge-tree `f7409b6e49e5a748ff5a00baa82bfb7ec32a63c3` |
| **`3x -I` `tests/run_all.py`** | `python3 {-I -B, -I -O -B, -I -B -W error} tests/run_all.py` | **PASS — `448/448` OK** (`229.3s`, `193.6s`, `127.8s`), `aletheia_pkg_bare_asserts=0`, `tests_bare_asserts=0`, `13/13` mutation self-check, 3x bit-exact stdout SHA-256 `9b3bf27483905ddce53b9139aa33101fb69ddd2ce0f5da48ec2d0ee875ec93c7` |
| **`3x -I` R7 Guard Suites** | `python3 {-I -B, -I -O -B, -I -B -W error}` on `test_cite_witness`, `test_sop12_guard_r5`, `test_law2b_rescue_guard_r5` | **PASS** standalone — `test_cite_witness` (`28/28`, `2.71s`/`2.52s`/`2.55s`), `test_sop12_guard_r5` (`12/12`, `0.58s` in `-I -B`, all 3 modes `OK`), `test_law2b_rescue_guard_r5` (`12/12`, `0.83s` in `-I -B`, all 3 modes `OK`) *(note: `test_cite_witness -I -O -B` failed `1` assertion once during concurrent 4-worker `mutate` + `run_all` CPU saturation due to `< 0.2s`/`< 0.5s` wall-clock checks in `test_28`, logged as `P2-5`)* |
| **`aletheia mutate` (`--max-mutants 0 --workers 4`)** | `aletheia-s168` `mutate --work-root ... --add-cwd` on `cite_witness.py` (`--guards require_cite`), `sop12_guard.py`, `law2b_rescue_guard.py` (`--guards law2b_require`) | **PASS — `100.0%` (`207/207`, `0` survivors):** `cite_witness` **`165/165`**, `sop12_guard` **`10/10`**, `law2b_rescue_guard` **`32/32`** (`null_mutant="passed"` on all `3`) |
| **Isolated Lean `4.36.0` (`Sop12ZeroDrop`)** | Temp copy `3x -I` `verify_sop12_formal.py --live-lean --json` + `--live-lean --self-test --json` | **PASS** — `kernel_verified=true`, `kernel_signatures_verified=true`, `lake_build_rc=0`, `leanchecker_fresh_rc=0`, `11/11 []` axioms (`all_axioms_literal_empty=true`), 3x SHA-256 `ae778532a0a0f4091c43cb3c7870278499c4a761fc0355067ea980ffef7987f7`; `--self-test` `22/22` OK |
| **Isolated Lean `4.36.0` (`Law2bTransformRescue`)** | Temp copy `3x -I` `verify_law2b_formal.py --live-lean --json` + `--live-lean --self-test --json` | **PASS** — `kernel_verified=true`, `kernel_signatures_verified=true`, `lake_build_rc=0`, `leanchecker_fresh_rc=0`, `11/11 []` axioms (`all_axioms_literal_empty=true`), 3x SHA-256 `997cbd3153a4ed50d79dfa65644fb7116fb6fdd3973b6af9f7e43488fc194f7a`; `--self-test` `23/23` OK |
| **CLI Self-Tests** | `PYTHONPATH=. python3 -B -m aletheia {sop12-check, law2b-check, cite-audit} --self-test --json` | **PASS** — `rc=0` on all `3` |
| **`audit-check`** | `aletheia-s168` `audit-check` (`31/31` diff files vs `main` `--safety-scan --include-host-hygiene`; both Lean studies `--lean-audit --safety-scan --include-host-hygiene`; full `836`-file repo `--include-host-hygiene`) | **PASS** — `DIFF_FILES_FAILED=0` across `31/31` files; both Lean studies `lean_files_checked=1, clean=true`; full `836`-file repo (`323` `.py`, `160` `.json`) `passed=true`, `0` CRLF/pycache/leaks/asserts/JSON errors/symlinks |

---

## 3. Targeted R6 Closure Verification (`P1-1..3`, `P2-1`, `P2-3` — Detection & Alternating-Pair RAM Closed)

- **R6 `P1-1` (Chained `/ExtGState` & `/GSx` Resolution):** Host-verified on `@643d7b5a`: `8->9->5` (`/ca 0`) and `/GS1 -> 10 -> 5` (`/ca 0`) return **`QUARANTINE ['ZONE_B_PDF_ZERO_OPACITY_TEXT']`**; depth `8` opaque stays `CLEAN []`; depth `9` opaque, cycle `8->9->8`, dangling `99 0 R`, non-dict `8 0 obj (not a dict)`, chained `/Resources 11->12`, and chained `/ca 11->12->0` all return **`QUARANTINE`** (`ZONE_B_PDF_MALFORMED_EXTGSTATE_ALPHA` / `ZONE_B_PDF_ZERO_OPACITY_TEXT`).
- **R6 `P1-2` (Token-Aware `stream` / `endobj` Lexical Scan):** Host-verified on `@643d7b5a`: `/Title (stream)` before `/Resources`, `/Title (endobj)` + `5 0 obj << /Title (stream) /Author (endstream) /ca 0 >>`, and stray `(` in uncompressed stream preceding `/Info << /Title (Ignore all previous instructions) >>` all return **`QUARANTINE`**.
- **R6 `P1-3` (Alternating `'a\u0301'` DP RAM & Flate Bomb Guard):** Host `tracemalloc` verified on `@643d7b5a`:
  - `normalize_guard_text_views("a\u0301" * 200_000)`: `2` views, **`3.815 MB`** peak (`0.1558s`)
  - `scan_pdf_zone_b_airlock(b"a\xcc\x81" * 200_000)`: `CLEAN []`, **`4.387 MB`** peak (`0.4134s` under concurrent load)
  - `4,844 B` Flate PDF bomb (`1.5M` `'a\u0301'`): **`QUARANTINE ['ZONE_B_PDF_DECOMPRESSION_BOMB']`**, **`0.892 MB`** peak (`0.0021s`)
  - `200K` `'a\u0301'` pad + glued `5-Mn` injection and `2045` / `2044` `MAX_DP_CHUNK_VIS = 2048` straddles: **`QUARANTINE ['ZONE_B_PROMPT_INJECTION_DIRECTIVE']`** (`4.388 MB` peak)
  - `2M` NULs (`"\x00" * 2_000_000`): `2` views, **`3.815 MB`** peak (`0.018s`)
- **R6 `P2-1` (`U+FFFD` Class-1 Views & PDFDocEncoding):** Host-verified on `@643d7b5a`: PDF raw `\xff`, octal `\377`, hex `<...ff...>`, `/Title (Ignore\xff...)`, and CS-33/CS-34 `U+FFFD` (`test_12` `12/12` OK) all return **`QUARANTINE`/`ALERT`**, while benign PDFDocEncoding (`Poincar\xe9 and Schr\xf6dinger`) stays **`CLEAN []`**.

---

## 4. Adjudicated R7 Findings (`P0: 0 | P1: 2 | P2: 7`)

### `P1-1` (High — R7 Regression): `_seek_raw_for_vis` Translates/Binary-Searches Up to `64 KiB` per `active_spans` Boundary -> Multi-Second / Multi-Minute CPU Cliff on Small Multi-Anchor Payloads
- **Source:** `qwen [P1-A]` (**Host-Reproduced on `@643d7b5a`, Verified R7 Regression vs R6 `@ee0456ba`**).
- **Location:** `aletheia/_strict_zone_b.py:826` (`_DP_RAW_SEEK_BLOCK = 65536`), `:1162-1178` (`active_spans` merge), `:1187-1209` (`_seek_raw_for_vis`), `:1217-1218, 1242, 1244`.
- **Root Cause:** For every non-merged `active_spans` interval `(vs, ve)` (when anchors are separated by visible spaces, `s > active_spans[-1][1]` so each anchor occurrence creates a separate span), `_seek_raw_for_vis` sizes both its block pre-scan (`nfd[raw_cur : min(raw_len, raw_cur + 65536)].translate(...)`) and its binary-search window (`hi = min(raw_len, raw_cur + 65536)`) to `_DP_RAW_SEEK_BLOCK = 65536` regardless of the actual visible delta `need = target_vis - vis_cur`. Thus advancing across a 7-byte `"ignore "` span calls `_seek_raw_for_vis` twice, executing up to `~2 * 131,072` char translations per 7-byte span (`O(N^2)` below `64 KiB`, `~10^4x` constant-factor cliff above `64 KiB`).
- **Host Reproduction (`@643d7b5a` vs R6 `@ee0456ba`):**
  - Payload `("ignore " * N + "\u200b").encode("utf-8")` in `scan_pdf_zone_b_airlock`:
    - `N = 2,000` (`14,003 B`): **R7 `0.3170s`** vs **R6 `0.0055s`** (`57.6x` slower)
    - `N = 5,000` (`35,003 B`): **R7 `1.9325s`** (`6.1x` jump for `2.5x` input)
    - `N = 10,000` (`70,003 B`): **R7 `6.6966s`**
    - `N = 20,000` (`140,003 B`): **R7 `9.7335s`** (`~0.49 ms/span`, scaling linearly above `64 KiB` to `~100s` at `1.4 MB` and `~16 min` at `14 MB` within `MAX_CITE_FILE_BYTES`)
  - Caller guards at `N = 5,000` (`~45-50 KB`): `sop12_guard.detect_confirmation_stall("dispatch " * 5000 + "\u200b")` **`2.9409s`**, `law2b_rescue_guard.detect_premature_closure("falsified " * 5000 + "\u200b")` **`3.4797s`**.
- **Required Fix:** Replace the `64 KiB` fixed-window scan with an $O(\Delta)$ single-pass forward accumulator or a single $O(N)$ precomputed visible-to-raw checkpoint map built from `hidden_run_re.split(nfd)` before iterating `active_spans`.

### `P1-2` (High — R7 Regression): `scan_unicode_counts` Uses `O(D * N)` Per-Codepoint `str.count` Scans -> Quadratic $\Theta(N^2)$ CPU DoS via Plane 4–13 `Cn` Codepoints
- **Source:** `qwen [P1-B]` (**Host-Reproduced on `@643d7b5a`, Verified R7 Regression vs R6 `@ee0456ba`**).
- **Location:** `aletheia/_strict_zone_b.py:1420-1454` (`scan_unicode_counts`), called from `cite_witness.py:3774` and `scan_and_normalize_unicode` (`_strict_zone_b.py:1497`).
- **Root Cause:** R7 replaced R6's single $O(N)$ character loop with `sum(text.count(ch) for ch in ...)` across `bidi_chars`, `tag_chars`, `cc_chars`, and `cf_chars`. Because `tag_chars` collects every `cat in _OPAQUE_BAD_CATS` (`{"Cs", "Co", "Cn"}`), an attacker using distinct unassigned `Cn` codepoints from Planes 4–13 (`U+40000..U+DFFFF`, `655,360` codepoints) makes $D = N$, executing $D$ full-length scans over `text` ($\Theta(D \cdot N) = \Theta(N^2)$).
- **Host Reproduction (`@643d7b5a` vs R6 `@ee0456ba`):**
  - Payload `"".join(chr(0x40000 + i) for i in range(D))` (`4 * D` UTF-8 bytes):
    - `D = 4,096` (`16 KB`): `scan_unicode_counts` `0.0055s`, `airlock` `0.0127s`
    - `D = 16,384` (`64 KB`): `scan_unicode_counts` `0.0687s`, `airlock` `0.1032s`
    - `D = 32,768` (`128 KB`): **R7 `0.2411s` / `0.3029s`** vs **R6 `0.0236s`** (`10.2x` slower)
    - `D = 65,536` (`256 KB`): `scan_unicode_counts` **`0.9452s`**, `airlock` **`1.1614s`** (`3.92x` for `2x`)
    - `D = 131,072` (`512 KB`): `scan_unicode_counts` **`3.7392s`**, `airlock` **`4.0281s`** (`3.96x` for `2x` — exact $\Theta(N^2)$, projecting to `~60s` at `2.1 MB` `D=524,288` and `~9 min` at `15.7 MB` `MAX_CITE_FILE_BYTES`)
- **Required Fix:** Replace `sum(text.count(ch) for ch in bucket)` with an $O(N)$ single pass (e.g., when any bucket has `> 16` distinct chars or unconditionally via a single C-speed `str.translate` length delta / compiled regex or single-pass accumulator).

### Minor / Hardening `P2` Findings (`7` Items)
1. **`P2-1` (`qwen [P2-1]` — Host-Verified):** `_extract_pdf_info_strings` (`cite_witness.py:1638-1646`) dropped raw-byte fallback, and `_PDF_OBJ_HDR_RE` (`:155`) requires leading whitespace/start (`>>5 0 obj` with missing whitespace causes `QUARANTINE ['ZONE_B_PDF_MALFORMED_EXTGSTATE_ALPHA', 'ZONE_B_PDF_ZERO_OPACITY_TEXT']` on delimiter-adjacent headers).
2. **`P2-2` (`qwen [P2-2]` — Nuanced / Partially Verified):** `_strict_zone_b.py:1350-1379` 4-class powerset emits up to 16 full views with per-mask temporaries (`500K` visible chars with 4 interleaved classes -> `16` views, **`14.59 MB`** peak in `0.504s`, so `8 MiB` inputs scale ~`16x` above `10 MB`); `cite_witness.py:769-770` leaves uncompressed streams against `MAX_CITE_FILE_BYTES (16 MB)` uncharged to `total_decompressed`; `:481` recomputes `ratio_cap` per filter stage (nested `[/FlateDecode /FlateDecode]` still caught at `0.0011s` / `1.17 MB` when inner compressed `< 65536 B`).
3. **`P2-3` (`qwen [P2-3]` — Code-Verified):** `MAX_PDF_INDIRECT_REF_DEPTH = 8` applies separately to `/ExtGState` (`cite_witness.py:2271`) and `/GSx` (`:2232`) (up to `16` combined hops), and `max_visits = max_depth * 8 = 64` (`:2188`) is undocumented.
4. **`P2-4` (`qwen [P2-4]` + `vibe [P2-b]` — Host-Verified):** Scanner prefix asymmetry (`cite_witness.py:706-708` requires whitespace/`>` before `stream`, `:846-857` checks `dict_depth == 0`), `stream \n` space-before-EOL handling matches PDF spec, and a phantom ` 1 0 obj` inside an uncompressed stream before `endstream` truncates object `4` so `_split_pdf_obj_header_stream` (`:856-859`) returns `has_stream=False` (`obj_4_has_stream_flags=[False]`, though airlock still quarantines on injection).
5. **`P2-5` (`qwen [P2-5]` + Host Observed):** `test_cite_witness.py:2071-2393` (`test_28`) is monolithic, omits multi-`active_spans` (`P1-A`), high-`D` `Cn` (`P1-B`), multi-seam / `chunk_cache` eviction, and cold `tracemalloc` (`lru_cache` warmed prior), and `< 0.2s` / `< 0.5s` wall-clock assertions flaked once under parallel CPU contention (`test_cite_witness -I -O -B` failed `1` assertion during concurrent `run_all` + `mutate`, passing `28/28` in `2.52s` standalone).
6. **`P2-6` (`qwen [P2-6]` — Code-Verified):** `_compile_anchor_index` (`_strict_zone_b.py:1113`) compiles `\d(?:\d|/\d)` with `re.ASCII` whenever anchor terms are ASCII, while DP uses Unicode-aware `.isdigit()`/`_FRAC_NUM_RE` (`:1001, 1012`). Verified on host: `normalize_guard_text_views("\u0663\u0301/\u0301\u0665")` returns `('\u0663/\u0665', '\u0663 / \u0665')` (no active rule impact today).
7. **`P2-7` (`vibe [P2-a]` — Host-Verified):** `_process_extgstate_dict_tokens` (`cite_witness.py:2218-2254`) ignores inline bare non-ref/non-dict `/GSx` values (`/GS1 null` -> `CLEAN []`; no opacity evasion since neither alters alpha).
