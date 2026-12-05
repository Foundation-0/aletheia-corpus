# Hotfix Receipt — Live `Foundation-0/aletheia#146` (`feat/cs33-cs34-cite-audit`)

- **Target Repository:** `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit` (`feat/cs33-cs34-cite-audit`)
- **PR URL:** https://github.com/Foundation-0/aletheia/pull/146
- **Hotfix Comment:** https://github.com/Foundation-0/aletheia/pull/146#issuecomment-7430456071
- **Base -> Hotfix Commit:** `643d7b5ada447853f29987f1c2a3887e4bede89f` -> `ad8ea09b7bb42d9d8415fa675528d45bdad02f0c` (`3 files changed, 332 insertions(+), 58 deletions(-)`; clean `git merge-tree --write-tree main HEAD` = `c8f625e95e061c112c82d8d1f4c581a1470285ef`; clean `git status --porcelain --ignored`)
- **Source Audit Report:** `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_R7_DEC04.md`

## Fixes Applied

1. **R7 P1-1 (`aletheia/_strict_zone_b.py` — `_seek_raw_for_vis` / `_build_resegmented_view` / `_extract_hidden_positions`):**
   - Eliminated per-span `64 KiB` (`_DP_RAW_SEEK_BLOCK`) `.translate()` and binary-search rescans. Replaced with a monotonic `O(need)` forward cursor using C-speed `str.translate` + hidden-run skipping (`<=16`-char `hidden_run_re.match`, or exponential doubling `probe.translate(strip_all_trans)` + single-sentinel `collapse_trans` when `len(all_hidden_list) > 16`, also avoiding `O(D*N)` regex compiles on high-`D` `Cn` + anchor inputs).
   - **Host Benchmark:** `140 KB` (`20,000` spans) airlock `0.0604s` (`QUARANTINE`, down from R7 `9.7335s`); `sop12_guard` `5,000` spans `0.0424s` (down from `2.9409s`); `law2b_rescue_guard` `5,000` spans `0.0519s` (down from `3.4797s`).
2. **R7 P1-2 (`aletheia/_strict_zone_b.py` — `scan_unicode_counts`):**
   - Replaced `O(D * N)` per-codepoint `text.count(ch)` loops with single-pass `collections.Counter` tallying when `len(distinct) > 256` (or bucket `len > 16`), checking `_OPAQUE_BAD_CATS` first, and collapsing `>64` distinct combining marks via `str.translate` to one sentinel before regex matching.
   - **Host Benchmark:** `512 KB` (`131,072` distinct Plane-4 `Cn`) `scan_unicode_counts` `0.0487s`–`0.0576s` (down from R7 `3.7392s`); `airlock` `0.1905s` (down from `4.0281s`); `normalize_guard_text_views` on `131K Cn + "ignore"` `0.1601s` (down from `8.2799s`).
3. **CI Timing Flake & P2 Hardening (`tests/test_cite_witness.py`, `aletheia/cite_witness.py`, `aletheia/_strict_zone_b.py`):**
   - Updated `test_28` `200K` timing assertions (`0.2s` / `0.5s` -> CI-resilient `1.5s` / `2.0s` bounds) so shared-runner jitter no longer flakes (`0.2001s >= 0.2s`) while still catching `O(N^2)` regressions.
   - Added `test_29_r8_linear_multispan_high_d_cn_and_p2_hardening` covering `140 KB` multi-span `O(N)` scaling, `sop12`/`law2b` `5K`-span latency, multi-span seek accuracy, `512 KB` `131K` Plane-4 `Cn` (raw + anchored + homoglyph high-`D`), `>64` combining marks, cold `tracemalloc` multi-seam DP RAM `<10 MB`, and the 3 surgical P2 closures:
     - `P2-1` (`cite_witness.py`): delimiter-adjacent object headers (`>>5 0 obj`) matched in `_PDF_OBJ_HDR_RE` / `_PDF_INT_OBJ_RE`.
     - `P2-6` (`_strict_zone_b.py`): Unicode `\d` enabled alongside `(?ai:...)` ASCII trie matching in `_compile_anchor_index`.
     - `P2-7` (`cite_witness.py`): inline non-ref/non-dict values in `/ExtGState` (e.g., `/GS1 null`) fail closed (`ZONE_B_PDF_MALFORMED_EXTGSTATE_ALPHA` + `ZONE_B_PDF_ZERO_OPACITY_TEXT`).

## Independent Verification Gates (Post-Final-Edit, CPU-Only)

- **`3x -I` `tests/run_all.py` (`-I -B`, `-I -O -B`, `-I -B -W error`):** PASS — `449/449` tests (`60.559s` on `-W error` mode), `13/13` (`100.0%`) fixture mutation self-check, `0` bare asserts, 3x bit-exact stdout SHA-256 `612f900f45cf80caea25d7a9a1770c8c70571b210a7faa15b82f065d31cd2ee7`.
- **`3x -I` `tests/test_cite_witness.py`:** PASS — `29/29` (`2.631s`, `3.430s`, `3.261s`).
- **`aletheia mutate` (`--max-mutants 0 --workers 4`, `aletheia-s168`):** PASS — `207/207` (`100.0%`, `0` survivors, `null_mutant="passed"`): `cite_witness.py` (`165/165`), `sop12_guard.py` (`10/10`), `law2b_rescue_guard.py` (`32/32`).
- **Live Lean `4.36.0` (`3x -I`, temp-dir `lake build` + `leanchecker --fresh RC=0` + `11/11 []` axioms):**
  - `Sop12ZeroDrop`: PASS, `kernel_verified=true`, `kernel_signatures_verified=true`, 3x SHA-256 `ae778532a0a0f4091c43cb3c7870278499c4a761fc0355067ea980ffef7987f7`, `--self-test` `22/22`.
  - `Law2bTransformRescue`: PASS, `kernel_verified=true`, `kernel_signatures_verified=true`, 3x SHA-256 `997cbd3153a4ed50d79dfa65644fb7116fb6fdd3973b6af9f7e43488fc194f7a`, `--self-test` `23/23`.
- **CLI Self-Tests:** `sop12-check`, `law2b-check`, `cite-audit --self-test --json` -> `PASS` (`rc=0`).
- **`audit-check` (`aletheia-s168`):**
  - `34/34` diff files vs `main` (`--safety-scan --include-host-hygiene`): `DIFF_FILES_FAILED=0`.
  - `aletheia/_strict_zone_b.py`, `aletheia/cite_witness.py`, `tests/test_cite_witness.py` (`--safety-scan --include-host-hygiene --strict-ancestors`): `PASS` (`0` bare asserts).
  - `studies/aletheia_sop12_formal` & `studies/aletheia_law2b_formal` (`--lean-audit --safety-scan --include-host-hygiene`): `PASS` (`clean=true`).
- **Full `836`-file repo (`--include-host-hygiene --scripts tests/run_all.py examples/worked_resonance_cycle/run_demo.py`):** `PASS` (`0` CRLF, `0` pycache, `0` leaks, `0` bare asserts, `2/2` R4 scripts).
- **Live PR #146 CI (`gh pr checks 146 -R Foundation-0/aletheia` on `ad8ea09b`):** `0` failing (`CodeQL` 5/5 `SUCCESS`, `twin-coherence` `SUCCESS`; `verify-r4-r5 (3.12)` `Run full CLI test & R5 mutation suite across all 3 isolated R4 modes` & `run_demo.py` `SUCCESS`, remaining `verify-r4-r5` mutation steps & `evidence-tracks` `IN_PROGRESS`).
