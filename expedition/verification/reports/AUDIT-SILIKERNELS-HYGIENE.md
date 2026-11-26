# External & Deterministic Hygiene Audit Report — `AUDIT-SILIKERNELS-HYGIENE`

- **Audit ID / Queue Item:** `AUDIT-SILIKERNELS-HYGIENE` (`#4021`)
- **Repository / Branch / Commit:** `publish/silikernels-issue5-9-11-hygiene` (`HEAD = 4ce6f2d1819b81909948388360b27e9487aafbe3`, `git merge-tree --write-tree origin/main HEAD` `RC=0`)
- **Timestamp (UTC):** `2026-11-26T18:16:30Z`
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Read-only external review via **`qwen4-max` (`qwen 0.28.6 --approval-mode plan`)** (`7,338 B` static audit of all `7` PR diff files), independently verified across `3× -I` `check_readme_figures.py`, `verify/test_check_readme_figures_r5.py`, `verify/verify_s125_avx512_l3.py --check`, `aletheia mutate --workers 6`, `aletheia audit-check --strict-ancestors`, `make check-zero-spill NVCC=/nonexistent/nvcc`, and live decoy/FIFO/float/regex repro probes (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
- **Overall Verdict:** **`NEEDS-FIX`**

---

## 1. Verified Artifact Manifest (`7` PR Diff Files)

| File | SHA-256 |
|---|---|
| `.github/workflows/ci.yml` | `3c5920532ae212ca5468e49582df99259a0cc9e005b1f2b21f484768994ce170` |
| `.github/workflows/verify-holosphere-kernels.yml` | `d7bcf28df54b894376e69b440e14215da3f91777433d1214e9b023d319c1da27` |
| `Makefile` | `3f96a82e82c0c64c3dd691a619f471164966ec9f4feb199375d250a7ca664fe3` |
| `README.md` | `034ba817e3cbeed40fec4bc6a1218652c0c17b0fcdb56ac1f83b0f4095d6bfcc` |
| `cpu/avx512/README.md` | `b9fe155000c038bbfca977394089f32077172f6bf2cb46e6e2eb5fb0e60bd714` |
| `verify/check_readme_figures.py` | `bd5ac17fe2654b02feaab100f252a968a4f7d5d2946b663ab360245886a6cca7` |
| `verify/test_check_readme_figures_r5.py` | `174c80649448fbce72e54242fa67593c48d83027b37cb19f76fdfde4683e906d` |

---

## 2. Deterministic & Functional Verification

- **Mergeability:** `git merge-tree --write-tree origin/main HEAD` exited `RC=0`.
- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `verify/check_readme_figures.py --check --json` produced bit-identical output (`SHA-256 = f4804c6b81afbcdf1f771967bd02c70ead3e687424a9147fe4ac65ac428ce1ba`).
- **R5 & Mutation Testing:** `verify/test_check_readme_figures_r5.py` passed (`Ran 3 tests in 0.958s — OK`, earlier `0.651s`); `aletheia mutate --workers 6` on `verify/check_readme_figures.py` killed **`25 / 25`** (`0` survived).
- **Hygiene & Negative Fail-Closed Checks:** `aletheia audit-check --strict-ancestors` returned **`PASS`**; `make check-zero-spill NVCC=/nonexistent/nvcc` failed closed **`RC=2`**; all `80` checked README figure values and `8` pinned receipt hashes match disk receipts today.

---

## 3. Blocking Findings (External Audit + Live Reproductions)

### Finding 1 (HIGH): First-Match-Only `re.search` Permits HTML-Comment Decoy Bypass
- **Locations:** `verify/check_readme_figures.py:813-825`; `verify/test_check_readme_figures_r5.py:81`
- **Live Reproduction:** `verify_readme_figures` uses single-match `re.search(pattern, readme_text)` (`:814`) without uniqueness checking (`len(findall) == 1`), comment stripping, or section binding. Prepending `<!-- decoy ... -->` carrying the expected figure (`33.37`) while corrupting the real rendered figure (`999999.99`) exited **`RC=0`** (`PASS silikernels readme_figures=80 receipt_pins=8 summary_sha256=d220b708...`).

### Finding 2 (MED): Unpinned `cpu/avx512/README.md` Figures & Unpinned Headline Prose Metrics
- **Locations:** `README.md:48, :87`; `cpu/avx512/README.md`; `verify/check_readme_figures.py:808`; `verify/verify_s125_avx512_l3.py`
- **Details:** `check_readme_figures.py:808` audits only root `README.md` while `verify/verify_s125_avx512_l3.py` has `0` references to `README` (`S125_README_GREP=0`), leaving `cpu/avx512/README.md` numbers unverified by CI. In root `README.md`, rounded `4.3%` (`:48`) and `400.58` vs. `571.37 tok/s` (`:87`) have no `README_FIGURE_SPECS` check.

### Finding 3 (MED): Blocking/Unbounded File Reads (`read_regular_bytes`) & Case-Sensitive Policy Regex Gaps
- **Locations:** `verify/check_readme_figures.py:50-58, :107-123`
- **Live Reproductions:**
  1. `read_regular_bytes` (`:110-120`) uses `os.O_RDONLY | os.O_NOFOLLOW` without `os.O_NONBLOCK` and performs unbounded `fh.read()` with no `st_size`/streaming cap: opening a FIFO hung past `timeout 2.0s` (`blocked open() until 2s timeout!`).
  2. `FORBIDDEN_README_PATTERNS` (`:50-58`, ReDoS-free linear patterns) misses `'5 watts'`, `'5 MJ'`, `'5 J'`, `'5 kWh'`, `'5e3 mJ'`, `'5 \u03bcJ'` (Greek lowercase mu vs U+00B5), `'fp16'`, `'(FP16)'`, `'FP-16'`, and `'MB/s'` (all returned `[]` live).

### Finding 4 (MED): CI Pipeline Exit Masking & Fragile `if grep` Hygiene Gate
- **Locations:** `.github/workflows/ci.yml:16, :33`; `.github/workflows/verify-holosphere-kernels.yml:46`
- **Details:**
  1. `ci.yml:33` pipes `./build/holosphere_v3_scalar ... | python3 -I -B -c ...` without `set -o pipefail`, masking nonzero C binary exit codes whenever valid JSON reaches stdin.
  2. `ci.yml:16` and `verify-holosphere-kernels.yml:46` use `if grep ...; then exit 1; fi`, which treats `grep` `RC=2` (unmatched glob or read error) as clean (all listed globs expanded cleanly on disk today: `GREP_EXIT_WITH_WORKFLOW_ARGS=1`, so this is a fail-open fragility).

### Finding 5 (LOW): Overflow Float Acceptance, Ancestor Symlink Scope, & Minor Hardening Nits
- **Locations:** `verify/check_readme_figures.py:126-148, :806-807, :849`; `.github/workflows/ci.yml`; `Makefile:96`
- **Details:** `load_strict_json` (`:126-141`) accepts overflow exponent `1e999` live as `{'x': inf}` (mitigated later for checked float specs by `math.isfinite`, `:821`); intermediate parent directories of arbitrary `--repo-root` aren't checked (`:806-807`); malformed number tokens raise uncaught `ValueError` -> `RC=1` traceback (`:145, :849`); `Makefile:96` `grep -c '0 bytes stack frame...'` relies on `:92` to stop `N0` matches; `ci.yml` omits `permissions: contents: read` and `.github/` leak scanning.
