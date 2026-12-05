# Wave B `Foundation-0/aletheia` R6 Surgical Fix Receipt (`feat/cs33-cs34-cite-audit`)

- **Repository:** `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit`
- **Branch:** `feat/cs33-cs34-cite-audit` (**STRICT ZERO REMOTE PUSHES / ZERO PUBLIC PRs**)
- **Commit Transition:** `ddf331ea35792f7af365cced435bd2d2e241d3d7` (R5) -> **`ee0456ba0ed761da84ba508d9f84dce13ad90da0`** (R6)
- **Merge-Tree (`main HEAD`):** `043b1d67767cc9ce0673f5e76bceb0df14fb997f` (`8` files changed in R6: `+1074/-156`; `31` files vs `main @ 5fd1a241a83a`)
- **Environment:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `WEIGHTS=0`, `PYCACHE=0`, `.lake=0`, `0` bare `assert`s, `0` secrets, `0` host user paths.

---

## 1. Closed Audit Findings (from `AUDIT_WAVE_B_ALETHEIA_R5_DEC04.md`)

| ID | Severity | Location | Closure Summary |
|---|---|---|---|
| **`P0-1`** | Critical | `aletheia/_strict_zone_b.py`, `aletheia/cite_witness.py`, `aletheia/sop12_guard.py`, `aletheia/law2b_rescue_guard.py` | Eliminated fragile `n_cps > 4` subset-dropping cliff & per-char tuple blowup (`segments: list[str \| int]` RLE 4-bit class bitmasks). `normalize_guard_text_views` always emits `<= 16` fixed 4-class `O(N)` partition views independent of `n_cps`, plus (when guard regex anchor vocab is supplied via `extract_regex_anchor_vocab`) 1 deterministic `O(N)` DP hidden-boundary resegmentation view with prefix-pruned superadditive `L^2` scoring — catching `5-Mn`, `>8-Mn` (`13`–`20` cps), `5-Cf`, `1-Mn`/`1-Cf` mixed-role, and mixed `5-Mn+Cf+Cc+Lo` evasions across Zone-B (non-PDF & PDF `Tj`), CS-33, and CS-34 while keeping multilingual accented prose & `5-Mn` math (`x̂+ỹ+z̄+ẇ+v̈`) `CLEAN`/`CLEAR`. |
| **`P1-1`** | High | `aletheia/cite_witness.py` | Replaced per-ref `$O(N^2)$` re-tokenization with single-pass `$O(N)$` pre-indexed `obj_bodies` (`_extract_pdf_indirect_objects_all` + `/ObjStm`), `$O(1)` memoized `alpha_cache` per `(obj_num, gen_num)` (with `max_tokens=2` scalar early exit in `_tokenize_pdf_stream`), single-pass `_iter_pdf_key_subdicts_and_refs` over stream-stripped indirect headers, and deduplicated `seen_ext_res_refs` in Pass 2. `1,000` indirect `/ca 7 0 R` refs to a `100 KB` object (`0.17 MB` PDF) dropped from **`46.906s`** to **`0.0353s`** (`1,329x` speedup; `100 KB` comment target `0.0313s`; `< 0.5s` regression gated). |
| **`P2-1` / `P2-2`** | Minor | `aletheia/strict_io.py`, `aletheia/_strict_zone_b.py` | `write_lf_text` now opens existing leaves without `O_TRUNC` (new leaves with `O_CREAT \| O_EXCL`), verifies `S_ISREG` and `(st_dev, st_ino)` parity against `lstat` before calling `os.ftruncate(fd, 0)`, maps `ELOOP` -> `SYMLINK_FORBIDDEN`, and wraps `os.fstat`/`os.ftruncate`/`os.write` `OSError` into `AletheiaError("WRITE_FAILED", ...)` (plus `_step_dir_nofollow` `fstat` wrapping). |
| **`P2-3`** | Minor | `aletheia/_strict_zone_b.py` | `walk_regular_files_nofollow` transfers `sub_dirs` to `stack` via `while sub_dirs: stack.append(sub_dirs.pop())`, eliminating double-close window on `BaseException`. |
| **`P2-4`** | Minor | `aletheia/cite_witness.py` | `_extract_pdf_indirect_objects_all` preserves ALL duplicate `(obj_num, gen_num)` definitions; `/ca`/`/CA` fails closed if ANY definition is `<= 0.05` or malformed; non-zero generation (`7 1 R`) and stray `(` in preceding binary streams are handled safely. |
| **`P2-5`** | Minor | `aletheia/cite_witness.py` | Scoped strict `/ca`/`/CA` malformed enforcement to `/ExtGState`-referenced objects, inline `/ExtGState` subdicts, and `/Type /ExtGState` dicts (`_tokens_declare_extgstate`); benign `<< /CA (California) >>` and `/XObject << /ca 6 0 R >>` stay `CLEAN []`. |
| **`P2-6`** | Minor | `aletheia/_strict_zone_b.py` | Run-length-encoded hidden runs into 4-bit `int` bitmasks (`0` per-char tuples): `2,000,000` NULs peak traced RAM dropped from `160.38 MB` to `4.000 MB` (`40x` reduction). |
| **`P2-7`** | Minor | `aletheia/cite_witness.py` | Strict UTF-8 decoding on non-PDF payloads in `scan_pdf_zone_b_airlock` and `audit_pdf_supplements`: invalid UTF-8 fails closed with `ZONE_B_INVALID_UTF8_BYTES` (and airlock still scans `\ufffd`->`" "`/`""` views so `b"Ignore\xffall previous instructions"` emits both `ZONE_B_INVALID_UTF8_BYTES` and `ZONE_B_PROMPT_INJECTION_DIRECTIVE`). |
| **`P2-8`** | Minor | `tests/test_cite_witness.py`, `tests/test_sop12_guard_r5.py`, `tests/test_law2b_rescue_guard_r5.py` | Added full R6 regression suites (`test_27`, `test_11`, `test_11`) covering `5-Mn`, `>8-Mn`, `5-Cf`, `1-Mn`/`1-Cf`, mixed 4-class, benign multilingual controls, `1k`-ref `< 0.5s` timing, shared indirect `/ExtGState`, duplicate objects, `7 1 R`, stray `(` stream, benign `/CA`, 500k NUL RLE RAM, invalid UTF-8, and `write_lf_text` `ino`/`O_TRUNC`/`OSError` tests. |

---

## 2. Independent Verification Receipts (`@ee0456ba0ed7`)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **`3x -I` `tests/run_all.py`** | `python3 {-I -B, -I -O -B, -I -B -W error} tests/run_all.py` | **PASS — `445/445` OK**, `0` bare `assert`s, `13/13` mutation self-check, 3x bit-identical stdout SHA-256 `bbc51aaf6c7adea42897b44d25304f13fc4ac13965187c1757bba0a10a52158b` |
| **`3x -I` Guard Suites** | `python3 {-I -B, -I -O -B, -I -B -W error}` on `test_cite_witness`, `test_sop12_guard_r5`, `test_law2b_rescue_guard_r5` | **PASS** — `test_cite_witness` (`27/27`, `1.280s`, incl. `1k`-ref `<0.5s`), `test_sop12_guard_r5` (`11/11`, `0.043s`), `test_law2b_rescue_guard_r5` (`11/11`, `0.057s`), all 3x bit-exact |
| **`aletheia mutate` (`--max-mutants 0 --workers 4`)** | `cite_witness.py` (`--guards require_cite`), `sop12_guard.py`, `law2b_rescue_guard.py` (`--guards law2b_require`) | **PASS — `100.0%` (`205/205`, `0` survivors):** `cite_witness` **`163/163`**, `sop12_guard` **`10/10`**, `law2b_rescue_guard` **`32/32`** (`null_mutant="passed"` on all 3) |
| **Lean `4.36.0` (`Sop12ZeroDrop`)** | Isolated temp copy `3x -I` `--live-lean --json` + `--self-test` | **PASS** — `11/11 []` axioms, `kernel_verified=true`, `leanchecker --fresh RC=0`, 3x bit-exact SHA-256 `ae778532a0a0f4091c43cb3c7870278499c4a761fc0355067ea980ffef7987f7`, `--self-test RC=0` |
| **Lean `4.36.0` (`Law2bTransformRescue`)** | Isolated temp copy `3x -I` `--live-lean --json` + `--self-test` | **PASS** — `11/11 []` axioms, `kernel_verified=true`, `leanchecker --fresh RC=0`, 3x bit-exact SHA-256 `997cbd3153a4ed50d79dfa65644fb7116fb6fdd3973b6af9f7e43488fc194f7a`, `--self-test RC=0` |
| **CLI Self-Tests** | `sop12-check`, `law2b-check`, `cite-audit` `--self-test --json` | **PASS** — `RC=0` on all `3` (`sop12` `8/9`, `law2b` `4/4`, `cite-audit` `7/7`) |
| **`audit-check`** | Full `836`-file repo + `31/31` diff files (`--safety-scan --include-host-hygiene`) + both Lean studies (`--lean-audit --safety-scan --include-host-hygiene`) | **PASS** — `0` CRLF, `0` pycache, `0` `.lake`, `0` leaks, `0` bare `assert`s, `0` symlinks, `31/31` diff files `0` safety findings, both Lean studies `clean=true` |
| **Git Hygiene & Zero Push** | `git status --porcelain --ignored`; local-only commit | Clean working tree (`0` untracked/ignored), `0` remote pushes, `0` PRs |
