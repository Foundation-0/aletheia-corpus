# Surgical R5 P1-1 Closure Receipt — `EXP-PC-WSC-V1.1`

- **Date (UTC):** `2026-12-06 10:59Z`
- **Owner:** `pcwsc-v1-symlink-p1` (`#7092`, `$0.00` CPU-only, zero GPU runs needed)
- **Target Study:** `$HOME/Projects/expedition/studies/pc-wsc-v1/`
- **Closed Finding:** `AUDIT-PCWSC-V1-R5-DEC06` (`sha256:4b7c2aecdb8f89a6bee34d2a14b58b073944c85bb49fddf89b3b6da229860676`) — **`P1-1`** (`audit_python_hygiene_and_oracle_ast` skipping symlinks and returning unconditional `oracle_zero_floats_ast_ok = True` when `pcwsc_oracle.py` is symlinked or absent), plus full `O_NOFOLLOW | O_NONBLOCK` + `fstat` `S_ISREG` hardening across all file reads/writes in `pcwsc_verify.py`.
- **Immutability Confirmed:**
  - `$HOME/Projects/expedition/studies/pc-wsc-seq/` (`BLINDED_PASS 0|0`): **UNTOUCHED** (`SHA256SUMS` `94056ba70aeebb3bbf0bb3700189758ce66cc4fce52a06cf4525b2cebb0c73fc`, `18/18 OK`).
  - `pcwsc_oracle.py` (`0e09590a2427be8206d4013eab0113523698d49c0109b0eba85435305443d78d`), `pcwsc_real_model.py` (`ec86bf34c1f86d8c997386f33befa20bf50815695641c65ebf735c0f1f6b3fdf`), `artifacts/tier2a_smollm2_results.json` (`28b23b2c1ab1313f5c7c02f69e4f5d51b5aae02692d5b77dd99344c088177602`), `artifacts/tier1_results.json` (`38d3fbab98c02e9257a88585c612f11b7e24233bebf0a48b861a48727d1924e7`), `artifacts/smollm2_360m_cert.lean` (`adc1d28a2744d17e032ea08a358d6eb8cae3b1c9c8962946af18dad090827f23`), `lean/PCWSCCompositionCert.lean` (`d3f27688927aa34b3e50357dc168d9c52eecc6d95f024ca6fdc01af01e6c6581`), `lean/VerifyAxioms.lean` (`5ead37b398a94eb9c6790d862ce9bb67076168438cc668515321538cb489827f`), `c11/pcwsc_kernel.c` (`6c6c6e47c1bc310f80264c2fb9bdf8fba45e7d7fc27fde815e57db602356d135`), and all locked prereg files: **100% UNTOUCHED (`22/26` byte-identical)**.

## 1. Surgical Changes

1. **`$HOME/Projects/expedition/studies/pc-wsc-v1/pcwsc_verify.py`** (`sha256:70e4519d15d8dac967105b5db6502d767740594d81db5ce6c9582d7a9eb11102`):
   - Added fail-closed POSIX file/directory helpers `_open_dir_nofollow`, `_read_regular_file_nofollow`, and `_write_regular_file_atomic`: segment-by-segment `O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC` directory walk (handling both `ELOOP` and Linux `ENOTDIR`+`lstat` symlink-to-dir -> `HYGIENE_SYMLINK`), leaf `O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC` + pre/post `os.fstat(fd)` `stat.S_ISREG` + `(st_dev, st_ino)` identity check (zero `getattr(os, "O_NOFOLLOW", 0)` fallback), and atomic `O_CREAT | O_EXCL | O_NOFOLLOW` `.tmp` writes via `dir_fd`.
   - Hardened `audit_python_hygiene_and_oracle_ast`:
     - Validates `study_dir` itself via `_open_dir_nofollow` (rejects symlinked `study_dir`).
     - Replaces `study_dir.rglob("*.py")` skip-symlinks pattern with a single sorted `os.walk(..., followlinks=False, onerror=_walk_onerror)` pass that rejects EVERY symlinked directory, symlinked file, dangling symlink (`HYGIENE_SYMLINK`), and non-regular file/FIFO (`HYGIENE_NON_REGULAR`).
     - Reads every `.py` file (and 4-byte ELF header on non-`.py` files) strictly via `_read_regular_file_nofollow(..., base_dir=study_dir)`.
     - Tracks `oracle_audited = False` explicitly and sets `oracle_audited = True` ONLY when top-level `study_dir / "pcwsc_oracle.py"` (`rel_f == Path("pcwsc_oracle.py")`) is confirmed regular non-symlink AND passes `audit_pure_q_oracle_ast`; checks `bare_asserts == 0` first (preserving `R5-M14`), then sets `oracle_zero_floats_ast_ok = bool(oracle_audited)` and fails closed (`ORACLE_MISSING`) unless `oracle_zero_floats_ast_ok is True` (never returning hardcoded `True`).
   - Added `ORACLE_IMPORT_MISMATCH` identity lock in `build_or_check` verifying imported `sys.modules["pcwsc_oracle"].__file__` matches `(st_dev, st_ino)` of regular non-symlink `STUDY_DIR / "pcwsc_oracle.py"`.
   - Eliminated remaining unhardened `read_bytes`/`read_text`/`shutil.copy2`/`write_bytes` paths in `strict_load_json_file`, `audit_lean_source_static`, `verify_lean_library_live` (with explicit `copied_lean_files == set(required_lean_files)` invariant + LF/UTF-8/host-path hygiene on `lean-toolchain` and `lakefile.toml`), `verify_emitted_cert_matches_manifest`, and `build_or_check`.
2. **`$HOME/Projects/expedition/studies/pc-wsc-v1/test_pcwsc.py`** (`sha256:9dfed94596cd8bb6d18f4dd8ef95d1bf9e78030ba12a84c5899553b8f87a474e`):
   - Added **`R5-M29`** (`EXPECTED_R5_MUTANTS = 29`) inside `run_r5_mutant_suite()`: tests absent `pcwsc_oracle.py` (empty dir, helper-only dir, nested decoy `nested/pcwsc_oracle.py`, dir named `pcwsc_oracle.py` -> `ORACLE_MISSING`; `oracle_zero_floats_ast_ok=False` -> `KG-6_in_script=False` & `STAGE1_KILL_FALSIFIED`), symlinked `pcwsc_oracle.py` to clean & float-bearing targets (`HYGIENE_SYMLINK`), stray symlink file, dangling symlink, stray symlink directory, symlinked `study_dir` (`HYGIENE_SYMLINK`), FIFO non-regular `pcwsc_oracle.py` (`HYGIENE_NON_REGULAR`), and `O_NOFOLLOW` symlink rejection on `strict_load_json_file` (leaf + parent dir) & `audit_lean_source_static`.
   - Added `test_r5_m29_symlink_and_absent_oracle_fail_closed` verifying end-to-end `pcwsc_verify.py --static-lean --check` subprocesses on a temp study copy FAIL CLOSED (`RC != 0`) for missing `pcwsc_oracle.py` (both `-B` with `PYTHONPATH` shadowing -> `ORACLE_MISSING` and `-I -B`), symlinked `pcwsc_oracle.py` -> clean oracle (`HYGIENE_SYMLINK`), stray symlink file (`HYGIENE_SYMLINK`), and stray symlink directory (`HYGIENE_SYMLINK`), while genuine `studies/pc-wsc-v1` passes.
3. **Regenerated Artifacts:**
   - `STAGE1_VERDICT.json`: `sha256:7c9721da3513582f5fe345813d98b4a4a57ce8576f1ce19f9d1f417e95d24d0a` (`payload_sha256:dc379694dd6c2479d7f31e206a26dc9d24446df1d18427d6ae37883f6a515b8a`, `r5_mutants_killed=29/29`, `overall_verdict=STAGE1_PARTIAL_FRAGILE`, `KG-1=true`, `KG-5=true`, `KG-6_in_script=true`, `H4=VERIFIED`).
   - `STAGE1_REPORT.md`: `sha256:4ea62fe2d5557f1cf2849fa6b25030052643b6657ddf0726cde7674932aeaeca` (exact byte parity with `render_stage1_report`).
   - `SHA256SUMS`: `sha256:f647799d4e5e6e9b9a535b04669a50e04bb092a839b01185dd90e4765fb9090f` (`26/26 OK`).

## 2. Verification Gates (All `PASS`, `$0.00` CPU-Only)

| Gate | Result |
|---|---|
| **`3x -I` `pcwsc_oracle.py`** (`-I -B`, `-I -O -B`, `-I -B -W error`) | `3/3 RC=0`, `0 B` stderr, bit-exact `037c2560c9ec1d6e65d58c653225bfc754a07633a12190a7f0536089afb71fdb` |
| **`3x -I` `pcwsc_verify.py --check`** (live Lean each run) | `3/3 RC=0`, `0 B` stderr, bit-exact `1e5807f9a6da548d20e675a3c46eea33762a7b3999fd3dcaa82a1eddf618c875`; `--static-lean --emit` refused (`RC=1 [STATIC_EMIT_FORBIDDEN]`), `--static-lean --check` refused (`RC=1 [VERDICT_PARITY_FAIL]`) |
| **`3x -I` `test_pcwsc.py`** | `3/3 RC=0`, `Ran 12 tests OK` x 3 (`29/29` R5 mutants killed, `100%`) |
| **Lean `4.36.0` Live (`275/275 []`)** | `233/233 []` (`PCWSCCompositionCert.lean` `d3f27688`) + `42/42 []` (`smollm2_360m_cert.lean` `adc1d28a`, `manifest_to_lean_exact_byte_parity=true`), `lake_build_rc=0`, **`4/4` `leanchecker --fresh RC=0`** (re-verified live on emit + all `3x -I` `--check` runs) |
| **C11 `-O2` & ASan/UBSan** | `2/2 RC=0`, `0 B` stderr (`-O2` `overhead_ratio=1.045769`, ASan/UBSan `1.017362`, `checksum=4.463620`, `c11_feistel_bijection_ok=true`, `c11_swar_256_ok=true`, `c11_max_bw=109`, `c11_bf16_128_exact=true`, `c11_bf16_129_break=130`, `c11_had163_orth_ok=true`) |
| **Hygiene & `SHA256SUMS`** | `sha256sum -c SHA256SUMS` `26/26 OK` (`f647799d`); `PYCACHE=0`, `0 .lake/`, `ELF=0`, `SYMLINKS=0`, `0` host-path literals; `pc-wsc-seq` `18/18 OK` (`94056ba7`) |
| **`aletheia audit-check`** | `PASS` on `$HOME/Projects/expedition/studies/pc-wsc-v1` (`27` files, `8` py, `8` json, `3` lean, `2/2` R4, `0` findings/notices/symlinks), receipt, and `AUDIT_LOG.md` tail |

- **GPU Re-Check Needed:** None (`0` changes to `pcwsc_real_model.py`, `artifacts/tier2a_smollm2_results.json`, `pcwsc_oracle.py`, or Lean files; ready for final R6 blinded sign-off).
