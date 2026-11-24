# AUDIT-169 — Independent Clean-Room Audit of Frozen CEER Cycle 4 `Track S69` (`track-s69-sorted-blockh4-and-coupled-routing/`)

- **Audit ID:** `AUDIT-169`
- **Date:** 2026-11-24
- **Auditor:** `silicon-architect` (independent zero-shared-code adversarial clean-room audit; strictly CPU-only `0` GPU execution, `0` edits to source directory or `AUDIT_LOG.md`, `0` GitHub writes, all private `0o700` snaps deleted post-run)
- **Target:** `track-s69-sorted-blockh4-and-coupled-routing/` (`10` frozen files from `#2179`)
- **Certificate Identity:** `rtx3080_s69_certificate.json` (`0o600`, `4,928` B, inner `certificate_sha256 = 29640bbf590a1d354d823f39f6d4ce0b0e6ee3ad0e9001a676a8dc45fafdcd83`, file SHA-256 `7526c50285bb837f14e23373fbc7d8ab7c678a9a1de32fb9cf72d5d6ef9ee0ef`)
- **Verdict:** **`VERIFIED`** (`0` blocking defects; `2` non-blocking `[INFO]` direct-API hardening notes — cleared for verbatim Ready-PR staging into `Moissanite-Labs/siliquant`!)

---

## 1. Manifest, Hygiene & Causal Hardware Provenance (`100.0%` PASS)

1. **Exact `10/10` Frozen Manifest & Modes:**
   - All `10/10` files on disk match `#2179` bytes, line counts, modes, and SHA-256 digests (`MANIFEST_MISMATCHES = []`), and all `9/9` manifest table rows in `RTX3080_S69_SORTED_BLOCKH4_REPORT.md` match live disk bytes and digests exactly (`0` mismatches).
   - Strict `0o600` verified on `s69_preregistration.json` (`59540d4e...`), `mlos_zone_b_receipt.json` (`19bbdd74...`), and `rtx3080_s69_certificate.json` (`7526c502...`); `0o644` on all other `7` files.
   - Hygiene clean: `PYC = 0`, `ELF = 0`, `WEIGHTS = 0`, `CRLF = 0`, `LEAKS = 0`, `DEVNULL = 0`, `PROSE_TAGS_STRICT = []` (`0` internal `AUDIT-*`/`Track S*`/`Zone-B`/`4-Mode` leaks; note `4-Model` in section heading is legitimate model-count prose).
   - AST hygiene: `0` float literals, `0` `float()` calls, `0` bare `assert` statements, `0` `.isdigit()`, and `0` `os.path.islink` across `rtx3080_s69_oracle.py`, `rtx3080_s69_audit.py`, and `test_rtx3080_s69_r5.py` (`rtx3080_s69_sorted_blockh4_eval.py` also carries `0` bare `assert`s, `0` `.isdigit()`, `0` `islink`).
2. **Causal Pre-Registration & Isolated RTX 3080 Receipt:**
   - `s69_preregistration.json` locked at `created_utc = 2026-11-24T18:06:33Z` (independently recomputed inner canonical SHA-256 `b2213512967263de16ab680e833bfc8e2eee7da41621eb49ce1fa7d8872cebd8` exact), strictly **`+1,729 s`** before GPU execution started (`started_utc = 2026-11-24T18:35:22Z`, `ended_utc = 2026-11-24T19:44:47Z`, duration `4,165 s` / `4,164,377.515 ms`).
   - `mlos_zone_b_receipt.json` independently recomputed compact inner `receipt_sha256 = f58343289768a3691a234cf4d3c5a550d916352b963b199ade6bc7b761a87665` exact; `determinism_zone = "B"`, `clean_hardware_run = true`, `anomalies = []`, `exit_code = 0`, `graphics_processes = [] / []`, `compute_processes = [] / []`.

---

## 2. Independent CPU-Only `nvcc 13.4 -arch=sm_86` PTX & Cubin Inspection (`100.0%` PASS, Zero GPU Exec)

Compiled `sm86_s69_sorted_blockh4_kernel.cu` inside an isolated `0o700` snap using `/opt/cuda/bin/nvcc` (`V13.4.92`, `-O3 -std=c++17 -arch=sm_86 --ptxas-options=-v -cubin` and `-ptx`, strictly zero CUDA binary execution):
- **Compiled Kernels:** **`9/9`** entry functions (`rmsnorm_quant_i8_kernel<true/false>`, `gemv_4_5bpw_a16_block_h4_dp4a_kernel<true/false>`, `gemv_4_5bpw_a16_preencoded_dp4a_kernel<false/true>`, `verify_block_h4_int32_exact_kernel`, `gemv_4_5bpw_a16_block_h4_inline_gather_dp4a_kernel`, `stream_triad_kernel`).
- **Registers & Spills:** `20..40` registers/thread (`[21, 21, 39, 38, 36, 40, 36, 40, 20]`), **`0 B` stack frame**, **`0 B` spill stores**, **`0 B` spill loads** across all `9/9` kernels.
- **PTX Instructions:** **`0` `ld.local`**, **`0` `st.local`**, **`32` `dp4a.s32.s32`** — **100.0% exact match** to `rtx3080_s69_empirical_results.json` (`ptxas_verification`) and report Section 5.

---

## 3. Zero-Shared-Code Pure-$\mathbb{Z}/\mathbb{Q}$ Recomputation & Programmatic `Decimal` Report Audit (`100.0%` PASS)

Independently parsed `rtx3080_s69_empirical_results.json` with `parse_float=Decimal` and `Fraction` (zero imports of `rtx3080_s69_oracle.py`):
- **All `1,036/1,036` Numeric Table Cells (`Decimal ROUND_HALF_UP`, `0` Mismatches):**
  - Table 2A (`10` rows × `6` numeric columns, `SmolLM2-360M` `32` blocks & `Qwen2.5-3B` `36` blocks): **`60/60` exact** (`0` mismatches).
  - Tables 4.1–4.4 (`91` live arms across `4` models + `8` BF16 PPL header fields): **`899/899` exact** (`0` mismatches; `0` syndrome errors and `0` non-block tensor diffs across all `91/91` arms).
  - Tables 5A & 5B (`down_proj` `4096×11008`, `gate+up` `22016×2048`, `qkv` `2560×2048`, incl. `tokens_per_s` `220.16`/`219.10`/`218.49`, Triad GB/s, GPU mJ/W, CPU RAPL mJ, parity tuples): **`77/77` exact** (`0` mismatches).
- **All `17/17` Derived Prose Percentages/Ratios & `11/11` Exact Rational Certificate Ratios (`0` Mismatches):**
  - Confirmed `hA16_BlockH4_sort_real` global cannibalization on `4/4` models (`3B` `-4.99 dB` err drop yet KL worsens `0.024774 -> 0.026025`), `hA16_BlockH4_sort_grp128_real` beating global sort `4/4` & beating `hA16_BlockH2_real` on `1.5B` (`0.023176 < 0.023281` Wiki, `0.014083 < 0.014356` Py), `hA16_BlockH4_zerocost_down_real` setting `#1` `3B` Py PPL (`3.1543`), `A16_BlockH4_sort_wcol` (`-21.71%` Wiki / `-23.29%` Py on `1.5B`, `-5.26%`/`-16.23%` on `0.5B`, `-1.16%`/`-3.54%` on `360M`), `3B` `R_cross` `+6.33%` spike (`0.584405 > 0.549633`), `ProjType_Uniform` (`0.046336` Wiki `-8.10%` vs oracle, `0.034327` Py `-6.57%` vs `E8_H8`), `Coupled_RelRatio_ZeroCal` (`0.045768`, `-10.62%` vs `PerMatrix_ZeroCal`), `down_proj` `606.20 Gw/s` (`99.72%` of unpermuted), `gate+up` `+4.47%` (`2.79x` ms / `3.25x` mJ vs inline), and `qkv` `+10.35%` (`2.49x` ms vs inline).
  - Independently recomputed `rtx3080_s69_certificate.json` inner `certificate_sha256` (`29640bbf...`), file SHA-256 (`7526c502...`), all `11/11` `[num, den]` rational ratios, and verdict (`all_passed = True`).

---

## 4. Official Adversarial Gates, Direct-API & CI Simulation (`100.0%` PASS)

- **4-Mode `-I` Parity + `umask 077` + Simulated `chmod 644 *.json` CI Checkout:**
  - `-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`: `5/5 OK ×4`, `--standalone --json` bit-identical `7526c502... ×4`, `--check RC=0 ×4`, `--verify-receipts RC=0 ×4`.
  - `umask 077` `--write`: strictly `0o600`, `cmp -s` bit-identical to frozen `rtx3080_s69_certificate.json`.
  - Simulated `chmod 644 *.json` CI checkout: `test_rtx3080_s69_r5.py` `5/5 OK`, `--check RC=0`, `--verify-receipts RC=0`.
- **Filesystem Security, Direct-API & Structural Tamper Probes (`0` Bypasses, `0` Crashes):**
  - Live scratch FIFO `O_NONBLOCK` (`NON_REGULAR_FILE`), hardlink R/W (`HARDLINK_FORBIDDEN`), symlink target & ancestor (`SYMLINK_FORBIDDEN`), `chmod 500` atomic write (`ATOMIC_WRITE_FAILED`, `0` temp leaks), NUL/surrogate paths (`INVALID_PATH`), `4,299`/`5,001`/`50,000`-digit ints (`INT_TOO_LARGE` / `JSON_PARSE_ERROR`; CLI `rc=2`, `0` tracebacks), `bool`-as-`int` (`False == 0`) across `exit_code`, `syndrome_errors`, `max_stack_bytes` (`all_verified=False`), inner SHA tampers (`digests_match=False`), `MyFloat(float)` in dict (`TypeError`), non-terminating `Fraction(1, 3)` (`ValueError`), and `Fraction("1/0")` (`ZeroDivisionError` direct API / `RECEIPT_SCHEMA_ERROR` on CLI).
  - Exhaustive leaf & list-emptying resigned certificate tamper sweep: **`101/101`** (`sec_byp = 0`, `fr0_byp = 0`).
- **4-Surface v2.1 `zone_b_fuzzer`:** **`82/82 PASS`** (`CLI 25/25`, `FR1 19/19`, `FR0 19/19`, `SEC 19/19`, `byp = 0`, `cr = 0`).
- **Live `aletheia-fast-mutate --guards require_ok --workers 4 --timeout 180 --max-mutants 0`:** **`78/78` (`100.0%`: `rtx3080_s69_oracle.py 6/6` + `rtx3080_s69_audit.py 72/72`, `survived = 0`, `timed_out = 0`, `truncated = False`, `verdict = PASS`)**.
- **Baseline-Checked Whole-File DFS AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`):** **`254/254` (`100.0%`: `oracle 209/209` [`28` nodes] + `audit 45/45` [`14` nodes], `survived = 0`, `timeout = 0`, `BOOLOP_BASELINE_RC = 0`)**.
- **Dual `audit-check --strict-ancestors --safety-scan --scripts` (`aletheia-fix-lean-gates-v2` & `aletheia-fast-mutate`):** **`2/2 PASS`** (`failures = []`, `safety = 0`, `leaks = 0`, `pyc = 0`, `crlf = 0`, `bare_assert = 0`, `r4 = 2/2`).

---

## 5. Non-Blocking Direct-API Hardening Notes (`[INFO]` Only — `0` Blocking Defects)

1. **`S69-NOTE-01` [INFO — Non-Blocking]:** In `rtx3080_s69_oracle.py:300-311` (`_reject_floats_iter`), `isinstance(node, float)` properly catches `float` and `float` subclasses inside plain `dict`/`list`, while container recursion uses `type(node) is dict` / `type(node) is list` (skipping `tuple` and `dict`/`list` subclasses on direct calls to `oracle.canonical_json_bytes`). All trust paths in `rtx3080_s69_audit.py` invoke `_validate_json_tree_iter` beforehand (rejecting `tuple` and container subclasses fail-closed with `INVALID_VALUE_TYPE`), and `verify_live_receipts` rejects tampered `prereg_obj` via `digests_match = False`. For future tracks, prefer `isinstance(node, dict)` / `isinstance(node, (list, tuple))`.
2. **`S69-NOTE-02` [INFO — Non-Blocking]:** In `rtx3080_s69_oracle.py:372-390` (`_parse_iso_utc_seconds`), slice parsing calls `int(...)` without an ASCII-digit check or `hr >= 0, mi >= 0, se >= 0` lower bounds, so synthetic direct strings like `"2026-11-24T-5:-9:-9Z"` or `"+026-11-24T18:30:24Z"` return an integer instead of `ValueError`. Cannot bypass `verify_live_receipts` or `verify_receipts_directory` because both `s69_preregistration.json` and `mlos_zone_b_receipt.json` outer and inner SHA-256 digests are cryptographically pinned.

---

## 6. Sign-Off Decision

- **Verdict:** **`VERIFIED`** (`0` blocking defects; `2` non-blocking `[INFO]` notes).
- **Clearance:** Source directory `track-s69-sorted-blockh4-and-coupled-routing/` (`10/10` frozen files untouched, `PYC = 0`, `ELF = 0`, `WEIGHTS = 0`) is cleared for verbatim Ready-PR staging into `Moissanite-Labs/siliquant`.
