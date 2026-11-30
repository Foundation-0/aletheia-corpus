# R2 Independent Verification Audit: `Track S233` (`SiliGemma-3.0`)

- **Scope:** CPU-only blinded 2-CLI R2 verification audit of `$HOME/Projects/expedition/track-s233-siligemma-v3/` and metadata/text/JSON/receipts of `$HOME/hf-releases/staging-siligemma-3.0/` (zero GPU, zero PyTorch weight loading, zero HF upload).
- **Verdict:** **`FAIL_FIX_REQUIRED`** (`0C / 0H / 0M / 4L` open: `7/8` R1 findings CLOSED, `1/8` R1 finding OPEN (`L7`), plus `3L` newly identified hygiene/defense-in-depth items).

## 1. Independent Router Pre-Checks (CPU-Only)

| Check | Command / Target | Result |
|---|---|---|
| ASan+UBSan CPU selftest | `make test-cpu` in `$HOME/Projects/expedition/track-s233-siligemma-v3` | **PASS** (`CPU_SELFTEST_PASS bf16_128k_mib=4994.31 kv3b3b_128k_mib=3322.14`, `cpu_arena_ref` + `siligemma_v3_bench_sm86 --cpu-selftest`, exit 0) |
| Build clean | `make clean` + ELF scan | **PASS** (`0` ELF binaries remaining) |
| Aletheia hygiene & safety | `aletheia audit-check "$HOME/Projects/expedition/track-s233-siligemma-v3" --safety-scan --include-host-hygiene --strict-ancestors` | **PASS** (`files_scanned: 10`, `leak_count: 0`, `safety_findings_count: 0`, `ancestor_permission_findings_count: 0`, `pinned_mismatch_stale_count: 0`) |
| `3x -I` Python parity | `-I -B`, `-I -O -B`, `-I -B -W error` on `test_s233_cpu.py` & `verify_s233_siligemma_v3.py --check` | **PASS** (`6/6` tests OK; `--check` `PASS`, `53/53` R5 probes, identical hashes across all 3 runs) |
| Staging checksums | `cd "$HOME/hf-releases/staging-siligemma-3.0" && sha256sum -c SHA256SUMS` | **PASS** (`9/9 OK`) |
| HF publish gate (dry-run) | `publish_hf_artifact.sh --type model --repo ahrazzle/SiliGemma-3.0 --dir "$HOME/hf-releases/staging-siligemma-3.0" --dry-run` | **PASS** (`DRY_RUN_COMPLETE=PASS`, all 8 pre-upload gates `PASS`) |

## 2. R1 Closure Matrix (`7/8` CLOSED, `1/8` OPEN)

| R1 ID | Status | Exact Evidence (`file:line`) | Verification Summary |
|---|---|---|---|
| **M1** | **CLOSED** | `Makefile:15,78-82,84-98` | `SANFLAGS` enables `-fsanitize=address,undefined -fno-sanitize-recover=all`; `test-cpu` runs `cpu_arena_ref` (`sg3::run_arena_cpu_selftest()`) under `ASAN_OPTIONS`/`UBSAN_OPTIONS`, asserts `test ! -s cpu_test.stderr`, and runs `siligemma_v3_bench_sm86 --cpu-selftest`; `clean` removes all 15 artifacts. |
| **L1** | **CLOSED** | `siligemma_v3_arena.hpp:576,674,707`; `verify_s233_siligemma_v3.py:1282-1283,1783` | `KNOWN_THROTTLE_MASK=0x1FF`, `unknown_bits = throttle_or_ & ~mask`, `telemetry_complete` requires `unknown_bits==0`; verifier fails closed on `NVML_UNK_NONZERO` with a must-fail probe. |
| **L2** | **CLOSED** | `siligemma_v3_bench_sm86.cu:1751,1763,1768-1769` | `h_log_prev(GEMMA4_VOCAB_SIZE)` allocates all `262,144` floats, snapshots at `pos==131070`, and diffs `i < GEMMA4_VOCAB_SIZE` requiring `diff > 0.0`. |
| **L3** | **CLOSED** | `siligemma_v3_arena.hpp:745-760,781-783,891-905` | `parse_uint64_strict_field` uses digit-only precheck + `strtoull` (`errno==ERANGE`, `endptr`) and overflow-safe `d1-d0` / `file_size` bounds; selftest exercises `ERANGE`, `UINT64_MAX` wrap, and negative offsets. |
| **L4** | **CLOSED** | `staging-siligemma-3.0/README.md:29,84,97-98`; `siligemma_verification_receipt.json:3,11-16`; `SHA256SUMS:6` | Zero `s204`/internal IDs in any staging filename or content; `3b3b` parity table (`0.938155`/`5/6` and `0.907610`/`44/48`) matches receipt and verdict. |
| **L5** | **CLOSED** | `staging-siligemma-3.0/NOTICE_UPSTREAM_LICENSE.txt:1-10` | Lines 1–5 preserve upstream `google/gemma-4-E4B-it` Apache-2.0 attribution; lines 6–10 use public `"Standard-Stack Release"` and HF URLs (stale `"Companion Form A Drop-In Release"` removed). |
| **L6** | **CLOSED** | `STAGE1_VERDICT.json:93`; `verify_s233_siligemma_v3.py:3244`; `test_s233_cpu.py:52-60` | `files_scanned: 10` matches the 10 track files; `run_check` enforces `CHECK_HYGIENE_STALE` via `_strict_json_eq` against live `scan_track_hygiene`. |
| **L7** | **OPEN (LOW)** | `SILIGEMMA_REPO_SYNC_NOTES.md:13` | Public-tracker sync instruction still names `gemma4_e4b_s204_farkas.slgb` instead of the released `gemma4_e4b_farkas_v4.slgb` (`README.md:29`, `siligemma_verification_receipt.json:3`, `SHA256SUMS:6`), leaking the internal `s204` ID if followed. |

## 3. Newly Identified Findings (`0C / 0H / 0M / 3L`)

1. **R2-L1 (LOW)** — `verify_s233_siligemma_v3.py:36` vs `Makefile:6-7`: `BUILD_DIR` is hardcoded to `$HOME/.cache/siligemma_v3_build` while `Makefile` honors `XDG_CACHE_HOME`; when `XDG_CACHE_HOME` is set, `--run-live-gpu`/`--check` can hit `GPU_BUILD_MISSING` after a successful `make all`.
2. **R2-L2 (LOW)** — `verify_s233_siligemma_v3.py:2288-2292`: `if BENCH_BIN.is_file():` silently skips the C++ `--cpu-selftest` when `BENCH_BIN` is absent (e.g., after `make clean`), yet still prints `"cpu_selftest": "PASS"`.
3. **R2-L3 (LOW)** — `verify_s233_siligemma_v3.py:1284`: `throttle_mask` is checked only for `lo=0` without an independent `(throttle_mask & ~0x1FF) == 0` cross-check against `KNOWN_THROTTLE_MASK`.

## 4. False-Positive / Noise Dispositions

- **Auditor A vs Auditor B line-number variance:** Auditor A cited snapshot-relative line numbers from an earlier slice offset on `Makefile`/`siligemma_v3_arena.hpp`; router verified exact line numbers directly in `$HOME/Projects/expedition/track-s233-siligemma-v3/` (matching Auditor B's exact lines).
- **Memory safety / CUDA / barrier checks:** Both independent auditors confirmed zero C++/CUDA UB, overflow, barrier, or staging-leak regressions.
