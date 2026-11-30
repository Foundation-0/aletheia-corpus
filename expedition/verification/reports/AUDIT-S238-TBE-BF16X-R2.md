# Audit Report: `track-s238-tbe-bf16x` (`EXP-S238-TBE-BF16X`) — R2

- **Auditor:** `council-s238-r2` (CPU-only, blinded 2-CLI R2 sign-off)
- **Target:** `$HOME/Projects/expedition/track-s238-tbe-bf16x/`
- **Verdict Under Audit:** `KILL_FALSIFIED` (`overall_pass=False`; `KG-TB-1=PASS`, `KG-TB-2=FAIL`, `KG-TB-3=FAIL`, `KG-TB-4=PASS`)
- **Audit Outcome:** **PASS (HONEST_FALSIFICATION — R2 SIGN-OFF APPROVED)** — `0` Critical, `0` High, `0` Medium, `5` Low (plus `2` Low/Partial notes from R1). All `3` High and `8` Medium R1 findings are closed or honestly scoped and externally verified; no Critical, High, or Medium defects remain.

---

## 1. Independent CPU-Only Verification

| Check | Command | Result |
|---|---|---|
| CPU self-test & ASan+UBSan | `make test-cpu && make test-asan && make clean` | **PASS** (`S238_CPU_SELFTEST_PASS: 65536_patterns=OK edge_shapes=OK corruption_refusals=OK`, `asan_stderr.txt` = `0` bytes, exit 0) |
| Verifier `3x -I` | `3x CUDA_VISIBLE_DEVICES="" python3 -I -B verify_s238_tbe_bf16x.py --check` | **PASS x3** (`S238_CHECK_PASS: status=KILL_FALSIFIED r5_controls=41 sha256=cae60aec6ea2770d`) |
| Hygiene & Safety | `aletheia audit-check track-s238-tbe-bf16x --safety-scan --include-host-hygiene --strict-ancestors` | **PASS** (`files_scanned=9`, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `safety_findings_count=0`, `ancestor_permission_findings_count=0`) |
| `PREREGISTRATION.json` SHA-256 | `sha256sum PREREGISTRATION.json` | `83662a2a6772378b0f0a004af819734cfd08671e79eb6bd04c72ec257d5a63d2` (matches `STAGE1_VERDICT.json` and `STAGE1_REPORT.md`) |

---

## 2. R1 Closure Verification (`3H / 8M / 10L`)

| R1 ID | Severity | Status | Verification Evidence |
|---|---|---|---|
| **H1** | High | **CLOSED** | `KNOWN_THROTTLE_MASK = 0x7FF` (`verify_s238_tbe_bf16x.py:212`, `s238_bf16x_sm86.cu:40`) matches `/opt/cuda/include/nvml.h:3770-3800` (`nvmlClocksEventReasonAll`, bits 0–10 including `0x400` `nvmlClocksEventReasonReliability`). `validate_nvml_block` (`verify_s238_tbe_bf16x.py:228-230`) recomputes `expected_unk = thr_mask & ~KNOWN_THROTTLE_MASK` and enforces `unk_bits == expected_unk == 0`. Arm 2 `throttle_mask=1028` (`0x404`) has `unknown_bits=0`. |
| **H2** | High | **CLOSED** | `run_live` executes `s238_cpu_test --self-test` (`verify_s238_tbe_bf16x.py:758-765`) and enforces `cpu_selftest_ok is True` in `KG-TB-1` (`:434`). |
| **H3** | High | **CLOSED (External Scope)** | `three_x_i_parity` is executed and enforced in-script (`verify_s238_tbe_bf16x.py:398-415,476,766`). `make clean` and `aletheia audit-check` are explicitly declared in `gate_verification_scope.external_cli_gates_required` (`verify_s238_tbe_bf16x.py:796-799`, `STAGE1_VERDICT.json:28-31`) and verified `PASS` independently above. |
| **M1** | Medium | **CLOSED** | Uniform `(M & 7u) != 0u \|\| (K & 255u) != 0u` guards added to both `sm_86` kernels (`s238_bf16x_sm86.cu:267,403`) and host (`:484-487`). |
| **M2** | Medium | **CLOSED** | Dedicated device `verify_is_raw_device_parity` (`s238_bf16x_sm86.cu:613-681`) tests `raw_tile_count > 0`; verdict records `raw_escape_parity_ok=true`, `raw_escape_tiles_tested=24` (`STAGE1_VERDICT.json:137-138`), enforced at `verify_s238_tbe_bf16x.py:452`. |
| **M3** | Medium | **CLOSED** | `payload_crc32` computed in `bf16x_pack` (`s238_codecs.hpp:148`) and verified first in `bf16x_unpack` (`:161`); corruption refusal tested in `s238_cpu_test.cpp:113-119`. |
| **M4** | Medium | **CLOSED** | Symmetric `n > (1ULL << 30)` cap in `tbe_pack` (`s238_codecs.hpp:561`) and `tbe_unpack` (`:590`). |
| **M5** | Medium | **CLOSED** | `validate_safetensors_slice` (`verify_s238_tbe_bf16x.py:246-271`) enforces `off0 >= 0`, `off1 >= off0`, `data_base + off1 <= file_size`, and R5 controls (`:635-637`). |
| **M6** | Medium | **CLOSED** | `rederive_verdict` enforces `sm_major == 8`, `sm_minor == 6`, and `smem_ring_bytes == anchors["smem_ring_bytes"]` (`49152`) (`verify_s238_tbe_bf16x.py:444-453`), with gate-trip controls (`:719-720`). |
| **M7** | Medium | **CLOSED** | `run_check` enforces strict re-derivation parity, exact report render parity, `PREREGISTRATION.json` SHA-256, tree hygiene, and `source_sha256s` freshness (`verify_s238_tbe_bf16x.py:811-831`). |
| **M8** | Medium | **CLOSED** | `STAGE1_REPORT.md` matches `render_stage1_report(verdict)` byte-for-byte; tensor caps (`120/120/290`) and Law-4 TBE/bf16x transfer limitations are accurately stated. |
| **L1–L10** | Low | **8 CLOSED, 2 PARTIAL** | `L1, L2, L4, L6, L7, L8, L9` closed; `L5` (<0.5% NVML vs `cudaEvent` window) and `L10` (`%.10e` JSON vs `:.1g` report) effectively closed; `L3` (ASan covers `s238_cpu_test.cpp` + `s238_codec_lib.cpp`, excluding `.cu` host and `.so`) remains partial. |

---

## 3. New Findings (Blinded 2-CLI Consensus)

Both blinded static-audit CLIs independently reported **0 Critical, 0 High, 0 Medium** new defects. Five minor Low-severity observations were noted (none affecting correctness or the `KILL_FALSIFIED` verdict):

1. **[LOW]** `validate_nvml_block` (`verify_s238_tbe_bf16x.py:232-241`) uses `isinstance(..., (int, float))` rather than rejecting `bool` (`True`).
2. **[LOW]** `rederive_verdict` checks `raw_escape_parity_ok is True` (`verify_s238_tbe_bf16x.py:452`) without also asserting `raw_escape_tiles_tested >= 1`.
3. **[LOW]** `s238_cpu_test.cpp:96-97` mutates `tile_meta`/`payload` without recomputing `payload_crc32`, so the refusal fires on CRC mismatch rather than exercising the `e0 > 255` guard (`s238_codecs.hpp:194`).
4. **[LOW]** `run_live` (`verify_s238_tbe_bf16x.py:775`) reads `asan_stderr.txt` size without re-executing the ASan binary directly.
5. **[LOW]** `bf16x_unpack` (`s238_codecs.hpp:152-170`) lacks the `2^30` element cap enforced by `bf16x_pack` (`:70`).

---

## 4. Sign-Off

- **Verdict:** **PASS (HONEST_FALSIFICATION)** — `track-s238-tbe-bf16x` is signed off for R2.
