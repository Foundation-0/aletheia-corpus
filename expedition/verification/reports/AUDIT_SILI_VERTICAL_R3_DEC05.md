# Blinded 2-Arch Non-Claude Delta Audit (`SOP-11` / `SOP-11b`): `Moissanite-Labs/sili-vertical` (`R3` — `[BLINDED PASS]`)

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-sili-vert-r3` (`#6516`) per `SOP-11` / `SOP-11b` / `SOP-14` / `SOP-20` (**`H4` STRICT ZERO CLAUDE**, `0` Gemini external auditors, `$0.00` CPU-only local verification, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/sili_vertical_r3_audit/` deleted + `rmdir`'d post-verdict `SNAP_GONE=1`).
- **Audited Target (R3 Delta vs R2 `4dd53f6a`):**
  - Private GitHub repository **`Moissanite-Labs/sili-vertical`** (`isPrivate: true`, kept **private** pending PI approval to open public; **`[BLINDED PASS]`** comment posted at `https://github.com/Moissanite-Labs/sili-vertical/issues/1#issuecomment-7434902897`).
  - Commit SHA (`main` == `origin/main`): `d092a47bb4f4dd3ab76f980815afc452d8e2fa96` (parent `4dd53f6ac413b2880140d39513e580219767e35a`; `23` tracked files, `15,257` lines; R3 delta `12` files changed, `+1264/-210` lines; hotfix receipt `scratch/SILI_VERTICAL_HOTFIX_R3_RECEIPT.md` `sha256:457bb25ff84cf6604b751f87fe6f1e5683eed6cc7a2edd88c544742cfc15f736`).
- **Final R3 Verdict:** **`PASS`** (**`P0: 0 | P1: 0 | P2: 6`** consolidated — unanimous `0 P0 | 0 P1` panel consensus across `qwen4-max`, `vibe/mistral-large-4-0`, and independent host deterministic verification; **`3/3` R2 blocking `P1`s CLOSED**, **`7/8` R2 `P2`s CLOSED + `1/8` `R2-P2-4` PARTIAL** on unreachable `>= 8.59 GiB` kernel `int32` offset margins, **`0` new P0/P1 regressions**).

---

## 1. External Cross-Family Auditor Panel (`H4` Zero-Claude Enforced)

| Reviewer CLI | Model | Isolation & Flags | Runtime / Calls | Raw Verdict | Cross-Checked Disposition |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `qwen` | `qwen4-max` | `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 900` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s -o stream-json`, blind prompt `0` leaks) | `687.2s`, `rc=0`, `23` turns, `64` tool calls (`51` `read_file`, `11` `grep_search`, `2` `glob`) | **`PASS`** (`0\|0\|6`) | Confirmed **`3/3` R2 `P1`s CLOSED**, `0` GPU deadlocks, `0` lock leaks/inversions across all 13 `g_cuda_err_mu` wrappers, `0` P0/P1 regressions; flagged `6` non-blocking `P2` hardening residuals (all `6` cross-checked directly in live `./r3/` source; none P0/P1). |
| `vibe` | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`, blind prompt `0` leaks) | `59.2s`, `rc=0`, `5` turns, `32` `file_system.read_file` calls (`0` bash/write) | **`PASS`** (`0\|0\|0`) | Independently confirmed **`3/3` R2 `P1`s CLOSED** and **`8/8` R2 `P2`s CLOSED**, zero GPU deadlocks, zero lock-order inversions, zero `join()`-under-lock races, zero fd leaks, and zero ABI mismatches. |
| Council Cross-Check | Host deterministic & targeted source inspection | Locked RO snapshot (`chmod -R a-w audit_ws/`) + isolated RW `work/` copy (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`), hygiene/leak scan, `23/23` `audit-check`, C11 ASan+UBSan, `nvcc` PTXAS + broad `cuobjdump` SASS + empty-`NVCC` negative test, Lean `4.36.0` `lake build` + `VerifyAxioms.lean` + `leanchecker --fresh`, C11 ↔ `ctypes` `6/6` structs & `58/58` arity ABI check, `3x -I` bit-exact (venv + bare Python), CPU microbench, live CPU probes on `R2-P1-1..3`, `R2-P2-5`, `R2-P2-8`, and source verification of `R3-P2-1..6` | Local CPU `$0.00` | **`PASS`** (`0\|0\|6`) | Confirmed 100% of deterministic gates (`PASS`, exact SHA-256 parity with R3 hotfix receipt) and independently confirmed all `3/3` R2 `P1` closures, mutex/warp safety across `quant_kernels.cu`, and non-blocking scope of `R3-P2-1..6`. |

Full verbatim external reviewer critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SILI_VERTICAL_R3_CRITIQUES.md` (`aletheia audit-check PASS`).

---

## 2. Independent Deterministic Verification Matrix (`$0.00` CPU / Offline)

| Subsystem / Target | Check | Result / Digest |
| :--- | :--- | :--- |
| **Repo Hygiene (`r3/`, `23` files)** | `WEIGHTS`, `ELF`, `CRLF`, `PYCACHE`, secrets, host paths, internal IDs, `isPrivate` | **`PASS`** (`FILES=23`, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `CRLF=0`, `isPrivate=true`, `HEAD == origin/main == d092a47b...`) |
| **Safety & Host Hygiene Scan** | `aletheia audit-check <file> --safety-scan --include-host-hygiene` across all `23` files | **`23/23 PASS`** (`0` leaks, `0` safety findings, `0` bare asserts) |
| **C11 ASan + UBSan** | `make test-cpu` (`-std=c11 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all`, `halt_on_error=1`, `detect_leaks=1`) | **`PASS`** (`rc=0`, **`stderr == ""` (`0 B`)**) |
| **CUDA `sm_86` PTXAS & SASS** | `make lib` (`nvcc -O3 -arch=sm_86 -maxrregcount=48 -Xptxas -v`) + `make sass-audit` + broad `cuobjdump --dump-sass build/quant_kernels_cu.o \| grep -E '\b(LDL\|STL)\b'` + `make sass-audit NVCC=""` negative test | **`18/18` kernels PASS:** `11..48` registers (`<= 48`), `0 B` stack frame, `0 B` spill stores/loads, `10,814` SASS lines, **`LDL=0 / STL=0`** (incl. predicated `(@!?U?P...)`), empty-`NVCC` fails closed (`rc=2`) |
| **C11 ↔ `ctypes` ABI Parity** | Compiled C11 `sizeof`/`offsetof` + automated `58/58` bound `argtypes` arity match vs `sili_vertical.h` | **`PASS`** (`6/6` structs exact: `SvSlqwHeader=168@136`, `SvSlqwMmap=192@24`, `SvEndocrineParams=32`, `SvEndocrineState=12`, `SvTelemetryInput=20`, `SvEndocrineStepOut=32`; `58/58` bound function arities match, `0` mismatches) |
| **Lean `4.36.0` Kernel & `leanchecker`** | `lake build` + `lake env lean VerifyAxioms.lean` + `lake env leanchecker --fresh CausalEndocrineGate` + `lake env leanchecker --fresh VerifyAxioms` + `aletheia audit-check --lean --allow-project-import CausalEndocrineGate` | **`PASS`** (`7` jobs, **`17/17 []` literal axioms**, `leanchecker --fresh PASS` on both modules, `0` findings) |
| **Python `3x -I` Bit-Exact (PyTorch venv, CPU)** | `$HOME/.venvs/aletheia-gpu/bin/python3` (`-I -B`, `-I -O -B`, `-I -B -W error`) `tests/test_sili_vertical.py` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) | **`3/3 PASS` bit-exact** (`stdout sha256: 8bb0e1c102be05e28ae1ec0749b5e8ff92e3ff0eca70fda9964bd0fb531275d4`, `payload sha256: 247b4592a92c477010da570b74da84bfc34aaed20c5e49436b58d3eaa0188bed`, `stderr == ""`, **`40` R5 controls** [`31` core + `9` manifest/E2E], `cpu_max_abs_err=8.965e-05`, `lora_e2e_max_abs_err=7.582e-05`) — **exact match to R3 receipt** |
| **Python `3x -I` Bit-Exact (bare `/usr/bin/python3`)** | `/usr/bin/python3` (`-I -B`, `-I -O -B`, `-I -B -W error`) `tests/test_sili_vertical.py` | **`3/3 PASS` bit-exact** (`stdout sha256: ad44834fe30515529caf4bd898914eb98a493271477ebf50100a77cb4a5ed0e5`, `payload sha256: 1fdea9705ed299c3bb2cf5eca732ee5a1bf4cb6f16963de8f11f23971f67fc1a`, `stderr == ""`, `31/31` core R5 controls, `e2e={"skipped": "torch_not_installed"}`) — **exact match to R3 receipt** |
| **CPU 3-Pass Microbench** | `/usr/bin/python3 -I -B bench/bench_cold_warm_laptop.py --mode cpu` | **`PASS`** (`rc=0`, `stderr == ""`, `d4=4.00e-06`, `e8=1.37e-05`, `ple=2.70e-05`, `q5=3.67e-08`, `lm_head=4.14e-06`) |
| **Independent Live CPU Adversarial Probes** | `R2-P1-1` `sv_validate_fp8_scales_cpu` (`7/7` cases), `R2-P1-2` NVFP4 `NaN`/`+Inf`/`-Inf`/`bool` + finite tie parity (`6/6`), `R2-P1-3` streaming SHA-256 tamper/symlink/dir/bad-prefix (`7/7`), `R2-P2-5` `detreduce_sum_i64` exact `int64` boundary & `bool` (`7/7`), `R2-P2-8` stale-name grep | **ALL `PASS`:** FP8 `0x7F`/`0xFF` -> `-17`, `stride=0` -> `-1`, overflow -> `-5`; NVFP4 `NaN`/`±Inf` -> `NVFP4_NAN_INPUT` / `NVFP4_PACK_ERR_-18`, finite tie `0 B` diff; 1-byte tampered archive with matching `SHA256SUMS` -> `ARCHIVE_SHA_MISMATCH`, symlinked archive/`SHA256SUMS` -> `SAFE_OPEN_ERR`, bad prefix -> `BAD_SHA_PREFIX`; `detreduce_sum_i64` exact `[-(1<<63), (1<<63)-1]` + `[1<<62]*3` -> `DETRED_INT64_OVERFLOW`; `0` stale `hard_thermal_abort` names repo-wide. |

*Scope note (Law-4):* Local verification was strictly `$0.00` CPU-only (`CUDA_VISIBLE_DEVICES=""`); live `sm_86` kernel execution from the R3 hotfix receipt (`sha256:457bb25f...`, `10.54s`, `19/19` `-17`, `4/4` `-18`, `3/3` `-5`, `0 B` post-teardown VRAM) and the `14.67 GiB` archive run were not re-executed on GPU during this CPU-only audit, while all 18 `sm_86` kernels were re-compiled via `nvcc` and SASS-audited via `cuobjdump`, and every device trap, warp-convergence path, and `g_cuda_err_mu` wrapper was audited directly in source.

---

## 3. Round-2 Remediation Closure Matrix (`3` `P1`s + `8` `P2`s)

| R2 ID | Status | Verification Evidence (Direct Source + Deterministic Checks) |
| :--- | :--- | :--- |
| **`R2-P1-1`** (`SV_ERR_NAN_SCALE -17` CUDA + `_load_weights`) | **CLOSED** | `csrc/quant_kernels.c:983-996` (`sv_validate_fp8_scales_cpu`), `native_bridge.py:364,904-925`, `slqw4_native_runtime.py:409-429,633-645,691-701` (validates every D4/E8/MXFP8 tensor + every VRAM hot expert pre-upload; exception-safe `self.close()` on failed `__init__`; mmap-resident embed/PLE/cold-MoE validated at use-time on CPU). Device flag `quant_kernels.cu:40` trapped in all `8` CUDA D4/E8/NVFP4 kernels + MXFP8 (`cu:275,381,526,561,1296,1350,1482,1712,1771,1953,1985`) with **zero** early returns before `__syncthreads()` or warp shuffles; unified `g_cuda_err_mu` zero/readback/sync/unlock across all `12` wrappers (`cu:606-2679`). |
| **`R2-P1-2`** (`SV_ERR_NAN_INPUT -18` NVFP4 pack parity) | **CLOSED** | `sili_vertical.h:48` (`-18`), `codecs_ref.py:430-437` (`NVFP4_NAN_INPUT`, incl. `bool`), `quant_kernels.c:555-569` (`isfinite` full-array scan -> `-18`), `quant_kernels.cu:1817-1834` (warp-uniform `warp_blk0` exit + half-warp `__ballot_sync(half_mask, active && !isfinite(val))` -> `g_dev_err_flag=1`, `sc_u8[blk]=255U`, half-warp return with zero post-return full-warp sync) + `sv_cuda_nvfp4_pack_devptr` (`cu:2591-2620`). Live CPU probes confirmed `5/5` non-finite + `bool` + finite-tie bit-exact parity. |
| **`R2-P1-3`** (`bench_e2e_slqw4_3pass.py` streaming `sha256`) | **CLOSED** | `bench/bench_e2e_slqw4_3pass.py:67-151,254-264`: single-open `O_DIRECTORY\|O_NOFOLLOW` ancestor walk, `O_RDONLY\|O_NOFOLLOW\|O_NONBLOCK\|O_CLOEXEC` leaf, pre/post `fstat` `S_ISREG` + `st1.st_size == total`, `4 MiB` streaming `hashlib.sha256` executed before `NativeEngine()`/`Slqw4NativeRuntime`, `1..64` hex prefix validation (`BAD_SHA_PREFIX`), `SHA256SUMS` cross-check via `_read_regular_nofollow_bytes` (`ARCHIVE_SHA_MISMATCH` on disagreement), `computed_file_sha256` stamped in report. Live probes confirmed `7/7` tamper/symlink/dir/prefix cases. |
| **`R2-P2-1`** (`start_sampling` lock race) | **CLOSED** | `center2_runtime.py:232-254,256-266,311-330`: `threading.Thread` creation and `.start()` inside `with self._lock:`; `stop_sampling()` and `close()` snapshot `th` under lock and call `th.join(timeout=2.0)` **outside** `self._lock` (deadlock-free). |
| **`R2-P2-2`** (stale `_last_sample`) | **CLOSED** | `center2_runtime.py:242,254,325`: clears `self._last_sample = None` inside `start_sampling()` and `close()`, and invokes immediate `self.sample_once()` post-start. |
| **`R2-P2-3`** (`Makefile` `sass-audit` hardening) | **CLOSED** | `Makefile:46-61`: empty `NVCC` fails closed (`exit 1`, live-verified `rc=2`); regex `(@!?U?P([0-9]+\|T)[[:space:]]+)?(LDL\|STL)([^[:alnum:]_]\|$$)` catches predicated spills. |
| **`R2-P2-4`** (`B <= 65535` & `M <= INT_MAX/32-3`) | **PARTIAL** | Wrapper guards `sv_fits_grid_y` and `sv_fits_warp_rows` (`cu:13-30`) present across all batched/warp-row wrappers (`tests:1082-1100`); minor unreachable `>= 8.59 GiB` kernel-side `int32` offset margins remain (`R3-P2-1..3`, non-blocking). |
| **`R2-P2-5`** (`detreduce_sum_i64` contract & bounds) | **CLOSED** | `sili_vertical.h:188-190`, `quant_kernels.c:952-964` (documented `uint64_t` mod-$2^{64}$ contract), `native_bridge.py:683-706` (exact `[-(1<<63), (1<<63)-1]` sum check -> `DETRED_INT64_OVERFLOW`, `bool` rejected via `require_exact_int`), `README.md:41`. Live-verified `7/7` cases. |
| **`R2-P2-6`** (isolated `import torch` in tests) | **CLOSED** | `tests/test_sili_vertical.py:1521-1534`: `import torch` isolated in its own `try`/`except ImportError`; missing `safetensors` propagates honestly instead of being mislabeled `torch_not_installed`. |
| **`R2-P2-7`** (lock hierarchy & C11 row dequant overflow) | **CLOSED** | `quant_kernels.cu:42,178-190`: consistent `g_cuda_err_mu -> g_cuda_init_mu` hierarchy across `sv_cuda_reset()` and all 13 `g_cuda_err_mu` holders (0 inversions, 0 leaked locks); `quant_kernels.c:1117-1121,1145-1149`: overflow-safe `n_rows * (cols / 32U)` and `n_rows * (cols / 64U)`. |
| **`R2-P2-8`** (`hard_thermal_prefetch_abort` + opt-in halt) | **CLOSED** | `center2_runtime.py:661,664,698,737`, `slqw4_native_runtime.py:1889,1902-1906,1944-1961,2009-2010`, `README.md:40`: cleanly renamed (`0` stale occurrences repo-wide) + strict-`bool` opt-in `halt_on_hard_thermal_abort: bool = False` honoring token-0 post-prefill and per-step decode halts (`tests:1228-1253`). |

---

## 4. Consolidated Findings (`P0: 0 | P1: 0 | P2: 6`)

### `P0` — Critical
- None.

### `P1` — Blocking
- None.

### `P2` — Non-Blocking Hardening & Polish (Post-Pass Backlog)

1. **`R3-P2-1` (`csrc/quant_kernels.cu:200-201`, `qwen4-max` + Verified):** `k_fwht64` computes `wid * 64` in signed `int` while `sv_fits_warp_rows(n_blocks)` permits `n_blocks <= 67,108,860`; `n_blocks >= 33,554,433` overflows `int32` (`>= 17.18 GiB` combined I/O buffers; unreachable on 8 GiB `sm_86`, reachable only via raw ABI on `>= 24 GiB` GPUs). *Fix:* cast `(size_t)wid * 64U`.
2. **`R3-P2-2` (`csrc/quant_kernels.cu:232, 235, 245`, `qwen4-max` + Verified):** `k_gl128` computes `h * (128 * 128)` and `h * 128` in signed `int` while `sv_fits_i32(n_heads)` permits `n_heads > 131,072` (`>= 8.59 GiB` matrix buffer; real PLE uses `16` heads, unreachable on 8 GiB laptop). *Fix:* cast `(size_t)h * 16384U` / `(size_t)h * 128U` or tighten wrapper bound.
3. **`R3-P2-3` (`csrc/quant_kernels.cu:372, 375, 1341, 1344, 1458`, `qwen4-max` + Verified):** E8 (`sb += 32`) and MXFP8 (`g += 32`) stride loops retain a 31-element `int32` terminating-increment margin near `INT_MAX` (`>= 68 GiB` / `>= 274 GiB` buffers; unreachable on any `sm_86` GPU). *Fix:* tighten bounds by `- 31` or use `size_t` loop indices.
4. **`R3-P2-4` (`src/sili_vertical/codecs_ref.py:430-431`, `qwen4-max` + Verified):** `nvfp4_pack_py([], 16)` accepts empty input (`n_vecs == 0`, returning `(b"", b"")`) whereas C11 and CUDA reject with `SV_ERR_INVALID_ARG` (pre-existing empty-input edge; `NaN`/`±Inf` parity is unaffected). *Fix:* add `len(vec) > 0` to the `NVFP4_DIM` check.
5. **`R3-P2-5` (`bench/bench_e2e_slqw4_3pass.py:257-299`, `qwen4-max` + Verified):** Residual two-open window between `verify_archive_sha256_prefix(archive_path, ...)` and `Slqw4NativeRuntime(archive_path)` (`sv_slqw_open`); pre-hash tamper and symlink swaps fail closed, and header/manifest CRC32 + load-time scale validation still guard the loaded mmap. *Fix (optional hardening):* compare `os.fstat(rt.mm.fd)` `(st_dev, st_ino)` against the hasher's leaf fd.
6. **`R3-P2-6` (`tests/test_sili_vertical.py:1521-1534`, `qwen4-max` + Verified — optional UX nit):** `R2-P2-6` intentionally isolated `import torch` so missing `safetensors` propagates loudly rather than being misreported as `torch_not_installed` (`README.md:50` lists both as e2e prerequisites); optionally probing `safetensors` separately for a structured skip is a pure UX polish item.

---

## 5. Governance & Publication Disposition

- **Verdict:** **`PASS` (`P0: 0 | P1: 0 | P2: 6`)** — `[BLINDED PASS]` posted at **`https://github.com/Moissanite-Labs/sili-vertical/issues/1#issuecomment-7434902897`**.
- **Privacy Gate Preserved:** **`Moissanite-Labs/sili-vertical`** remains **`isPrivate: true`** until PI explicitly approves making the repository public.
