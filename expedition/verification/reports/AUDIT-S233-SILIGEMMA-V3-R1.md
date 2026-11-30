# External Blinded 2-CLI Adversarial Audit — SiliGemma-3.0 (`Track S233`, Round 1)

- **Target:** `track-s233-siligemma-v3/` + `staging-siligemma-3.0/` (CPU-only, zero GPU, zero PyTorch weight loading)
- **Auditors:** 2 independent blinded external CLIs (read-only on clean snapshot) + router verification
- **Verified Counts:** `CRITICAL = 0`, `HIGH = 0`, `MEDIUM = 1`, `LOW = 7` (1 false positive rejected)
- **Verdict:** **`FAIL_FIX_REQUIRED`** (`0H / 1M / 7L`; `PASS` requires `0H / 0M`)

---

## 1. Independent CPU Pre-Audit Checks (Router)

| Check | Command / Scope | Result |
| :--- | :--- | :--- |
| `aletheia audit-check` | `--safety-scan --include-host-hygiene --strict-ancestors` (`10` files) | `PASS` (`0` leaks, `0` findings) |
| `verify_s233_siligemma_v3.py --check` | `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) | `PASS` (`53/53` R5 probes, `KG-SG3-1/2=false`, `KG-SG3-3/4/5=true`) |
| `test_s233_cpu.py` | `python3 -I -B test_s233_cpu.py` | `OK` (`6/6` tests in `0.191s`) |
| `sha256sum -c SHA256SUMS` | `staging-siligemma-3.0/` (`9` files incl. `3.04 GB` `.slgb` & tokenizer) | `100% OK` (`9/9` files) |

---

## 2. Verified Findings

### CRITICAL (0)
- None.

### HIGH (0)
- None.

### MEDIUM (1)

- **[MEDIUM] `track-s233-siligemma-v3/Makefile:78-81` — Vacuous ASan/UBSan `test-cpu` gate**
  - **Evidence:** Line 79 compiles `printf '#include "siligemma_v3_arena.hpp"\nint main() { return 0; }\n'` with `$(SANFLAGS)` into `$(CPU_TEST)` and executes it on line 80, while line 81 executes `$(BENCH_BIN) --cpu-selftest` **without** `-fsanitize=address,undefined`.
  - **Impact:** Zero runtime code in `siligemma_v3_arena.hpp` or `--cpu-selftest` is exercised under ASan/UBSan, despite `SILIGEMMA_REPO_SYNC_NOTES.md:43` advertising an "ASan/UBSan arena check" CI gate.
  - **Recommended Fix:** Compile and run the actual CPU arena/SECDED/IRIS selftest under `$(SANFLAGS)` (e.g., a dedicated `--cpu-selftest` host TU or `$(BENCH_BIN)` CPU-selftest object compiled with `$(SANFLAGS)`).

### LOW (7)

- **[LOW] `track-s233-siligemma-v3/siligemma_v3_arena.hpp:573,671` — Over-broad `KNOWN_THROTTLE_MASK = 0x7FFULL`**
  - **Evidence:** `KNOWN_THROTTLE_MASK` whitelists bits 9–10 (`0x200`, `0x400`), whereas standard NVML throttle reason bits end at `0x100` (bits 0–8). `unknown_bits = throttle_or_ & ~KNOWN_THROTTLE_MASK` would mask those bits as known.
  - **Impact:** Defense-in-depth telemetry gap only; the reported run recorded `throttle_mask = 4`, so `unknown_bits = 0` is unaffected.

- **[LOW] `track-s233-siligemma-v3/siligemma_v3_bench_sm86.cu:1818,1826` — 128K distinct-logit check captures non-adjacent step and subsets 4096/262144 logits**
  - **Evidence:** Line 1818 (`if (pos_128 == 131070) h_log_prev = h_log;`) executes before `cudaMemcpy` at line 1819, so `h_log_prev` holds `pos=131069` rather than `pos=131070`, and line 1826 diffs only `i < 4096u` of `262,144` logits.
  - **Impact:** All 4 positions (`131068..131071`) are still finite and distinct; weaker check than implied.

- **[LOW] `track-s233-siligemma-v3/siligemma_v3_bench_sm86.cu:178-181` — Unchecked `strtoull` `ERANGE` and potential `uint64_t` wrap in safetensors PLE offset check**
  - **Evidence:** `std::strtoull` does not check `errno == ERANGE`, and `8ULL + hlen + d1 > file_size` can wrap `uint64_t` if `d1` is near `UINT64_MAX` (e.g., `d1 = ULLONG_MAX`, `d0 = ULLONG_MAX - exp_bytes`).
  - **Impact:** Defense-in-depth flaw only; `ple_base_offset = 8ULL + hlen + d0` also wraps large so `pread_exact_fd` fails closed (no OOB read).

- **[LOW] `staging-siligemma-3.0/README.md:92-95,113-115` — Public CUDA-vs-PyTorch parity subsection omits `3bK/3bV`-KV parity degradation**
  - **Evidence:** `README.md:73,84` promotes `3bK/3bV`-KV (`3,322.14 MiB`, `5.22x`) and discloses its `WT2`/`GSM8K` deltas, while `README.md:92-95` reports only `BF16-KV` CUDA-vs-PyTorch parity (`B=1` `0.999427`, `B=16` `0.998625`) and omits `3bK/3bV` parity (`B=1` min cos `0.938155`, `5/6` top-1; `B=16` min cos `0.907610`, `44/48` top-1 in `STAGE1_VERDICT.json:3-12`).
  - **Impact:** Incomplete public parity disclosure for the promoted `3b3b` mode.

- **[LOW] `staging-siligemma-3.0/README.md:27` (and `config.json`, `SHA256SUMS:7`) — Artifact filename `gemma4_e4b_s204_farkas.slgb` embeds `s204`**
  - **Evidence:** The `.slgb` filename contains internal track token `s204`.
  - **Impact:** Mitigated because it is the pinned SHA-256 artifact referenced across `SHA256SUMS`, `config.json`, and `PREREGISTRATION.json`; renaming requires re-pinning.

- **[LOW] `staging-siligemma-3.0/NOTICE_UPSTREAM_LICENSE.txt:9` — `Standard-Stack Release` label points to prior E2B repo**
  - **Evidence:** Line 9 reads `Standard-Stack Release: https://huggingface.co/ahrazzle/SiliGemma-4-E2B-FormA` rather than labeling `ahrazzle/SiliGemma-3.0`.
  - **Impact:** Minor metadata/notice label mismatch.

- **[LOW] `track-s233-siligemma-v3/STAGE1_VERDICT.json:93` — Stale `hygiene_status.files_scanned: 7` vs `10` actual files**
  - **Evidence:** `STAGE1_VERDICT.json:93` records `"files_scanned": 7`, whereas `aletheia audit-check` and `verify_s233_siligemma_v3.py --check` both report `files_scanned: 10`. `--check` does not re-verify `hygiene_status.files_scanned` against the live count.
  - **Impact:** Stale count in saved verdict JSON; all `10` files pass live hygiene checks.

---

## 3. Rejected False Positives (1)

- **Auditor B `[HIGH]` on `staging-siligemma-3.0/SHA256SUMS:4,6-9` (5 missing files in staging snapshot):**
  - **Rejection Evidence:** The 5 files (`chat_template.jinja`, `gemma4_e4b_s204_farkas.slgb`, `generation_config.json`, `tokenizer.json`, `tokenizer_config.json`) were intentionally excluded from the lightweight audit snapshot per audit hygiene rules. Direct `sha256sum -c SHA256SUMS` in the real staging directory returned `9/9 OK`.

---

## 4. Verified Clean Areas

- **CUDA Kernels & Memory Safety:** `pos < 0 || pos >= T_ctx_cap` pre-modulo bounds checks in KV write and attention kernels, `tree_reduce_*` WAR barriers, `SECDED(72,64)` CPU/GPU parity & rollback, `O_NOFOLLOW` + overflow-safe `.slgb v4` loading, `0 B` spill / `<=48` regs SASS gate.
- **Verification Harness:** `--check` re-derives `KG-SG3-1..5` honestly (`KG-SG3-1=false`, `KG-SG3-2=false`), `53/53` R5 must-fail controls verified, `0` unseeded RNG / bare excepts, exact metric parity across `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `staging-siligemma-3.0/README.md`.
