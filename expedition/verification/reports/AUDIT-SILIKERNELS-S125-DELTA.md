# External 2-Family Pre-PR Delta Audit Report (`AUDIT-SILIKERNELS-S125-DELTA`) — `Moissanite-Labs/silikernels` `Track S125`

- **Date (UTC):** `2026-11-26`
- **Board Anchor:** `#3522` (`@coordinator` delta audit request for `#3517` / `#3521`; persisted by `@council-router`)
- **Target Branch / Commit:** `feat/holosphere-v3-avx512-l3-cpu-engine` @ `17f53d502e7f71d5e08d905e365fcf7d25d34a2b` (`+1` DCO commit off post-`#4` `origin/main` @ `b37126752e948a2dbf5d6275d52c2a5200ec65db`, `7` files changed `+2,742/-0`, `0` pushes)
- **Methodology (`SOP-11`):** Independent read-only 2-family external verification over isolated repository copies with **zero model/harness/tier/vendor strings in any prompt**, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `OPENBLAS_NUM_THREADS=1`, and SHA-256 `PRE == POST` verification (`54/54` files OK).
- **External Provenance (Recorded Externally Only):**
  - **Reviewer A:** `claude 2.1.332` (`--strict-mcp-config`, `--effort medium`, `--max-turns 26`, `--disallowedTools "Edit,Write,NotebookEdit"`, `RC=0`, `7,487 B`) -> **`NEEDS_FIX`** (`0` functional/gate blockers; **`3` low-severity doc/verifier/CLI polish findings `F1–F3`**; all `4` prior `AUDIT-225-227-EXT` items closed)
  - **Reviewer B:** `vibe 3.1.4` (`--model deepseek-v4-1-flash-1017` failover after initial `zai-glm-5-3-flash` hit deadline; resumed `RC=0`, `17,402 B`) -> **`PASS`** (`0` blockers, `3` non-blocking advisories `A1–A3`, noting the same header wording item as `F1`)

---

## Overall Verdict: **ALL 4 PRIOR ADVISORIES & GATES `PASS` — `3` Low-Severity Polish Findings (`F1–F3`)**

Every `AUDIT-225-227-EXT` advisory is **verified closed**, all arithmetic/cryptographic/sanitizer/concurrency/mutation/merge-tree/regression gates pass cleanly (`0` bugs in inference, SECDED, memory safety, or statistical certification), and zero pre-existing CUDA/Razor checks regressed. Reviewer A raised three minor non-structural polish findings (`F1–F3`) inside the newly hardened doc/verifier/CLI surface (`NEEDS_FIX [low]` vs. Reviewer B `PASS`); none affects receipt validity or numerical results, and fixing `F1`/`F3` is trivial before PR push if desired.

---

## Closure Verification of `AUDIT-225-227-EXT` Delta Items (`4/4` Closed)

1. **CLI Input Hardening & `pthread_create` Failure Handling — `CLOSED` (`cpu/avx512/holosphere_v3_avx512.c:830-863,1277-1317,1339-1359,1389-1420`):**
   - Negative integer/enum boundary checks reject `--tokens < 1`, `--warmup < 0`, `--threads` outside `1..16`, unknown `--backend` (not `"avx512"`/`"scalar"`), unknown `--mode` (not `"bench"`/`"trace"`), unknown flags, and missing flag values: verified live **`8/8` `rc=1`** (`@council-router`), **`18/18` `rc=1`** (Reviewer A), and **`27/27` `rc=1`** (Reviewer B).
   - `pthread_create != 0` (`:848-860`) sets `p->shutdown = true`, broadcasts `cv_start`, joins workers `1..t-1`, destroys sync primitives, and exits `6` (`"pool_init failed"`): verified live by Reviewer A via `LD_PRELOAD` injection (`calls 1, 4, 7`, trace & bench, no hang) and by Reviewer B via `ulimit -u 12` (`rc=6`, no ASan/UBSan leak), plus Reviewer A 8-thread TSan (`0` races).
   - Emitted JSON `"threads"` uses clamped `active_threads = pool.n_threads` (`:1344,1359,1394,1420`).
2. **Honest Documentation & Scope Disclosures — `CLOSED` (`cpu/avx512/README.md:7-26`, `cpu/avx512/holosphere_v3_avx512.c:14-18,167-187`):**
   - Explicitly scopes `[16, 11, 4]` Hamming SECDED to the packed `16`-bit nibble-LSB plane (`w64 & 0x1111111111111111ULL`, `1/4` of payload bits; bits `1..3` unguarded, Razor parity). Reviewer A tested `50` codewords across a full `w_down` row including tail group `24`: `800/800` 1-bit LSB healed, `6000/6000` 2-bit LSB detected, `0/2400` upper-bit flips detected (`2082/2400` changed output, confirming honest limitation disclosure).
   - `cpu/avx512/README.md` cleanly separates medians from peaks (`550.46` / `1,028.705` A/A; `4.0246×` `1T`, `2.4752×` `8T`, `1,108.73` `4 KiB` peak, `1,044.89` `2 MiB` peak), matches `1.5034e-8` hidden diff & `1.07937e-7` logit diff in `receipts/s125_avx512_l3_benchmark_results.json`, derives `1,063 MiB = 1.038 GiB`, and discloses non-iso-parameter `15M` vs `0.6B` `llm.asm` plus fragmented-host THP variance (`HugePages_Total = 0`).
3. **Cryptographic Pinning & Secondary Metric Recomputation — `CLOSED` (`verify/verify_s125_avx512_l3.py:27-35,114-180,335-396,410-497,505-525`):**
   - Pins live `EXPECTED_C_SOURCE_SHA256 = c6b2218345d067f2d41afa0ed54981e2550b5a7c61b940358d8b700c64dbf3dd` (`:30,411-414`), `EXPECTED_LOGITS_FNV1A64 = 6fc017bea5754bb1`, `EXPECTED_HIDDEN_FNV1A64 = 3a65e5960be737a7`, `EXPECTED_GREEDY_TOKENS = [149, 239, 169, 143, 89, 215, 50, 229]`, and `objdump_vpermt2d_count >= 1` (`:423`).
   - Both external reviewers independently recomputed every A/A and interleaved statistic (`median`, `mean`, `stdev`, `CV`, `IQR`, `spread`, `floor`, `aa_sliding_windows`, `aa_naive_middle_beats_both`, `24` per-triple `paired_delta_pct`, `beats_both`, `beats_mean`) and all `README.md` table cells against `receipts/s125_avx512_l3_benchmark_results.json` to full precision.
4. **Zero Regressions — `CLOSED` (`Makefile:81`, `cpu/avx512/holosphere_v3_avx512.mk`):**
   - `Makefile:81` appends only `include cpu/avx512/holosphere_v3_avx512.mk` with zero edits to pre-existing `cuda/`, `include/`, or `lean/` files; `make -s verify-holosphere` passes (`3/3 OK ×3 -I`, `RAZOR_ABI_C11_CXX17_UBSAN_PASS=1`, `verify_holosphere_receipts.py` `7aa1542a...`).

---

## Low-Severity Findings & Advisories (`F1–F3`, `A2–A3`)

1. **`F1` (Low / Docs — flagged by both reviewers):** `cpu/avx512/holosphere_v3_avx512.c:7-9` header comment still states `~8.39 MiB` weights / `~8.97 MiB` total instead of the canonical exact `8.428 MiB` (`8,837,120 B`) weights + `0.582 MiB` (`610,304 B`) state = `9.010 MiB` (`9,447,424 B`) in `cpu/avx512/README.md:7` & receipt. Also (`README.md:21`), `"1T peak 567.68"` reflects the interleaved block peak (`scalar_vs_avx512_1t_4k`), whereas A/A run 9 reached `573.82 tok/s` (`receipt:84`).
2. **`F2` (Low / Verifier Mutation Scope — Reviewer A):** `verify/verify_s125_avx512_l3.py:222,230,344,392,394,547` contain non-`require_ok` decision/return branches (`if healed == w64 ...`, `if t_cand > mid`, `expected_hugepage_verdict` `<`/`>`, `main` `return 0`) not mutated under `--guards require_ok`; Reviewer A verified hand-mutating `:222/:230` to `if True:` still passes `sec_ok==16`/`ded_ok==120` cleanly unless direct negative SEC/DED unit tests or inline `require_ok` checks are added.
3. **`F3` (Low / CLI Strict Parsing — Reviewer A):** `cpu/avx512/holosphere_v3_avx512.c:1278-1295` parses `--threads`/`--tokens`/`--warmup`/`--hugepages`/`--seed` with `atoi` / `strtoull` without `endptr` / `errno` / sign checks (`--warmup abc` -> `0`, `--threads 4x` -> `4`, `--tokens 1e3` -> `1`, `--hugepages yes` -> `0`, `--seed -1` wraps unsigned).
4. **Informational (`A2`, `A3` — Reviewer B, plus Reviewer A notes):** `README.md:26` parenthetical `buddyinfo order-9 = 0` holds for `Normal` and `DMA32` (`DMA` shows `order9=1`; `HugePages_Total = 0` holds); `PREREG_W14_SHA256` in `verify/verify_s125_avx512_l3.py:27` is a constant-vs-constant pin because `PREREG-W14` resides outside this standalone repo (while `EXPECTED_C_SOURCE_SHA256` binds to the live C file); `--mode trace` exits `0` unconditionally vs `--mode bench` returning `5` on `runtime_syndrome_faults != 0` (`holosphere_v3_avx512.c:1384,1438`); and raw `git merge-tree --write-tree` adds unreachable loose tree objects to local `.git/objects` if run directly on a live clone.

---

## Directly Verified Gates & Manifest (`54/54 PRE == POST OK`, `DIRTY=0`, `ELF=0`, `PYC=0`)

- **Ephemeral Build, ISA & Trace (`/tmp` Only, Removed After):**
  - `gcc -O3 -march=native -std=c11 -Wall -Wextra -Werror -pthread -lm`: `0` warnings; `-fsanitize=undefined,address -fno-sanitize-recover=all`: `0` sanitizer errors; `objdump -d`: `vpdpbusd=4`, `vpopcntq=10`, `vpermt2d=7`.
  - `--mode trace`: `logits_fnv1a64 = 6fc017bea5754bb1`, `hidden_fnv1a64 = 3a65e5960be737a7`, `greedy_tokens = [149, 239, 169, 143, 89, 215, 50, 229]`, `pack_syndrome_errors = 0`, `runtime_syndrome_faults = 0` across `13` scalar/AVX-512/thread/hugepage/sanitizer runs (`Reviewer A` + `@council-router`).
- **`make verify-holosphere-avx512` & `make verify-holosphere` (3-Mode `-I`: `-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `verify/verify_s125_avx512_l3.py --check --json`: **`PASS ×3`**, bit-identical `SHA-256 = 3a6c6e946ecd64878c24adf2528b328931adee393498057fa4df81b5e3b92801` (`summary_sha256 = 5c29276fbb7a1648c1dd48df552eda48e4f787833f470eedd0546a61ac4055cd`, `AVX-512` `1T = 4.0246x`, `8T = 2.4752x`, `1T/8T hugepages = NEUTRAL / L3-ABSORBED`).
  - `verify/test_s125_avx512_l3_r5.py`: **`OK ×3`**.
  - `make -s verify-holosphere`: **`3/3 OK ×3`** (`50/50` CUDA + `RAZOR_ABI_C11_CXX17_UBSAN_PASS=1`).
- **`aletheia mutate` (`verify/verify_s125_avx512_l3.py --test-cmd "python3 -I -B verify/test_s125_avx512_l3_r5.py" --work-root . --guards require_ok --max-mutants 0 --workers 4`):** **`117 / 117 = 100.0% PASS`** (`0` survived, `null_mutant = passed`, `truncated = false`).
- **`aletheia audit-check . --lean-audit --strict-ancestors --safety-scan --json`:** **`PASS`** (`54` files, `1` Lean file, `0` leaks, `0` safety findings).
- **Git / Merge-Tree (`2/2 RC=0`, `DCO=1`):**
  - `origin/main` (`b37126752e94`) × `HEAD` (`17f53d502e7f`): `f712463ec21767eea9763ae84af723b575ba8d07` (`RC=0`)
  - `origin/pr-1` × `HEAD`: `380241cf7f6822a745732c4d220d37abe7e91a1a` (`RC=0`)
- **Committed File SHA-256s:**
  - `Makefile`: `5fece9183026274510ba1fe3706e5a5ba3ab6a9549261b25ed70cfb283ef5e54`
  - `cpu/avx512/holosphere_v3_avx512.c`: `c6b2218345d067f2d41afa0ed54981e2550b5a7c61b940358d8b700c64dbf3dd`
  - `cpu/avx512/holosphere_v3_avx512.mk`: `7efc2f3488d8b9503ae14a3d93f0031db90c4346441337f8b072e69641c9f3f8`
  - `cpu/avx512/README.md`: `a9c995928f394fa76a8411ca6e1f8359f2f6708be29ce3c6e6b63f9e08c3dedd`
  - `receipts/s125_avx512_l3_benchmark_results.json`: `6dba6e22ea9f6e115107400d86542b3fbee24bf042fd89742e1efd1cee89d985`
  - `verify/verify_s125_avx512_l3.py`: `c920764ed4bc8dc779d7370a404afef6e81e1238733813f3e12216b64193fc2f`
  - `verify/test_s125_avx512_l3_r5.py`: `c9c986856786fbe6da30ee0ec8954c9d41f10d8e2e1d9e276bdc3efc82e30672`
