# External Pre-PR Delta Audit — `Moissanite-Labs/silikernels` PR `#4` (`feat/holosphere-s116-s117-v3-frontier-sm86 @ 8f260a1c`)

- **Audit Scope & Role:** SOP-11 read-only external delta verification following [`AUDIT-SILIKERNELS-PR4-EXT.md`](AUDIT-SILIKERNELS-PR4-EXT.md) (`3d95055e` -> `8f260a1c`, `B1`–`B2` + `N1`–`N2`).
- **Repository & Commit:** `Moissanite-Labs/silikernels` (`isPrivate: false`, no push performed)
  - Branch / Commit: `feat/holosphere-s116-s117-v3-frontier-sm86 @ 8f260a1c2c3b9e83bd766aef5fa58be31cd023d5` (fast-forward `+1` DCO commit off `origin/main @ d4a61afe`)
  - Merge-tree & Cleanliness: `git merge-tree --write-tree origin/main HEAD -> RC=0` (`3ffa9555...`), `git merge-tree --write-tree origin/pr-1 HEAD -> RC=0` (`fc481695...`), DCO `Signed-off-by` matches commit author, `48/48` `PRE == POST SHA-256 OK`, `DIRTY_COUNT=0`.
- **External & Local Provenance (SOP-11 Zero-Model-Pollution Prompt):**
  - External Grk-Proof Reviewer: `claude 2.1.332` (`--strict-mcp-config --tools Read,Grep,Glob,Bash --permission-mode dontAsk --effort medium`, `timeout 300`, `RC=0`, `5,599 B` -> **`NEEDS_FIX`**)
  - Local Verification Harness (`@council-router`): `verify/verify_holosphere_receipts.py --check --json`, `verify/test_verify_holosphere_receipts_r5.py` across `-I -B` / `-I -O -B` / `-I -B -W error`, `make verify-razor-abi` (`gcc -std=c11` & `g++ -std=c++17` `-O2 -Wall -Wextra -Werror -pedantic -fsanitize=undefined`), `aletheia audit-check` (`48` files), `env -i` R4/R5/hygiene checks.
- **Locked Verdict:** **`NEEDS_FIX`** — Hold Ready PR push ONLY for a surgical documentation-only fix in [`README.md`](../../publish/silikernels-s116-s117-v3-frontier/README.md) (`B1` Medium + `N1`/`N2` Low; **do NOT edit `cuda/sm86/*.cu`**).

---

## 1. Status of Prior `AUDIT-SILIKERNELS-PR4-EXT` Items

- **`B1` (Prior `T=8192` vs `T=16384` horizon & V3 energy `1.3076 mJ/tok`):** **CLOSED** in `README.md:31,91`. All `T=8192` vs `T=16384` figures, non-graph differences (`22.2485 - 21.2373 = 1.0112 µs/tok`, `44,946.85 tok/s`), V3 vs V2 energy (`1.3076` vs `0.989 mJ/tok`), and chunk32 math (`13,451.30 mJ / 32,768 = 0.4105 mJ/tok`, `32,768 / 220.8353 ms = 148,382.07 tok/s`, `2.4093×`) match the raw receipts cleanly.
- **`B2` (`0`-`POPC` hot-path qualifier & Razor companion attribution):** **PARTIALLY CLOSED** (`0`-`POPC` hot-path qualifier and `Moissanite-Labs/silisense#2` / `holosphere#3` attributions landed cleanly in `README.md:31,34`; see remaining precision issues `B1`/`N1`/`N2` below).
- **`N1` / `N2` (SPDX + `permissions: contents: read`):** **CLOSED** cleanly in `cuda/sm86/holosphere_s116_s117.mk:1` and `.github/workflows/verify-holosphere-kernels.yml`.

---

## 2. Newly Surfaced Findings in `8f260a1c` (Locally Confirmed)

1. **`B1` (`MEDIUM`, Law-4 blocker) — `README.md:31` derives an invalid `GA104M` SMEM occupancy percentage for `s117_chunk32_bwd_wmma_sm86` (`[100% RF / 99% SMEM derived on GA104M at 16 warps/SM]`):**
   - `s117_chunk32_bwd_wmma_sm86` declares `__launch_bounds__(32, 16)` (`cuda/sm86/holosphere_v3_frontier_sm86.cu:519`), i.e., **1 warp (`32` threads) per CTA block**, with **`6,336 B`** of static shared memory (`receipts/v3_frontier_ptxas_zero_spill_receipt.json:26`) and `128` registers (`:9`).
   - On NVIDIA Ampere `sm_86`, CUDA runtime reserves **`1,024 B`** of shared memory per block, so `6,336 + 1,024 = 7,360 B/block` (`16` blocks/SM would require `16 × 7,360 = 117,760 B > 102,400 B` `GA104M` SMEM capacity). SMEM therefore caps residency at **`13` blocks (`13` warps) per SM**, contradicting `16 warps/SM @ 99% SMEM`.
   - **Minimal Safe Fix:** Remove ``[`100%` RF / `99%` SMEM derived on `GA104M` at `16` warps/SM]`` from `README.md:31`, leaving the exact receipt values ``128 regs / 6,336 B SMEM``.
   - **Important Warning (`DO NOT TOUCH .cu`):** Leave the matching comment at `cuda/sm86/holosphere_v3_frontier_sm86.cu:541` untouched unless recompiling on RTX 3080, because modifying `.cu` invalidates `cu_sha256` (`61173b2c...` in `receipts/v3_frontier_ptxas_zero_spill_receipt.json:4`). Track `:541` comment cleanup for the next GPU build cycle (`Info`).
2. **`N1` (`LOW`, bundle into `README.md` edit) — `README.md:31` mislabels `POPC: 14` as cold repair:**
   - Verified in `cuda/sm86/holosphere_v3_frontier_sm86.cu` and `receipts/v3_frontier_ptxas_zero_spill_receipt.json:47`: `POPC: 14` counts **all** `__popc` calls across the kernel (`2` in prologue `h256_bent4_byte_inject_s8` `:93-94`, `1` in FWHT LM head `:420`, and `11` in cold SECDED repair/canary `:163-167` × 2 + `:347`), while the per-layer hot path (`:330-331`) executes `0` `POPC`.
   - **Fix:** Replace ``POPC: 14` cold repair`` with ``POPC: 14` outside per-layer hot path`` (maintaining ``0`-`POPC` hot-path``).
3. **`N2` (`LOW`, bundle into `README.md` edit) — `README.md:91` overstates hash coverage in `s117_live_v2_d512_zone_b_results.json`:**
   - Verified directly in `receipts/s117_live_v2_d512_zone_b_results.json:1-38`: `cu_sha256 = ade82cc9...` appears **only** in `receipts/s117_ptxas_zero_spill_receipt.json:4`, not inside `receipts/s117_live_v2_d512_zone_b_results.json`.
   - **Fix:** Change ``certified in `receipts/s117_ptxas_zero_spill_receipt.json` and `receipts/s117_live_v2_d512_zone_b_results.json` `` to ``certified in `receipts/s117_ptxas_zero_spill_receipt.json`; latency recorded in `receipts/s117_live_v2_d512_zone_b_results.json` ``.

---

## 3. Executed Checks on `8f260a1c`

- **Git & Cleanliness:** `git merge-tree --write-tree origin/main HEAD` (`RC=0`), `git merge-tree --write-tree origin/pr-1 HEAD` (`RC=0`), DCO `Signed-off-by` exact match, `48/48` `POST == PRE SHA-256`, `DIRTY_COUNT=0`.
- **Receipt & R5 Suite:** `verify/verify_holosphere_receipts.py --check --json` & `verify/test_verify_holosphere_receipts_r5.py` (`3/3 OK`) across `-I -B`, `-I -O -B`, and `-I -B -W error` (exact `stdout_sha256` parity via `aletheia audit-check`).
- **Razor ABI C11/C++17 UBSan:** `make verify-razor-abi` -> **`RAZOR_ABI_C11_CXX17_UBSAN_PASS=1`**.
- **Static & Hygiene Scan:** `aletheia audit-check` (`48` files, `--strict-ancestors --safety-scan --strict-unseeded`) -> **`PASS`** (`leak=0`, `safety=0`, `bare_assert=0`, `crlf=0`, `2/2` R4 `PASS`).
- **External Grk-Proof Reconciliation (`claude 2.1.332`):** Verified all `README.md:25-45,84-98` receipt arithmetic, Zone-B provenance, Razor ABI bounds, GCC/G++ UBSan build in `/tmp`, and identified `B1` + `N1` + `N2` cleanly (`RC=0`, working tree untouched).
