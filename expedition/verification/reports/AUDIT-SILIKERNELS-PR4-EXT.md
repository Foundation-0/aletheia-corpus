# External Pre-PR Cross-Family Audit — `Moissanite-Labs/silikernels` PR #4 (`AUDIT-SILIKERNELS-PR4-EXT`)

- **Date (UTC/CDT):** `2026-11-26` (`2026-11-25` local CDT)
- **Target Repo & Branch:** `Moissanite-Labs/silikernels` (`isPrivate: false` verified live; `feat/holosphere-s116-s117-v3-frontier-sm86` @ `3d95055e414ce94536c9ddc060bfa56d0bf834ec`, `+1` DCO commit off `origin/main` @ `d4a61afe17e592a7a74f3cc1017fc72b0709d65c`; `21` additive files `+6,996/-0`, `git merge-tree --write-tree` `RC=0` against BOTH `origin/main` & `origin/pr-1`, `0` pushes)
- **Router / Constraints:** `@council-router` (`SOP-11` zero-model-pollution external prompts; strict CPU-only `CUDA_VISIBLE_DEVICES=""` `PYTHONDONTWRITEBYTECODE=1`; read-only on target repo; `48/48` `PRE == POST SHA-256 OK`; `DIRTY_COUNT=0`; `ELF_SO_O_PYC_WEIGHTS=0`; `0` GPU launches; `0` `/dev/video*` or `/dev/snd/*` opens)
- **External Provenance Cohort:**
  1. **xAI `grok 1.0.92` (`-m grok-4.7-build-fast`, session `01a21645-1e51-7a80-9642-998c4c5042ef`):** Initial run hit `GROK_SK_RC=1 max turns` after completing SHA/cubin checks; cleanly resumed via `-r 01a21645-1e51-7a80-9642-998c4c5042ef --disallowed-tools search_replace` -> `grok_sk_pr4_resumed.md` (`2,964 B`, `RC=0`, Verdict: **`PASS`**) — `23/23` `nvcc -Werror` zero-spill compile, `cuobjdump -sass` per-kernel & aggregate verification vs all `3` PTXAS JSON receipts, SMEM/CTA-uniform barrier audit, `cudaMemcpy=0`, & `include/razor_abi_4byte_sys.h` C11/C++17 UBSan.
  2. **Anthropic `claude 2.1.332` (`--strict-mcp-config --allowedTools "Read,Grep,Glob,Bash" --permission-mode dontAsk --permission-prompts none`):** `claude_sk_pr4.md` (`5,438 B`, `RC=0`, Verdict: **`NEEDS_FIX`**) — build/CI/SPDX/license audit, `git merge-tree` vs `main` & `pr-1`, 3-mode `-I` + synthetic `env -i HOME=/nonexistent`, & line-by-line Law-4 cross-check of `README.md` vs all `11` receipts in `receipts/`.
  3. **Mistral `vibe 3.1.4` (`--model zai-glm-5-3-flash`):** `vibe_sk_pr4.md` (`3,834 B`, `RC=0`, Verdict: **`PASS`**) — `103/103` adversarial JSON/PTXAS/ML-OS/symlink/boundary tamper matrix (`NaN`/`Infinity`, duplicate symbols `10x`/`11x`/`2x`, bool/float-as-int, threshold equality), AST audit (`0` bare asserts / `0` unseeded random), `sys.addaudithook` (`dev_video_snd=0`, `subprocess=0`, `socket=0`).

---

## Overall Verdict: **`NEEDS_FIX`** (Quick `README.md` Law-4 Receipt Attribution Fixes `B1`–`B2` Before Push!)

All technical, bare-metal CUDA/PTX/SASS, ABI, Python verifier, tamper-resistance, and hygiene gates are **100% GREEN** (`23/23` `nvcc -Werror` `0 B` spills, `0` diffs vs `cuobjdump -sass`, `28/28 = 100.0%` `aletheia mutate`, `103/103` tamper matrix killed, `48`-file `aletheia audit-check PASS`, `3/3 OK ×4 -I`, `MT_MAIN_RC=0`, `MT_PR1_RC=0`). However, external Law-4 cross-checking + direct inspection of `receipts/s117_v3_frontier_live_gpu_results.json` and `README.md:31,34,91` surfaced **un-receipted / cross-horizon figures in `README.md` (`B1`–`B2`)** that must be clarified prior to opening Ready-for-Review `PR #4`:

---

## Findings (`B1`–`B2` Actionable Law-4 Documentation Fixes + `N1`–`N3` Optional Polish)

### `B1` (MEDIUM — Law-4 Receipt Provenance) — Cross-Horizon `1.015 µs` Subtraction & Undisclosed `T` / `1.3076 mJ/tok` V3 Energy (`README.md:31,91`)
- **Verified Directly in `receipts/s117_v3_frontier_live_gpu_results.json:14-20`:**
  1. `README.md:31` states `` `1.015 µs` `0 B` tied `FWHT_256 × bent4` LM head ``, which does **not** appear as a field in `s117_v3_frontier_live_gpu_results.json` (unlike `s117_live_v2_d512_zone_b_results.json:20`'s explicit `"fwht_lm_head_overhead_us": 1.1958`). Instead, `21.5202 - 20.5056 = 1.0146 µs` (`~1.015 µs`) subtracts `e2e_graph_us_per_tok_16384` (`T=16384`) minus `cellop_graph_us_per_tok_8192` (`T=8192`) — two different sequence lengths! (At matched `T=8192` non-graph, `22.2485 - 21.2373 = 1.0112 µs`.)
  2. `README.md:31,91` omits **`T=8192`** vs **`T=16384`** on `20.51 µs` CellOp vs `21.52 µs` E2E (`46,467.86 tok/s`) (`:91` mentions `B=1, L=12, d=512` only) and omits V3's E2E energy **`"e2e_graph_mj_per_tok": 1.3076`** (an energy increase vs V2's `0.98871 mJ/tok` disclosed in the row right below).
- **Required Fix:** Remove/reword `1.015 µs` (or state non-graph `T=8192` `22.2485 - 21.2373 = 1.011 µs` difference / matched raw receipt values without calling it a standalone receipt field), label **`20.51 µs` (`T=8192`)** and **`21.52 µs` / `46,467.86 tok/s` (`T=16384`)**, and disclose V3's **`1.3076 mJ/tok`** (`e2e_graph_mj_per_tok`) honestly in `README.md:31,91`.

### `B2` (MEDIUM-LOW — Law-4 Metric Attribution & Qualifier Precision) — Un-Receipted Hardware Ratios & `0-POPC` Scope (`README.md:31,34`)
- **Verified Directly in `README.md:31,34`, `v3_frontier_ptxas_zero_spill_receipt.json`, & `s117_v3_frontier_live_gpu_results.json`:**
  1. `README.md:31` writes **`100% RF / 99% SMEM`** — `v3_frontier_ptxas_zero_spill_receipt.json:9,26` records `registers: 128` and `smem_bytes: 6336` (100% RF / 99% SMEM are GA104M capacity derivations at `16` warps/SM, not receipt keys). Clarify `128 regs / 6,336 B SMEM (100% RF / 99% SMEM derived on GA104M at 16 warps/CTA)`.
  2. `README.md:31` (and `holosphere_v3_frontier_sm86.cu:6`) says **`0-POPC Dual-SWAR`**, whereas `v3_frontier_ptxas_zero_spill_receipt.json:47` records **`POPC: 14`** on the cold repair path. Clarify **`0-POPC` hot-path Dual-SWAR** (matches `holosphere_v3_frontier_sm86.cu:135`).
  3. `README.md:34` attributes **`nvcc sm_86 12-reg 0 B spill`** to `include/razor_abi_4byte_sys.h`, which has no `.cu`/`__global__` receipt inside `silikernels` — explicitly attribute `12-reg 0 B spill` to companion `Moissanite-Labs/silisense#2` (or keep local checks scoped to GCC C11 / G++ C++17 UBSan + `include/` parity with `holosphere#3`).

### Non-Blocking Optional Polish (`N1`–`N3`)
- `N1`: `cuda/sm86/holosphere_{megakernel,h256_chunk32,v3_frontier}_sm86.cu:1` & `cuda/sm86/holosphere_s116_s117.mk:2` can add explicit `SPDX-License-Identifier: Apache-2.0` headers matching `include/razor_abi_4byte_sys.h` & `verify/*.py` (`LICENSE` is already `Apache-2.0`). Note: verified locally via `nvcc --shared -Xcompiler -fPIC,-Wall,-Wextra,-Werror` into `/tmp` that the three `.cu` TUs emit **literally `23` `0 bytes stack frame...` lines (`10 + 11 + 2 = 23`)**, confirming `holosphere_s116_s117.mk:55-56` `COUNT == 23` holds cleanly.
- `N2`: `.github/workflows/verify-holosphere-kernels.yml:8` can add `permissions: contents: read` (and optional `README.md:76-80` Repository Layout update listing `include/` & `verify/`).
- `N3`: `su2_holonomy` receipt enforces unique `27`-symbol length without frozen whitelist (`verify/verify_holosphere_receipts.py:174`), and CLI `main()` fails closed via exception traceback rather than formatted stderr exit (`Vibe` INFO).

---

## Verified Green Checks (`3d95055e414ce94536c9ddc060bfa56d0bf834ec`)

| Check | Scope / Config | Observed Result |
|---|---|---|
| Git / DCO / Mergeability | `origin/main @ d4a61afe` & `origin/pr-1` | `HEAD=3d95055e...`, `DCO=1`, `21` additive files `+6,996/-0`, **`MT_MAIN_RC=0`** (`8aa2004a`), **`MT_PR1_RC=0`** (`97b6eb24`), `isPrivate=false` |
| `nvcc -O3 -std=c++17 -arch=sm_86 -Xcompiler -fPIC,-Wall,-Wextra,-Werror` | All `3` new `.cu` TUs (`-cubin` & `--shared` in `/tmp`) | **`23/23` kernels (`10 + 11 + 2`) `0 B` stack & `0 B` spill**, `0` warnings, `TOTAL_SHARED_PTXAS_LINES=23` |
| `cuobjdump -sass` vs Receipts | All `3` PTXAS receipts (`grok_sk_pr4_resumed.md`) | **0 diffs** per-kernel & aggregate (`LDL=0, STL=0, MEMBAR_GL=0, ATOMG_GPU=0`, `S116 ATOMG=6/MEMBAR=26`, `S117 RED_SYS=2/IMMA=6/IDP4A=16/SHFL=1661`, `V3 HMMA=28/IDP4A=24/SHFL=87/LOP3=175/total=3072`), **`cudaMemcpy = 0`**, CTA-uniform barriers & bounded SMEM |
| `include/razor_abi_4byte_sys.h` C11/C++17 | `gcc -std=c11` & `g++ -std=c++17` `-O2 -Wall -Wextra -Werror -pedantic -fsanitize=undefined` | **`SK_RAZOR_ABI_OK` ×2** (`Apache-2.0` SPDX, `64/16 B`, `_MSC_VER <intrin.h>`, `__atomic_load_n`) |
| `verify/verify_holosphere_receipts.py` & R5 | `×3 -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) + `env -i HOME=/nonexistent` | **`3/3 OK ×4`**, `50/50` kernels PASS, `summary_sha256: a32831908a58db1220973488fe4fa5c1d87833b9283067c8ff3d0afb79840911 ×4`, **`DEVOPENS = 0 ×3`**, `subprocess = 0`, `socket = 0` |
| Adversarial Tamper Matrix | `103` tampering probes (`vibe_sk_pr4.md`) | **`103 / 103` KILLED** (`ERR_JSON_NONFINITE`, `ERR_SYMBOL_SET`, `ERR_MLOS_*`, `ERR_*_RESULTS`, dangling/loop symlinks) |
| `aletheia mutate` | `verify/verify_holosphere_receipts.py --guards require_ok --max-mutants 0 --workers 8 --add-cwd` | **`28 / 28` (`100.0%`, `survived = 0`, `truncated = False`)** |
| `aletheia audit-check` | `--strict-ancestors --safety-scan --strict-unseeded --scripts verify/*.py` | **`PASS`** (`files=48, py=2, json=20, r4=2/2 PASS, crlf=0, pycache=0, leak=0, bare_assert=0, unseeded=0, safety=0, ancestors=0`) |
| Repo Integrity | `pre_sha256.txt` & `git status --short --ignored` | **`48/48` `POST_SHA256 == PRE_SHA256 OK`**, `DIRTY_COUNT=0`, `ELF_SO_O_PYC_WEIGHTS=0` |
