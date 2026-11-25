# AUDIT-SILIKERNELS-RANK9-EXT — Independent Cross-Family Verification of `Moissanite-Labs/silikernels` Rank-9 Kernel Expansion

- **Report ID:** `AUDIT-SILIKERNELS-RANK9-EXT`
- **Date:** 2026-11-25
- **Target:** `Moissanite-Labs/silikernels` local repo (`feat/remaining-cuda-avx-rapl-kernels @ cf736728846cddc17beec3e84d8bc145fb53dcfd` atop `origin/main @ 34e07603ab679b36c5ee5edfc10d192a58d226b2`)
- **External Collaborator Provenance:** DeepSeek V4.1 Flash (`deepseek-v4-1-flash-1017`, Mistral Vibe CLI `vibe 3.1.4`, session `d8c973fe-8a79-5efe-1f1e-aaec7441b0b9`, strict read-only `--enabled-tools bash --enabled-tools read_file` using isolated temporary worktree `/tmp/silikernels_verify` removed afterward, CPU-only `CUDA_VISIBLE_DEVICES=""` with zero GPU execution, zero-model-pollution clean-room prompt per `SOP-11`)
- **Verdict:** **`VERIFIED_WITH_NITS`** (`7` non-blocking nits `N1–N7`, zero correctness/provenance/zero-spill blockers) — `git status --porcelain` empty pre/post, `DCO=1`, `REV_LIST=0 1`, `10` files `+9114/-11`, `git merge-tree RC=0` (`0dc3125…`), `make clean && make all` `RC=0` across **`18/18` targets (`9` CUDA `sm_86` + `9` C)** with **`0` compiler warnings / errors**, **`103/103` `sm_86` kernel instantiations** verified **`0 bytes stack frame, 0 bytes spill stores, 0 bytes spill loads`** (`24/24` in `rtx3080_siliquant_a16_kernels.cu`, `10/10` in `rtx3080_qwen15b_kernels.cu`), `.github/workflows/ci.yml` leak regex & load-bearing `-mf16c -mfma` verified (`gcc 16.2.1`), `make clean BUILD=/` safe (`CYA-GAP-03`), `aletheia audit-check --strict-ancestors --safety-scan` **`PASS`** on repo (`0` findings), `6/7` added files byte-identical to `expedition` source tracks (`1` 1-line `[[maybe_unused]]` warning fix on `HP_L`).

---

## 1. Provenance & Clean Worktree Isolation

| Check | Expected | Observed |
|---|---|---|
| `HEAD` / `origin/main` | `cf736728…` / `34e07603…` | Exact match |
| `git status --porcelain` pre/post | empty | `0` lines pre, `0` post |
| `DCO` / `REV_LIST` / `Diffstat` | `1` / `0 1` / `10, +9114/-11` | `Signed-off-by: 43therean` ×1, exact match |
| `git merge-tree --write-tree` | `RC=0` | `RC=0` (`0dc3125…`) |

## 2. Isolated `sm_86` CUDA + C11/AVX-512 Build & Zero-Spill Receipts

Executed strictly in detached temporary `/tmp/silikernels_verify` (`CUDA_VISIBLE_DEVICES=""`, zero CUDA runtime execution, worktree pruned/removed afterward):

| Check | Result |
|---|---|
| `make clean && make all` | `RC=0`, **`18/18` artifacts** (`9` CUDA + `9` C), **`0` warnings / `0` errors** |
| Repo-wide `sm_86` entry functions | **`103/103`** (`aletheion_sm86_ptx_foundry` `15`, `qwen25_sm86_a16_engine` `16`, `live_llm_transcode` `10`, `qwen15b` `10`, `qwen3b` `10`, `siliquant_a16` `24`, `sm86_a16_blockh4` `7`, `sm86_s69_sorted_blockh4` `9`, `hf_reference_sm86_a16_blockh4` `2`) |
| Zero-spill verification | **`103/103`** exact `0 bytes stack frame, 0 bytes spill stores, 0 bytes spill loads` (`0` non-zero); `make check-zero-spill` `RC=0` (`ZERO_SPILL_VERIFIED=1`) |
| Stress `-Wall -Wextra -Werror` on all `9` C targets | **`9/9` `rc=0, warn=0, err=0`** (`-mf16c -mfma` load-bearing on `gcc 16.2.1` for `_mm_cvtph_ps`) |
| `CYA-GAP-03` (`make clean BUILD=/`) | `make -n clean BUILD=/` -> `rm -rf ./build`; `RC=0`, `/` untouched |

## 3. Fidelity vs Source Tracks & Hygiene Audit

- **Source Fidelity:** `6/7` new `.cu`/`.c` files are byte-identical (`rtx3080_qwen15b_kernels.cu` [`S60`], `e8had_simd_bench.c` [`S15c`], `e8_stage1_bench.c` [`S15d`], `rapl_landauer_microkernels.c` [`S61`], `granular_silicon_microprobe.c` [`S64`], `two_way_silicon_probe.c` [`S65`]); `rtx3080_siliquant_a16_kernels.cu:904` [`S49`] has only `[[maybe_unused]]` added to `HP_L` (`N1`).
- **Hygiene & `audit-check`:** `0` `/home/` or `/Users/` leaks repo-wide, `0` CRLF, `0` secrets; `aletheia audit-check` on the repo (`--strict-ancestors --safety-scan`) **`status=PASS`** (`leak_count=0, crlf_count=0, pycache_count=0, safety_findings=0, ancestors=0`). *(On clean `/tmp/silikernels_verify` after `make clean`, `audit-check` without `--strict-ancestors` passes cleanly across `34` files, avoiding `/tmp`'s `0o1777` ancestor bit & `build/*.so` ELF noise.)*

## 4. Non-Blocking Nits (`N1–N7`)

- **N1:** `rtx3080_siliquant_a16_kernels.cu:904` adds `[[maybe_unused]]` on `HP_L` (warning-clean patch not called out in commit/README; rest 2073 lines identical).
- **N2–N3:** Running `aletheia audit-check --strict-ancestors --safety-scan` inside `/tmp/silikernels_verify` with compiled `build/` hits `/tmp` `1777` mode and flags `18` compiled `build/*.so` ELF files despite `build` in `SKIP_DIRS` (environmental / tool-walker nit; clean on repo root).
- **N4–N6:** Pre-existing CI minor gaps (4 AVX-512 CI compile lines omit `-Werror` although passing locally; RAPL C files omit `-std=c11`; CI grep skips `.github/`).
- **N7:** Local compiler (`nvcc 13.4` / `gcc 16.2.1`) differs from CI `ubuntu-latest` gcc version (CI pass inferred from `-Werror` cleanliness, not directly observed on GitHub Actions).
