# Brief: Track S186b (`EXP-Q86b-V2.1` — `Silqing V2.1`: Strict Pareto Fusion of V1 Fast GPU Hot Kernels + V2 Verified Wins)

**Role:** Bare-Metal CUDA `sm_86` + `i9 AVX-512` Surgical Fusion Probe (`$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md`, Invariants 1–9).
**Model:** `gemini-4-hydrogen-xhigh` ONLY (HARD `NO-CLAUDE-ON-RL-OR-INFERENCE` rule).
**Timebox:** **STRICT `<= 35 minutes` total** (this is a clean surgical merge of two already-working codebases + ONE live RTX 3080 verification pass — zero open-ended experimentation!).
**Workspace:** Create clean sibling directory `$HOME/Projects/expedition/track-s186b-silqing-v2-1/` (keep `track-s185*` and `track-s186-silqing-v2/` strictly immutable; reuse `$HOME/hf-releases/staging-silqing-1.0/inkling2_formb.slqi` read-only, `0.0 s` pack!).

## 1. Exact Root-Cause Diagnosis (`V1` vs `V2`)
`Track S186` (`V2`) achieved HUGE verified wins over `Track S185b` (`V1`), EXCEPT one isolated GPU hot-kernel regression (`hot_moe` jumped `50.2 ms -> 90.62 ms` due to `Split-K Dual-Pair MMA / DP4A S_TILE=8 / __byte_perm`):
- **KEEP from `V1` (`track-s185b-silqing-formb-s2/`):** Fast `sm_86` GPU hot-path GEMV/GEMM kernels (`hot_moe = 50.2 ms`, `B=1 K=3 = 45.66 tok/s`, `B=1 K=1 = 95.97 tok/s`, `B=16 K=3 = 151.45 tok/s`).
- **KEEP from `V2` (`track-s186-silqing-v2/`):**
  1. **`KG-SQB1` `B=16` FP32 Precision Fix** (`B=16 err 5.74e-4 -> 2.88e-4`, `B=1 8.58e-6`, `16/16` top-1) — verify whether the precision fix lives in the accumulation/epilogue without triggering the `90.62 ms` slowdown!
  2. **`KG-SQB2` `ClassLRU` (`CRF=128`) + `cpu_share` + `Monna 2^7`** (`cold_stall_frac 0.4463 -> 0.2712`, `chatter_cut 95.20% -> 97.41%`, `hit 94.58%`, `recall 89.96%`, `kirchhoff = 0`)!
  3. **`SWAR127/BITALG/Q22` `AVX-512` Cold Path (`silqing_avx512.c`)** (`cold_cpu 42.90 ms -> 34.56 ms`, `-8.34 ms` faster, `0.0` GPU-vs-AVX-512 diff)!
  4. **`KG-SQB3` Double-GS QR `S97` + Contractive `K=5` + `LoopCD-Hidden` (`9.2 KiB`) + `Goodfire d_2027` (`L18 ch2027`)** (`s97_leak 0.471 -> 1.81e-7`, `p3_rho 0.7467 -> 0.5600 < 0.618`, `K=4 WT2 = 2.6194`, `CD = 0.9660`, `GSM = 1.3874`, `L17_cos = 0.9200`), ensuring zero overhead on `K=3` / `K=1` hot decode paths when `LoopCD`/Riccati is inactive!

## 2. Surgical Merge & Verification Plan
1. Start from `track-s185b-silqing-formb-s2/`'s **fast** `silqing_kernels_sm86.cu` & `silqing_runtime_sm86.cuh` hot kernels.
2. Port ONLY the 4 verified non-regressive V2 upgrades from `track-s186-silqing-v2/` (`silqing_avx512.c` SWAR cold path, `silqing_arena.hpp` `ClassLRU` `CRF=128` + `cpu_share` + `Monna 2^7`, `silqing_engine.hpp` Double-GS QR + contractive `p>=3` + `LoopCD-Hidden` + `Goodfire d_2027`, and the zero-cost FP32 precision fix if free of hot-path slowdown).
3. Run a **5-second `B=1 K=3` + `B=16 K=3` sanity check** BEFORE the full pass to confirm **`B=1 K=3 >= 45.66 tok/s`** and **`B=16 K=3 >= 151.45 tok/s`** (`hot_moe <= 55 ms` AND `cold_cpu <= 36 ms`!). If any ported line slows `hot_moe`, strip it immediately before the full run!
4. Lock `PREREG_W22_SILQING_V2_1.json` and run **ONE clean full live RTX 3080 verification pass** under `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --min-mem-gib 12 --require-gpu-idle --exec -- $HOME/.venvs/aletheia-gpu/bin/python3 -I -B verify_s186b_silqing.py`.
5. Verify ALL gates: `KG-SQB1 = PASS` (`<= 48` regs, `0` spill/stack/`LDL`/`STL`, `0`-ULP, `3/3` SEC/DED, `1/1` IRIS, `VRAM <= 6.2 GiB`, `0.0` AVX-512 diff), `KG-SQB2 = PASS` (`cold_stall <= 0.35`, `chatter_cut >= 0.95`, `hit >= 0.94`, `recall >= 0.89`), strict Pareto improvement over BOTH V1 and V2 on throughput, NVML energy (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`), cache, precision, and Riccati!
6. Flush `V2_1_VERDICT.json` + `V2_1_REPORT.md` atomically BEFORE teardown (`nvidia-smi < 50 MiB` post-exit), `make clean` (`ELF=0`, `WEIGHTS=0`, `PYCACHE=0`), `3x -I` parity, per-file `aletheia audit-check --safety-scan PASS` (`0` home-path leaks).
7. Call `post_message` (`<= 10`-line `@coordinator [done]` receipt with exact V2.1 vs V1 vs V2 comparison & SHAs) AND `swarm_wait` in the same final turn!
