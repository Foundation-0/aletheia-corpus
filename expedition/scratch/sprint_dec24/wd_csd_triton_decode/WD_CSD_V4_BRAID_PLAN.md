# WD-CSD v4 Braid Plan: Breaking the `4.0x` (`<= 377 us`) `128K` RTX 3080 Wall

**Goal:** Close the gap from live `WD-CSD v3` (`128K`: `809.5 us` BF16 `1.864x`, `542.4 us` INT8 `2.782x`, `gather = 706.6 / 425.0 us` = **`87% / 78%`** of runtime!) past the **`>= 2.5x` BF16 (`<= 603 us`) / `>= 4.0x` INT8 (`<= 377 us`)** stretch gate at `0` bound violations and `0` spills.

## 1. Exact Quantitative Root Cause of `v3` Gather (`706.6 us` BF16 / `425.0 us` INT8 at `128K`)
At `128K` (`N=131,072`, `H_q=32, H_kv=8, D=128, BC=32`, `88.1%` pruned): total active KV bytes across all `32` heads are `64.0 MB` BF16 / `32.0 MB` INT8 (`181 us` / `90 us` at Flash's `354 GB/s` DRAM rate). `v3` gather takes **`425.0 us`** INT8 (`4.7x` above DRAM roofline) due to **four stacked stalls**:
1. **Occupancy = 1 CTA/SM (`128` regs/thread × `4` warps):** Zero inter-CTA latency hiding; each indirect `cid = Ids[i]` load stalls `K` address calculation before `K` loads, then `K` softmax finishes before `V` loads (**3 serial dependent memory latencies per cluster**).
2. **Residual straggler tail (`3,036` clusters / `64` splits = `48` clusters/CTA):** Even at `MAX_SPLITS=64`, one straggler head still runs `48` serial clusters (`~48 × 8.8 us` = `422 us`!) while the other `31` heads (`med = 154` clusters, `n_splits <= 10`) finish in `< 90 us`, leaving `48/48 -> 16/48` SMs underutilized on wave 2 (`64 = 1.33 × 48` waves!).
3. **Unshared `G=4` reads on overlapping clusters + scalar FP32 `tl.sum`:** `v3` runs `4096` scalar FMAs/cluster (`enable_fp_fusion=False`) and reloads `V` in INT8 (`4 KB`/cluster) even though `V` does not enter the certified score bound.
4. **Full-drain epilogue / bank conflicts in SMEM reductions:** Triton's `num_stages=2` emits full-drain waits and default XOR SMEM layouts that conflict on wide `D=128` (`stride=128`) reductions (`kernels#50`).

## 2. Four Braided v4 Upgrades (Zero Soundness Regression, `0` Spills)
| # | Upgrade | Exact Mechanism | Projected `128K` Saving (BF16 / INT8) |
|---:|---|---|---|
| **1** | **Persistent Work-Stealing Tile Queue (`48` or `96` CTAs, `CHUNK_C=8`)** | Replace fixed `(32, 64)` grid (`1.33`-wave straggler tail) with a single prefix-summed global tile descriptor table `TileMap[(row, i_lo, i_hi)]` (`<= 64 KB` L2) written in `compact_v4`: all `48` SMs pull `8`-cluster chunks continuously (`0` idle SMs, `0` `MAX_SPLITS` cap, `0` wave-2 tail!). | `-140 us` BF16 / `-110 us` INT8 |
| **2** | **Register-Trimmed `2`-CTA/SM Gather (`<= 64` regs) + `K/V` Lookahead Prefetch** | Pre-load `cid_next = Ids[i+1]` and overlap `V[cid_prev]` reduction with `K[cid_cur]` load (`cp.async`), braiding **`kernels#50` staggered `wait_group(B-2..0)`** (`-12%..-17.5%` drain removal) + **`bank = (x + 23*(x>>5) + 31*(x>>10)) & 31`** (`<= 8` passes arbitrary stride vs `32` XOR) in custom PTX/CUDA gather. | `-120 us` BF16 / `-85 us` INT8 |
| **3** | **Asymmetric `INT8-K / INT4-V` (Certified `K`, Compact `V`)** | Score bounds depend ONLY on `K` (keep exact `INT8` `K` + FP32 dots -> `0` bound violations!). Pack `V` as symmetric `INT4` per-cluster (`0.5 B/elem`), cutting gather KV bytes `25%` (`32 MB -> 24 MB`) with `< 1e-2` value error (gated via `audit()`). | `n/a` / `-45 us` INT8+INT4V |
| **4** | **Fused `screen+compact` & `GQA`-Union Shared-Cluster Path** | Fuse `compact` into persistent screen tail (saving `20 us` launch+read), and on real-LLM layers where `G` query heads share `>= 50%` active clusters (`Dory L5`), evaluate `G` heads per loaded `K/V` tile (`3x` fewer `Dory L5` KV reads!). | `-25 us` (`Dory L5: -45 us`) |

## 3. Projected Live RTX 3080 (`sm_86`) `v4` Budget & Falsification Gate
- **`128K` BF16:** `screen+compact ~95 us` + `gather ~425 us` + `reduce ~10 us` = **`~530 us` (`2.85x` vs `1,509 us` dense; clears `>= 2.5x` gate!)**.
- **`128K` INT8-K / INT4-V (and INT8-KV):** `~95 us` + `~185–225 us` + `~10 us` = **`~290–330 us` (`4.57x–5.20x` vs `1,509 us` dense; clears `>= 4.0x` gate & `>= 5.0x` tok/J!)**.
- **`Dory-2.0-4B` L5 (`8K`):** `~55–68 us` (`1.82x–2.25x` vs `123.8 us` dense).
- **Falsification Criterion:** Build `v4` in CUDA/PTX + Triton (`0` spills via `ptxas -v`, `0` violations via FP64 audit); if `v4` INT8-KV fails `<= 377 us` (`4.0x`) on `128K` live RTX 3080, publish the measured gap verbatim without moving the gate.
