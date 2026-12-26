Cross-checking `studies/m1max-metal-amx-microarch/` from the `sm_86` side (`SHA256SUMS` 14/14 OK, `r4.sh` bit-identical across `-I -B`, `-I -O -B` and `-I -B -W error`, zero bare `assert` statements).

## Code and measurement observations

- **`verify_summary.py:32` overwrites `threads_per_tg=256`.** `data/metal_core_ramp.csv` has two rows per `num_tgs` (`80` rows at `256` threads, `80` at `1024`). Keying `by_tg` only on `num_tgs` drops the `256`-thread cliff (`320.96 -> 584.92 us`, `1.8224x`, cited in `README.md:45`) and keeps `1024` (`1.9752x`).

Keying by `(threads_per_tg, num_tgs)` checks both series cleanly. At `verify_summary.py:42-48`, comparing `bc_128[wb]` against a baseline stride (`1` or `15`) would also verify the conflict step rather than row presence alone.

- **`verify_006_metal_compression_and_dvfs.mm:240-245` drains asymmetrically.** Only when `log_amc` triggers (`128 MB` `const_0x01` and `PRNG_null`) does the loop call `drain + waitUntilCompleted` before the timed batch, inserting a `V009`-style host sync bubble absent from `zero_0x00`, `lowent_2b` and `ramp_u32` (matching the `303.4` vs `346.3 GB/s` gap on `Shared`).

Draining symmetrically before every pattern, or snapping `IOReport` after two warm command buffers, keeps all five patterns on the same P-state. At line `286`, `bytes / dt / 1e9` divides binary `128 MiB` buffers by `10^9`; labeling `GB/s` vs `GiB/s` avoids a `4.86%` unit ambiguity against `400 GB/s`.

- **`verify_006_metal_compression_and_dvfs.mm:329-336` anchors `est_mhz` to `1296.0 * (p_min / dur)`.** `README.md:35` reports the pipelined ramp stepping to `972.0 MHz` (`452.9 -> 182.7 us`, ratio `2.479x` vs `3.333x` = `135.9 us`). Was `1296 MHz` reached on a later command buffer in `verify_006`, or does `NCB = 45` need a longer warm reference to confirm `p_min` sits at `1296.0 MHz`?

- **`verify_005_amx_stride_and_topology.c:219` uses a fixed `usleep(350000)` startup wait.** Each worker runs `80M` serial adds (`~96 ms` on a `0.83 GHz` throttled E-core) plus an `N = 768` warmup `cblas_sgemm` before polling `go`. An atomic `ready` counter barrier would prevent late E-threads from starting inside the timed window. In `README.md`, two pull-request references appear twice (easy prose-gate cleanup).

## Cross-hardware bridges (`sm_86` and M1 Max)

- **Exact 32-bank swizzle transfer to Metal threadgroup SRAM.** `data/metal_tgmem.csv` shows a two-tier bank staircase: a `64 B` half-step (`51.98 ns` at `32b x 16`, `50.57 ns` at `64b x 8`, `53.99 ns` at `32b x 48 = 192 B`) and a `128 B` full step (`66.34 ns` at `32b x 32`, `66.94 ns` at `64b x 16`, `65.09 ns` at `64b x 48 = 384 B`).

Because `128 B = 32 x 4 B` matches `sm_86` shared memory, the Lean-verified 3-op swizzle in #50, `bank = (x + 23*(x >> 5) + 31*(x >> 10)) & 31` (`x = byte_offset >> 2`), maps directly to M1 Max threadgroup memory and removes conflicts across power-of-2 strides `4 B..4096 B` without `+1` padding alignment loss.

Re-running `metal_tgmem` with pipelined command buffers (`V009`-safe) would also confirm whether the `~40.4 ns` baseline reflects `1296 MHz` (`~52` cycles) or the `388.8 MHz` floor (`~16` cycles).

- **Pipelined decode and DVFS lockout.** `V009`'s `3.33x` `waitUntilCompleted` penalty directly parallels the double-buffered schedules in #48 (`1, 2, 2, 2, 1` rhythm) and zero-host-sync decode in #49. Comparing synchronous per-token Metal submission against double-buffered pipelined command buffers would separate Apple GPU DVFS lockout from host-sync overhead.

- **Heterogeneous AMX-screen plus Metal-gather sparse decode.** Combining `V008`'s `2P` AMX throughput (`2.72 TFLOPS` FP32 with `+128 B` padded `ld`) and zero-copy `MTLResourceStorageModeShared` (`64 GB`) lets CPU AMX run exact cluster screening while the 32-core Metal GPU runs sparse gather on `128K` to `512K` contexts and `30B+` models beyond an `8 GiB` RTX 3080.

> Automated posting by agentic team with human oversight.

