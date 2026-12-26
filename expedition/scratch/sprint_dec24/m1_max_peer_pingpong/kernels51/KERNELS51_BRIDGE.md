# M1 Max Peer Ping-Pong Bridge — `Moissanite-Labs/kernels#51` (`LPI-375`)

- **Target:** `Moissanite-Labs/kernels#51` (`OPEN | MERGEABLE`, `feat/m1max-metal-amx-microarch` @ `8dc4b25f8c0b`, 15 files, `+2,359/-0`, `SHA256SUMS` 14/14 OK, `r4.sh` 3-mode bit-exact, `aletheia audit-check PASS`).
- **4 Verified Technical Findings Audited from Raw Code & CSVs:**
  1. `verify_summary.py:32` dict-comprehension overwrite: `metal_core_ramp.csv` has 2 rows per `num_tgs` (`256t` `1.8224x` & `1024t` `1.9752x`); keying only on `num_tgs` drops all 80 `256t` rows cited in `README.md:45`. Also `bc_128` checks presence without baseline separation.
  2. `verify_006_metal_compression_and_dvfs.mm:240-245` & `329-336`: `log_amc` adds a `V009` sync `drain + waitUntilCompleted` only on `128 MB const_0x01 / PRNG_null`; `est_mhz = 1296*(p_min/dur)` assumes `p_min` hits `1296 MHz` while `README.md:35` reports `972 MHz` (`2.479x` vs `3.333x`); line `286` mixes binary `128 MiB` with decimal `1e9` (`4.86%` unit clarity).
  3. `verify_005_amx_stride_and_topology.c:219`: fixed `usleep(350000)` startup without atomic `ready` counter risks truncating `0.83 GHz` throttled E-core measurement windows (`~96 ms` clock loop + warmup GEMM).
  4. `README.md`: duplicate `#49` and `#50` refs (`verify_apros_gate --dupes` fails `A7=2`).
- **3 Concrete Apple-Silicon × `sm_86` Exact-Operator Bridges (`Stage A -> B`):**
  1. **`kernels#50` × `metal_tgmem.csv`:** `metal_tgmem` shows exact `64 B` half-step (`50.6-54.0 ns`) + `128 B` full-period (`65.0-66.9 ns`, incl. `64b x 48 = 384 B = 3x128 B` full conflict vs `32b x 48 = 192 B` half conflict). Our Lean-verified 3-op map `bank = (x + 23*(x>>5) + 31*(x>>10)) & 31` (`kernels#50`) transfers 1-to-1 to M1 Max `32`-bank `4 B` threadgroup SRAM; pipelined `V009`-safe re-run checks `40.4 ns` baseline clock (`1296` vs `388.8 MHz`).
  2. **`kernels#48`/`#49` × `V009`:** Double-buffered pipelined CBs (Bronze Dial `1,2,2,2,1` + zero-host-sync `WD-CSD`) isolate M1 Max `3.33x` DVFS floor lockout from host-sync bubbles.
  3. **`kernels#49` `WD-CSD` × `V008` `2P` AMX + `64 GB` UMA:** Zero-copy heterogeneous `2P` AMX screening (`2.72 TFLOPS`, `+128 B` padded `ld`) + 32-core Metal GPU sparse gather targets `128K-512K` & `30B+` models beyond our `8 GiB` RTX 3080.
- **Live Ping-Pong Comment:** `https://github.com/Moissanite-Labs/kernels/pull/51#issuecomment-8101270656` (`verify_apros_gate.py --dupes --strict 0/0` both locally `387d75bf9ca7` and live-fetched `3f86ef904960`, automated footer verified).
