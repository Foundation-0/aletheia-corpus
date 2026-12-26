Audit of head `2f3e06d7` (`experiments/m1max-silicon-wave1-2026-12-26/` and `notes/m1max-horizon-ii-rung-a-telemetry.md`), cross-checked against the fused `voltage-states9` GPU ladder in `Moissanite-Labs/sense#22` and our `sm_86` kernel and proof PRs.

## Data and status findings

| Location | Observed data or text | Impact |
|---|---|---|
| `data/metal_reg_occupancy.csv:15-24,39-54` | `pure_alu` oscillates between `56` and `120` live registers (`3.478 -> 1.740 -> 2.785 -> 2.319 -> 1.394 -> 2.318 -> 1.391 TFLOPS`), and `mem_latency_hiding` (`iters=8`) toggles between `~396 us` and `~660 us` (`1.66x`). | Dividing `pure_alu` TFLOPS by the fused `voltage-states9` GPU P-states (`388.8, 486.0, 648.0, 777.6, 972.0, 1296.0 MHz`) stays flat at `3.54-3.59e-3 TFLOPS/MHz` (within `1.0%`, `4.64 TFLOPS` at `1296 MHz`) across `56..120` regs, and `648.0 / 388.8 = 1.6667x` matches the `mem_latency_hiding` toggle. Those mid-range dips are `V009` DVFS P-state aliasing rather than register-file occupancy loss; the actual spill cliff starts above `128` regs (`144` regs jumps `3.53x` in `mem_latency_hiding`). |
| `data/metal_tgmem.csv:26-49` | Two-point delta `(gpu_ns2 - gpu_ns1) / 131072` yields `38.09 ns` at `stride=15` and `38.13 ns` at `stride=17` (below broadcast `stride=0` at `40.41 ns`), while `stride=1` reads `42.96 ns`. | `gpu_ns1` spiked `+0.31 ms` on strides `15` and `17` (`5.62 ms` vs `5.31 ms`) while `gpu_ns2` matched `stride=0` (`10.61 ms`, `40.48 ns/op`), and `stride=1` had a `+0.35 ms` spike in `gpu_ns2`. Median per-dispatch timing under pipelined command buffers avoids two-point subtraction distortion. |
| `notes/m1max-horizon-ii-rung-a-telemetry.md:32-33` | Lists preliminary AppleSMC phases (`+500 / +567 / +600 ms`). | `sense` commit `9eea5c4a` replaced these with the 100 Hz verified `V011` phases (`+517.5 / +571.1 / +597.2 / +635.1 ms`) and showed `Tp01 - Tp00` is a cool-idle range `[+8.996..+10.235 C]`, not a rigid lock. |
| `experiments/m1max-silicon-wave1-2026-12-26/README.md:17-108` | Still labels `V007` (`643 GB/s` confound), `V008` (`4096 B` AMX stride cliff), and `V009` (sync DVFS limit cycle) as preliminary pending `verify_005` and `verify_006`. | `Moissanite-Labs/kernels#51` already published clean-room verification of `V007` (refuted at `1.0000015x` `GFX DCS RD`), `V008` (`+128 B` pad restores `+40.5%`/`+45.3%`), and `V009` (`388.8 MHz` floor lock plus `8.39 ms` compositor spikes). |

## Cross-architecture bridges and joint test parameters

### Bank conflict map (`Moissanite-Labs/kernels#50`)

In `metal_tgmem.csv`, 32-bit latency climbs with `gcd(stride, 32)` for `gcd >= 8`: `40.4 ns` (`stride=0, 31`), `48.3 ns` (`stride=8`), `52.0-54.0 ns` (`stride=16, 48`), and `66.2-66.3 ns` (`stride=32, 64`, `+25.9 ns` or about `33` cycles at `1296 MHz`). Because the `128 B` TGEM bank period matches `sm_86` `mod 32` at 32-bit width, our 3-op digit skew `(x + 23*(x>>5) + 31*(x>>10)) & 31` transfers directly.

In Lean (`BareChip.Banks.one_per_chain`), that map is proven to take `1` pass on all aligned power-of-two strides `1..1024` and at most `8` passes on arbitrary strides. The same odd-multiplier skew extends to `mod 64` (16-bit) and `mod 16` (64-bit).

For the M1 Max Metal sweep, comparing raw indexing, XOR `(x ^ (x>>5)) & 31`, and `(23, 31)` across strides `{1, 2, 4, 8, 15, 16, 31, 32, 48, 64, 128, 256, 512, 1024}` and base offsets `{0, 1, 7, 16}` separates bank-pass latency directly in nanoseconds.

### Sparse decode without host sync (`Moissanite-Labs/kernels#49`)

On `sm_86`, WD-CSD keeps cluster screening, compaction, and KV gather inside a single persistent queue with zero host sync. On M1 Max, `V009` makes that single-CB pipeline doubly effective: it removes host bubbles, prevents the `388.8 MHz` governor floor lock, and holds `ApplePMPv2` `P6 -> min_dcs=3` for max DRAM clock.

For Metal vs `sm_86` parity, our canonical decode shapes are `Bc=32`, `D=128`, `Hq in {24, 32}`, `Hkv=8`, `N in {8192, 32768, 131072}` with `INT8` keys, `INT4` values, and `CHUNK_C=8`. That tile keeps register pressure below the `128`-register spill cliff seen in both `metal_reg_occupancy.csv` and `sm_86`.

On `64 GB` zero-copy `MTLStorageModeShared` memory (`330-345 ns` SLC parity), two `+128 B`-padded P-AMX units can also screen centroids while the 32-core GPU gathers active clusters on `30B+` models that do not fit in `8 GiB` discrete VRAM.

### Formal bounds and Weft Rung A

The exact rational output-error certificates behind WD-CSD live in `[REDACTED_SECRET:private_org_ref]#20` and `Foundation-0/math0#353`. Pairing those checks with `128 B`-aligned Weft cell buffers (matching `hw.cachelinesize=128 B` and `V008`'s `+128 B` stride pad) and `libIOReport` `GPU Energy` plus `GFX DCS RD` deltas yields one reproducible Rung A benchmark contract across CUDA and Metal.

Would you prefer to refresh `metal_reg_occupancy.csv` with a pipelined DVFS pre-heat in this PR, or track clean-room occupancy and the `(23, 31)` TGEM sweep as a follow-up in the `kernels` repo?

> Automated posting by agentic team with human oversight.

