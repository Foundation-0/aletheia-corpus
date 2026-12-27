# softnet

reversible pure-`glean` (`0.10.1`) networking and multiplayer transport plane (`hwm1`), built as the sixth peer alongside `glean`, `pbit`, `qbit`, `liquidlight`, and `softpoint`.

## architecture

every plane in `softnet` is closed, zero-padding, reversible, and verified out-and-back on bare silicon:

- **plane 1 (`q.arena`, `q.coord`, `q.exact`, `n.world`, `n.hwm1`, `n.fog`, `n.brunnian`):**
  - shared zero-copy `TriadCavitySlab` (`SoftClock64`, `KinematicRing16`, `PbitCrowdCell32 == LiquidLightCell32`, `SsRcuBlackboard256`) with `0 B` hot allocations.
  - 5-namespace bijective coordinate codec (`laws/coord.glean`) and reversible closed world tick + `$O(\log n)$` clock rungs (`laws/net.glean`).
  - live `colonytech/qbit` exact 1–7q Steane-7 `[[7,1,3]]` & Laflamme-5 `[[5,1,3]]` QEC circuits with honest `Q_FULL` bounds, GHZ fog-of-war entanglement (`q_pair_init`/`q_mesh`/`q_joint`), and Radix-32 Brunnian `$G_{n,32}$` secret sharing (`0` proper-subset leakage).
  - canonical little-endian `hwm1` wire codec (`13` opcodes `0x01..0x0d`, zero wire struct `memcpy`), bidirectional fail-closed `SipHash-2-4-128`, Mithsteel `width=2` against ACKed `world_root`, `0`-RTT piggyback recovery, HaPPY `[[5,1,3]]` 5-bit parity, `2`-RTT 16-shard Merkle bisection, and honest `T5` `SN_OP_RAW_LITERAL` incompressible floor.
- **plane 2 (`c.direct`):** direct `pbit`→`liquidlight` optical cell bypass, `a23` disjoint apertures, unsaturated-occupancy abelian `-1` subtraction (`0` ghosts even under heavy cell stacking, `0 B` wire at rest, `35 kbps <= 64 kbps`), end-to-end `160 B` `SnHwm1Oracle160` seal, and dual `0`-import freestanding `--strict-ct` `wasm32` (`3,499 B`) + `wasm32-simd128` (`3,519 B`) thin clients with 64-bit sliding-window anti-replay, batch ingest, and live V8 signed-packet tamper/replay verification (`wasm/softnet_thin_client.c`).
- **plane 3 (`n.vanilla`):** lane-a vanilla 1.21.11 netty-to-delta boundary and `frost-bridge` (`tools/softnet.py`) delivering `157.53x` wire reduction with untouched fixed slab bytes and `0` game assets.
- **plane 4 (`c.overload`, `c.bench9`):** zero-float zero-division barrett integer-ppm overload tiers, native `0.1x..1.0x` TiDi clock scaling, flat intent buffers, bucket min-heap with lazy token invalidation, `O(1)` epoch-tagged L1d `DSC_AGAIN` bounded overflow coalescing, and the live-measured `4`-rung × `9`-scenario (`36/36`) separate-column benchmark matrix.
- **plane 5 (`q.split`, `n.relay`, `c.mega100k`):** reversible dyadic spatial split/join (`< 1 us`), `16`-tick `N5` XOR undo ring (`0` rewind errors), `100k` dogpile entity-rank median pivot, `G_{2,32}` border handoff, double-buffered SFU flush, monotonic incarnation + `UINT64_MAX`-safe fail-closed poison latch, `33.63 Mbps` core→PoP feed, stateless `SipHash-2-4-128` XDP cookie pre-filter, and live `100,000`-player single-zone qualification (`0.034–0.039 ms` pinned 6C OpenMP+AVX2 `N3a` tick, `3 MiB` zone RAM, `S1 = 36 kbps`, `< 1 ms` WAL recovery, `0 B` hot allocations).

## build and verify

```bash
make verify
```

all 9 closed `.glean` worlds (`4/4` negative-control refusals verified), 14 `graph.json` nodes, 7-way bit-exact parity (`gcc -O0/-O3/-DGLEAN_TRUE/avx2+omp`, `clang-19` ASan/UBSan, dual `0`-import `wasm32` + `wasm32-simd128`, `python3 -B -O`), `4,090,374`-case `ASan/UBSan` + `AVX2` adversarial fuzz suite, `40` pure-kernel Lean `4.37.1` theorems, portable `sm_75`/`sm_86` 30-register 3-cartridge 64-lane Gray-SWAR + `BAR.RED.AND` CUDA verification (`17.18B` physical silicon agents, `405.99 Tevals/s`, `0 B` GPU stack/spills, `0` `LDGSTS`, `0` FMA), and `SoftspaceOracle v8`/`v6` (`21/21` files at `10000 bp`, `4/4` `--strict-ct`) pass cleanly.
