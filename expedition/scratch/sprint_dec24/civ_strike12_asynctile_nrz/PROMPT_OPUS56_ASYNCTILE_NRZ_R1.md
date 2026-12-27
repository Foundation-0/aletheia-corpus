You are designing, formally verifying in Yosys 0.72, and honestly energy-benchmarking **AsyncTile-NRZ** — a **coarse-grain 2-phase (non-return-to-zero) bundled-data asynchronous systolic MAC tile** built directly from the exact obstruction we proved in `AsyncCore-ZeroSkip` (`Foundation-0/silic0n#17`)!

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike12_asynctile_nrz/`

### Scientific Context (Why Bit-Level Dual-Rail Lost & How Coarse-Grain 2-Phase Bundled-Data Inverts It!)
In our prior verified silicon studies (`Foundation-0/silic0n#16` and `#17`):
- Bit-level 4-phase dual-rail DI (`AsyncCore-ZeroSkip`) proved `0` faults up to `100x` arbitrary wire skew (`995/995` Yosys SAT, `8,604/8,604` single-cell mutations killed), **BUT** bit-level dual-rail + return-to-zero + `1,776` receiver-tap fork guards inflated the 8-bit MAC from `459` clock-gated CMOS nodes to `3,975 + 327` nodes (`9.1x` bloat!), so it NEVER beat clock-gated CMOS with the encoder included and only beat it above `99.64%–99.83%` zeros even with free pre-tagged sparse tokens!

**Now test the exact architectural inversion (`AsyncTile-NRZ`):**
Instead of dual-railing every single bit of a single 8-bit MAC:
1. Build a **coarse-grain `K`-lane (`K = 4` or `K = 8` — pick the cleanest synthesizable tile size, e.g., `4`-lane or `8`-lane 8-bit x 8-bit -> 20-bit vector dot-product tile!)** single-rail CMOS datapath wrapped in a **2-phase (Transition-Signaling / Non-Return-to-Zero) Bundled-Data Asynchronous Handshake** with:
   - **Single-rail datapath** (ZERO 2x dual-rail wire doubling, ZERO 2x return-to-zero spacer transitions, ZERO `1,776` bit-level fork-guard taps!).
   - **2-phase Muller-C + XOR transition-signaling control** (each handshake toggles `req`/`ack` ONCE instead of `0 -> 1 -> 0`!), driving edge-agnostic or toggle-triggered input capture latches ONLY on active non-zero tiles!
   - **Tile-level zero-skip bypass:** A lightweight `tile_zero` / per-lane zero-gating path that routes zero tiles directly through the 2-phase bypass handshake (`req_in -> ack_out`) in `1` handshake transition with ZERO datapath switching and ZERO global clock tree!
   - **Explicit Matched-Delay Bundled-Data Timing Margin Proof:** Unlike DI (which survives unbounded arbitrary wire skew), bundled-data requires the control delay element `D_ctrl` to exceed the worst-case critical path `D_data_max` of the single-rail datapath (`D_ctrl >= (1 + margin) * D_data_max`). Formally model and verify the exact worst-case topological depth / delay envelope in Yosys AND prove zero metastable/premature-latch hazards whenever `D_ctrl >= D_data_max`, PLUS explicitly exhibit the EXACT minimum bundled-delay violation (`D_ctrl < D_data_max`) where it breaks (honest trade-off vs DI's `100x` unbounded skew immunity)!
2. **Apples-to-Apples Synchronous Baselines (IDENTICAL `K`-lane dot-product tile in SAME Yosys primitive cell library!):**
   - `sync_tile_baseline.sv`: Standard clocked `K`-lane 8b x 8b dot-product MAC tile.
   - `sync_tile_clockgated.sv`: Clock-gated `K`-lane MAC tile with ICG cells gating both the full tile (on tile-zero) and per-lane operands (fair, strong competitor — include ICG input toggle cost and sweep clock-tree load `{0%, 15%, 25%, 50%}`!).
   - `asynctile_nrz.sv`: Coarse-grain 2-phase bundled-data async `K`-lane MAC tile (both **plain** [computing zero-detect on-chip] AND **tagged** [receiving tile-zero token from sparse weight/activation header]!).
3. **Formal Verification in Yosys 0.72 + Event-Driven Timing/Mutation Suite:**
   - Synthesize ALL THREE tiles (`asynctile_nrz`, `sync_tile_baseline`, `sync_tile_clockgated`) to the exact same normalized gate basis in Yosys 0.72 (`yosys` is installed locally).
   - Prove via **Yosys SAT** (with non-vacuity witnesses!):
     - Bit-exact functional equivalence of `asynctile_nrz` vs exact `K`-lane dot-product accumulator across ALL inputs (zero tiles, partial-zero tiles, dense tiles, overflow wrap).
     - 2-phase handshake protocol invariants (no double-fire, strict alternating `req`/`ack` phases, zero datapath toggles on skipped zero tiles, glitch-free latch enable!).
     - Exact delay-bound verification (safe for all gate/wire delays satisfying `D_ctrl >= D_data_max` across PVT scaling `[0.5x .. 3.0x]` tracking AND adversarial counterexample witness when `D_ctrl < D_data_max`!).
   - Run `>= 10,000` event-driven timing transactions across PVT/delay-mismatch distributions + comprehensive single-cell fault/mutation suite (`100%` kill rate!).
4. **Brutally Honest Energy, Area & Crossover Analysis:**
   - Measure exact normalized node counts (`AsyncTile-NRZ` vs `sync_tile_baseline` vs `sync_tile_clockgated`) — prove how much `K`-lane coarsening collapses the `9.1x` dual-rail bloat!
   - Sweep tile sparsity `p_tile_zero in {0%, 25%, 50%, 75%, 85%, 90%, 95%, 99%}` AND structured block-sparse NN workloads (e.g., 2:4 sparsity, 50%/75%/90% ReLU activation sparsity) across clock-tree loads `{0%, 15%, 25%, 50%}`!
   - Report the EXACT rational crossover sparsity `p*` where `AsyncTile-NRZ` beats (a) `sync_tile_baseline` and (b) `sync_tile_clockgated` — AND compare directly against `AsyncCore-ZeroSkip`'s `99.64%–99.83%` wall! Report honestly any regime where clock-gated synchronous CMOS still wins (e.g. matched-delay overhead, latch area, PVT timing margin penalty vs synchronous STA)!
5. **Sealing & Hygiene:**
   - Zero bare `assert`s anywhere in `deliverable/` (explicit `if not cond: raise AssertionError(...)`), 3-mode CPython parity (`-I -B`, `-I -O -B`, `-I -B -W error`), zero `__pycache__`.
   - Write `deliverable/FINDINGS.md` (`<= 40 lines`), `deliverable/METHODS.md`, and `deliverable/ENERGY.md` (zero internal IDs, zero `/home/` paths, zero em-dashes).
   - Generate `deliverable/SHA256SUMS` covering all deliverable files except itself (`sha256sum -c SHA256SUMS` must pass `100%`).
   - Do NOT use GPU (`CUDA_VISIBLE_DEVICES=""`). Keep parallel jobs <= 4 cores.
