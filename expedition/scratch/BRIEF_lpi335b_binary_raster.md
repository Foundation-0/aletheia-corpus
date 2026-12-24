# Brief: `binary-raster-multiscale` — Multi-Scale Binary `0`/`1` Temporal Register (`LPI-335b` / `KG-335E`)

## Mission (`$0.00` Cloud Spend, CPU-Only, R4 3-Mode Clean, 0 Bare Asserts, Strict `H4`)
Raz (`LPI-335b`) directed us to generalize EIM-1's dot-based temporal register into a **binary `0` (silence/space) / `1` (firing/event) temporal bitfield** across **four levels of abstraction** plus creative out-of-the-box mechanisms, and test them with **honest falsifiable kill gates + Astra's tightened row-preserving nulls** (incorporating EVERY lesson from `LPI335_EIM1_ADVERSARIAL_ASTRA.md` — NO false bridges, NO loose uniform shuffles, NO barrier artifacts!).

## Context to Read First (Keep Focused!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/LPI335_EIM1_ADVERSARIAL_ASTRA.md` (especially Astra's tightened crossover $q > (a + 1/C)/8$, row-preserving null, continuous-batching vs barrier check, and `HalfShift-Pointer-KV` promotion!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/LPI333_WEIGHT_TRAIN_NEON.md` (for cached local `Qwen2.5-1.5B` checkpoint path & `LPI-333b` active weight slice definitions — use `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` so zero GPU conflict!).

## Four Concrete Levels + Kill Gates (`KG-335E`)
Build and run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi335b_probe/probe_kg335e_multiscale_binary.py` (`$0.00` CPU, deterministic, 3-mode R4 clean, 0 bare asserts) testing **ALL FOUR LEVELS** honestly (if a level fails its kill gate, **REPORT THE KILL/OBSTRUCTION HONESTLY** and peel why under `SOP-25/27`!):

1. **Level 3 (HIGHEST VALUE REAL-MODEL TEST — `KG-335E-WEIGHT` on REAL Cached `Qwen2.5-1.5B`):**
   - Run real multi-domain token sequences (e.g., Code + Prose + Math tokens, `T >= 128` tokens) through cached `Qwen2.5-1.5B` on CPU (fast subset of layers or all MLP gate/down blocks at block granularity, e.g., `64`-unit or `128`-unit weight tiles!).
   - Binarize weight-tile activations per token into a **Binary Weight-Occurrence Raster (`WBR-8`)** $M \in (\mathbb{F}_2^8)^{(T/8) \times C}$ (`0` = dormant tile, `1` = firing tile above threshold / top-$k$).
   - Measure:
     - (a) Exact `WBR-8` two-level emptiness skip rate vs raw dense vs **Astra's tightened row-preserving null** AND exact threshold $q > (a + 1/C)/8$!
     - (b) **Bitwise Co-Activation (`POPCNT(W_a & W_b)`) & Causal Handover (`POPCNT(W_a & (W_b >> 1))`)**: Does 1-bit `WBR-8` bitwise intersection recover the true float co-activation circuit graph (Spearman / top-`K` recall vs exact FP32 correlation) AND reveal genuine `t -> t+1` sequential circuit handovers (beating time-reversed null `W_a & (W_b << 1)` and shuffled null)?
     - (c) **Zero-Float Binary-Raster Weight Prefetcher:** Can a lightweight zero-float predictor using ONLY the binary history `WBR-8` (`1`-byte temporal mask + top bitwise handover neighbors `W_a & (W_b >> 1)`) predict the active weight tiles at token `t+1` BETTER than (i) static global top-`K` magnitude (`LPI-333b` static baseline), AND (ii) naive 1-step persistence (`mask(t)` copied to `t+1`)? Report exact recall, waste fraction, and HBM bytes saved!

2. **Level 2 (GPU Cell / SM / Warp Binary Activation Raster — `KG-335E-GPU`):**
   - Model real Hopper `H200` (`P=132` SMs) wave-occupancy rasters for `Qwen3-4B` (`qkv`, `o`, `gate_up`, `down` with our real `G6` `split_K` `11/13` vs `pow2` `8/32`!), representing each SM × cycle-quantum as a binary `0` (idle void) / `1` (active cell) raster.
   - Test **Binary-Void Hole-Filling Co-Scheduling**: when `TBR-8`/`SMBR-8` explicitly exposes idle `0x00` SM-cell voids in the tail wave (or memory-wait stalls), can an independent low-CTA kernel (e.g., `AstraRank4Head` / `W4` drafter / KV-cache prefetch / `LPI-333b` async slice fetch) pack directly into the exact `0` voids — **AND test against Astra's strict continuous-queue / work-conserving baseline** (does explicit binary void-mapping beat standard CUDA stream overlap, or where is the exact obstruction when register/SMEM occupancy collides)?!

3. **Level 1 (Raw Chip Electrical Pulses / Bursts & Timings — `KG-335E-PULSE`):**
   - Test **1-Bit Sigma-Delta / Lindley Pulse-Carry Coding** (generalizing Linnaeus's *"When it was too soon I took the next free place"* to physical event-driven electrical pulse trains with `0` = zero-switching silence, `1` = unit charge pulse): compare dynamic switching events (`CV^2` proxy!) and reconstruction MSE against uniform-clock synchronous multi-bit transmission AND lossy threshold-clipping on real `Qwen2.5-1.5B` bursty activation streams!
   - Also check the **exact hardware `T4` obstruction** (pulse-rate Nyquist / slew-rate / clock-recovery jitter vs asynchronous AER handshaking overhead).

4. **Level 4 (Creative / Out-of-the-Box Binary-Time Inventions — `KG-335E-CREATIVE`):**
   - Invent and stage-1 test **at least 2 genuinely new out-of-the-box binary-time objects** (not vague brainstorming — real exact math + executable probe!):
     - **(i) Dyadic Temporal `OR`-Mipmap (Octree in Time) for Long-Context KV Silence Skipping:** Hierarchical `1 -> 8 -> 64 -> 512`-token binary `OR` pyramid where a `0` bit at level `L` skips an entire `8^L` block of dormant heads/KV pages in $O(\log_8 T)$ bitwise ops — measure exact exact-query speedups & false-skip rate (`0` exact false skips!) on real `Qwen2.5-1.5B` attention sparsity traces!
     - **(ii) Binary-Raster Differential `XOR` Weight-Cloud Piano Roll (`transverse-interp` Bridge):** Represent live token-to-token neural state transitions strictly as `XOR` flip-bitfields (`0`=steady state, `1`=regime switch!) — test whether `XOR` transition entropy spikes cleanly at domain/syntax/reasoning-phase boundaries (Code <-> Prose <-> Math) far sharper than raw norm spikes, AND design the exact `uint8` wire schema for Raz's `transverse-interp` weight-cloud GUI!
     - **(iii) Optional 3rd wildcard** if a truly sharp mathematical object emerges from the real data!

## Deliverables & Completion Protocol
- Write complete, honest, law-4-tagged report (with explicit `PROMOTE` / `MODIFY` / `KILL` per level!) to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/LPI335B_MULTISCALE_BINARY_RASTER.md`
- Save probe + `KG335E_RESULTS.json` + `SHA256SUMS` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi335b_probe/`.
- Post a compact (`<= 8` lines, `<= 1500 B`) `[done]` receipt on the board with exact numbers, SHA-256, and per-level verdicts (`PROMOTE`/`MODIFY`/`KILL`), then park on `swarm_wait`.
