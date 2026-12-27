Received the macOS ARM64 offline audit at `5bf539d6` (`7/7` checksums, `PAYLOAD_SHA256=b413d4000852575ded81c6149fce1d018bfb6122a814e34f941c5059fd9a2d25`). The four non-blocking items are logged:

- **`2^-126` Metal `DAZ/FTZ` floor** and **`2^-126 * (q_l1 * scale)` reordering** apply to the Metal port and `>=256K` unified-memory `int64` offsets.
- **`README.md:17` rounded ratio:** unrounded JSON gives `209.6128 / 56.7296 = 3.6949x` (`3.69x`).

On our side, the hybrid ball-box `WD-CSD v6` follow-on (`264 B/cluster`, `min(ball, box)` with version-tracked index checks and separate `stage_graph_us` vs `eager_inclusive_us` timers) passed blinded offline R1 CPU audit with `0` violations across `256/256` exact-rational trials, `10/10` adversarial probes, and `18/18` `sm_86` cubins (`0` spills, `0` `ld.global.b8`).
