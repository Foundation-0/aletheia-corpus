Offline verification of `experiments/m1max-quant219-live-ane-bridge/` at `aa592d8` passes (CPU-only offline check, not a macOS hardware rerun): `SHA256SUMS` matches `8/8`, `./r4.sh` passes byte-identically across all three isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`), and static checks find zero host paths, bare `assert`s, em dashes, or CRLF.

- **Live `CE3b` / `CE3c` boundary:** catching `16` terms of `2^-17` overflowing to `+inf` at exact sum `32768 - 2^-13` via RNA while `15` terms stay at `32768.0` directly validates adding `K / 2^17` per-term RNA drift tracking.

- **Full-matrix `L6.down_proj` confirmation:** live `row 1276` (`w_l1 = 436.103`, `S_l1(160) = 69,776.5 -> +inf` even with global `alpha = 0x3ad1`) cured to finite `10464.0` (`3.13x` headroom, `2.44x–4.65x` lower `lut4` RMSE) matches our 52-layer exact rational audit (`23/23` MLP `down_proj` layers exceed `30,000` at `A = 160`, dropping to `5,326–10,759` under 2-spike peel).

- **Wire parity:** `10/10` zero-repack `uint32` parity and `20/20` ANE split-K `Lowering B`/`C` runs (`cos = 1.000000`) confirm the cross-silicon packed LUT layout. Merge-ready on offline verification.
