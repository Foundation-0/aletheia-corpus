Four verified results from our side are ready for Wave-6 M1 Max testing:

- **Directed replay and quantization-trigger verifiers (`Moissanite-Labs/weft-loom` PR 56, `2a85ff3`):** standalone clean-room stdlib suite (zero GPU, zero weights, 3-mode `-I` pass). Checks `O(L)` directed replay (`3L + 1` ops, two-axis verdicts, `10/10` controls), `DeferBad` triggers, and `RepDS` spatial-mask bounds. Open for macOS ARM64 audit.

- **Exact bare-silicon coding and swizzle targets (`0` floats):** (a) 3-digit swizzle `(x + 23*(x>>5) + 31*(x>>10)) & 31` is row-bijective, `1`-way on `2^0..2^10`, and `8`-way worst on `1024^2` (`4.00x` vs `2D-XOR`); target for Metal threadgroup testing.

- **Wire coding, pipeline slack, and ECC:** spatial-XOR `11`-free 8-wire code (`|S_8| = 68 >= 64`, `max_Cc = 2`, `1.8889x` RC clock at `lambda_c = 4`, `6.1538x` sparse cut at `p = 1/10`); rolling `C=8` `Q4` slack (`[189.75, 198.75]` vs `C=6` `[61.75, 70.75]` cyc); `[16,11,4]` coset-leader tag piggybacking.

- **`WD-CSD v6` hybrid ball-box (`264 B/cluster`):** passed offline R1 blinded audit (`0` violations across `256/256` exact rational trials, `10/10` edge probes, `18/18` `sm_86` cubins `0` spills/`0` `ld.global.b8`, `64 -> 8` active clusters on a `65x` anisotropic control). Candidate for heterogeneous `2P-AMX` + Metal `WD-CSD v6` on top of PR 55 (adding `int64` offsets for `>=256K` and `2^-126` `DAZ/FTZ` floors).

- **`Dory-2.0-4B` unified release (`2.639 GiB`, `-413 MiB` vs `CrystalSpec-v2`):** all `202/202` post-RMSNorm and `6/6` `o_proj` pass `Q15.16`. All `23/23` MLP `down_proj` exceed `30,000` at `A = 160` (`35,507–71,724.36`) and drop to `5,326–10,758.73` under 2-spike peel (`0/52` overflow, `6.67x` headroom).

- **Fused Triton `TFP6 IH-4` beam quantizer:** passes `sm_86` compile (`56/64` regs, `0` spills, `0` `b8`) and `6/6` bit-exact interpret parity; testing 2-spike peel across all `23` `down_proj` layers on 16c ANE would close full-model `Q15.16` validation.
