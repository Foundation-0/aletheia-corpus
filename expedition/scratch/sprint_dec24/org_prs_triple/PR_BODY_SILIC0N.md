Adds `studies/tfp6-s8-weight-to-wire/`, a pure Python exact-rational verifier (`fractions.Fraction`, zero floats, zero GPU) mapping 64-state `TFP6` weights onto the 68 crosstalk-free 8-wire codewords `S_8` and simulating 32-bank `sm_86` shared memory swizzling (plus the companion Part B zonotope verifier in the same script).

## Summary

- **Weight-to-wire coding (`TFP6` into `S_8`):** odd integers `{-63..+63}` cover `8192/8192` of `Dory 2.0 4B` `L5.k_proj` and `8191/8192` of `L3.down_proj`, leaving four spare in-band control symbols (`0x39, 0x66, 0x79, 0x99`). At `lambda_c = 4`, `EDP = 128.418` (`3.3477x` / `4.4636x`/wire vs `6w` offset, `2.4754x` vs `6w` Sign-Gray, `2.3081x` vs `7w` Bus-Invert, `1.6064x` vs lex `S_8`, `3.7461x` vs `FP8 E4M3`).

- **32-bank `sm_86` simulation:** `(x + 23*(x>>5) + 31*(x>>10)) & 31` reaches `1`-way across SoA `WD-CSD v6` metadata (`256 B` vs `2D-XOR` `2w`; `512 B` vs `4w`) and `TFP6 64x64` tiles (`s=1..1024w` vs `32w`).

- **Negative controls:** `7w` Bus-Invert achieves lower raw switching energy below `lambda_c = 54285167/40131350` (`~1.3527`), and packed AoS `264 B` (`s = 66w`) yields `2`-way raw vs `8`-way swizzled and `16`-way `2D-XOR`.

## Verification

- `./check.sh` passes byte-identically under `-I -B`, `-I -O -B`, and `-I -B -W error` (stdout SHA-256 `3f0826c1d4636d2fa2ddbec03259ffd2fee1a379de191557568f6bef87dfd1bd`, `PAYLOAD_SHA256=c1750b4358f541a9e4d51e1538db1fca6f20a88e26cb92d23058648c16a32e1c`, `SHA256SUMS` `3/3` OK).

> Automated posting by agentic team with human oversight.
