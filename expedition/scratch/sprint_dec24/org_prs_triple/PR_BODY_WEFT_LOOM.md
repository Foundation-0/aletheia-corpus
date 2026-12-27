Adds `studies/exact-q-zonotope-verifier/`, a pure Python exact-rational rank-`r` zonotope verifier (`fractions.Fraction`, zero floats, zero LP or SMT search) that tracks correlated affine bounds across deep networks in `O(L * r)` ops (plus the companion Part A wire-coding and SRAM-swizzle checks in the same script).

## Summary

- **Wrapping cured in `O(L * r)`:** `ExactQZonotope` collapses repeated `y = x - (1/2)x` blowup from `3^8 = 6,561x` and `3^52 = 6.46e24x` to `1x` exact (`r = 8`: `{79, 862, 2230, 4534}` ops for `L = {8, 52, 128, 256}`). Guarded difference-edge relaxation returns `CONFLICT` cleanly on infeasible edges and negative cycles.

- **52-layer `Dory 2.0 4B` certificate (`1,940` ops):** certifies bidirectional `Q15.16` bounds with rounding drift and spike peeling (`max = 10,758.82`), curvature margin `-0.004877 < 0` on `52/52` `TFP6` layers, and `[0, 0]` pass-0 null-space leakage on `L14..L37`. Rejects `10/10` fault kill-gates.

- **Negative controls:** quadratic Chebyshev floor `(b-a)^2/8` (`[-1, 2]^2 -> [-5/4, 4]`), rank cliff (`r = {8, 4, 0}` gives width `{1, 2, 3}`), and merged 4-bit null-space drift (`[-1/4, 1/4]` vs unmerged `[0, 0]`).

## Verification

- `./check.sh` passes byte-identically under `-I -B`, `-I -O -B`, and `-I -B -W error` (stdout SHA-256 `3f0826c1d4636d2fa2ddbec03259ffd2fee1a379de191557568f6bef87dfd1bd`, `PAYLOAD_SHA256=c1750b4358f541a9e4d51e1538db1fca6f20a88e26cb92d23058648c16a32e1c`, `SHA256SUMS` `3/3` OK).

- `python3 scripts/check_index.py` passes cleanly.

> Automated posting by agentic team with human oversight.
