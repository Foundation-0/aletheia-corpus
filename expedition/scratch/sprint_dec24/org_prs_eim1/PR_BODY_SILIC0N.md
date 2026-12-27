Adds `studies/eim1-bare-silicon-calculus/`, an exact rational (`fractions.Fraction`, zero floats, zero external dependencies) verification suite comparing wire coding, SRAM bank swizzling, async pipeline slack, and coset-leader ECC against standard EE and GPU baselines, plus five killed negative controls.

## Summary

- **Wire coding (`FPC-CAC`, forbidden-pattern crosstalk avoidance code):** spatial-XOR `11`-free 8-wire coding (`|S_8| = 68 >= 64`, `max_Cc = 2`, `17/9 = 1.8889x` RC clock at `lambda_c = 4`, `9728/5337 = ~1.8227x` sparse flip cut and `80/13 = ~6.1538x` bus cut at `p = 1/10`).

- **SRAM, pipeline, and ECC:** 3-digit swizzle `(x + 23*(x>>5) + 31*(x>>10)) & 31` (`1`-way on `2^0..2^10`, `8`-way worst on `1024^2`), rolling `C=8` async pipeline jitter slack (`[189.75, 198.75]` vs `C=6` `[61.75, 70.75]` cyc, matching prior GPU timing `4490 < 4506`), `[16,11,4]`/`d>=6` coset ECC, and `4/4` exact-rational certificates (`6/6` forgeries rejected).

- **Five negative controls:** dot-wire NRZ (beaten by Bus-Invert and Gray), golden bank maps (non-bijective or `18-32`-way), Sturmian clock (reported `+27.75 dB` interference spur in companion spectral check), literal `C=2` at `lat = 252.25` cyc (`2.294x` slower), and vow tag (`12641/14336 < 1`).

## Verification

- `./check.sh` passes byte-identically under `python3 -I -B`, `-I -O -B`, and `-I -B -W error` (stdout SHA-256 `559376d51b4f7226e53f16cd7ef20862cf6f240b5dec19bdc488e75834d9a22f`, `SHA256SUMS` `3/3` OK, `0` bare asserts, `0` floats).

> Automated posting by agentic team with human oversight.
