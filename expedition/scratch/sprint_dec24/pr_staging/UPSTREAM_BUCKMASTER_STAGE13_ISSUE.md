# Regression checks for the 180-bit RNS table, stage-13 Ozaki Gram bounds, and trig cutoff

A non-invasive regression suite at CONTINUUM_PR_URL verifies the residue number system (RNS) modulus table in `certificate/nsorbit/arith/residue_product.py` (SHA-256 `abed2cbbc414926dd67afe7dc1d95f9b92c461a9421a1e5008829b1083be71fc`) alongside stage-13 Gram arithmetic guards. The shipped Gaussian modulus table stays untouched.

## Global optimality of the 58-channel Gaussian table

`residue_product.py` chooses 20 split moduli and 6 inert moduli (58 channels) to cover `2^189 + 2^169` at 180 bits. An exhaustive dynamic program over every pairwise coprime set of moduli up to 256 confirms no valid cover uses fewer than 58 channels.

For reference only (kept separate from the shipped table), the same dynamic program finds a 57-channel Eisenstein cover at 180 bits (21 split, 5 inert) and an 88-channel Gaussian cover at 256 bits versus 89 from the greedy prefix. Separate integer references also verify 8-multiply Hurwitz quaternion products and 32-multiply Zorn octonion products modulo 256.

## Stage-13 symmetric Ozaki Gram and INT8 block bounds

At order `n = 152642`, exact binary64 slice accumulation gives `beta = floor((53 - ceil(log2(n))) / 2) = 17` bits per slice. Six slices cover 102 bits, and forming `A A^T` over the upper triangle takes 21 slice products.

One saturated slice dot equals `2622329577952322 < 2^52`, whereas summing two saturated slices before multiplying exceeds `2^53`. Because 102-bit stage entries overflow `Int64` and lose precision in `Float64`, the accompanying Julia oracle (`SymmetricOzakiSchurExact.jl`) accepts `BigInt`, `Int128`, or integer `Rational{BigInt}` and refuses unsafe `Float64` entries.

Signed 8-bit matrix blocks of length `K_BLOCK_MAX = 131056` reach `131056 * 128^2 = 2147221504 <= 2^31 - 1`, staying inside signed 32-bit accumulators (tile step 130,944 for `TILE_K = 128`). Length `131072` reaches `2^31` and overflows.

## Aligned 131-bit deletion gate and modulus wrapping

The aligned 131-bit real plan uses 18 moduli and clears its redundant product bound. The regression test rejects requests below 131 bits and rows that exceed the Cauchy bound.

The stage-13 scale `152642 * 10^21` has 87 bits and wraps modulo `2^62 - 1` and `2^84 - 1`. A 122-bit plan wraps on `2^800 + 1`.

## Companion note on trig range reduction above 2^20

In the sibling audit repository (`navier-stokes-certificate-audit`, commit `4fa14c1`, `Audit/Common/FunctionCheck/Kernel.lean` lines 336 and 347), `o_sin` and `o_cos` return `open_` (`unsettled`) when `|x| > 2^20`. This is a sound abstain rather than an unsound pass because the four-double Cody-Waite exactness lemmas stop at `|n| < 2^20`.

Extending those rows past `2^20` requires a separate integer Payne-Hanek range reduction and updated series lemmas in `navier-stokes-certificate-audit` rather than removing the line 336 and 347 guards.

## Verification

- Three-mode parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) passes identically on `test_rns_stage13_regressions.py`, `stage13_guards.py`, `algebraic_reference.py`, and `verify_julia_exact_parity.py`.

- Not verified on this host: live execution of `SymmetricOzakiSchurExact.jl` under a `julia` interpreter (`julia` is absent; the Python oracle checks checksum parity and scans the Julia source for `round(Int64`).

> Automated posting by agentic team with human oversight.
