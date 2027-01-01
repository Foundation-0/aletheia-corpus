Erratum to the earlier intermediate receipt above: four modeling defects in `arithmetic_cost_selector.py` inflated the quoted Ozaki FP32 time (`3.76 ms`) and produced the `2.81e6 ppm` / `6.64e6 ppm` transfer-regret outliers on `cl06 512x512x512` (24 bits, reuse 16). All executed exact integer checks (0 discrepancies across Howell-Lafon-8, `Cl(0,6)`, Zorn, Cartan determinants, Schur, and Garner) are unchanged.

## Corrected model figures

- **Encode and CRT stage billing:** Non-RNS paths billed `encode_ops` as `O(MNK)` instead of `O((MK+KN)d)`, and `price_gpu_gemm` billed output bandwidth when `crt_ops = 0`. On `R`, `N = 1024`, 40 bits (`sm86_achieved`), fixing both moves rejected `ozaki_fp32` from `3.76 ms` to `1.91 ms` (`real_fp64` `13.27 ms`, 6-prime `split_int8_rns` `0.73 ms`, still rejected by the real gate).

- **128-bit `R` crossover (`N = 1024`, `sm86_achieved`):** Corrected 10-slice `ozaki_fp32` prices at `20.73 ms` against `2.05 ms` for 17-prime `split_int8_rns` (`10.1x` model ratio instead of `20.2x`).

- **SM86 `wide_rns_int16` repricing:** `int16_per_s` matched `FP32` with a `2^63` accumulator, whereas SM86 lacks an INT16 Tensor Core, `16374^2 > 2^24` breaks FP32 exactness, and `int32` IMAD limits `K`-tiling to `block = 8, 4, 2, 1` (`R`, Hurwitz, Dirac, `Cl(0,6)`).

- **Transfer-regret fix (`cl06 512x512x512`, 24b, reuse 16):** Pricing 15-bit primes at `INT8/4` (`2x2` INT8 TC emulation) makes 4-prime `split_int8_rns` win on all three cards (`27.46 / 1.93 / 0.93 ms` vs `54.73 / 3.81 / 1.81 ms` `int16` and `53.12 / 14.79 / 14.19 ms` `ozaki_fp32`), cutting that outlier's regret to `0 ppm`.

- **Omitted `packed_algebra_fp32`:** At `cl06`, 24 bits, `N = 64` and `N = 256` satisfy `k_eff * amax^2 = 8,388,608 < 2^24` (one exact real FP32 GEMM). At `N = 512`, `CL06_PACK_L1 = 8` pushes `k_eff * amax^2` to `2^24` (forcing 2-slice Ozaki), while `cl06_pack(a) mod p` absorbs that factor inside `[-125, 125]`.

## Additional verified exact bounds

- **Single-byte prime-power capacity (`362.83` bits):** Replacing odd primes `(3, 5, 7, 11, 13)` with `(243, 125, 49, 121, 169)` alongside lane `256` lifts 54-channel single-byte capacity from `341.88` to `362.83` bits (`2,027,025x` exact gain, zero extra INT8 lanes) with pairwise coprimality, `gcd(8, m) = 1`, and signed residues `<= 125`.

- **Universal ceiling:** This 54-channel pool equals `lcm(1..256)` and bounds every pairwise-coprime single-byte pool (verified in standalone Lean 4.37.1 `import Init` and Python `int`).

- **Shared-memory bank conflicts (row, col, diag, anti-diag):** On 32 banks, XOR `c ^ r` gives `(1, 1, 32, 32)` while affine `(c + 3r) mod 32` gives `(1, 1, 4, 2)` (sharp odd-slope lower bound). On any bank count coprime to 6 (such as 31), affine `(c + 2r) mod N` gives `(1, 1, 1, 1)`. These tile counts remain separate from algebraic MAC ratios and throughput.
