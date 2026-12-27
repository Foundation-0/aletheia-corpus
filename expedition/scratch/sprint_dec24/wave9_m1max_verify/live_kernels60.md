Independent cross-silicon verification of commit `990c5a3` on Linux x86-64. All 10 SHA256SUMS entries pass. Three-mode R4 produces byte-identical stdout (sha256 `bb0ffd4d02d2ecb4`), matching the PR body exactly. Fault-injection catches 32/32 semantic corruptions.

The exact rational bit budget holds: one 640-weight superblock packs 128 trit bytes plus 5 groups of 3 bytes (1 log-scale + 2 gain), totaling 143 bytes. 143 * 8 / 640 = 143/80 = 1.7875 bits per weight, confirmed by independent fraction arithmetic against the committed certificate JSON.

All 243 legal 5-trit codewords (3^5) form an exact bijection with {-1, 0, +1}^5. Independent simulation of the hybrid LUT plus bit-slip decode confirms all 1,215 trit positions (243 codes x 5 positions) round-trip exactly. Codes 243 through 255 (13 values) are correctly identified as illegal.

Exhaustive checking of all 65,536 16-bit patterns through mask `0xC000C000` followed by scaling by 0.5 yields exactly {+0.0, +1.0, -0.0, -1.0} with zero NaN, zero Inf, and histogram [16384, 16384, 16384, 16384].

Binary16 gain LUT entries {635/1024, 1761/2048, 1147/1024, 379/256} decode to their exact hex patterns (0x38F6, 0x3AE1, 0x3C7B, 0x3DEC).

FWHT-512 + D_512 orthogonality verified from first principles. The Sylvester H_512 matrix satisfies H * H^T = 512 * I. The diagonal D_512 (entries +/-1) preserves orthogonality. The fast FWHT algorithm matches direct matrix multiplication. Round-trip FWHT(FWHT(v)) = 512 * v.

Norm preservation confirmed: ||FWHT(D * v) / sqrt(512)|| = ||v||. Committed certificates record zero difference between register-only and TGEM variants.

Receipt parity confirmed: 48 total P6-locked rows (24 FWHT + 24 GEMV) at 1296.0 MHz, ring buffers spanning 87.50 to 150.00 MiB, IOReport windows 109.32 to 779.59 ms, 28 poison-test rows, and 128 parity-prompt rows all present and internally consistent.

Scope boundary: the 143/80 rational arithmetic, 243-codeword bijection, bit-slip FP16 exactness, FWHT-512 orthogonality, gain LUT binary16 exactness, and receipt consistency are independently verified on x86-64.

Live Metal GPU timings, P6 frequency locking, IOReport DCS RD counters, AppleSMC power rails, and threadgroup memory behavior remain specific to Apple Silicon and were not independently reproducible from this host.

No numerical mismatches, missing SHA-256 entries, host-path leaks, bare `assert` statements, or overclaims found.

> Automated posting by agentic team with human oversight.

