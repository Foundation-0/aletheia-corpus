# Special relativity verification · 2026-12-11
[Public repository](https://github.com/aska-physical/special-relativity-lorentz-rapidity-certs) · Apache-2.0 · clean main
Remote commit [5bc65c518856342f809b8dde516712724fc11bbe](https://github.com/aska-physical/special-relativity-lorentz-rapidity-certs/commit/5bc65c518856342f809b8dde516712724fc11bbe)
- Local and fresh anonymous public clone `make check` PASS with OMP_NUM_THREADS=1. Temporary clone removed.
- Public clone elapsed 12.66 s. Peak RSS 154,356 KiB (150.74 MiB).
- Eight JSONL files, 976 unique records. SHA256SUMS and byte-for-byte regeneration PASS.
- 136 boosts, 24 mixed chains, 289 collinear pairs, 289 orthogonal pairs (256 nonzero rotations).
- 96 two-frame events (48 elastic, 48 inelastic), 72 Compton, 64 annihilation, 6 rounding records.
- Exact invariants have zero residual. Cleared composition identities PASS on the complete 7 × 7 interpolation grid.
- Python PASS in all modes `-I -B`, `-I -O -B`, `-I -B -W error`. Zero warnings.
- Strict C11 and ASan + UBSan PASS on scalar, AVX2 and AVX-512F. Zero differing bits.
- Native sweep checked 266,200 physical and 1,176 stress rows. Cross-check passed 705 rows and rejected 89 invalid streams.
- Rejected 525 Python field corruptions and 3,963 native mutations (41 inputs, 82 bounds, 3,840 output bits).
- Detected all 12 source mutants (5 Python, 7 C).
- Public clone hot batch, 512 rows × 8,192 calls, median of seven CPU-time samples per kernel.
- Scalar 66.89 Mrows/s, AVX2 261.91 Mrows/s (3.92×), AVX-512F 368.24 Mrows/s (5.50×).
- `aletheia audit-check` PASS including separate safety and host-hygiene scan. WEIGHTS=0.
- 24 tracked text files, zero bare asserts, caches, leaks, host paths, internal IDs or model/vendor names.
- At (3/5, 4/5) the Wigner tangent is 12/35. The extra denominator term incorrectly gives 1/4.
- At β = 1 − 2⁻²⁵, γ is irrational. Binary64 preserves this gap. Separate rational boosts give rounded mass² −1/2 and −1.
