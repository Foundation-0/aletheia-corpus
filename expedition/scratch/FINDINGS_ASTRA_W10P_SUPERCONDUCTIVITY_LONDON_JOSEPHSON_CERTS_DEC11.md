# Superconductivity verification receipt · 2026-12-11
[aska-physical/superconductivity-london-josephson-certs](https://github.com/aska-physical/superconductivity-london-josephson-certs) · public · Apache-2.0
Remote main `97d90d2882c8bb1993e7ed7b0610783616f690b7` matches the clean local tree and anonymous clone.
- Local and fresh public clone `make check` PASS with OMP_NUM_THREADS=1. Temporary clone removed.
- Clone wall time 10.22 s. Peak child RSS 142,088 KiB. Sampled process-tree peak 149,728 KiB.
- Seven JSONL files, 607 rows. SHA256SUMS and byte-for-byte regeneration PASS.
- Slab 76 (64 screened, 12 normal), 2,174 interior stencils, 2,250 currents, zero residuals.
- GL 55 (25 I, 5 boundary, 25 II), 270-point polynomial proof, 36 lower-field balances given line energy.
- Junction 135 (30 overcritical), SQUID 147, ring 144, binary32 traces 14.
- Python PASS in all three modes `-I -B`, `-I -O -B`, `-I -B -W error`. All 6,723 mutations rejected per mode.
- Strict C11 and ASan + UBSan PASS. Scalar, AVX2 and AVX-512F each checked 16,688 rows with zero differing bits.
- Detected 1,122 native corruptions and six compiled source faults. Rejected 43 invalid native cases.
- Python-to-C replay PASS on 857 London/GL and 291 Josephson/SQUID rows plus 12 invalid inputs.
- Clone benchmark medians over nine samples, 256 rows × 16,384 calls each. Speedups relative to scalar.
- London/GL scalar 1.129 ns/row, AVX2 4.490×, AVX-512F 5.960×.
- Josephson/SQUID scalar 4.126 ns/row, AVX2 5.726×, AVX-512F 6.314×.
- aletheia audit-check PASS including separate safety and host hygiene scans. WEIGHTS=0, leaks=0, bare asserts=0, caches=0.
- Direct binary32 retains signs at 1 ± 10^-5. Offset subtraction can erase or reverse them. Direct 1 ± 10^-8 rounds to 1.
- The interior mean vanishes for diverging thickness in penetration depths. The trapezoid also needs growing N.
