# Exact embedding retrieval certificates

- [Public repository](https://github.com/Moissanite-Labs/embedding-quant-matryoshka-certs) on `main`, Apache-2.0, WEIGHTS=0.
- Commit `b57f7bf3874b23d0832fa61ac78d9043f8bcd76d` verified by anonymous clone. Clean tree, 22 payload checksums passed.
- 473 records verified independently in Python and C11. The 471 integer records cover 32 energies, 135 margins, 96 binary, 96 ternary, 96 asymmetric and 16 rotations. Two more cover cosine drift.
- All 32 energy ladders were monotone at 16, 32, 64, 128 and 256 dimensions.
- Ordered top three (1, 3, 5) certified at all five widths with 90/90 comparisons. Online scoring requires trusted tail energies.
- 94/135 strict Cauchy–Schwarz certificates succeeded. Seven positive gaps reversed, including +1 to −1. Forged bounds rejected.
- Hamming–dot and ternary residuals were zero. The int8 L1 bounds were attained on both sides.
- Hadamard rotation took orthogonal spikes from zero Hamming distance to D/2 in 16/16 cases.
- Binary32 and bf16 each flipped top-1 from x to y at D=256, both after input rounding alone and under fully rounded arithmetic.
- All 9 Python files passed three isolated modes. 28/28 unit tests per mode, 159/159 source mutations killed, 742/742 distinct corruptions rejected by both readers.
- Native checks passed 531 dimensions. Python matched 46,320/46,320 scores per mode across scalar, AVX2, AVX-512F and automatic dispatch.
- At D=4096 and 4096 documents, binary/asymmetric speedups over scalar were 4.34×/32.01× for AVX2 and 3.63×/24.07× for AVX-512F.
- Clean `make check` passed strict builds, portable fallback, address and undefined behavior sanitizers. Single-thread peak child RSS was 146,420 KiB.
- `aletheia audit-check` PASS, 23 files. Zero leaks, caches or bare assertions. Safety and host hygiene scans also passed.
