# Algebraic error-correcting codes

[Public repository](https://github.com/Foundation-0/error-correcting-bch-rs-certs) · main · Apache-2.0
Commit `bc2c5942a829bf4e1e90c499ff33a7ba1d62c442` matches the remote. Working tree clean.

- 388 records verified. All 9 Python files passed three isolated modes, 27 unit tests per mode (81 runs).
- 130/130 source mutants killed (85 changed results, 45 rejections). 1,422/1,422 corruptions rejected.
- GF(256) checked 65,536 products and 255 inverses. In 0x11b, 3 has order 255 and 2 has order 51.
- Six RS codes meet Singleton equality. 5,789 minors enumerated on four small profiles, Vandermonde proof for the two larger profiles. GF(17) Cauchy passed 126/126 minors.
- Berlekamp–Massey, Euclid and independent C Hankel decoding recovered 367/367 traces through [255,223,33]. Chien and Forney verified every correction.
- 8,850 admissible RS support pairs checked per implementation. Python swept 65,025 magnitude pairs at one fixed support.
- Extended Golay is self-dual. All 4,096 words give 1 + 759x^8 + 2576x^12 + 759x^16 + x^24. Corrected 2,325 masks and detected 10,626 quadruples.
- Hamming covered 128/128 and 32,768/32,768 vectors. BCH distances 5 and 7 verified.
- RS [8,4] miscorrected three errors to a word two symbols away. Punctured Golay decoded 0x63 to 0xae3. Both residual syndromes vanished.
- Zero differing bits over 814,188 output bytes in 102 layouts across scalar, AVX2, AVX-512F and automatic dispatch. C checked 248 layout/dispatch pairs.
- RS [24,16] encode/syndrome MiB/s measured 279.3/286.1 scalar, 4859.7/4337.2 AVX2 (17.40×/15.16×), 1261.9/1265.9 AVX-512F (4.52×/4.42×).
- Clean-clone `make check` passed strict C11, scalar fallback, ASan and UBSan. Peak child RSS 162,392 KiB (158.6 MiB), single-threaded, WEIGHTS=0.
- `aletheia audit-check` PASS on 21 files. Explicit parity audit passed 9/9 scripts. Zero leaks, bare assertions or bytecode caches.
- SHA256SUMS verified all 20 other tracked files.
