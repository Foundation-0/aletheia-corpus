# NF4 double quantisation verification
[Public repository](https://github.com/Moissanite-Labs/qlora-nf4-double-quant-certs) · Apache-2.0 · WEIGHTS=0
Remote `main` at `ba0ed32b8387972d93614c4a4cb94cea8f2c15b8` matches local and anonymous HEAD.
- Verified 9 exact theorems and 9 counterexamples in all three strict Python modes. SHA256SUMS and regeneration matched byte for byte.
- The full-group saving is 191/512 bits per weight, or 191/256 of the scale metadata.
- All 5 binary32 witnesses matched. Rational replay matched 512 blocks and 32,768 lanes.
- Strict C11 and ASan/UBSan passed. Scalar, AVX2 and AVX-512F differed by 0 bits over 8,192 blocks and 524,288 weights.
- Killed 36/36 Python mutations and 12/12 native mutations, with none skipped.
- Anonymous clone CPU medians over 7 trials with OMP_NUM_THREADS=1 were 42.400 ms scalar, 5.625 ms AVX2 (7.54×) and 5.215 ms AVX-512F (8.13×).
- Local and fresh anonymous `make check` passed. The temporary clone was removed.
- `aletheia audit-check` passed locally and on the clone, with 0 bare assertions, 0 warnings, 0 __pycache__ directories, 0 leaks and 0 safety findings.
