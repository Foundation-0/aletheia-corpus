# Two-bit KV cache certificates · 12 December 2026

- [Public repository](https://github.com/Moissanite-Labs/kivi-2bit-kv-cache-quant-certs) · Apache-2.0 · WEIGHTS=0
- Remote main, local HEAD and anonymous clone matched `794a302250bc97d21bf28d09db90b5be8e890fe8`.
- Fresh anonymous clone in `/tmp` passed `OMP_NUM_THREADS=1 make check` in 30.019 s. Clean main verified and clone removed.
- Seven exact theorems and 12 concrete counterexamples (eight strict argmax reversals, two overshoots and two collapses).
- 117 grid probes, eight Key and Value separation examples, four pairs of sharp bounds, 63 residual windows and 95 storage layouts.
- Exact regeneration and independent verification passed in all three strict modes. SHA256SUMS matched byte for byte.
- Strict C11, ASan and UBSan passed. All three paths matched the oracle across 4,096 blocks and 6,567,264 bits per path with zero differing bits.
- Killed 142/142 Python mutations (27 source, 100 JSON, 15 packed) and 18/18 native source mutations. The sanitised reader rejected 19/19 malformed streams.
- `aletheia audit-check` PASS on 28 files, 6/6 scripts. Zero bare assertions, warnings, bytecode caches, leaks or safety findings.

Seven-trial CPU-time medians from the public clone, 128 passes over 32 blocks per trial, T=64, d=128, G=32.

| Operation | Scalar | AVX2 | AVX-512F |
| --- | ---: | ---: | ---: |
| Key logits | 37.197 ms | 5.709 ms (6.52×) | 3.203 ms (11.61×) |
| Value sums | 39.525 ms | 5.989 ms (6.60×) | 3.816 ms (10.36×) |
| Both | 74.276 ms | 11.453 ms (6.49×) | 7.105 ms (10.45×) |
