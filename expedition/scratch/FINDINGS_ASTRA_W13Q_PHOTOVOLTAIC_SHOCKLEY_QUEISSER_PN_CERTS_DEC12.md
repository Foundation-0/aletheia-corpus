# Photovoltaic p–n junction certificates · 12 December 2026
[Public repository](https://github.com/aska-physical/photovoltaic-shockley-queisser-pn-certs) · Apache-2.0 · WEIGHTS=0
Remote `main` at `d0aa8976c87859e265f45ebf4b8224a3c45e0f46` matches the clean local tree.
14 theorems and 5 counterexamples across junctions (6/1), spectrum and strings (7/3), and precision (1/1).
A tenfold series resistance increase halves interpolated peak power. The smooth half-power crossing lies in (1, 21/20) Ω cm².
Anonymous clone passed `OMP_NUM_THREADS=1 make check` and was removed. All three isolated modes reproduced the certificates, plot and SHA256SUMS byte for byte.
Strict C11, ASan and UBSan passed. Scalar, AVX2 and AVX-512F had 0 differing bits on 8,191 × 12 outputs. All 31 invalid tables were rejected.
Mutation kills were 886/886 Python (16 formulae, 31 targeted, 839 field changes) and 9/9 native, both 100%.
Seven-trial CPU-time medians in µs per 512 sweeps from the anonymous clone, with speed-ups relative to scalar.

| Kernel | Scalar | AVX2 | AVX-512F |
| --- | ---: | ---: | ---: |
| Spectrum | 19,130 | 8,876 (2.16×) | 4,187 (4.57×) |
| Operating point | 4,900 | 2,552 (1.92×) | 2,299 (2.13×) |
| Tandem | 7,354 | 3,503 (2.10×) | 3,202 (2.30×) |
| Combined | 31,854 | 15,612 (2.04×) | 10,175 (3.13×) |

`aletheia audit-check` PASS locally and in the clone. Both scripts passed all three modes. 0 bare assertions, 0 warnings, 0 `__pycache__`, 0 leaks and 0 safety findings.
