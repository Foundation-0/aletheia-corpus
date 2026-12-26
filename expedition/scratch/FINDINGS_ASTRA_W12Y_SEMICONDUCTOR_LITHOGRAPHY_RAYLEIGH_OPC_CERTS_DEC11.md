# Optical lithography certificates and verification kernels
[Public repository](https://github.com/aska-physical/semiconductor-lithography-rayleigh-opc-certs) · Apache-2.0 · clean main · WEIGHTS=0
Remote main, local HEAD and anonymous clone matched `344bfc3c83ddf62c8bb617e8275e9c9b45323ce4`.
Fresh anonymous clone in `/tmp` passed `OMP_NUM_THREADS=1 make check` in 10.764 s. Clone removed.
Verified 9 theorems and 4 counterexamples using integers and exact fractions. Optics 4 + 1, patterning 3 + 2, imaging 2 + 1.
All three strict Python modes reproduced three datasets and SHA256SUMS byte for byte.
Checked 15 Rayleigh settings, 55 pupil cases, seven interface traces and all 1,099 labelled simple graphs on one to five vertices.
Alternating phase restored contrast from 0 to 1. Stitches repaired both odd cycles. OPC restored both ends and eliminated the two-cell width bias.
At 23/32 − 2⁻²⁵, binary32 rounding moved both edges and changed the printed width from one cell to three.
Strict C11, ASan and UBSan passed. Scalar, AVX2 and AVX-512F had 0 differing bits across 8,195 combined cases and 32 unaligned lengths.
The rational cross-check matched 4,099 process cases, 376 colourings and 212 two-pass contour sites.
Python killed 1,248/1,248 mutations (1,234 values and 14 source edits). Native killed 585/585 (576 bit flips and 9 source edits). Total 1,833/1,833 (100%).
Seven-trial CPU medians over 8,391,680 combined rows per trial were 97.559 ms scalar, 16.474 ms AVX2 (5.92×) and 11.672 ms AVX-512F (8.36×).
PASS `aletheia audit-check` and extended safety scan on 27 files. Zero bare assertions, warnings, bytecode caches, leaks or safety findings.
