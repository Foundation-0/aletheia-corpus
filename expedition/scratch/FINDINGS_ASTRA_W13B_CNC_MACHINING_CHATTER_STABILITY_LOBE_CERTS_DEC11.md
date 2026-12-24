# CNC machining chatter stability lobes
- [Public repository](https://github.com/aska-physical/cnc-machining-chatter-stability-lobe-certs) · Apache-2.0 · WEIGHTS=0
- Remote `main` SHA `72f6baa439b6af77eaf5be68cb1291847f520b3d` matches the clean local checkout.
- 8 theorems with 19 checked polynomial identities and 2 exact binary32 counterexamples.
- The single-mode example certifies 12,000–15,000 rpm at 0.8 mm. Direct enumeration matched 285 fixed-speed decisions.
- A fresh anonymous clone passed `OMP_NUM_THREADS=1 make check` including all three isolated modes, byte regeneration, SHA256SUMS, strict C11, ASan and UBSan. The clone was removed.
- 34,510 grid points, including 32,712 matched to 3,072 speed intervals. Oracle, scalar, AVX2 and AVX-512F had 0 differing bits.
- Mutation kills were 16/16 Python and 12/12 native, 28/28 overall (100%).
- Seven-trial median CPU times in the clone were scalar 41,052 µs, AVX2 11,141 µs (3.68×) and AVX-512F 7,777 µs (5.28×).
- `aletheia audit-check` PASS locally and in the clone. 0 bare assertions, 0 warnings, 0 __pycache__, 0 leaks and 0 safety findings.
