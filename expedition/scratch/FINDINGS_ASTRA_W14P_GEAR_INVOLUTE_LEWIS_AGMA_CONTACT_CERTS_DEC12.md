# Involute gears and planetary trains · 12 December 2026
[Public repository](https://github.com/aska-physical/gear-involute-lewis-agma-contact-certs) · Apache-2.0 · WEIGHTS=0
Local, remote main, remote HEAD and anonymous clone matched `59edc5e00afe6654768bf19fbd2e5124e63c718b`.
- The 24/48 pair retains a signed ratio of −2 during contact. The contact ratio falls from 1.567 through 1.293 to 0.984.
- Full-depth rack thresholds are 18 teeth at 20° and 32 at 14.5°. A shift of 1/100 clears 17 teeth at 20°.
- Fourfold loading takes Lewis bending from 96 to 384 MPa, modified bending from 180 to 720 MPa and contact from 390 to 780 MPa.
- Exact safety 79691775/79691776 falls below one. Binary32 gives a false pass at 8388609/8388608.
- Sun/planet/ring 25/20/65 gives Willis ratio −13/5. Three planets fit and four miss by half a pitch. Net torque and power are zero.
- Local and anonymous `OMP_NUM_THREADS=1 make check` passed. All three isolated Python modes regenerated three certificates and SHA256SUMS byte for byte.
- Strict C11 scalar, AVX2 and AVX-512F each matched 3,045,760 bits across 95,180 rows in both optimised and ASan/UBSan builds, with 0 differences and tail lengths 0–47 checked.
- Killed 100% of injected mutations, 27/27 Python source, 223/223 certificate leaves and 42/42 native cases per build from 30 source edits.
- Rejected 29 mathematical fixtures, 15 malformed documents or manifests and 80 invalid native tables per build.
- Anonymous seven-trial CPU medians for 4,064,162 rows were scalar 164.231 ms, AVX2 25.060 ms (6.554×) and AVX-512F 15.448 ms (10.631×).
- `aletheia audit-check` PASS locally and anonymously, including both scripts and the safety scan. Zero bare assertions, caches, leaks or safety findings. Temporary clone removed.
