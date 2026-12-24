# Bell, CHSH, Tsirelson and GHZ certificates · 11 December 2026
[Public repository](https://github.com/Foundation-0/quantum-bell-chsh-tsirelson-certs) · Apache-2.0 · clean main · WEIGHTS=0
Remote SHA `19ac3272e2b2292d36ec9ea40525e8a090048c04` matched the local and anonymous clone heads.
Fresh anonymous clone in `/tmp` passed `OMP_NUM_THREADS=1 make check` in 17.198 s. Clone removed.
All three isolated Python modes passed with byte-exact regeneration of three certificates and SHA256SUMS.
All 16 local vertices attained |S| = 2, eight per sign. Zero violations. Verified 16 positivity and eight CHSH facets.
Fine’s 64 affine differences gave 56 positivity sums and eight CHSH slacks. Of 3,105 quarter-grid tables, 2,809 were local and 296 separated.
Four operator identities proved S² ≤ 8. All 16 rational quantum witnesses violated CHSH, with eight rank-two and eight positive definite Grams.
Verified 256 exact witness probabilities and 255 principal minors across the witnesses and PR box.
PR satisfied non-signalling with S = 4. A minor of −1 and eigenvalue 1−√2 obstruct the zero completion. A negative minor sum excludes every completion.
Werner boundaries were v = 1/3 for entanglement and v² = 1/2 for CHSH. GHZ gave parity −1 and M = 4 against 64 classical parities +1 and 32 scores per sign at ±2.
One binary32 collision between two exact tables falsely accepted both S² and the determinant for the outside table.
Strict C11, ASan and UBSan passed. All 8,195 rows × 20 words gave zero differing bits across scalar, AVX2, AVX-512F and the oracle.
Killed 163/163 mutations (100%). Python caught 33 certificate, 10 input and 9 source faults. Native caught 51 source and 60 single-bit faults.
Anonymous clone CPU medians over seven trials of 256 passes were 42,400 µs scalar, 7,086 µs AVX2 (5.98×) and 5,494 µs AVX-512F (7.72×).
`aletheia audit-check` PASS with 5/5 scripts and extended safety scan. Zero bare assertions, warnings, bytecode caches, leaks or safety findings.
