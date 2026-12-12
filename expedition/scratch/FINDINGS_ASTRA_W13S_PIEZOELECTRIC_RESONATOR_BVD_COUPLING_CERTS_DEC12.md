# Piezoelectric resonator certificates · 12 December 2026

[Public repository](https://github.com/aska-physical/piezoelectric-resonator-bvd-coupling-certs) · Apache-2.0 · WEIGHTS=0
Remote `main` and anonymous clone both matched `0d01ca91682e2fe8e4ad031a49e7c1cc45388d94`.
Verified 12 theorems (44 polynomial identities), 4 counterexamples, 10 designs, 83 frequencies in three configurations and 6 material cases.
The terminal prefactor uses C₀ + Cₘ. With motional Qₘ the shunt merit is M = Qₘ Cₘ/C₀. M ≤ 2 excludes positive reactance.
The quartz case has C₀/Cₘ = 2048. Terminal reactance changes from +0.255516 Ω to −0.228075 Ω in binary32.
All three isolated Python modes passed, including byte-exact regeneration and SHA256SUMS.
Scalar, AVX2 and AVX-512F agreed pairwise and with the rational oracle on 26,931 rows × 15 fields with 0 differing bits.
Strict C11, ASan, UBSan and 31 short lengths passed. All 28/28 Python and 15/15 native source mutants were killed (100%). Rejected 736/736 binary32 bit flips.
Anonymous-clone CPU medians over 7 trials, 1,024 sweeps each, OMP_NUM_THREADS=1.
Scalar 170.054 ms · AVX2 59.933 ms (2.837×) · AVX-512F 60.104 ms (2.829×).
Fresh anonymous `make check` passed. The temporary clone was removed and the local tree is clean.
`aletheia audit-check` PASS on both trees, 5/5 scripts, 0 bare assertions, 0 warnings, 0 __pycache__, 0 leaks and 0 safety findings.
