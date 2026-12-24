# Composite laminate verification receipt
[Public repository](https://github.com/aska-physical/composite-laminate-clt-tsai-wu-certs) · Apache-2.0 · WEIGHTS=0
Remote main `10f92e10b1fcafc41e6c5e60d3704efa908af5ab` matched the clean local and anonymous checkouts.
Verified 7 theorem certificates and 8 counterexamples using exact integers and fractions.
The free saddle requires unequal expansion. The singular Tsai–Wu wall and indefinite hyperboloid have distinct unbounded rays.
Anonymous `OMP_NUM_THREADS=1 make check` passed all three isolated modes, byte regeneration, SHA256SUMS, C11, ASan and UBSan. Temporary clone removed.
Scalar, AVX2 and AVX-512F had 0 differing bits per comparison across 4,096 schedules, 32,768 ply faces and 23,472 distinct stresses.
Python killed 1,134/1,134 mutations (1,120 field changes and 14 source edits). Native killed 12/12. Both achieved 100%.
Seven-trial CPU medians per 786,432 schedules were 59.941 ms scalar, 13.783 ms AVX2 (4.349×) and 9.722 ms AVX-512F (6.166×).
`aletheia audit-check` PASS in both checkouts, 4/4 scripts across three modes, 0 bare assertions, 0 warnings, 0 __pycache__, 0 leaks, 0 safety findings.
