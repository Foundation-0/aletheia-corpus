# photonics-abcd-certs verification receipt
Local repo `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5q-photonics-abcd-certs` on main, clean, no remote or push. MIT, 2026 aska-physical Contributors.
Commit `998b8023f43e90ce7e6a003ad5f2c48047af3e9e`
SHA256SUMS SHA-256 `5dbed777a227666581ed511d6ab888909dc76d0209bae978d24b15aaf4be2e5f` with 34/34 files verified.
10,122 records = 122 certificates (34 interfaces, 41 stacks, 25 ray and cavity, 22 polarization) + 10,000 joint sweep points.
Fresnel s/p power balances, Brewster p zeros, TIR unit phases and three critical brackets at ±1/10⁷ passed.
Stacks of 2, 4, 8, 16 and 32 layers, three AR zeros, DBR law through 32 pairs, 12 matched defects at T=1 and two flanks at T<1/20 passed.
Seven stable cavities preserve the quadratic invariant. Python traced all seven for 1,000 trips each. C traced five periodic cases and proved all seven by pullback.
Confocal leg order four, round trip −I. Gaussian fixed points and the upper stability bracket at ±1/10⁷ passed.
11 pure Jones trains, six rank 2–4 depolarizers and five negative Cloude eigenpairs passed. Sweep had 7,071 gap points and 5,000 stable, one marginal, 4,999 unstable cavities.
Four isolated Python modes (optimization and warnings as errors toggled), C11 -O3 and ASan/UBSan produced identical SHA-256 and count.
`59a9704bd48ae30457e91db623023ca6a881010d65503279f5d4cbd305c3bf81  10122`
Clean make check passed. Each C build matched 3,628 SHA-256 comparisons and rejected one length overflow.
Mutants killed 3,362/3,362 (100%) = 3,330 records + 16 Python source + 16 C source. Zero sanitizer diagnostics.
Median C speedup over five runs was 49.62× on certificates, 13.77× on sweep, 22.68× combined (2,825,917,958 ns Python vs 124,585,998 ns C).
Peak RSS 65,800 KiB including build and audit, 19,696 KiB for parity. OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES="".
32-pair binary64 det−1 = 4.611686018427388e+18 and R+T−1 = 2.220446049250313e-16. Both exact errors were zero.
Law-4 novelty tag — N0 optics/physics, N1 engineering candidate for independent cross-language exact certification. WEIGHTS=0.
