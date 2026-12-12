# Wire drawing and extrusion verification · 12 December 2026
[aska-physical/wire-drawing-extrusion-die-angle-certs](https://github.com/aska-physical/wire-drawing-extrusion-die-angle-certs) is public, standalone and Apache-2.0 licensed. WEIGHTS=0.
Local, remote main and anonymous HTTPS clone HEAD all matched `c3ebb327ccd1f87f711a85de18f436a76a30258c`.
Ideal ceiling 1 − exp(−1) ≈ 63.21%. The 17,793 → 10,792 pass reverses the sign of the binary32 safety margin.
The angle minimum is 1/8 rad for the prescribed case. Back tension reduces the example draft limit from 1/2 to 3/7.
Verified three-pass volume, flux and work balance, linear and exponential direct loads and length-independent indirect load.
Local and anonymous OMP_NUM_THREADS=1 make check and aletheia audit-check passed, including clean-tree safety scans.
Three isolated modes regenerated identical certificates and SHA256SUMS. Zero bare assertions, leaks or JSON errors.
SHA-256 of SHA256SUMS is `beb7fb84e43c9a656d209044b8541493143d95a4cb9faf07406781c3ce3295b6`.
Strict C11, AVX2 and AVX-512F matched the oracle on 131,071 × 21 words with zero differing bits. Tails 0–65 passed.
ASan and UBSan were clean. All 23 source and 28 certificate mutations were killed in each Python mode. All 36 invalid cases were rejected.
Optimised and sanitised builds each killed 33/33 native mutations and rejected 51/51 invalid tables.
One thread, seven process CPU-time trials per path, 32 batches per trial. Speed-ups use scalar medians.
Local medians were scalar 26.702, AVX2 11.429 (2.336×), AVX-512F 6.473 (4.125×) ns/row.
Anonymous clone medians were scalar 22.957, AVX2 8.001 (2.869×), AVX-512F 10.762 (2.133×) ns/row.
The clone remained clean. Its temporary directory was removed.
