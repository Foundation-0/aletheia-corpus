# Exact SDP certificates · 11 December 2026

[Foundation-0/convex-sdp-duality-certs](https://github.com/Foundation-0/convex-sdp-duality-certs) is public under MIT on `main`.
Local, remote and fresh clone agree on `bd99103e5006ee0abe74c77a563ddfbc5a2e2985`.

- Verified 24 records covering 6 SDP, 7 Max-Cut, 4 Lovász theta and 7 SOS claims.
- C11 independently verified 16 optimal and 2 feasible rational pairs. Python checked all symbolic and algebraic proofs.
- All 70 unit tests passed in each of three isolated modes. All 17 Python files produced identical stdout across modes.
- Killed 192/192 targeted mathematical mutations and 1,448/1,448 C frame mutations. Rejected 720/720 corrupt records.
- The 3×3 SDP has p* = 1 and d* = 0. Facial reduction restores 1 = 1 on the minimal face.
- The 2×2 infimum is 0 along 1/k. A determinant of −1 excludes attainment. Only dual strict feasibility fails.
- Goemans–Williamson optima on C₃, C₅, K₄, K₃,₃ and Petersen are 9/4, 5(5+√5)/8, 4, 9 and 25/2. Cuts are 2, 4, 4, 9 and 12.
- Lovász bounds give 2 < √5 < 3 for C₅ and 4 = 4 < 5 for Petersen. C₇ and C₉ use exact cubic fields.
- The Motzkin multiplier gives three squares with zero residual. A forced −3 Gram diagonal and a moment pairing of −1 independently rule out SOS.
- Binary64 gave pivot +2⁻⁴⁹ at determinant −10⁻¹⁴ and spurious XS = −2⁵⁴I on an exactly complementary pair.
- Scalar, AVX2, AVX-512F and automatic dispatch matched all 47,374 words per path on 1,290 inputs with zero bit differences.
- The order-four benchmark used 2,049 problems, prepacked C buffers and an all-principal-minors Python oracle.
- Initial AVX-512F took 0.367 ms, 2.088× scalar and 811.75× Python, at 29.38 MiB peak RSS.
- Public clone AVX-512F took 0.754 ms, 1.633× scalar and 1,053.57× Python, at 29.49 MiB peak RSS.
- Clean build and test peak child RSS was 150.59 MiB. OMP_NUM_THREADS=1 and WEIGHTS=0.
- audit-check PASS. Source and host hygiene scans found zero issues. SHA256SUMS covers all 30 other tracked files. Git is clean.
