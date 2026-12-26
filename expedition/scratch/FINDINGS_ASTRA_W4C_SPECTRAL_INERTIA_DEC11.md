# Exact Hermitian spectral certificates
Checkout `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4c-spectral-inertia`
Branch `feat/exact-hermitian-sturm-habicht` from main `8394da9`
Commit `0b0b8bee31ee5568a239d1581a4cea52cdb80e92` · clean tree · CPU only · no pushes, PRs or Lean/Lake builds.
Reviewed all 3 remote branches, open issue 1 and PRs 2 and 3. No changed files overlap either PR.
Faddeev–LeVerrier verifies imaginary cancellation and Cayley–Hamilton. Signed Sturm–Habicht layers count multiplicities on (a,b).
See EXACT_SPECTRA.md for proofs and verifier/README.md for replay.
Hankel leading determinants check every principal coefficient. Hermite inertia independently counts distinct interior roots.
Projection gives R_k = n − det(H_{r+1})/det(G_r), exact once k covers all distinct nonzero nodes.
For variance v, n²v/floor(n²/4) ≤ spread² ≤ 2nv for n>1, with both bounds sharp. The noise quartic peaks at V/U for U=Σt(t+τ)²>0 and V=Σt²(t+τ)².
Minimal PSD ambiguity at fixed first two moments is (0,3,3) versus (1,1,4), of ranks 2 and 3.
For every n≥3, signed cycle Laplacians agree through moment n−1. At k=ceil(n/2), ranks n−1,n and masses 0,2 on (0,12/n²) separate.
For the 2×2 matrix with zero diagonal and upper entry 1+i, every Theorem A2 bound is ≤0. The order-two form on (0,2) detects one positive root.
Bernstein–Schur certificates cover whole boxes. det M=(x−1/2)(1+y²) gives (1,1,0) → (1,0,1) → (2,0,0) across the exact wall.
Portable C profile uses checked __int128, spectral n≤6, box n≤4, m≤2, degree≤2 per axis. Out-of-range intermediates cause refusal.
30 unit tests passed. Both checkers accepted 36/36 valid records and rejected 240/240 distinct mutants.
Source mutants caught 113/113 Python and 104/104 C plus 41/41 legacy. GCC -O3 -Wall -Wextra -Werror and ASan+UBSan clean.
3× identical stdout under -I -B, -I -O -B, -I -B -W error. Peak process RSS 97,356 KiB including compilation.
Combined stdout SHA-256 `0aac69832f6ec8adbbd226b61b5cba5b226078aa3a03e4b7ee2e6d3d96f0ce27`
sha256sum -c SHA256SUMS passed 38/38. Manifest SHA-256 `881f2da861d8ff2096dfaedfa6e21a87e2991ef0d149e0eecb7849dcfa095481`
