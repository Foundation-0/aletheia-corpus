# Ramanujan certificates • 11 December 2026
Local main at [REDACTED_SECRET:unix_home_path]/Projects/astra-w4f-ramanujan-certs
Commit b3c7151deb4ab6f3b3a23440868bf484ce11facd • MIT • target Foundation-0/ramanujan-certs
CPU only, CUDA_VISIBLE_DEVICES="" • no remote, pushes, PRs or Lean/Lake builds.
Exact Faddeev–LeVerrier, algebraic Sturm and closed quadratic Jury agree on 30 records + 7 double covers.
Ramanujan families include K4–K8, K3,3 through K5,5, Petersen, Heawood, Coxeter, Hoffman–Singleton and Higman–Sims.
Also Paley q=5,13,17,29,37,41 and LPS (13,5),(17,5) plus odd-field variants (5,3),(29,7).
MSS mean = matching polynomial over 2,229,824 signings via 1,944 switching classes. Python verifies every sibling pair.
In order K4, K5, K6, K3,3, K4,4, Petersen, Heawood, two-sided masks are 8, 16, 608, 16, 96, 256, 9216.
Two-sided fractions are 3/4, 31/32, 109/128, 15/16, 495/512, 31/32, 117/128. K6 mask 32766 fails only below.
Boundary24 has λ²=8 exactly. Correct binary64 rounding followed by squaring gives 8+2^−49, a false rejection.
Outside28 and Outside32 have 10^15(λ²−8) in (2516710785,2516710786) and (1665889517,1665889518). A 10^−6 eigenvalue tolerance accepts both.
Q=MᵀM. Nullity counts bipartite components. Mixed10 refutes global nonbipartiteness alone.
With no bipartite components and d≥3, Ramanujan implies λmin(Q)≥(√(d−1)−1)²>(d−2)²/(2d)>0. Shear12 attains 1 at d=5.
The transfer is to unsigned energy and scalar relaxation. The 99-vertex SRG spectrum is conditional on existence.
SOP-27 bedrock is d−1 forward choices, Chebyshev U recurrence, reciprocal Bass quadratic, path-tree compression and Q translation.
Clean make check passed 30 tests. Python and standalone checked C11 each rejected 874/874 mutants with 209 field guards isolated per language.
ASan+UBSan clean. Three isolated Python modes and sanitizer replay gave identical stdout SHA-256 d3f7c74bfcce8fb750b57cbb39a7dbf25df2a5c4347cda68882001d85613d298.
Peak process RSS 110764 KiB including builds (<250 MiB). C rejects overflow or inconclusive modular evidence.
sha256sum -c SHA256SUMS passed 56/56. Manifest SHA-256 6276a141e0af1495824d6b71bba9f72fe6d69def1468e1bc9851b02e5132bb1c.
