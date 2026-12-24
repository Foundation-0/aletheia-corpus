# Cayley control frames | 2026-12-13
[PR 27](https://github.com/Moissanite-Labs/holosphere/pull/27) targets main from feat/cayley-geodesic-retraction-vctrl.
Verified origin and PR head 446e83eb1436261e6b4da5d2c48e55f5bb2554c0, based on c8b3713.
All ten files are new under studies/cayley-geodesic-retraction-vctrl/. Root and workflows unchanged.
Lean 4.36.0 pure Init, 154 theorems with empty axiom reports. Lake and fresh replay both exited 0.
Fresh replay peak was 183792 KiB (179.48 MiB). The study check passed.
Three isolated Python modes and both strict GCC builds gave identical output, including ASan and UBSan.
The optimized cofactor benchmark measured 601301 retractions/s on the local host.
Each verifier rejected 120 mutations in ten classes with zero false accepts.
Both 64-step exact paths kept zero Gram and norm error at every prefix.
Euclidean final first-column squared norms were 1175.181 and 12656.398 in dimensions 3 and 4.
All rounded prefixes kept squared Gram defect below 1 at grids 16, 64 and 256.
The single-step bound is n^4(4B+1)^2/(16B^4). Grid 64 finished best on these paths.
The volatile cofactor inverse at scale 2^27 gave squared defect 11.654321 versus zero exactly.
Certificate SHA-256 8afa987b02b6e52b4c5a8219ebf061cda38acd640b57a31c60e18126b6b192b3.
Safety, host hygiene and Lean audit passed with zero findings.
Removed the verified temporary checkout.
15 GitHub checks passed, including CodeQL. The repository Lean workflow was still running at last check.
