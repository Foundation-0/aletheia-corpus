# Exact error-code certificates · 11 December 2026
Local repository `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4v-error-codes-certs` on `main` for `Foundation-0/error-codes-certs`.
Commit `0e376ff08c96ae0467cdd36e0d59a3adf08ade4f` · MIT · clean tree.
Manifest SHA-256 `10876dc4a34eed70e322d385eb0d3004435b0ebf0b85025a3150adb3a78b6a1a` · 22/22 files verified.
11 full-rank prime-field codes satisfy GHᵀ=0, exact distance and both enumerators by exhaustive counts.
Binary Hamming [7,4,3] and [8,4,4] attain LP 16. Simplex [7,3,4] attains LP and Plotkin 8.
Ternary Golay [11,6,5] and [12,6,6] attain 729. Binary [23,12,7] and [24,12,8] attain 4096.
All three extensions are self-dual. RM(1,4) [16,5,8] attains 32.
MDS over F₇ [6,3,4] and [6,2,5] attain 343 and 49. F₅ [5,3,3] attains 125.
All 11 attain exact Delsarte optima. Binary [8,5,4] fails Griesmer 9>8 and LP 16<32.
Binary [15,8,5] meets Griesmer and LP 256. A forced [10,7,≥3] residual needs 128>256/3, excluding linear codes.
LP beats Singleton, Hamming and Griesmer at binary (n,d)=(9,4),(10,4),(16,7) with 128/5, 128/3, 2688/53.
Stabilizers [[5,1,3]], [[7,1,3]], [[9,1,3]], [[15,7,3]], [[23,1,7]] commute and have exact distances. Last four use CSS.
B_d−A_d = 30,21,39,105,759. Shor has nine weight-2 ZZ stabilizers. Other low counts vanish.
All 11 MacWilliams and five Shor–Laflamme transforms agree coefficientwise with direct dual counts.
Five qubits saturate Hamming 16=16 and Singleton 4=4. [[4,1,3]] fails 3<4. Broken five-qubit rows rejected.
Independent C11 -O3 and ASan/UBSan match Python in all three isolated modes. No sanitizer diagnostics.
Median full verification 125.67 ms optimized, 341.41 ms sanitized, 3789.18 ms Python (30.15× optimized speedup). Peak process RSS 73,348 KiB including builds.
Each verifier killed 168/168 source mutants and rejected 448/448 semantic changes, 1,667 omissions and 20 malformed records.
Three byte-identical replays · report SHA-256 `bd569bded0755613626c0f0ee9abea7e8c48334d8e9ea29f613d87304f2b5476`.
CPU only · one thread · WEIGHTS=0 · no network, pushes, PRs or Lean builds.
N0 covers established mathematics. N1 covers local implementation and test design. No priority claim.
