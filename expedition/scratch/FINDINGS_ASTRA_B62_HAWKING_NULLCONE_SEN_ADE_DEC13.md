# Null-cone focusing, Sen and ADE space forms · 13 December 2026 UTC

- PR https://github.com/Foundation-0/hawking/pull/3 is open against main, unmerged, 10 added files only (+1958/−0). No workflows configured.
- HEAD `a41f4d5919675d25fe0e9ed6daacb3ea076dddba` on `feat/null-cone-focusing-sen-spaceforms`. No path overlap with main or PRs 1 and 2.
- Source correction: https://arxiv.org/pdf/2611.34924v4#page=62 Fig. 36 agrees with Eq. (5.97) on p. 61. The v4 TeX, main.tex line 3039, explicitly groups (212/45 − 1). No published erratum here.
- Uncharged pure gravity, angular momenta summed: 212/45 → 167/90 → 257/90 → 257/302 → 106/45. Spin 0, Dirac, 1, 3/2, 2 area terms (4,14,−52,−233,848)/360.
- Transcription mutant: 122/90 → 212/90 → 212/257 → 167/90. Edge, diamond and mass shift −1/2 each, Δq=−2025/77614.
- Finite Gram minors 2,9,13. Xi(1,0,1)=7 gives 1/8 vs linear −6. Discrete ray tail ≤1/(7N), no continuum UV claim.
- With S=2^52 and input offsets 47453120/S and 47453146/S above one, the exact shear square is 676/S² vs binary64 −2/S.
- Left quotient curl −2/R, right quotient via inversion and transported orientation. Half-period iff even order. All ADE families give 2/(d1 d2)=1/|Γ|, 130 series cross-checks.
- Abelianisation orders n,4,3,2,1. Only 2I is nontrivial and perfect. Mixed designs 2T/2O/2I reach 5/7/11, first misses 3/32,15/256,133/4096.
- 600-cell even zonal moments 1,1/4,1/8,5/64,7/128,21/512. Degree 12 gives 133/4096 vs 132/4096.
- Zenodo 24616012 p. 24: unit norm above cutoff, 9,216 fidelity tests, 144 equalities. B=3, D=6, q=2/5, μ=18/5, F=2/5.
- Mass search p. 2: 57/57 table, 56/57 paired, 188/190 synthetic, 178/190 at 10× tighter, 0/190 fixed integers. This tests search selectivity.
- Transport pp. 25–26: 128 shuffles + 128 increasing sequences, 3,072/3,072 paths obey all identities independently of zeta zeros.
- Rejected 87/87 mutations with zero false accepts in each implementation. C11 −O3 reached 164.99 million paired residue/fidelity checks/s (67,108,864 rows). ASan/UBSan clean.
- Lean 4.36.0, Init.Data.Int.Basic only, 39 theorems, all axioms []. GNU time peak RSS 163,268 KiB overall, 128,300 KiB replay in suite, 127,424 KiB in separate leanchecker --fresh NullConeSenAdeCert, RC=0.
- Three isolated Python modes and both C builds byte-identical. Pushed certificate.json verified. SHA-256 `8e82cdf1682c13e77811cd5bee1ac68075f47c6e0af2c9812a93a33965580634`.
