# Exact prestress and second-order rigidity · 11 Dec 2026
Local feat/prestress-second-order-cert · 8546f4b2b1ad5185e8f2e2ecc8d97780f12ca8ee
Base main 95908460d17eac0d81bc9c0b877593303971fe70 · clean, one commit, no push or PR.
Examined all remote heads. Continuum 79b572d, verifier 060bdf2 and bracing 40caa33 are ancestors of main.
Length-box 078e9c9 / PR #5 targets #4 and remains open with changes requested. No overlap or closure claimed.
Open #6 describes the audit already merged via #7. This adds free-mechanism inertia and fixed-period layer tests.
MODEL / CHECKER only. No issue edits, material load rating, infinite-period guarantee or global uniqueness claim.
R_e v=(p_j+s_e−p_i)·(v_j−v_i), Rᵀω=0, M=ker R ∩ T⊥, m=nd−rank R−dim T.
Ω=Bᵀdiag(ω)B, H=Mᵀ(Ω⊗I)M, UHUᵀ=diag(D). All D>0 implies prestress stability and local second-order rigidity.
b_e=‖v_j−v_i‖². If Q≤0, solve Rᵀy=0 with y=Ra+b. y=0 gives a flex, else y·b=‖y‖²>0 blocks this v.
At t=3/5, c=(d−1)(tu−(2−t)w)/(1−t) balances intra weight u and tie weight w.
F₂ u=λ,w=−1. Primitive energy 20(λ+1), minimal parity index 2 gives 16(λ−1). At 0 inertia (1,0,0) → (1,2,0).
F₃ c=−2,w=λ,u=(7λ−2)/3. Minimal xy checker plus silent layer index 4, n=24, e=108, rank=61, m=8, s=47.
Q_layer=(320λ−64)/3 >0 iff λ>1/5. All eight modes positive iff λ>1/2. At 1/3 inertia is (4,4,0).
Python 3.12.16 isolated -B, -O -B, -B -W error gave byte-identical stdout. No bare asserts in 7 new Python files.
13 existing + 13 new tests passed, 60 main numerical cases, 8/8 controls, 729 small symmetric forms, 13 committed proofs.
Both verifiers killed 46/46 distinct mutants. GCC 16.2.1 C11 -O3 -Wall -Wextra -Werror and ASan+UBSan clean.
Checked __int128 rejects intermediate overflow. Signed bar weights and fixed periods only. See docs/PRESTRESS.md.
i9-11900H median wall per 13 files incl parsing, 7 warm-cache trials. Release 6.628 ms (40 batches), sanitized 44.269 ms (5).
CPU only, CUDA hidden. Combined verification tree peak sampled every 20 ms was 167660 KiB. No Lean, Lake or paid API.
Evidence directory fibral-rigidity-dec11-8546f4b2b1ad/ · run sha256sum -c on SHA256SUMS from repo root.
SHA256SUMS (all 24 changed paths) deb852bfb8e62e64a57eec49dad40f8e3306e3e7809bc8d1edb9af47bd774f71
C source 696acd42c48101c172c3e625c6c9e4a2c41f0faa95f5964b2788a57f59e6d3ba
Python exact core 236536e58d7aea75b100cd6542d6688492eec0904a321c32f1d59ad58e1aec2b
Layer certificate eb587bbfc83dd7ff893fda652d1f1a43eb9fed105da7ceca0c39e4a6427325df
Combined stdout (main, regenerate, check, tests) ce598c73549223d6e49b7a3e062c4ccbd0c9733086d0641e739f13e91cc8370b
