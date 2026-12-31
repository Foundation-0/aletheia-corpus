# VIBE_EMNLP_ARXIV2507_RECEIPT — LPI-451
Paper: MoKGR (Du/Liu/Zhang) — arXiv:2507.20498v1 = EMNLP 2025 main-23 (SAME paper)
## Verdicts
- N0: Eq.33 `∑1/√t=∞` CORRECT (p=1/2 diverges). N1: steelman `η_t=η_0/t^α, α∈(1/2,1]` VALID.
- N2: Eq.34 `∑1/t<∞` FALSE — harmonic diverges (`H(2^k)≥1+k/2→∞`). Thm1 invalid beyond Eq.34 (non-convexity/variance/TopK/Lipschitz unaddressed). Thms 2,4 CIRCULAR; Thm 3 INVALID (unstated independence).
## Eq.34 Diagnosis + Steelman
Paper uses `η_t=η_0/√t` (α=1/2): `η_t²=η_0²/t`, `∑1/t=∞`. RM cond (b) violated. Not a typo. Repair: `α∈(1/2,1]` (α>1/2 for `∑1/t^{2α}<∞`; α≤1 for `∑1/t^α=∞`).
## Top Transfers
1. Harmonic divergence → Pure Math (spectral_inertia_duality): `H(2^k)≥1+k/2` exact, 96/96 verified.
2. Top-K union pruning → SiliQuant/Weft (discrete_sign_pruning_mask): `|∪S_i|≤k₂·K` verified.
3. PPR Neumann → Pure Math: `π=(1−α)v(I−αP)^{-1}`, `Σπ=1`, exact `π=[4/7,2/7,1/7]`.
## Verifier
`verify_lpi451_papers.py`: stdlib int/Fraction/isqrt, zero floats/asserts. 3 modes (`-I -B`/`-I -O -B`/`-I -B -W error`): RC=0, byte-identical stdout, empty stderr, PYCACHE=0. 96/96 PASS.
## SHA-256
7e90067a683c4999a369c41d4e592da3fe19e49fdb7ed83ad2b130ec41298913  verify_lpi451_papers.py
e6519387e898d630d93b611790d6d623eb46360925d4709219ddbafbbf72d231  FULL_REPORT.md
dc416dc3ab556c89f58e60c8235554c63719b3ff6e8b1c8466d880caa75dbab5  bare_ops_arxiv.txt
20c628fb0d4deaa3a48e3a8a95e0b90e3b7cc503cff0479627ef5e81f0cad3eb  bare_ops_emnlp.txt
91d6cda45efcdf8ee9651d00666831f44970982df9b2995414525d17c6073133  interpose_arxiv.json
c132188855a823c2de38b910b2afa7b362220ec653556d5f230df1d8806218ee  interpose_emnlp.json
f1fe26c34a0b386cc31ace591953fe6dc2ace3afb82b3521a7dbf865187b7da5  mode1_stdout.txt
44c10a277de8354664bdf5b6f1720ddbb6ac4bf6388b5102a677a1e040132a6e  t0_raw/arxiv_2507_20498v1.txt
728b6a9778c2e9f9a52775808912842b2d4268a3e52fd27af0ad61d4a7c89249  t0_raw/emnlp_2025_main_23.txt
