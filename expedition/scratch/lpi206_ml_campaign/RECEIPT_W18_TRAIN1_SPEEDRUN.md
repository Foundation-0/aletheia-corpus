# W18-TRAIN1 speedrun operator map receipt

- PR: https://github.com/Moissanite-Labs/train/pull/6 (branch `research/nanogpt-speedrun-operator-map`, 2 files, +987)
- Commit: `daba545060cc2c75cdbdf47fb89c748b0d9aad98` (author/committer Ahraz Arifuddin)
- Portals: `kellerjordan/modded-nanogpt` checkout `4ea6b93` (92-record history, ANVIL2 stack), Prime Intellect speedrun frontier (153 runs / 18 models; best 81.7% of the 3,290-to-2,600 gap), Epoch AI public CSV (2,700 s -> 39.9 s, 67.7x).
- Exact matches: ANVIL six-map Gram cascade = polynomial spectral filter, nullspace-preserving like the covariant nullspace guard; value-residual path = affine numerator / quadratic RMSNorm denominator, so winner sets are intervals (exact rational check); squared-ReLU Jacobian diagonal is PSD, removing the SwiGLU gate-switch source; A16/PIWL, FP8 delayed amax and bf16 mantissa split are lattice quantizers with residual memory.
- Obstructions: ANVIL filters the gradient Gram, not the activation/Fisher Gram (no curvature); a degree-6 polynomial cannot equal a Tikhonov resolvent beyond 7 spectral points; softcap and MUDD gates break the theorem's frozen-gate form; full-product tail ordering depends on convention; PIWL residual is bounded but information loss is not recovered.
- 3x R4: `-I -B`, `-I -O -B`, `-I -B -W error` byte-identical, sha256 `c1b10a7654944a382dad22a1e4d0269b2a152d1df64dcdbbeb530d1c5e1769fb`, `SPEEDRUN_OPERATOR_CHECKS=4`, `ALL_CHECKS_PASS=1`.
- Stage-1 experiments: (1) value-residual skip under prefix hoisting, kill if cached-source drift > 1e-12; (2) Riccati-Cayley vs sign-gated decay at matched rho, kill if exit-cosine delta < 0.01; (3) A16/PIWL vs delayed-scale at 4 bits, kill if MSE ratio > 0.8 on the heaviest tail.
- Hygiene: 0 issues (no home paths, secrets, internal IDs, CRLF or bare asserts); weights untouched; CI green on 3.11/3.12/3.13 + CodeQL.
