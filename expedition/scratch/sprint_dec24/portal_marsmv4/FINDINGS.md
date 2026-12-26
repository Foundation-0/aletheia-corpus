# LPI-369 · MarsMV4 findings
- Pin 420e29b58196f2a6270bd178c97a2411ea9bc08f. One master commit, zero additional branches, PRs or open issues, 11 same-tip public forks, one owned public repo.
- T0 indexed 20 text blobs, 37,022 lines and 2,130,994 bytes. The 110,672-byte embedded Metal shader matches its source. The initial object-size query materialized excluded blobs in Git's cache. That cache was removed and the source-only replacement verified.
- Native schema reproduced 32,666 parameters, 97 spans, 34 MP-2S slots and 28,588 matrix parameters. LOMG FP32 payload with header is 130,680 B. Raw Q1.15/INT8 weights are 65,332/32,666 B.
- SWAR/SIMD matched the coordinate oracle on 5,805 boards and the portable exact solver matched scalar minimax on 96 seven-empty boards. Perft 1–5 was 4, 12, 56, 244, 1396.
- Fixed-field Cayley/boost dyads reproduce to 1.110e-15. Fixed-field antipode gain 1.375574979 rules out uniform strict contraction. Radius preservation alone gives no QH-EQN equilibrium certificate.
- P=C^(−1/4)O implies (PPᵀ)²=C⁻¹ with an exact factor. Two-stage finite refresh gave diag(QC−I)=(−0.186091858,+0.223243764). sym(CZ) can be indefinite for SPD C and Z.
- Interposition 6/7. Exact seams are HoloSphere/Weft/Bayt Cayley rotation and Quotient-LP Reynolds projection. WS-AMM shares SPD congruence and damping with a different update. SR-FNN/Dory/SiliQuant transfer precision and operator tests. Coherence shares restriction with distinct retention and causality.
- Six patches passed all three CPU R4 modes. Ranked first are trainer batch preflight, INT8 weight-stage separation, and decoupled matrix decay. The turn, empty-probe and release checker fixes also passed.
- INT8 oracle before → after 0.1206556765815538 → 0.1206435180183777 in both reference paths. Zero-gradient eligible matrix 1.000000000 → 0.980000019. Upstream declares the release-check script non-executable and make check-clean fails.
- Reported headline 120–32–104 gives 53.125% and +21.743065 Elo by arithmetic. Accelerator results, champion inference and dataset provenance remain unverified. All review artifacts are local.

## SHA-256

- EXCAVATION_MARSMV4.md  c14ddac9be835e5cd8dfd377638f581e7463b48acdb1d58c76b752aee272fd2a
- PR_CANDIDATES.md  82768ff3c084fe5cb975ea619e6429357262a2dfe88ede46e2dec157f03a0357
- interpose_marsmv4.json  02fac88b5b000cc7d955a7d006bb7015b047da4ce429b56413e60fd378215dad
- FINDINGS.md is covered in [SHA256SUMS](SHA256SUMS).
