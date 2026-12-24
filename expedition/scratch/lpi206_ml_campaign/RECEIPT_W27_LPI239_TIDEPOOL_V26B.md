# Tidepool v2.6b W27 receipt (LPI-239)
Verdict: HOLD
Frozen SHA-256 before: 4ac8a52eed00d37ed81ba3e37f4ce23147947ba11a5c02d212537ca8abacd0fb
Frozen SHA-256 after:  4ac8a52eed00d37ed81ba3e37f4ce23147947ba11a5c02d212537ca8abacd0fb
SHA bit-identical before/after: True
self-test-v2: 279/279 PASS; driver ckpt+resume 10/10; new save-ckpt hook 3/3; 0 build warnings
Idle 64-step sites/s: v2.5_ref=27570 | v2.6b_full=22878 | v2.6b_no_orth=33501 | ar_ref=59707
Matched-400 LPI-261 delta (full - no_orth): G2 mix -0.0738 | G2 det -0.0967 | G4 W4 -0.0726 | R_ret 0.1298
Matched ||W^T B||_F: full 2.034e-13 | no_orth 0.000e+00 (limit 1e-6)
Pilot throughput is below the 18000 sites/s idle gate; cause unresolved.
30s pilot G1 sites/s: v2.5_ref=24451.80461855555 | v2.6b_full=3447.4666370184536 | v2.6b_no_orth=3652.2666014128367 | ar_ref=13858.133158720855
30s pilot G2 mixture BPB: v2.5_ref=3.5777701584423003 | v2.6b_full=3.9873804848879457 | v2.6b_no_orth=4.012004355034835 | ar_ref=2.753381586024513
30s pilot G4 W4 BPB: v2.5_ref=3.5821 | v2.6b_full=3.9883 | v2.6b_no_orth=4.0128 | ar_ref=2.7892
30s pilot Eq. 10 R_ret (1024 sites): v2.5_ref=0.24556888659151796 | v2.6b_full=0.36051167688607155 | v2.6b_no_orth=0.24891240639151485 | ar_ref=0.50999604165929
30s pilot G3 invalid of 128: v2.5_ref=0.0 | v2.6b_full=0.0 | v2.6b_no_orth=0.0 | ar_ref=5.0
30s pilot G6 MSE random/central: v2.5_ref=0.0089/0.0160 | v2.6b_full=0.0089/0.0160 | v2.6b_no_orth=0.0089/0.0160 | ar_ref=0.0269/0.0330
G5 certified acc/flips: v2.6b_full=0.3333 acc/0 flips | v2.6b_no_orth=0.4501 acc/0 flips | v2.5_ref=0.5673 acc/0 flips | ar_ref=unsupported
WEIGHTS=0: repo weight-like files=0; all artifacts under stage3b_v26b_pilot/w27
Dash counts: em=0 en=0
