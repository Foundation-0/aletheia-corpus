# Tidepool v2.6c W28 receipt (LPI-239)
Verdict: GO_TO_220S_STAGE3B
Root cause: g_use_simd not set true in interleaved_pilot (scalar kernels); fix = one-line g_use_simd=true + compute-only time charging
Frozen SHA-256 before: 4ac8a52eed00d37ed81ba3e37f4ce23147947ba11a5c02d212537ca8abacd0fb
Frozen SHA-256 after:  4ac8a52eed00d37ed81ba3e37f4ce23147947ba11a5c02d212537ca8abacd0fb
Frozen SHA match: True
v2.6c SHA-256: 01acba059cf8832b3746225d1b7cd24925854cd4ed1b26ff10ed80570c36e456
v2.6c SHA before/after match: True
self-test-v2: 279/279 PASS; driver ckpt+resume 10/10; 0 build warnings
Idle 64-step sites/s: v2.5_ref=29333 | v2.6c_full=23663 | v2.6c_no_orth=33733 | ar_ref=56981
30s pilot G1 sites/s: v2.5_ref=29096 | v2.6c_full=23523 | v2.6c_no_orth=32126 | ar_ref=57642
30s pilot v2.6c_full >= 18000 gate: True (23523 sites/s)
30s pilot G2 mixture BPB: v2.5_ref=3.5991 | v2.6c_full=3.6086 | v2.6c_no_orth=3.5304 | ar_ref=2.1489
30s pilot G4 W4 BPB: v2.5_ref=3.5988 | v2.6c_full=3.6100 | v2.6c_no_orth=3.5346 | ar_ref=2.1777
30s pilot Eq. 10 R_ret: v2.5_ref=0.2449 | v2.6c_full=0.3866 | v2.6c_no_orth=0.2489 | ar_ref=0.5598
30s pilot G3 invalid of 128: v2.5_ref=0.0 | v2.6c_full=0.0 | v2.6c_no_orth=0.0 | ar_ref=1.0
30s pilot G6 MSE random/central: v2.5_ref=0.0089/0.0160 | v2.6c_full=0.0089/0.0160 | v2.6c_no_orth=0.0089/0.0160 | ar_ref=0.0225/0.0366
G5 certified acc/flips: v2.6c_full=0.5568 acc/0 flips | v2.6c_no_orth=0.5966 acc/0 flips | v2.5_ref=0.5241 acc/0 flips | ar_ref=unsupported
||W^T B||_F: v2.6c_full=3.214e-13 | v2.6c_no_orth=0.000e+00 (limit 1e-6)
WEIGHTS=0: repo weight-like files=0; all artifacts under stage3b_v26b_pilot/w28
Dash counts: em=0 en=0
