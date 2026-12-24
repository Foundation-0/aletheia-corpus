# RECEIPT W19-INTELLECT4-ARCH (LPI-229)

- Model: Prime Intellect INTELLECT-4 (DeepSeek-V4-Flash-Base post-train), MIT license, model_type deepseek_v4.
- Exact params: 284,334,567,511 total; 13,801,959,511 active (incl embed+head); 12,742,897,751 active (no-embed "13B" convention); native MXFP8 checkpoint 296,280,377,692 bytes (== index.json total_size, verified).
- Quant verdict RTX 3080 8 GB: NO-GO at any bpw (1.5 bpw floor = 53.3 GB bare weights, 6.7x over).
- Quant verdict M1 Max 32 GB: NO-GO at any bpw (floor 53.3 GB bare / 62.2 GB with scales, 1.9x over).
- Quant verdict M1 Max 64 GB: NO-GO at >= 2.0 bpw (80.0 GB); marginal GO only at 1.5 bpw floor (~57-59 GB with KV+overhead), quality-degenerate.
- verify_intellect4_operators.py: PASS 36/36 checks, zero floats, zero bare asserts; 7 draft bugs fixed (incl. false C6 oblique-kernel claim, C8 negative-rotation identity bug, C9 wrong 4:1 exchange model).
- R4 parity 3x (-I -B / -I -O -B / -I -B -W error): all exit 0, identical SHA-256 d4e2ae365c29a75704f2fb92e1ce6c1d33984b3ef722e08fec8724ffafc43721 (w19intellect4_r4/out_{A,B,C}.txt).
- Top bare-operator lessons: (1) mHC gates read RMSNorm(flat streams) so hc_head is degree-1 homogeneous and final RMSNorm annihilates the radial direction exactly (our radial killer is structurally preserved, C7 certified); (2) compressor pooling is an exact rank-1 oblique projector C = 1 w^T, kernel {w.v = 0}, contrasts annihilated only by uniform pooling (C6); (3) Sinkhorn comb is a per-token soft permutation, doubly stochastic so ||C||_2 <= 1 exactly (C5); (4) Value-Brake 4:1 bit-move tie at S1 = 4*S2 certified exactly under E = S*4^-b (C9), directly applicable to expert w1/w3 vs w2 bit allocation; (5) hash-layer tid2eid routing gives bit-exact deterministic routes for RL replay (C11).
- Artifacts: scratch/lpi206_ml_campaign/scripts/verify_intellect4_operators.py; scratch/lpi206_ml_campaign/w19intellect4_r4/out_{A,B,C}.txt; scratch/lpi206_ml_campaign/intellect4_artifacts/ (config.json, ds4.cpp, intellect4_tech_report.txt, tensor_shapes.json, index.json, README.md, blog.txt); scratch/lpi206_ml_campaign/REPORT_W19_INTELLECT4_ARCHITECTURE.md.
