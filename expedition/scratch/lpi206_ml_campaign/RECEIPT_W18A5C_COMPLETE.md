# RECEIPT — W18-A5C COMPLETE (B + I, 3× R4 byte-identical)
script_sha256 = 3f5947521a746c32be3435b7ccc2862a6626f63490ea5c9ef7c330aff0afefde
B 3×R4 SHA-256 = 9d20e3acdd804f89f52e8fd1fadf821e0760014e256f306467bc5ab649132abc (r1=r2=r3 identical)
I 3×R4 SHA-256 = 7ff0720a025a282cfe812bd35e330823dd08f605dc83920b553cdc977e863594 (r1=r2=r3 identical)
merged JSON SHA-256 = 9bc77e74fc7668d6f090045d626a2dc950f50b42dc677b651e1ff51b450cc41c; all cache/down-shortcut verifications = 0.0
FP32 B: NLL 3.3990 PPL 29.9347 acc 140/142 margin 2.8646 | FP32 I: NLL 3.4435 PPL 31.2965 acc 141/142 margin 4.1468
Isolated KL (G2/V2): B 0.1721/0.2291  I 0.1388/0.2048 — dissociation replicates (prose); arithmetic only partial (B 137 vs 140, I 140 vs 140)
E2 KL: B G3_V3 0.0453 best, G4_V2 0.2340 worst, INV 0.1918 < SURG 0.2181
E2 KL: I G3_V3 0.0475 best, G4_V2 0.2099 worst, INV 0.1586 < SURG 0.1895 — full replication, no T3 flip
E3 3b ACT: B KL 0.0500 NLL 3.3666 PPL 28.9793 (<FP32) norm 1343.06 H 3.0158
E3 3b ACT: I KL 0.0469 NLL 3.4190 PPL 30.5398 (<FP32) norm 1305.66 H 3.0150
E3 2b legacy wall: FROB=RAW=GAIN pinned 70/70 @0.65, identical matrices (diff 0) on BOTH B and I — T1 grid-wall bug
E3 2b extended B: mean α ACT 0.5321 FROB 0.5986 RAW 0.5736 GAIN 0.5821; pins@0.35 = 0; KL 0.6176→0.1269 (FROB) vs RTN_MAX; acc up to 139/142 (ACT)
E3 2b extended I: mean α ACT 0.5214 FROB 0.5986 RAW 0.5757 GAIN 0.5793; pins@0.35 = 1 (ACT only); KL 0.6362→0.1254 (RAW); ACT acc 141/142 = FP32
ACT_EGAMMA_CAL verdict: below-FP32 PPL at KL>0 = logit-norm/temperature damping — B norm -5.45%, H +7.25%; I norm -6.39%, H +8.47% (3b); over-shrinkage in 2b extended reverses the NLL benefit
Convexity: prose KL grows 5.53–8.50x per bit vs arithmetic 1.30–2.35x; ratio 2.35–5.70x > 2.125x threshold on BOTH B and I — barrier holds
T4: bedrock certified (FP32 + 3×R4 parity + 0.0 verifications); open = 1 block pinned @0.35 (I ACT), all 2b PPL > FP32; only 3b loss-based clipping beats FP32 PPL
