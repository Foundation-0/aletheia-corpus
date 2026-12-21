# W18-P2 · Stage 2 referee receipt
MAJOR_REVISIONS — 6 CRITICAL, 8 MAJOR, 3 MINOR. Ready for Stage 3 integration by mistral-5-0-flash + apros. Hold submission.
Report in interp_headline_paper/REVIEW_W18P2_ASTRA63.md. Four draft files unchanged. Four missing source names mapped to local equivalents.
W18-A5C Qwen2.5-1.5B B then I. Six archived CPU runs, 3× R4 byte-identical within each checkpoint, 12/12 zero checks each.
Merged SHA-256 9bc77e74fc7668d6f090045d626a2dc950f50b42dc677b651e1ff51b450cc41c. Driver and per-model digests verified in §2.
766 test positions, 142 arithmetic prompts. FP32 PPL B 29.934664 I 31.296459, hits 140 and 141. Below, KL is in nats.
Isolated G3,V3 KL B 0.031137,0.026936 I 0.019622,0.032460. Only B flips the KL ranking at 2 bits.
Isolated G2,V2 KL B 0.172089,0.229086 I 0.138774,0.204798. Hits B 137,140 I 140,140. Partial replication.
E2 G3_V3,G4_V2,G2_V4 KL B 0.045284,0.233961,0.174501 I 0.047536,0.209909,0.141395. Uniform wins.
INV < SURG KL B 0.191754 < 0.218051 I 0.158566 < 0.189505. G4_V4 wins 4 bpw, B 0.009827 I 0.010085.
L27 down 3-bit FROB KL B 0.033276 I 0.035514. Legacy 2-bit FROB=RAW=GAIN at 0.65 on 70/70 each, KL 0.152349 and 0.149823.
Extended 2-bit RTN to best KL B 0.617648 → 0.126903 FROB, I 0.636181 → 0.125357 RAW. ACT hits 139 and 141, one I floor pin.
3-bit ACT KL/PPL B 0.050017/28.979259 I 0.046937/30.539841. Norm −5.45%, −6.39%, entropy +7.25%, +8.47%. Temperature alone excluded.
Value grid B 63,53,46,38,30 I 75,70,67,58,48. All 33 B and 27 I lost wins return to source IDs. I index 55 wins only at midpoint on grid.
Proofs corrected for winner ties, conditional 17/8 and >4 threshold, RMSNorm and Fisher weighting. Gram calibration is a proxy.
26/26 keys audited locally. Six addition records and two replacements supplied. qfnx is engineering precedent. Four figures specified.
All four Markdown/LaTeX table pairs verified against JSON. Final typesetting, citation integration and removal of five markers per draft remain with Stage 3.
