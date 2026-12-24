# RECEIPT: W19-FLOW SOP-27 PEEL

Script: scripts/verify_flow_plc_livelock_peel.py | 32/32 PASS, 0 floats, 0 bare asserts, 0 em dashes

## SHA-256 (3x R4, byte-identical, exit 0)
b25dc86d2d7c384f42d1c792cbc0b137dd816988a979d0d86199037a5341eb1c

## Top 4 Findings
1. P1: Local Delta>2delta + dwell>=2 does NOT imply global termination. 3-coil ring livelocks (24 sw @ K=12, 48 @ K=24). Priority DAG repair terminates (6 sw).
2. P2: Sequential CBF projection violates h1 (=-1/4). Exact simultaneous = KKT corner (0,1). Infeasibility via Farkas (n1+n2=0, b1+b2>0).
3. P3: Raw threshold chatters when sigma_t >= Delta/2. SNR-normalized (s/sigma_t) is sigma_t-invariant.
4. P4: RMSNorm Jacobian != tangent projector at finite eps. Gap = (d eps/s) x x^T. Leakage d eps/(d eps+s). Equality iff eps=0.

## Files (all under scratch/lpi206_ml_campaign/)
scripts/verify_flow_plc_livelock_peel.py, SOP27_WHY_PEEL_W19_FLOW_PLC_DIFFUSION.md,
w19flow_peel_r4/out_{A,B,C}.txt, RECEIPT_W19_FLOW_SOP27_PEEL.md
