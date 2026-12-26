# SOP-25 x SOP-27: Tidepool v2.4 false-bedrock sieve

T1: At 384 matched updates C0/C1/C2/C3/C4 deterministic BPB is 4.861315/5.081438/5.108085/4.840311/4.861315; C0/C1 gates are 0.507671/0.368462. The pilot 4.777844 FP32 deterministic versus 5.059035 W4 mixture is not a same-protocol comparison.

T2: V4-3 on costs +0.241127 BPB with V4-5 on and +0.246770 with it off. V4-5 on improves by 0.021004 with V4-3 off and 0.026647 with it on. This identifies the bundled V4-3 intervention under these settings, not its unique microscopic cause. One seed does not establish generality.

T3: Code sets r=b+(wave mod (64-b)), reveals [b,r), supervises only CE(r) at weight 1, and suppresses paired complementary supervision. Changed masks, targets, weighting and time are plausible explanations of changed gate learning; no recorded test separates them. Gate correlation is not proof of mechanism. V4-5 slot-22 gradients can conflict, but its observed net factorial effect is favorable.

T4: Restore targets, complement, time and weighting separately at fixed updates and compare gradient and gate trajectories on multiple seeds. Reject any mechanism that does not reproduce the regression in an isolated comparison.

T1: Fixed GF(16) readout diagnostic, eight suffix sites: total gradient squared norm 11.5950320885684, projected 4.4189283913727522. T2: P=W(W^T W)^+W^T gives R_ret=0.38110531800333658 and residual squared-norm fraction 0.61889468199666342. T3: rank 64 leaves directions in ker(W^T) invisible to this fixed head, not necessarily to other paths; the fraction is measured for this aggregate gradient, not universally. T4: measure per-example retention and Jacobian rank for matched-budget twin heads, memory and nonlinear normalizers, with separate ablations and held-out BPB. A rank escape remains a hypothesis until measured.
