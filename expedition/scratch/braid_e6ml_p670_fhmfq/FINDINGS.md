# SOP-22b · U-E6-ML × P670 | Both regimes miss the 20/24 gate
Synthetic CPU only, seeds 67001–67024, 32×3840 weights, 256 calibration and 256 fresh tokens/seed. No checkpoints or real Gemma inference.
Mixed weights pair 16 t5 rows (one amplified coordinate/block) with 16 sparse rows (one spike carries 25% energy). Gaussian uses iid normal inputs and weights.
Every decoded row occupies 1920 bytes (4.00 bpw). Base-15 packing includes format, two regular scales, one exceptional block and scale, and 4-bit Walsh means replacing zero DC.
This budget changes Stage 2 BF16 means and scales. PC uses block Gram plus 0.15 mean-diagonal ridge. Fisher uses unrotated PC candidates, sampled-label diagonal Fisher and P670 α=.5.
Braid minimizes each row’s max absolute calibration logit error, thus the joint calibration maximum. Crest tests the mechanism. This objective does not minimize held-out mean ε.
Each cell gives mixed / Gaussian. ε averages token max absolute logit errors. Exits move from RTN-INT4 ρ≤1 to ρ>1 (5473 / 3988 eligible). KL is forward in nats.

Arm | Mean ε | Exits | Flips | Mean KL | Braid ε wins of 24
---|---|---|---|---|---
1 RTN-INT4 | .524652 / .233774 | 0 / 0 | 1219 / 677 | .016779 / .004604 | 24 / 0
2 RTN-FP4 | .496175 / .259830 | 193 / 143 | 1240 / 757 | .015515 / .005673 | 24 / 24
3 FWHT+PC-WSC INT4 | .279470 / .240400 | 1229 / 230 | 731 / 712 | .005089 / .004854 | 0 / 0
4 PC-WSC FP4 | .501419 / .262110 | 167 / 150 | 1195 / 793 | .015853 / .005800 | 24 / 24
5 FH-MFQ-Fisher | .501488 / .238818 | 168 / 161 | 1159 / 681 | .015578 / .004752 | 24 / 1
6 BRAID-TropicalCrest-Hybrid | .282160 / .248295 | 1210 / 191 | 746 / 744 | .005168 / .005151 | —
7a NULL-RandomRouter | .290111 / .248609 | 1154.65 / 195.95 | 743.90 / 735.55 | .005334 / .005172 | 14 / 14
7b NULL-InvertedRouter | .500677 / .255863 | 167 / 162 | 1189 / 783 | .015779 / .005512 | 24 / 23

Random averages 20 mask permutations per seed. Ties earn no win. All main evaluations including permutations had 0/43710 and 0/54955 strict violations (gap > 2ε).
Heavy block peak/RMS fell 3.054→1.884, sparse rose 2.118→2.148. Yet Walsh-INT4 won 382/384 heavy and 368/384 sparse rows. Sparse crest resistance failed to predict FP4 superiority.
Mixed braid added 15 flips vs arm 3 and tied it on 11 seeds. Mask inversion hurt vs 2 and 3 only among pure arms. Gaussian inversion hurt vs 1 and 3 only.
Gaussian falsifier rejected pure collapse (507/768 INT4). No gain over either INT4 arm or Fisher. Braid beat PC FP4 in both regimes.
Post-plan mixed controls clarify inversion. Forcing INT4 on sparse and FP4 on heavy gave ε .500854, 170 exits, 1103 flips, KL .014486. Reversing gave ε .294605. Crest alone gave .291663.
Even retrospective per-row minimax on scored tokens gave ε .281764 / .241120, worse than arm 3. Integrity checks passing does not imply a scientific win.
Plan SHA-256 34eac7148fb0cdf5ffd210ec4eb527f8caa6e5489bbfa71caef3fa38bb2b4027
Verifier SHA-256 877fb8cee9e67d1f441270b71a490813030785dc6597188d65d87b1e8cd95ab3
Certificate SHA-256 732aa94eb3376e509c5adafa5cbc526d4a3d7844000eff72aa5a3b00582027b4
