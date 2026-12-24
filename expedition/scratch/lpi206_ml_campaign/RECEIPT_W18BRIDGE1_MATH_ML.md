# RECEIPT W18-BRIDGE1
**Verdict:** `5 PASS / 2 OBSTRUCTED` across `7` Law-5 bridges; `345` exact checks, `3× R4` byte-identical (`615b31aa9602…`), `0` floats, `0` bare asserts.
**PASS:** B1 RMSNorm Jacobian `J_x = ρ^{-1}(I + xx^T/(dε))^{-1}` = Tikhonov/Sherman–Morrison resolvent; the sphere is the `ε=0` limit only.
**PASS:** B2 softmax Fisher `F_p = diag(u)(I − uu^T)diag(u)`, `In = (V−1,0,1)`; the Hellinger map is a `4×` isometry (curvature `1/4`) that does NOT cancel.
**PASS:** B3 `2^{-2b}` exchange criterion `S_1 > 4S_2` and `17/8` barrier; measured `S_G < S_V < 4S_G` predicts all six Gate/Value orderings.
**PASS:** B5 winner sets are exact intervals under the fixed readout; third-token preemption obstruction logged.
**PASS:** B6 Schur complement = Farkas certificate = Strassen separation locally; global Riemannian transfer obstructed.
**OBSTRUCTED:** B4 block-separable down-projection risk — the diagonal `Σ_a` proxy strictly reverses the true Kronecker risk ranking.
**OBSTRUCTED:** B7 per-block MSE clipping as an explanation of the measured `4.87×/5.07×` KL.
**Q1 peel:** T1 legacy grid-wall artifact confirmed and peeled; T2 metric-relative optimum real; T3 the PPL/KL inversion is the exact `ΔNLL` identity, not a better distribution; T4 certified = resolvent, Fisher congruence, Kronecker trace, norm-shift sign indefiniteness, `FALSE_BEDROCK_SUSPECT` = "MSE drop explains KL".
**Q2 peel:** T1 partly tooling (sphere hub tags); T2 inertia is congruence-invariant; T3 inverse/cancellation: sphere cancels for RMSNorm (`ε→0`) but not for Hellinger; T4 bedrock = cone duality + Sylvester, `FALSE_BEDROCK_SUSPECT` = "all math is holospheric".
**Strike 1 (`quant`):** full-`Σ_a` Fisher-weighted 2-bit `L27 W_down` block clipping; kill if KL gain `< 3%` or shuffled-`Σ_a` null matches.
**Strike 2 (`interp`):** radial-vs-tangential error KL ratio `≈ ε/ρ²`; kill if ratio `> 1/10`.
**Strike 3 (`quant`):** 4:1 exchange ordering reproduced on a third checkpoint; kill on any ordering sign flip.
**Honest:** `caelis_interpose.py` unavailable (`transformers` missing); CPU exact-rational verification only, no GPU, packed-memory or speedup claim.
**Artifacts:** `REPORT_W18BRIDGE1_HOLOSPHERIC_MATH_ML.md`, `scripts/verify_w18bridge1_operators.py`, `w18bridge1_r4/out_{A,B,C}.txt`.
