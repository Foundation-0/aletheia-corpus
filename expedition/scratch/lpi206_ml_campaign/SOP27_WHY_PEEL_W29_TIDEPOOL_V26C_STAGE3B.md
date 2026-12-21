# SOP-27 why peel: W29

Verdict: **STAGE3B_LOCKED_MIXED_NEEDS_FOLLOWUP**. Full retains more projected gradient than either Tidepool control, but loses throughput, BPB and certified accuracy to both. AR has much better BPB and throughput, but more invalid outputs and worse visual MSE. One seed and one run do not establish statistical reliability.

| arm | steps | sites/s | compute s | mix BPB | det BPB | invalid/128 | G3 accuracy | W4 BPB | certified acc | flips | cert flips | random MSE | central MSE | R_ret |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| v2.6c_full | 5219 | 24312.33 | 219.563939 | 3.320335 | 3.371328 | 0 | 0.087891 | 3.320182 | 0.513650 | 0.000000 | 0.000000 | 0.008941 | 0.015975 | 0.383477 |
| v2.6c_no_orth | 7124 | 33184.61 | 219.644975 | 3.292646 | 3.268168 | 0 | 0.124023 | 3.291203 | 0.618907 | 0.000000 | 0.000000 | 0.008920 | 0.015968 | 0.248588 |
| v2.5_ref | 6417 | 29866.60 | 219.806184 | 3.207132 | 3.203696 | 0 | 0.119629 | 3.208720 | 0.630390 | 0.000000 | 0.000000 | 0.008909 | 0.015949 | 0.260173 |
| ar_ref | 12763 | 59525.67 | 219.454353 | 1.831454 | n/a | 2 | 0.392090 | 1.902975 | n/a | n/a | n/a | 0.021069 | 0.035157 | 0.532457 |

G1 sites/s uses charged compute time, not wall time. Invalid is the fraction multiplied by 128. G5 is unsupported for AR. Certified fractions are 1.0 and bound violations 0 for all three Tidepool replays; minimum reported bound slack is 0, so a positive margin is not established.

Orthogonality from checkpoint manifests, ||W^T B||_F: full 9.18596e-13; no_orth 0. The no_orth model has no active bypass matrix; the implementation returns zero when the matrix is absent, so its zero is not evidence of a nontrivial orthogonal matrix.

## 30 seconds to 220 seconds

W28 full mixture BPB 3.6086 falls to 3.320335; no_orth 3.5304 to 3.292646; v2.5 3.5991 to 3.207132; AR 2.1489 to 1.831454. Full retention 0.3866 to 0.383477 remains above no_orth 0.2489 to 0.248588 and v2.5 0.2449 to 0.260173. Full certified accuracy falls from 0.5568 to 0.513650 while no_orth rises from 0.5966 to 0.618907 and v2.5 from 0.5241 to 0.630390. Training time, sample paths and checkpoint quality all change together; the two time points do not isolate a cause.

## Mechanism and competing explanations

The active full arm adds an orthogonal context bypass to bent FWHT, increasing the retained gradient component. Its B rebuild and manifold work cost optimizer time, leaving 5219 updates against 7124 for no_orth and 6417 for v2.5. Reduced update count plausibly contributes to the full arm's worse BPB, but altered feature geometry and pruning are also confounded. The recorded OBD totals are 39320 and 53082; no equal-update or isolated projection-cost experiment was run. The AR learned linear map and different model objective provide a useful empirical comparator, not a controlled bypass ablation. Its higher R_ret does not translate to lower visual error or valid output.

Certification checks early exit against a bound; all certified flips are zero, but minimum slack is zero and the full certified accuracy is lower. Zero flips on this panel is not a global robustness guarantee. Investigate the intermittent finite-difference self-test, repeat seeds, separately profile projection and pruning, and compare matched update counts before attributing quality differences to orthogonalization alone.
