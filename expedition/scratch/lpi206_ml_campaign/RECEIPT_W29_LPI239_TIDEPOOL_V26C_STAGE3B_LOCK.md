# W29 receipt

Verdict: **STAGE3B_LOCKED_MIXED_NEEDS_FOLLOWUP**. Full retains more projected gradient than either Tidepool control, but loses throughput, BPB and certified accuracy to both. AR has much better BPB and throughput, but more invalid outputs and worse visual MSE. One seed and one run do not establish statistical reliability.

| arm | steps | sites/s | compute s | mix BPB | det BPB | invalid/128 | G3 accuracy | W4 BPB | certified acc | flips | cert flips | random MSE | central MSE | R_ret |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| v2.6c_full | 5219 | 24312.33 | 219.563939 | 3.320335 | 3.371328 | 0 | 0.087891 | 3.320182 | 0.513650 | 0.000000 | 0.000000 | 0.008941 | 0.015975 | 0.383477 |
| v2.6c_no_orth | 7124 | 33184.61 | 219.644975 | 3.292646 | 3.268168 | 0 | 0.124023 | 3.291203 | 0.618907 | 0.000000 | 0.000000 | 0.008920 | 0.015968 | 0.248588 |
| v2.5_ref | 6417 | 29866.60 | 219.806184 | 3.207132 | 3.203696 | 0 | 0.119629 | 3.208720 | 0.630390 | 0.000000 | 0.000000 | 0.008909 | 0.015949 | 0.260173 |
| ar_ref | 12763 | 59525.67 | 219.454353 | 1.831454 | n/a | 2 | 0.392090 | 1.902975 | n/a | n/a | n/a | 0.021069 | 0.035157 | 0.532457 |

G1 sites/s uses charged compute time, not wall time. Invalid is the fraction multiplied by 128. G5 is unsupported for AR. Certified fractions are 1.0 and bound violations 0 for all three Tidepool replays; minimum reported bound slack is 0, so a positive margin is not established.

Orthogonality from checkpoint manifests, ||W^T B||_F: full 9.18596e-13; no_orth 0. The no_orth model has no active bypass matrix; the implementation returns zero when the matrix is absent, so its zero is not evidence of a nontrivial orthogonal matrix.

SHA-256 before=after: v2.5_ref: 4ac8a52eed00d37ed81ba3e37f4ce23147947ba11a5c02d212537ca8abacd0fb; v2.6c: 01acba059cf8832b3746225d1b7cd24925854cd4ed1b26ff10ed80570c36e456
Wall budget 220 s/arm; interleaved elapsed 661.279 s; frozen elapsed 221.427 s.
self-test retry PASS 279/279; first attempt failed v25.fd.ngram4.
WEIGHTS=0 in tidepool for checked weight-like extensions; em=0 en=0.
