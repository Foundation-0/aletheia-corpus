# W18-A5B — incomplete; no full-run parity established

The W18-A5 script imports `ALPHAS` from W18-A3: its actual grid is 0.65–1.00 in steps of 0.05, not 0.50–1.00. The two conditions cannot both be called the same experiment. The new runner records the original grid and the requested wider grid separately, plus the 2-bit fine grid. The original Base measurements below are from `w18a5_results.json`; they are not newly verified W18-A5B results.

The interrupted development pass reproduced all four Base FP32-to-cached hidden/logit comparisons at both boundaries with maximum absolute difference 0.0; its shared FP32 numeric outputs match W18-A5 exactly. It was stopped before completion to correct the clipping shape check. Its checkpoint is `w18a5b_B_initial_partial.json`, not a parity run. The fresh pass was also stopped before completion; it reached four isolated and six E2 conditions, with maximum absolute difference 0.0 across 173 shared numeric values against W18-A5. Complete Base and Instruct hashes and an Instruct replication remain open.

| B condition | KL nats | PPL | arithmetic correct / 142 | mean margin |
|---|---:|---:|---:|---:|
| FP32 | 0 | 29.934664 | 140 | 2.864609 |
| isolated G2 | 0.172089 | 35.049378 | 137 | 2.484095 |
| isolated V2 | 0.229086 | 35.823409 | 140 | 3.015759 |
| G3/V3 | 0.045284 | 30.878379 | 136 | 2.993154 |
| G4/V2 | 0.233961 | 36.111069 | 139 | 3.037679 |
| G2/V4 | 0.174501 | 35.246951 | 130 | 2.494766 |
| SURG | 0.218051 | 37.289140 | 138 | 3.046992 |
| INV | 0.191754 | 34.073022 | 139 | 2.645340 |
| G4/V4 | 0.009827 | 30.234127 | 140 | 2.830869 |
| G5/V3 | 0.032065 | 30.992130 | 139 | 2.919905 |
| G3/V5 | 0.021776 | 30.219628 | 139 | 3.009849 |

For the 2^-2b heuristic only, estimate each isolated 4-bit KL as its measured isolated 3-bit KL divided by 4. Using unrounded input values, the Base G4/V2 additivity ratio is 0.9877190804; the G2/V4 ratio is 0.9758324064. These are empirical ratios against model-dependent estimates, not exact additivity identities. The extra high-rate assumptions and possible cross terms prevent a strict causal inference from these numbers alone.

On the original Base 3-bit grid, RTN, FROB, RAW, GAIN, ACT respectively had KL 0.0457745, 0.0332760, 0.0343783, 0.0372060, 0.0500167 and PPL 30.0809, 29.5725, 29.7276, 29.6055, 28.9793. Base 2-bit RTN and FROB had KL 0.617648 and 0.152349; RAW selected the same alphas as FROB. The remaining Base 2-bit and all Instruct outcomes require complete fresh runs. The previous report `SOP27_WHY_PEEL_W18A5_SILIQUANT_CACHED.md` contains the full historical tables.

T1–T4: Base shows a sample-specific prose/arithmetic ranking difference, not yet replicated in Instruct; Base INV beats SURG in held-out KL but does not isolate which layer caused it. The bit-convexity mechanism is a heuristic, and no strictly causal 4:1 threshold follows from these comparisons. ACT has lower Base PPL and higher KL than FP32; the logit-norm and entropy diagnostics were not measured in the completed historical experiment, and even a damping-consistent correlation would not prove the cause without a controlled temperature intervention. All Instruct, fine-grid, repeatability, and causal conclusions remain OPEN.
