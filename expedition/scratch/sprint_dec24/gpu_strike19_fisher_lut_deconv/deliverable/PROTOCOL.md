# Strike 19 | Plan before new measurements

Use the pinned Strike 18 BF16 weights, packed A, S, N_scale and S+R slots. Verify hashes and rescore controls. Only cal.json enters fitting. Split the 64 windows into 48 for fitting, 8 for hyperparameters and 8 for selection, in order. Rank by mean forward KL with the original norm. Resolve ties in listed order. Freeze all arms before opening test tokens.

* S_damp uses the best of 1, 0.8 and 0.65 on selection. Interpolate from A and round to FP16. Match the null by reflecting the stored offsets. Record the three KL values.

* F1 uses squared same-position output gradients on A. Weight tokens by the squared gradient norm of sqrt(2 KL) and pooled row costs by mean squared KL gradients. Raise both to beta, normalising token weights to unit mean per projection. Choose 0 (S1), 0.25, 0.5 or 1 on hyper-validation. Use the original sequential march, four folds and ridge grid.

* Compare M2 projections fitted to teacher outputs and to teacher weights applied to student inputs. Choose the lower hyper-validation KL. Repeat both target choices from that winner for M3. Freeze the previous rounded model within each pass and fit increments about it. Enforce the original total scale bounds about A.

* C1 starts with S1 as scale step one. Solve all 16 centroid coordinates jointly against teacher outputs on the rounded trajectory. Alternate once more with a causal ridge refit and a second centroid solve. Fit globally and by projection. Choose shrinkage multipliers 0.01 and 1 times mean diagonal of the normal matrix independently on hyper-validation.

  Use the full activation Gram and round centroids to FP16. Store a global table in runtime constants or a 4896 byte sidecar for separate tables.

* For each family take the best selection improvement over S1. Combine qualifying changes in order F, M, C, damping, retaining the best of S1, singles and combined on selection. For combinations, use the winning F weights throughout and use the entering scales as the first C step.

  Reflect all BEST scale and centroid offsets at the original norm. Fit BEST+R with Strike 18's 27 proposals and KL + 0.05 NLL on hyper-validation. Choose between BEST and BEST+R on selection KL.

* W3 predicts lower KL and lower reflection ratios for F1 than S1 on all four splits. Record the counts below 4 and at most 3. This intervention tests the prediction. A line search measures only the curvature along that line.

* Promotion requires the specified gains over unrounded S+R, no short null wins against A, unchanged codes, zero added inference FLOPs, exact cold logits and real decode parity (at least 95% median paired rate in three alternating pairs). Stop before release checks if quality fails. Use Strike 18's two sets of eight greedy prompts and all 22528 test targets.
