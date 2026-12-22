# SOP27 | W31 Tidepool v2.6d staging certificate

**Scope**. The single-factor comparison is staged and numerically checked. W29's reversal has no unique causal explanation from this smoke. Keep promotion on hold.

## T1 | Prototype and capacity

Why could the old no_orth arm fail as a control? In v2.6c, `v26_c_index(a,j)` starts at E0 offset 64 with stride 64. The first 16 entries of 192 TwinHead rows double as C. The v2.6 path disables TwinHead, blends the n-gram step and prunes periodically. Turning off B alone leaves those changes in place.

**Confirmed.** Clean C begins at 229712, beyond all v2.5 parameters. Each bypass arm owns its own tail and B cache. Learned gradients start at 328400. Frozen C has no gradient or optimizer slots. All three arms use the same v2.5 initialization, TwinHead, full n-gram step and zero OBD. Joint E0 and C FD errors were 5.64649e-11 and 1.15296e-12. A C update left TwinHead unchanged. Reject the comparison on any initialization mismatch, overlap or frozen mutation.

## T2 | Basis and metric

Why could retention rise without useful learning? Under isotropic gradients the expected captured energy scales with rank. An 80-column projector has a 1.25-fold dimension advantage over a 64-column projector. The old comparison also used different gradients.

**Controlled at rank 16.** The learned and frozen Gaussian coordinates start identically in the 192-dimensional kernel of the fixed W transpose. Eq. 10 includes each site's routed TwinHead contribution. Both augmented maps have 80 columns and fully retained a test direction from the last column. Clean evaluation rejects a failed Cholesky pivot. Learned 0.3372607274 minus frozen 0.3151536733 gives +0.0221070541. Replacing only B while retaining the learned base and delta gives +0.0221178611. This separates the geometric comparison from the cross-arm difference. Replicate across draws and seeds before attributing general alignment.

## T3 | Failure mechanism and cost

Why could 5/5 original passes coexist with the W29 failure? The FD test added 33090 to an already absolute v25 index. Fixture 83 selected ngram4 offset 254285 outside the 229712-element vector, also exceeding gradient storage after adding the w prefix. The 2-gram probe checked a different in-range coordinate. Invalid memory access permits inconsistent observations. The W29 log cannot reconstruct the particular values read.

**Defect confirmed and repaired.** Correct offsets 221195 and 73605 are active. The seeded serial double path has no training reduction. Three runs produced identical traces, with the 4-gram analytic derivative 0.000152554737325 and centered estimate 0.000152554768817 at the unchanged h = 1e-5. The 1e-4 and 1e-6 probes corroborate the scale. No tolerance change.

**Cost attribution remains open.** W30 measured whole-gradient and refresh times. Those buckets cannot isolate a particular per-site kernel. The smoke matched all 16 updates, 10240 sites and stream hashes. Computed rates were 25559.62, 22733.79 and 27446.74 sites/s for base, learned and frozen. Compare matched updates and actual wall slices separately. Do not extrapolate the short timing order.

## T4 | Boundary and falsification

The final build had zero warnings. Three consecutive 298/298 passes and the finite smoke completed in 29.153 s. Maximum learned and frozen Frobenius residuals were 9.59150e-15 and 4.38365e-15. The baseline has no B. Stop on a residual above 1e-6, nonfinite state, dimension failure, unequal matched streams or a mutated null.

The staged command schedules 11 rotating 20 s slices per arm. Matched-step runs use separate 2000 and 6000 update limits. None of those long runs were executed. Before promotion, replicate at multiple seeds, compare both BPB protocols and G5 certified accuracy against the clean baseline at equal steps and wall budgets, check support and require zero certificate violations. The current diagnostic evaluates suffix BPB and retention only. No long-horizon gain or publication claim is certified.
