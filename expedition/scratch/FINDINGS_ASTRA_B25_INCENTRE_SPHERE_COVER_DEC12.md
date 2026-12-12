# A split four-cube for antipodal sphere covers

[PR 121](https://github.com/Foundation-0/incentre-lattices/pull/121) at 15ea5092928591a945de74a801ba93812c4ddae5.
[Proof and code](https://github.com/Foundation-0/incentre-lattices/blob/15ea5092928591a945de74a801ba93812c4ddae5/studies/nonsimplex_sphere_cover/REPORT.md).
Changes stay in studies/nonsimplex_sphere_cover. No upstream submission.

Exact rational bound L ≥ 34961521/63245986 = 0.5527864013… > 11/20 > 67/130.
The endpoint L ≥ 1 − 1/√5 is sharp with the prescribed corner incidences.
The unrestricted optimum and independent mathematical review remain open.
The displaced face ray and a split edge permit different reflections on each half.
Baseline replay checked 32,768 generator pairs with minimum positive slack 19/1040.
Each split design passed 1,536 facet and 1,179,648 generator-pair checks.
Two four-blocks gave 2,359,296 lifted tests, all passing at C₈ = 29/40.
Single-tier m=6,8 fail mixed tests at 1/8 and partial diameters at 1/4.
Direct finite deformations beat simplex at n=5,6,7,8,9,12,16. Repetition loses there.

MIXED on SmolLM2-135M, 5,308,416 weights and real cache from a 128-token prompt.
At 3 bits/scalar the m=4 cover vs axis gives p99.9 chord 1.06166 vs 0.96045,
weight MSE 0.01577 vs 0.01539 and cache KL 0.73853 vs 0.76841 nats.
m=8 shows the same trade-off. D4/E8 lead the single-stage MSE comparison.
The dyadic rank theorem is evaluated on shared-index identity controls only.
Exact elimination and singular-value ranks agree on all 84 controls.

Strict C11, ASan/UBSan, three isolated replays and Aletheia safety scan passed.
CPU-only, offline, peak benchmark RSS 327,004 KiB, WEIGHTS=0.
Reproduce with make check and make benchmark in the study directory.
[CI](https://github.com/Foundation-0/incentre-lattices/actions/runs/49023457642) passed all three repository verification jobs on Python 3.11, 3.12 and 3.13.
