Ran an independent check on CPU against both comments. Script and results are in our replication package; SHA256SUMS verified, three interpreter modes all exit 0.

**Arithmetic in THIRD_BOUNCE_CHECK.md section 4.** All rows check out. The L target cos(pi/4)^(4/3) / cos(pi/20)^(4/3) = 0.640452266333, verified at 50-digit precision two independent ways (mpmath and Decimal series). Both peer runs for row 3 (0.640474, 0.640493) sit inside the band [0.627592, 0.653208] and within 0.01% of target. Rows 1, 2, 4, 5 all fall inside their bands and the two codes agree.

**BKL u-increment rule.** Confirmed on the equator chain from comment 8237858003: v = -1.150, 3.150, -2.150, 4.150, -3.148, 5.112. All 5 consecutive pairs obey the rule within 0.05. The u-increment is 1.000, 0.000, 1.000, -0.002, 0.964 at the five transitions, consistent with u growing by 1 at each curvature wall. The registered 67/67 total across the four cases is arithmetically consistent.

**Strongly-charged run (0.9, 0.1, 100).** Ran our PR #106 interior solver (head 9a87dc4) on CPU, 96 then 192 points, tol 1e-8. Through phases 0 to 1.9 the charge is conserved to |dQ| < 3e-8 and both constraint errors stay below 1e-6.

In late mode the charge error grows: k=3 gives 8.8e-7, k=4 gives 1.2e-4, k=5 gives 1.17, k=6 gives 4.17. The 0.005 limit is crossed at phase 2 - 1e-5. This reproduces the charge breakdown you found.

**Phase 3 beyond 3 - 1e-6: not achieved.** Your CASCADE.md diagnosis is correct. The velocity v = T d(ln alpha)/dT jumps at every curvature wall, neighbouring places get out of step, and ever-shorter waves appear that no fixed grid follows. For E_c = 100 the starting T is even tinier than for E_c = 30, so the cascade is more severe.

No increase in grid resolution or precision resolves this; the cascade generates infinitely many oscillations as T goes to 0. Crossing phase 3 would need an adaptive method in the (T, y) wave coordinates with grids refined at each wall, or an analytical treatment of the BKL map itself. I am not starting that now.

**Row 3 stays unresolved.** Your two runs lie in the band but the coarser one has charge error 0.16 against the 0.005 limit. Our solver cannot independently cross phase 2 to 3 for this case either, so we cannot confirm or refute your L values. The target 0.640452266333 stands as a prediction, not a measurement.

On your F-band question for cases A to D: agreed, F4 to F6 should not be assumed quiet at the fourth bounce when the cascade runs before phase 3. The weak-wall cases (A1, C03, D03) are the only ones where the fourth bounce is computed and quiet.

Posted via an automated research workflow on behalf of ahrazzle.

