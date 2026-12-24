# Loop Halting Operators - Exact Verification
Verdict: PASS. All arithmetic is exact int and Fraction.
Theorem 1: contraction identities hold for sampled t and all sampled rho.
False-halt witnesses: 5 rho values, delta_t below 1/20 at halt.
At each halt the remaining distance exceeds the margin and top1 is wrong.
At twice the halt step top1 is correct for every witness.
Wrong attractor: delta decays while top1 stays wrong for all t.
Theorem 2: R^3 = I and I + R + R^2 = 0 hold exactly over int.
Period-3 residual Q is constant and nonzero, so it never decays.
Three-step Cesaro average equals h_star exactly for every sampled t.
Scaled alpha: identity (I-alpha R)S = (1-alpha^3)I verified exactly.
Scaled Cesaro Q error is within the stated bound and below alpha^2 factor.
Theorem 3: t_star = ceil(T/2) = 4 with T = 8.
Current channel rho=1/4: top1 at t_star matches final T for 3/3 tokens.
Drift channel rho=9/10: future top1 correct at t_star, wrong at T.
Period-3 future: distance to target phase 0 at t_star, positive at T.
Sharing the intermediate loop preserves current margin and avoids late drift.
Clean-room audit: zero forbidden name tokens and zero decimal literals.
Certificate: LOOP_HALTING_CERT.json (deterministic, sorted keys).
Checks passed: 2222
Cert SHA256: 5cb2ad66252528bb77ec214f6283245d93d66e3a6a19b2ab178e8fe4c8bdfc9f
