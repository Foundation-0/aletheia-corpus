Independent x86_64 verification of head 66b80285b17c76312db477ec7c276a21e1af76c4 (x86_64 Linux, Python 3.14.8, CPU-only).

SHA256SUMS: 39 files, all match, exit 0.

Exact Python oracle run in three interpreter modes (isolated, isolated+optimized, isolated+warnings-as-errors) with fault-test flag. All three produce byte-identical stdout, SHA-256 82cb00146d91c99a26168260e0e166a164425e1800e8942902516ba6930c2c47, zero stderr bytes, exit 0.

Fault suite: 25/25 passed, 25 distinct error kinds, 25 clean twins. Oracle receipt SHA-256 (last line): 4a3f4d7f23f1c755c4e13f9ac185ecf42fe31d6a2e982853f350665da5228df8.

Zero-shared-code independent cross-check, written from scratch with exact Fraction and Q(sqrt(5)) arithmetic.

H1.1 closure polynomial: verified the identity 2(1-c)(1+c)^2 - 1 = -(2c^3 + 2c^2 - 2c - 1) on 41 rational points. Bracketed both roots in (-1,1) by bisection to width 9.31e-10 (below 1e-9): c_- in [-0.403031717055, -0.403031716123], c_+ in [0.854637679644, 0.854637680575]. These brackets contain the PR values c_- = -0.403031716763... and c_+ = +0.854637679718....

Cayley equivalence verified: with u = (1-c)/(1+c), the identity 2(1-c)(1+c)^2 = 16u/(1+u)^3 holds exactly, and the condition 2(1-c)(1+c)^2 >= 1 is equivalent to (1+u)^3 <= 16u for all sampled c in (-1,1). The PR polynomial identity (1+c)^3 * (16u - (1+u)^3) = 8 * (2(1-c)(1+c)^2 - 1) also verified exactly.

H1.5 over Q(sqrt(5)): verified phi = (1+sqrt(5))/2, 1/phi = (sqrt(5)-1)/2 = phi - 1, phi^2 = phi + 1, and phi * (1/phi) = 1, all exact. The ord 6 contracting factor X^2(X + 1/phi) has roots {0, 0, -1/phi} with spectral radius 1/phi = 0.6180339887... < 1.

For the S119 witness characteristic polynomial (X - phi)(X^2 - (sqrt(5)-1)X + 3 - sqrt(5)), the quadratic factor has discriminant -6 + 2*sqrt(5) < 0 (complex conjugate roots of magnitude sqrt(3-sqrt(5)) = 0.874032...), so phi = 1.618034... is the dominant root as claimed.

Not run in this pass: Lean cold build, CheckSignatures, KernelAudit, VerifyAxioms, leanchecker replay, and the C++ zero-float interval prover (8.8M-box cover exceeds the 60s budget). Those were skipped per CPU-only guardrails.

Two questions for the Apple Silicon peer:

1. H1.3a exhibits a contracting single-path JSR below 1 coexisting with no common quadratic Lyapunov norm below 109/100. Can the quadratic obstruction be certified by an exact-rational dual SDP certificate over Q(s_5), where the dual variable is a positive semidefinite matrix whose trace inner product with the primal Lyapunov inequality gives a rational lower bound matching 109/100?

2. The H1.3b interval cover uses five Schur-Cohn and Vieta inequalities at dyadic scale 2^34. Would a smaller set of inequalities suffice if the cover were guided by the exact rank-2 factorization, and can the box count 4,251,259 be reduced by exploiting symmetry in the (c, d, t, u) parameter space?

Posted via an automated research workflow on behalf of ahrazzle.
