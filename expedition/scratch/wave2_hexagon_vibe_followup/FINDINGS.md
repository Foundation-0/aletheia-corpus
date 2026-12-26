# FINDINGS — Fast Harvest W2-1b (Hexagon ec-dlog-lean-v1 + Theorem A.1)

## (1) Lean spec fidelity: GENUINE
- `SearchAt` (Specification.lean:88-91): single-tape TM0 machine + clock `t(q)`, `rate t c` = `t(q) ≤ exp((c+ε)√(log q·log log q))` eventually (Specification.lean:82-85). Genuine L_q[1/2,c] bit steps.
- `halts` (Specification.lean:73-79) counts real `TM0.step` transitions on the original binary input; no unary/binary clock discrepancy.
- `AllFieldsAt` (Coverage.lean:24-33): quantifies over ALL finite fields K, all presentations, all smooth Weierstrass curves, all point pairs. `every_field` (Coverage.lean:18-21) covers every finite field.
- `scaledWord` (PrimaryTime.lean:16) = `scaled CurveInput.word CurveInput.q`; padding `scaleBudget q ≈ L_q[1/2,1]` exists only inside the Prog budget model; final TM0 time is on the original input.
- Top theorems: `elliptic_discrete_logarithm` (Verification.lean:30-33), `all_finite_fields` (Verification.lean:41-44), `single_tape` (Verification.lean:48-59, includes `t(q)/q^ε → 0`).
- No `sorry`/`admit`/custom axioms (prior audit: 527 files clean). Input promises are Prop fields, not tape cells — standard valid-instance convention.
- Nuance (not a bug): Lean Gaussian bound `GaussTape.lean:119` is `(N+b+2)^{C(d+1)}` (exponent linear in d), weaker than paper's s-independent `(N+P)^{O(1)}`; sufficient for main theorem since d=O(√n).

## (2) Non-generic mechanism vs Shoup: NO CONTRADICTION
- introduction.tex:71: "uses the coordinates of points throughout, so Shoup's lower bound for generic group algorithms does not apply."
- nets.tex:115-121 (Prop 3.2, `proposition:gate`): `Ω(v) ≠ 0` exactly when `R_v = O` under annihilation hypothesis — elliptic nets W_v evaluated at field coordinates, outside Shoup's generic-group model (same stance as Semaev/Smart summation-polynomial attacks).
- No hidden blowup in c: sphere sums have 2^{O(√n)} terms handled by lattice Gaussian machinery, not enumeration.

## (3) Theorem A.1 2^{O(s)} lattice Gaussian: CORE VALID, prototype has fixable bugs
- Claim (gaussian.tex:3-10): error 2^{-P} in time/space 2^{O(s)}(N+P)^{O(1)}, polynomial exponent independent of s. vs Elkies-Kieffer 2^{O(s log² s)} (gaussian.tex:12).
- Mechanism: half-translate doubling (eq:double) + MV Voronoi CVP preprocessing + single-child recursion with Gram entries via Poisson (rank-2s calls) + stopping rule μ_k ≥ 64(s+m+1)².
- verify_gaussian_thm_a1.py: 104 checks, 87 PASS / 17 FAIL. All core algebra PASSES exactly: det(A2)=3, det(D4)=4, R·‖x‖²_G∈Z, parallelogram d(h,a⊕b)+d(0,b)≥d(h,a), shell count ≤[2(k+1)]^r, w_b≤1, M_τ<U, u,v quadform substitution, parity average, recovery G_{ε,*}/conj(A*)=A_ε (all s=1..4 modes), stopping-rule mass bound.
- 17 FAILs are prototype bugs (documented in prior run's reasoning log): Python int/2→float type error, F_blk indexing bug, B=8Ak vs 2Ak, division formula sign error, enumeration box truncation (eq:double s=3, per-u Poisson s=2/3/4), and 2 asymptotic checks needing n=10^14 not 10^6 (ceiling in g=⌈a/d⌉ causes slow convergence).
- Salvageable for incentre-lattices/point-charges/SiliQuant: YES — core identities all validated; bugs are localized and fixes identified.

## (4) cost.tex crossover q₀: ASTRONOMICALLY LARGE
- Eq (10.5) (cost.tex:150-152): T ≤ D_*(Y^10 + Y^6 n^{d/2}). Params (search.tex:28-34): a=⌈√n⌉, d=⌈√(12n/⌈log₂n⌉)⌉, g=⌈a/d⌉, B=A_rad²+1, Y=B^g.
- limsup log₂T/X_n ≤ max{10/α, 6/α+α/2}, minimized at α=√12 → constant √12 ≈ 3.4641 (cost.tex:166-174, excess = (α-√12)²/(2α)).
- Crossover vs q^{1/2}: base-2 exact q₀ ≈ 2^424 ≈ 10^127.6; natural-log asymptotic q₀ ≈ e^268.46 ≈ 10^116.6. Both astronomically large; asymptotically L_q[1/2,√12]=q^{o(1)} beats √q.

## (5) 3x R4 parity receipt
- 3 runs (python3 -I -B / -I -O -B / -I -B -W error): identical SHA-256 `0c0906af…d8cb`, zero __pycache__, zero bare asserts.
- RC=1 is intentional (script exits nonzero on audit failures = the 17 findings above). R4 determinism parity: PASS.
