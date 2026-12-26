VERDICT: FAIL

**The principal results T1–T6 survive independent mathematical scrutiny. However, the report contains a demonstrably false quantitative inequality on its stated domain.** The defect is locally repairable.

### 1. Mathematical findings

- **T4 — PASS.** `SphericalSchurLPReport.md:116–157`. Both majorizations are correct. The full-support dependency lemma establishes component nullity at most one. The three convexity reductions correctly accommodate deficient rank, independent components and non-divisible dimensions.
- Strict convexity forces precisely the balanced regular simplices on the left. The right equality classification correctly includes the continuous family of planar triples for odd \(N\).
- Independently enumerated 30,578 component-rank profiles through \(d=20\), including deficient ranks. No counterexample found.
- Edge cases checked. \(k=1\) gives a simplex, \(k=d\) gives the cross-polytope. The intermediate dimension partitions for \(d=3,4\) are respectively \((2,1)\), and \((2,2),(2,1,1)\).
- **T6 — PASS.** `SphericalSchurLPReport.md:198–210`. Five obtuse vectors require at least two dependent components. Their possible decompositions are \(3+2\) or \(2+2+1\), giving minimum frame potentials \(17/2\) and \(9\), respectively.
- The unique minimizer up to orthogonal transformations and relabelling is an antipodal pair orthogonal to a regular triangle. Its spectrum is \((2,3/2,3/2)\).
- Independently verified the LP witness \(\nu=\frac12\delta_{-1}+\frac32\delta_{-1/3}+2\delta_0\). Degrees 1–12 are feasible, with zeros exactly at 1, 2, 5.
- Exact tail bounds give \(B_{12}(1/3)=42635/177147\), \(B_{12}(0)=231/1024\). Both parity margins are strictly positive. Hence the all-degree LP optimum is \(25/3\), with genuine gap \(1/6\).
- **T3 — PASS.** `SphericalSchurLPReport.md:90–110`. The divided-difference argument and equality conditions are correct. Deleting one ETF vector gives \(S=(M/d)I-uu^\top\), hence \(\delta_s=1/d\) and exact lower-bound attainment.
- **T2 — PASS.** `SphericalSchurLPReport.md:49–66`. The slack normalization, variance budget and determinant pinch are correct under the stated positivity conditions.
- **T1 and T5 — PASS.** `SphericalSchurLPReport.md:25–45,178–194`. The water-filling argument, conditional determinant inequalities and nested extremizers are sound.

### 2. Definite mathematical error

**`SphericalSchurLPReport.md:70–72` — FALSE for negative \(\lambda\).**

Take \(U=\{\pm e_1,\pm e_2,e_3\}\subset\mathbb R^3\), with \(\lambda=-1/3\), strictly inside the domain.
Then \(S=\operatorname{diag}(2,2,1)\), \(m=5/3\), \(\tau=4/9\). The claimed inequality becomes
\[
\log(32/27)\ge 3/16,
\]
which is false since \(\log(32/27)<5/27<3/16\).
The integral identity remains correct. Replace \((1+\lambda\mu_1)/\tau\) by \(\max_i(1+\lambda\mu_i)/\tau\), or restrict the estimate to nonnegative \(\lambda\).

### 3. Lean fidelity

- Inspected all 19 requested declarations. No `sorry`, `admit`, custom `axiom`, `native_decide`, vacuous configuration definitions or concealed conclusion assumptions found. Genuine matrix definitions appear at `SphericalSchurLP.lean:371–397`.
- Determinant, deficit, window and LP statements agree with their mathematical counterparts (`402–430,504–546,573–668`). Higher-degree positivity is explicitly assumed through `hr`, as disclosed in `SphericalSchurLPReport.md:264`.
- Obtuse, rigidity, stability, Turán, nested-block and attainment statements are substantive (`SphericalSchurLP.lean:806–895,1289–1294,1512–1523,1587–1603`).
- **Scope mismatch.** `block_chain` and `resolvent_trace` require \(\lambda\ge0\) (`1351,1443–1444`), whereas T1 covers the full positive-definite domain. `block_fischer` proves only the inequality (`1433–1434`).
- Full T4 majorization, equality classification and T6 LP feasibility remain informal, correctly disclosed at `SphericalSchurLPReport.md:254–262`. Lean was source-audited without recompilation under the directory restriction.

### 4. Oracle integrity

- `verify_oracle.py:31–34,895–911` — zero AST `assert` statements, zero floating-point literals. Both ordinary and optimized runs passed **7,518 checks**. Five independent in-memory mutants were detected.
- `verify_oracle.py:505–518` — exact \(S=30I\), with two modular determinant checks. Independently verified the full integer determinant by fraction-free elimination, obtaining \(8^{240}31^8\) exactly.
- `verify_oracle.py:827–860` — valid exact LP certificate computations. The universal tail conclusion additionally relies on the analytical integral argument.

**Recommendation:** Minor mathematical revision before acceptance. Correct the negative-\(\lambda\) counterexample and formalization scope. The central spectral sandwich and rank-versus-LP gap remain intact.
