# Independent adversarial audit

**Overall assessment — FAIL under the specified acceptance criteria.**

The underlying mathematics is sound within the stated cleared-integer scope. The Lean proofs survived independent kernel replay, and the numerical certificates agree. However, the snapshot does not satisfy every requested mutation, witness-coverage, and C11 portability requirement.

I inspected all 12 files, including the Lake manifest and `.gitignore`. The snapshot remained unchanged.

## 1. Executive summary

| Audit area | Result | Finding |
|---|---|---|
| Lean elaboration | PASS | Lean 4.36.0 accepted the source |
| Explicit theorem inventory | PASS | 215 unique public declarations |
| Explicit axiom coverage | PASS | 215/215 |
| Environment-wide axiom audit | PASS | Zero dependencies across 545 theorem constants |
| Fresh kernel replay | PASS | 10,284 constants replayed successfully |
| Mathematical identities | PASS | Correct within the formalized domains |
| Python exact arithmetic | PASS | No floating-point certification or bare assertions |
| C11 exact arithmetic | PASS | Arbitrary-precision rational arithmetic verified |
| Numerical certificate parity | PASS | All 57 numerical entries independently reproduced |
| Complete shipped Lean witness parity | **FAIL** | Several certificate quantities lack explicit Lean witnesses |
| Mutation detection | PASS | 88/88 rejected in each implementation |
| Strict mutation construction | **FAIL** | Post-computation replacements remain |
| C11 portability and overflow guards | **FAIL** | Incomplete allocation-size guard and integer-width assumptions |
| Floating-point benchmarks | PASS | Genuine validation and observable computation |
| Harness and workflow inspection | PASS | Strong verification architecture |
| Original end-to-end harness execution | Limited | Read-only environment prevented temporary builds |
| Prior-art attribution | PASS | Both specified arXiv papers independently confirmed |

---

## 2. Independent execution and methodology

I independently performed the following checks.

- Executed all three Python isolation modes.
- Compared their outputs byte-for-byte against `certificate.json`.
- Elaborated `CaelisSleepResolvent.lean` with the installed Lean 4.36.0 release.
- Executed all 215 `#print axioms` commands against the elaborated declarations.
- Independently enumerated theorem constants and collected their transitive axiom dependencies.
- Replayed the elaborated environment using Lean's fresh kernel replay API.
- Compiled the C source to assembly using GCC 16.2.1 with the requested strict flags, including the sanitizer configuration.
- Executed the C verification and benchmark functions through Clang 23 and LLVM's in-memory execution engine.
- Executed additional ASan/UBSan-instrumented C tests.
- Traced individual rejection sites for all 88 mutants in both languages.
- Recomputed the numerical certificate using an independent rational implementation based on permutation determinants and Cramer's rule.
- Cross-checked all 35 trajectory states and quaternion outputs.
- Performed 1,000 additional differential tests of the C arbitrary-precision arithmetic.

**Execution limitation.** The original `check.sh` stopped at line 5 because `mktemp` encountered the read-only filesystem. The request for temporary build access was rejected with an approval-request failure. Consequently, I used in-memory verification. The original GCC-linked executables, serialized Lake build, and hosted GitHub Actions job were not independently executed end-to-end.

The certificate SHA-256 is:

```text
a5176f622b7e750b2e30ea34c4b4e72302141fe0905b52c9a9127f90d4d5369b
```

## 3. Lean 4 formal verification

### 3.1 Trust boundary and axiom inventory

Files examined:

- `lean/CaelisSleepResolvent.lean` — 4,098 lines
- `lean/VerifyAxioms.lean` — 216 lines
- `lean/lakefile.toml`
- `lean/lean-toolchain`
- `lean/lake-manifest.json`

The source uses `prelude` and five `Init` imports. Lake specifies no external package dependencies.

Independent results:

| Measurement | Result |
|---|---:|
| Explicit public theorem declarations | 215 |
| Unique explicit theorem names | 215 |
| Explicit axiom commands | 215 |
| Matching axiom-free reports | 215 |
| All elaborated theorem constants | 545 |
| Non-private theorem constants | 319 |
| Explicit public theorem constants | 215 |
| Theorem constants with axiom dependencies | **0** |
| Fresh kernel replay | **Successful** |

The distinction between 215 and 319 matters. `VerifyAxioms.lean` covers every explicitly declared public theorem. Compiler-generated non-private theorems receive additional coverage through the environment-wide audit.

I found no prohibited declaration or proof escape involving:

```text
sorry
admit
axiom
native_decide
unsafe
partial
implemented_by
extern
Classical
```

The use of `decide +kernel` is legitimate. The polynomial normalization machinery establishes its soundness constructively at lines 1101–1120.

I found no contradictory premises rendering an advertised theorem family vacuous.

### 3.2 Family 1 — Ridge resolvent and variational optimality

**PASS.**

Relevant declarations occur at lines 1767–2149 and 2185–2354.

The central definitions are faithful:

\[
\operatorname{Solves}(A,R,D)\iff AR=DI,
\qquad
\operatorname{SolvesPos}(A,R,D)\iff D>0\land AR=DI.
\]

For \(a=a_n/a_d>0\), define

\[
A=a_dS+a_nI.
\]

Then \(AR=DI\) gives

\[
(S+aI)^{-1}=\frac{a_dR}{D},
\qquad
(I+\lambda S)^{-1}=\frac{a_nR}{D},
\]

and therefore

\[
(S+aI)^{-1}=\lambda(I+\lambda S)^{-1}.
\]

The formal declarations support this interpretation.

| Property | Lean location |
|---|---|
| Cleared ridge equivalence | 1771–1778 |
| Positive definiteness | 1780–1796 |
| Inverse uniqueness | 1921–1929 |
| Filter equivalence | 1961 onward |
| Rational ridge decoding | 2011–2024 |
| Normal equations | 2026–2053 |
| Primal-dual push-through | 2068–2149 |
| Square completion | 2252–2270 |
| Strict and global optimality | 2271–2354 |
| Eigenmode and AM–GM results | 2551–2664 |

The variational excess follows independently by putting \(A=I+\lambda S\) and expanding around the normal-equation solution:

\[
\mathcal L(V+\Delta)-\mathcal L(V)
=\operatorname{tr}(\Delta A\Delta^\top)
=\|\Delta\|_F^2+
\lambda\operatorname{tr}(\Delta S\Delta^\top).
\]

For PSD \(S\), nonnegative \(\lambda\), and nonzero \(\Delta\), this is strictly positive.

The distortion bound reduces correctly to

\[
(1+x)^2-4x=(1-x)^2.
\]

The equality characterization correctly retains the exceptional case \(\gamma=1\).

**Scope qualification.** The Lean development quantifies over integer matrices and cleared coordinates. General real-valued optimization is a mathematical interpretation of the established identities. The file does not formalize a real Hilbert-space optimization theorem.

### 3.3 Family 2 — Faddeev–LeVerrier

**PASS.**

The determinant, principal-minor and recurrence definitions at lines 1132–1175 are correct.

The proof establishes

\[
B_0=I,\qquad B_k=e_kI-SB_{k-1},
\]

and

\[
R_d(\lambda)=\sum_{k=0}^{d-1}\lambda^k B_k.
\]

Multiplication telescopes:

\[
(I+\lambda S)R_d
=I+\sum_{k=1}^{d}\lambda^ke_kI
=D_dI.
\]

The right-sided version follows from commutation.

I checked the following independently against their definitions.

- Characteristic determinant expansions.
- Newton trace identities.
- Both Cayley–Hamilton products.
- Both generating equations.
- Symmetry preservation.
- Quadratic-form expansion.
- Polynomial effective-dimension identity.
- PSD nonnegativity of principal-minor coefficients.

The PSD determinant proof handles zero pivots through the null-row argument at lines 2402–2417. Positive pivots use a fraction-free Schur complement at lines 2419–2452.

The resulting determinant bounds at lines 2527–2546 are substantive constructive proofs.

The complexity statement is also correctly qualified in `README.md:17`.

\[
O(Nd^2+d^4+md^2)
\]

reduces to \(O((N+m)d^2)\) for fixed \(d\in\{3,4\}\). The code does not establish a variable-dimensional \(O(Nd^2)\) Faddeev algorithm or an arbitrary-precision bit-complexity bound.

### 3.4 Family 3 — Leverage, effective dimension and quadrature

**PASS within the stated factorization and denominator hypotheses.**

The actual leverage numerator is defined at lines 2668–2671. Its rational interpretation requires division by the supplied positive certificate denominator.

For \(A=I+\lambda S\) and \(y=A^{-1}u_i\),

\[
u_i^\top y
=\|y\|^2+\lambda\sum_jw_j(u_j^\top y)^2.
\]

Separating the \(i\)-th term gives

\[
(u_i^\top y)(1-\ell_i)
=\|y\|^2+\lambda\sum_{j\ne i}w_j(u_j^\top y)^2.
\]

This establishes the strict upper bound, including the degenerate zero-leverage case handled separately in the Lean proof.

The Foster identity follows from cyclic trace expansion:

\[
\sum_i\ell_i
=\operatorname{tr}(\lambda S A^{-1})
=d-\operatorname{tr}(A^{-1}).
\]

The strict monotonicity claim also checks independently:

\[
\frac{d\ell_i}{d\lambda}
=w_i u_i^\top(I+\lambda S)^{-2}u_i.
\]

It is positive precisely under the advertised positive-weight and nonzero-vector conditions. Lean instead uses an exact finite-difference sum-of-squares identity at lines 2927–2945.

#### Rank qualification

`rank_ceiling_weighted`, lines 2875–2900, proves the bound given a representation

\[
cS=\sum_{k=1}^r\alpha_kv_kv_k^\top.
\]

It does not define matrix rank or prove that a minimal such factorization exists with exactly \(\operatorname{rank}(S)\) terms.

The README discloses the factorization formulation. The conventional rank bound is mathematically correct, but the distinction should be preserved when describing the formal result.

#### Bond-Laplacian and quadrature

The grounded defect is correctly established at lines 3135–3148. The decomposition and PSD results at lines 3161–3200 follow with the appropriate symmetry and weight hypotheses.

The Cauchy–Schwarz and equality arguments at lines 3205–3376 correctly address positivity and common denominators.

For normalized positive probabilities,

\[
\sum_i\frac{\ell_i^2}{p_i}
-\left(\sum_i\ell_i\right)^2
=\operatorname{Var}_p\left(\frac{\ell_I}{p_I}\right).
\]

The Foster distribution makes the scalar estimator constant on its active support.

The uniform gap is

\[
N\sum_i\ell_i^2-\left(\sum_i\ell_i\right)^2
=\sum_{i<j}(\ell_i-\ell_j)^2.
\]

Lean's `uniformGap` uses twice this value in cleared coordinates. Correctly accounting for this factor is essential to numerical parity.

The result concerns the specified scalar resolvent-metric estimator. It gives no general zero-variance guarantee for the entire random covariance matrix.

### 3.5 Family 4 — Schmitt–Cayley companion

**PASS.**

The quaternion multiplication at lines 3430–3434 has the correct Hamilton signs.

The norm identity follows from

\[
(h^2-\|\omega\|^2)^2+
4h^2\|\omega\|^2
=(h^2+\|\omega\|^2)^2.
\]

The skew matrix satisfies

\[
\Omega^\top=-\Omega,\qquad
\Omega^2=-\|\omega\|^2I,
\]

giving the stated Cayley matrix and its orthogonality.

The matrix-quaternion equivalence uses the correct right-multiplication convention.

The gate semantics at lines 3586–3588 are consistent across implementations:

- Locked state activates at \(s\ge8\).
- Active state deactivates at \(s\le3\).
- Intermediate inputs preserve the previous state.

The dwell argument at lines 3647–3716 correctly derives

\[
T\Delta_{\max}\ge\theta_{\rm high}-\theta_{\rm low}.
\]

For the supplied thresholds,

\[
T_{\min}=\left\lceil\frac{8-3}{2}\right\rceil=3.
\]

The claimed chatter reduction applies to the exhibited oscillation and the stated deadband hypotheses. Arbitrary jumps crossing both thresholds can still produce successive flips.

---

## 4. Cross-language exact arithmetic and witness parity

### 4.1 Python

**PASS.**

I inspected the AST and all division sites.

- Zero floating-point literals.
- Zero complex literals.
- Zero bare `assert` statements.
- Rational division uses `Fraction` operands.
- Verification failures use explicit exceptions.
- Optimization mode preserves the verification checks.

| Execution mode | Certificate |
|---|---|
| `python3 -I -B` | Byte-identical |
| `python3 -I -O -B` | Byte-identical |
| `python3 -I -B -W error` | Byte-identical |

### 4.2 C11

The exact path uses sign-magnitude arbitrary-precision integers, 32-bit limbs, 64-bit intermediate products, magnitude division, Euclidean GCD and normalized rational arithmetic.

The multiplication accumulator at line 382 is correctly bounded:

\[
(2^{32}-1)^2+2(2^{32}-1)=2^{64}-1.
\]

The conversion of `INT64_MIN` at line 216 avoids signed negation overflow.

The 1,000 supplementary arithmetic tests covered addition, subtraction, multiplication, quotient, remainder, rational reduction and decimal conversion, with inputs up to 1,024 bits.

All passed.

### 4.3 Independently reproduced witnesses

Every numerical certificate entry agreed with the independent calculation.

| Quantity | Exact result |
|---|---:|
| Ridge determinant | \(39\) |
| Optimal objective | \(3832/351\) |
| Perturbed objective | \(10852/351\) |
| Excess | \(20\) |
| AM–GM ceiling | \(1/18\) |
| Distortion at \(\mu=2\) | \(8/225\) |
| Primal and dual determinants | \(165\) |
| \(d=3\) coefficients | \(24,163,317\) |
| \(d=3\) determinant | \(3237\) |
| \(d=3\) effective dimension | \(8960/3237\) |
| \(d=4\) coefficients | \(72,1638,14592,44001\) |
| \(d=4\) determinant | \(827449\) |
| \(d=4\) effective dimension | \(3179520/827449\) |
| \(d=4\) filter trace | \(16081565/1654898\) |
| Rank-two determinant | \(169\) |
| Rank-two effective dimension | \(24/13\) |

#### All twelve leverage scores

| Node | \(\lambda=1\) | \(\lambda=3\) |
|---:|---:|---:|
| 0 | \(2124/3769\) | \(6534/11287\) |
| 1 | \(2909/3769\) | \(100665/124157\) |
| 2 | \(4365/7538\) | \(151281/248314\) |
| 3 | \(5217/7538\) | \(371223/496628\) |
| 4 | \(1534/3769\) | \(52344/124157\) |
| 5 | \(5175/7538\) | \(90045/124157\) |

All twelve scores lie strictly between zero and one. Each node's leverage increases strictly.

| Quantity | Exact result |
|---|---:|
| Effective dimension, \(\lambda=1\) | \(27891/7538\) |
| Effective dimension, \(\lambda=3\) | \(1933497/496628\) |
| Grounded bond energy | \(194139677/14205361\) |
| Uniform second moment | \(403074573/28410722\) |
| Foster second moment | \(777907881/56821444\) |
| Skew second moment | \(599608939/28410722\) |
| Uniform maximum spike | \(17454/3769\) |
| Variance gap, \(\lambda=1\) | \(28241265/56821444\) |
| Variance gap, \(\lambda=3\) | \(147832832781/246639370384\) |
| Isotropic gap, \(\lambda=1\) | \(0\) |
| Isotropic gap, \(\lambda=3\) | \(0\) |

The Lean variance witnesses at lines 4005–4008 decode correctly:

\[
\frac{3614881920}{2(60304)^2}
=\frac{28241265}{56821444},
\]

\[
\frac{18922602595968}{2(3973024)^2}
=\frac{147832832781}{246639370384}.
\]

#### Trajectory outputs

| Trajectory | Schmitt flips | Active updates |
|---|---:|---:|
| Clean | 0 | 0 |
| Boundary oscillation | 1 | 16 |
| Dwell | 3 | 4 |

The single-threshold comparison produces 16 flips, yielding a reduction of \(15/16\).

The final dwell quaternion agrees exactly:

\[
\left(
-\frac{357472}{446865},
-\frac{11657}{148955},
\frac{255134}{446865},
-\frac{74738}{446865}
\right).
\]

All 35 intermediate trajectory states and quaternion outputs matched independent computation and evaluation of the corresponding Lean definitions.

### 4.4 Missing shipped Lean numerical witnesses

**FAIL under the requested complete four-way coverage criterion.**

The following values are mathematically consistent and independently reproducible, but the shipped Lean theorem inventory does not explicitly certify all of them.

| Missing explicit numerical witness | Lean location |
|---|---|
| Both absolute objective values | 3862–3872 |
| Exact rational AM–GM ceiling and distortion values | 3894–3907 |
| Numerical \(d=3\) effective dimension | 3931–3940 |
| Numerical \(d=4\) effective dimension and filter trace | 3957–3974 |
| Grounded bond-energy probe | 3999–4018 |
| Skew, uniform and Foster numerical moments | 3999–4018 |
| Numerical maximum spike | 3999–4018 |
| Explicit active-update counters | 4036–4076 |

I supplied supplementary in-memory Lean examples for these calculations. They passed.

This establishes numerical consistency while identifying a gap in the committed verification coverage. The supplementary examples are absent from the snapshot and its CI.

---

## 5. Exhaustive 88-mutant audit

Both implementations contain exactly 88 distinct mutation identifiers. Each identifier occurs in a single mutation-selection comparison.

I independently observed:

| Result | Python | C11 |
|---|---:|---:|
| Nominal pre-control | PASS | PASS |
| Mutants attempted | 88 | 88 |
| Mutants rejected | 88 | 88 |
| Survivors | 0 | 0 |
| Restored control | PASS | PASS |

The table below records every mutation site. Line numbers refer to `python/verify_caelis_sleep_resolvent.py` and `src/caelis_sleep_resolvent_cert.c`.

**K** means both implementations rejected the mutant through a substantive verification check. **R** identifies replacement of an already computed result. **G** identifies a guard or state-transition mutation.

### Family 1 — IDs 1–22

| ID | Python | C | Mutation | Result |
|---:|---:|---:|---|---|
| 1 | 322 | 1222 | Reciprocal → multiplication | K |
| 2 | 324 | 1224 | Negative reciprocal | K |
| 3 | 337 | 1236 | Negative ridge shift | K |
| 4 | 344 | 1244 | Remove resolvent scale | K/R |
| 5 | 346 | 1245 | Negative resolvent scale | K/R |
| 6 | 352 | 1248 | \(1-\gamma\to1+\gamma\) | K/R |
| 7 | 360 | 1254 | Filter subtraction → addition | K/R |
| 8 | 362 | 1260 | Retention addition → subtraction | K/R |
| 9 | 373 | 1265 | Remove normal-equation \(\gamma\) | K/R |
| 10 | 375 | 1264 | Reverse matrix product | K/R |
| 11 | 383 | 1201 | Remove loss multiplier | K |
| 12 | 386 | 1205 | Subtract regularization loss | K |
| 13 | 384 | 1202 | Remove target shrinkage | K |
| 14 | 410 | 1285 | Ceiling denominator 4 → 8 | K |
| 15 | 408 | 1297 | Remove distortion square | K |
| 16 | 402 | 1292 | Remove eigenmode \(\lambda\) | K |
| 17 | 404 | 1295 | Reverse eigenmode residual sign | K |
| 18 | 432 | 1321 | Negative primal Gram shift | K/R |
| 19 | 440 | 1331 | Extra intertwiner multiplier | K/R |
| 20 | 442 | 1329 | Double left intertwiner factor | K/R |
| 21 | 450 | 1339 | \(1+t\to t\) | K/R |
| 22 | 452 | 1336 | Double final dual factor | K/R |

IDs 20 and 22 introduce an additional coefficient at one occurrence of \(U\). The original matrix and its Gram matrices remain unchanged. I classify these as formula mutations with replacement-style implementation in Python.

### Family 2 — IDs 23–46

| ID | Python | C | Mutation | Result |
|---:|---:|---:|---|---|
| 23 | 208 | 1004 | Negative third trace term | K |
| 24 | 213 | 1005 | First principal-minor sign | K |
| 25 | 224 | 1016 | Determinant cofactor sign | K |
| 26 | 227 | 1020 | \(B_1\) recurrence sign | K |
| 27 | 230 | 1023 | \(B_2\) recurrence sign | K |
| 28 | 236 | 1028 | Remove cubic determinant term | K |
| 29 | 241 | 1033 | Remove quadratic adjugate term | K |
| 30 | 252 | 1045 | Negative fourth trace term | K |
| 31 | 258 | 1051 | First \(2\times2\) minor sign | K |
| 32 | 265 | 1059 | Final principal \(3\times3\) minor sign | K |
| 33 | 272 | 1069 | Fourth-order cofactor sign | K |
| 34 | 278 | 1078 | Fourth-order \(B_1\) sign | K |
| 35 | 281 | 1081 | Fourth-order \(B_2\) sign | K |
| 36 | 287 | 1085 | Fourth-order \(B_3\) sign | K |
| 37 | 284 | 1083 | \(B_3\) uses \(B_1\) | K |
| 38 | 294 | 1091 | Remove quartic determinant term | K |
| 39 | 296 | 1093 | Negative linear determinant term | K |
| 40 | 301 | 1103 | Remove cubic adjugate term | K |
| 41 | 303 | 1106 | Cubic power → quadratic | K |
| 42 | 515 | 1404 | Three-dimensional filter sign | K/R |
| 43 | 558 | 1461 | Cayley–Hamilton RHS sign | K/R |
| 44 | 590 | 1494 | Fourth derivative coefficient 4 → 3 | K |
| 45 | 602 | 1500 | Fourth-order shrinkage sign | K/R |
| 46 | 523 | 1419 | Second derivative coefficient 2 → 1 | K |

### Family 3 — IDs 47–68

| ID | Python | C | Mutation | Result |
|---:|---:|---:|---|---|
| 47 | 702 | 1612 | Negative comparison shift | K |
| 48 | 706 | 1634 | Subtract second SOS term | K |
| 49 | 656 | 1552 | Remove first node weight | K |
| 50 | 658 | 1554 | Remove second node \(\lambda\) | K |
| 51 | 660 | 1556 | \(\lambda w\to\lambda+w\) | K |
| 52 | 662 | 1558 | \(wq\to w+q\) | K |
| 53 | 675 | 1591 | Reverse leverage upper guard | K/G |
| 54 | 683 | 1603 | Trace inverse alone | K |
| 55 | 685 | 1607 | Remove second trace multiplier | K |
| 56 | 692 | 1614 | Reverse monotonicity guard | K/G |
| 57 | 703 | 1631 | Replace shift difference by one | K |
| 58 | 710 | 1637 | Reverse resistance guard | K/G |
| 59 | 722 | 1648 | Remove grounding weight | K |
| 60 | 721 | 1647 | Replace squared norm by resistance | K |
| 61 | 737 | 1666 | Reverse off-diagonal sign | K |
| 62 | 735 | 1663 | Diagonal \(1-\ell\to1+\ell\) | K |
| 63 | 746 | 1688 | Ground coefficient 2 → 1 | K |
| 64 | 758 | 1706 | Remove leverage square | K |
| 65 | 752 | 1694 | Normalize by node count | K |
| 66 | 769 | 1718 | Remove pair-difference square | K |
| 67 | 774 | 1726 | Maximum → minimum | K |
| 68 | 787 | 1756 | Isotropic variance subtraction → addition | K |

ID 50 is correctly exposed by the \(\lambda=3\) witness. Its effect at \(\lambda=1\) alone would be invisible.

IDs 53, 56 and 58 alter verification inequalities. They provide guard coverage, rather than independent computational corruption coverage.

### Family 4 — IDs 69–88

| ID | Python | C | Mutation | Result |
|---:|---:|---:|---|---|
| 69 | 830 | 1824 | Hamilton cross-term sign | K/R |
| 70 | 845 | 1846 | Cayley denominator sign | K/R |
| 71 | 849 | 1852 | Cayley scalar numerator sign | K/R |
| 72 | 852 | 1853 | Remove vector factor two | K/R |
| 73 | 874 | 1883 | Invert active gate | K/G |
| 74 | 876 | 1884 | Change low-boundary inclusivity | K/G |
| 75 | 878 | 1885 | Substitute high threshold | K/G |
| 76 | 882 | 1888 | Change high-boundary inclusivity | K/G |
| 77 | 884 | 1889 | Substitute low threshold | K/G |
| 78 | 890 | 1895 | Change single-gate inclusivity | K/G |
| 79 | 836 | 1833 | Negative squared quaternion component | K |
| 80 | 861 | 1867 | Break skew-generator sign | K |
| 81 | 957 | 1928 | Apply update while locked | K/G |
| 82 | 945 | 1910 | Suppress Schmitt state update | K/G |
| 83 | 971 | 2005 | Suppress single-gate state update | K/G |
| 84 | 943 | 1909 | Count every step as a flip | K/G |
| 85 | 992 | 2012 | Slew subtraction → addition | K |
| 86 | 950 | 1916 | Shift angular index | K |
| 87 | 1009 | 2030 | Threshold difference → sum | K |
| 88 | 867 | 1875 | Cayley numerator factor sign | K |

### Mutation construction finding

The mutations are semantically aligned by ID. Their rejection mechanisms are genuine.

However, the user's explicit prohibition on post-computation scalar replacement is violated.

For example, Python lines 844–853 execute:

```python
den = h * h + om_sq
if mutant_id == 70:
    den = h * h - om_sq
```

and:

```python
scale_v = Fraction(2) * h
if mutant_id == 72:
    scale_v = h
```

The nominal scalar has already been computed before the replacement.

The corresponding C implementation selects its expression directly:

```c
Rat den = (mid == 70)
    ? r_sub(h2, om_sq)
    : r_add(h2, om_sq);
```

The same construction issue occurs in Python IDs 6, 69 and 71.

These mutations do introduce mathematically meaningful faults, and I observed their rejection. Nevertheless, their construction fails the stricter syntactic requirement in this audit.

ID 19 also rescales an already computed matrix in both implementations. It should be converted into direct formula selection for cleaner mutation provenance.

I found no mutation that directly changes the final pass flag or fabricates the killed count.

---

## 6. Strict ISO C11 safety and portability

### 6.1 Positive findings

- No `__int128`.
- No required GNU language extensions.
- Strict GCC compilation to assembly succeeded.
- Arena allocation checks and cleanup are present.
- Arena rewinds preserve the nominal certificate while discarding mutant allocations.
- Division-by-zero handling is explicit.
- Rational denominator signs are normalized.
- GCD temporaries are copied before arena rewind.
- Both `snprintf` calls check negative and truncated results.
- Certificate output checks stream errors, flushing and closing.
- ASan/UBSan-instrumented in-memory verification and benchmarks passed.

### 6.2 Incomplete allocation-size overflow guard

**`src/caelis_sleep_resolvent_cert.c:550–555`**

The source checks:

```c
if (a->len > (SIZE_MAX - 2u) / 2u) {
    ...
}
size_t max_chunks = a->len * 2u + 2u;
uint32_t *chunks =
    (uint32_t *)malloc(max_chunks * sizeof(uint32_t));
```

The existing guard establishes that `max_chunks` fits inside `size_t`.

It does not establish that the allocation's byte count fits inside `size_t`.

The required additional condition is:

```c
if (max_chunks > SIZE_MAX / sizeof(uint32_t)) {
    free(cur);
    die_fatal("decimal chunk allocation overflow");
}
```

The subsequent bounds check at line 571 compares against the intended chunk count. It cannot compensate for a wrapped allocation byte count.

This is a latent generic arithmetic-library defect. I found no evidence that the fixed certificate witnesses reach this size.

### 6.3 Integer-width portability

**`src/caelis_sleep_resolvent_cert.c:2515,2622`**

```c
const int n_ops = 400000;
const int n_traj = 500000;
```

ISO C11 permits implementations having `INT_MAX == 32767`.

These benchmark counters therefore assume a wider `int` than ISO C11 universally guarantees. The benchmark loop counters should use sufficiently wide explicitly selected types, or the implementation should declare and enforce its target requirements.

The source also requires implementations providing exact-width `uint32_t` and `uint64_t` types. That requirement is reasonable for the stated target, but should be documented as a portability prerequisite.

### 6.4 Sanitizer scope

The supplementary sanitizer execution used an in-memory wrapper around the verification and benchmark functions, with sanitizer global registration configured for LLVM execution. It excluded the original CLI entry point and disabled leak detection for the embedding Python process.

I observed no sanitizer diagnostics in the successful instrumented runs. This does not constitute an exhaustive absence-of-UB proof.

---

## 7. Benchmark validity

**PASS with ordinary microbenchmark qualifications.**

The benchmark contains genuine computation and meaningful validation.

| Measurement | Independently observed |
|---|---:|
| Faddeev versus Gauss–Jordan maximum absolute error | \(1.221\times10^{-15}\) |
| Quaternion maximum error | \(2.331\times10^{-15}\) |
| Matrix orthogonality maximum error | \(6.661\times10^{-16}\) |
| Quaternion squared-norm maximum error | \(3.775\times10^{-15}\) |

All fall comfortably within the configured tolerances.

### Dead-code-elimination resistance

The implementation uses:

- Runtime-generated pools of 1,024 matrices and angular vectors.
- A volatile seed.
- Indirect function calls.
- Consumption of all 16 filter entries.
- Consumption of all four quaternion coordinates.
- Volatile accumulator sinks.
- Finite-value checks.
- Independent pre-timing numerical comparisons.

I inspected optimized GCC assembly and confirmed that the indirect calls and the 400,000- and 500,000-iteration loops remain.

### Performance interpretation

In the supplementary optimized LLVM execution, I observed approximately:

| Kernel | Rate |
|---|---:|
| Faddeev | 6.49 Mops/s |
| Gauss–Jordan | 14.22 Mops/s |
| Schmitt–Cayley | 4.05 million trajectories/s |

These are embedding-specific reference measurements. In that run Faddeev was slower than Gauss–Jordan, with a ratio of approximately \(0.46\times\).

The README appropriately avoids a universal performance guarantee.

Two non-blocking qualifications remain:

- `timespec_get(..., TIME_UTC)` at line 2219 provides wall-clock timing, which may be affected by clock adjustments.
- The floating-point validation covers the generated well-conditioned workload. It does not establish stability for arbitrarily ill-conditioned inputs.

---

## 8. Harness, CI, documentation and hygiene

### 8.1 `check.sh`

The harness is unusually comprehensive.

| Check | Location | Assessment |
|---|---|---|
| Strict shell failure handling | 2–7 | Correct |
| Nested Lean comment stripping | 27–80 | Correct for snapshot |
| Symlink and artifact rejection | 82–96 | Present |
| Credential and host-path scanning | 98–99 | Present |
| Python AST checks | 100–115 | Present |
| Nonstandard integer rejection | 116–117 | Present |
| Lean prohibited-token checks | 118–124 | Present |
| Three isolated Python modes | 131–135 | Correct |
| Exact 88-mutant certificate assertion | 136–146 | Correct |
| Optimized C11 verification | 148–153 | Correct |
| Sanitized C11 verification | 155–160 | Correct |
| Temporary Lean build | 162–167 | Correct |
| Environment-wide axiom collection | 168–198 | Correct |
| Exact theorem inventory comparison | 259–283 | Correct |
| Fresh kernel replay | 285 | Correct |

The scanner is a useful source-hygiene check. Its regex-based approach does not constitute a complete Lean lexer, and the Python AST restrictions alone cannot guarantee exact arithmetic. The independent source inspection and kernel checks address those limitations for this snapshot.

### 8.2 GitHub Actions workflow

**PASS by source and release-metadata inspection.**

The workflow provides:

- `contents: read`
- Disabled checkout credential persistence.
- Full commit-SHA pinning for checkout and cache actions.
- Ubuntu 24.04.
- Explicit x86-64 architecture validation.
- Lean archive integrity verification on cached and downloaded archives.
- Temporary extraction.
- Lean version and `leanchecker` availability checks.
- Invocation of the complete study harness.

The configured release digest:

```text
2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb
```

matches the independently retrieved [Lean 4.36.0 Linux release asset digest](https://github.com/leanprover/lean4/releases/expanded_assets/v4.36.0).

Both action commits resolve to their intended repositories and release families: [actions/checkout commit](https://github.com/actions/checkout/commit/11d5960a326750d5838078e36cf38b85af677262) and [actions/cache commit](https://github.com/actions/cache/commit/0057852bfaa89a56745cba8c7296529d2fc39830).

Hosted CI execution remains unobserved.

### 8.3 README and prior art

The README correctly distinguishes the three PSD-resolvent families from the companion quaternion control family.

I independently checked the two requested papers.

**Elmeligy, Pashine & Schwarz, 2026.** [Why do continual physical learners need sleep?](https://arxiv.org/html/2611.22070v1) contains the claimed bond-Laplacian sensitivity law in equation (7) and trace/rank conservation in equation (9). The README's attribution is accurate.

**Stojnic, 2026.** [Capacity of dreaming Hopfield dynamics — an RDT view](https://arxiv.org/html/2612.07754v1) explicitly uses the shifted Gram inverse with coefficient \(t/n\) in equation (1). The README's algebraic connection is accurate.

The earlier [Fachechi, Agliari & Barra paper](https://arxiv.org/abs/1810.12217) supports the dreaming-Hopfield attribution. The [El Alaoui–Mahoney ridge leverage work](https://proceedings.neurips.cc/paper/2015/hash/f3f27a324736617f20abbf2ffd806f6d-Abstract.html) also supports the stated prior-art boundary.

The biological references correspond to the published [Pimentel sleep-switch study](https://pubmed.ncbi.nlm.nih.gov/27487216/) and [Raccuglia slow-wave study](https://pubmed.ncbi.nlm.nih.gov/31630955/).

#### Documentation qualifications

I recommend three minor corrections.

1. `README.md:11` should explicitly mention the positive-definiteness hypothesis used by the named `solves_unique` theorem.
2. `README.md:23` should repeat the active-support qualification immediately before discussing the Foster distribution's comparison against uniform sampling.
3. `lean/CaelisSleepResolvent.lean:2008–2010` describes the inverse numerators as \(R\) and \(a_nR\). For the original unscaled first ridge operator, the numerator is \(a_dR\). The README's formula is correct.

These do not invalidate the established identities.

### 8.4 Hygiene

I found no personal host paths, exposed credentials, stray internal task identifiers, hidden Unicode directional controls, committed bytecode, compiled Lean artifacts or unexpected files.

The `/tmp/lean_build.lock` reference is a generic runtime lock location.

The Lake manifest is dependency-free and consistent with the package configuration. The `.gitignore` is appropriate for the generated artifacts.

---

## 9. Required remediation

The strongest parts of the study are the constructive Lean development and exact numerical agreement. I would retain those results.

Before granting an unconditional pass under this audit specification, I would require:

- Direct expression selection for every mutation, eliminating nominal-result replacement.
- Explicit committed Lean witnesses for every numerical certificate quantity, accompanied by updated theorem inventory checks.
- Complete allocation-byte overflow validation.
- Explicit benchmark counter-width guarantees.

No mathematical counterexample was found to the four advertised families within their stated algebraic scope. The failing verdict concerns the stricter verification and implementation requirements.

VERDICT: FAIL

BLOCKERS:

1. `python/verify_caelis_sleep_resolvent.py:351–353,829–831,844–853` — Mutants 6 and 69–72 overwrite already computed scalar results, violating the explicit mutation-construction requirement.
2. `python/verify_caelis_sleep_resolvent.py:439–441`; `src/caelis_sleep_resolvent_cert.c:1330–1331` — Mutant 19 post-scales an already computed intertwining result. Select the mutated expression directly.
3. `lean/CaelisSleepResolvent.lean:3862–3872,3894–3907,3931–3940,3957–3974,3999–4018,4036–4076` — The shipped theorem inventory lacks complete explicit numerical witness coverage for `certificate.json:1`.
4. `src/caelis_sleep_resolvent_cert.c:550–555` — Decimal chunk allocation lacks a guard against overflow of `max_chunks * sizeof(uint32_t)`.
5. `src/caelis_sleep_resolvent_cert.c:2515,2622` — Benchmark counters assume an `int` capable of representing 400,000 and 500,000 without an explicit portability guarantee.