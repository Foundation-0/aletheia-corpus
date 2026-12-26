# Independent adversarial audit

**Overall assessment — PASS, with verification-environment limitations.**

I audited all 11 files in the snapshot, including the hidden `.gitignore`, the Lean dependency manifest, and the GitHub Actions workflow. I found no mathematical counterexample, unsound Lean proof, numerical witness discrepancy, surviving mutant, or reproducible C11 safety defect.

The snapshot remained unchanged throughout the audit.

## Executive summary

| Audit area | Result | Independently established |
|---|---|---|
| Lean formal verification | **PASS** | 234 explicit theorems, 357 public theorem constants, 594 total theorem constants, zero axiom dependencies |
| Exact arithmetic and witness parity | **PASS** | All 57 mathematical certificate entries matched independently |
| Mutation testing | **PASS** | 88/88 genuine mutations rejected in both implementations |
| ISO C11 and benchmarks | **PASS** | Strict compilation, optimized execution, ASan/UBSan execution, independent arithmetic tests |
| Harness, CI, documentation and hygiene | **PASS** | Correct source checks, theorem inventory, workflow structure, release digest and prior-art attribution |

### Execution limitations

The filesystem sandbox rejected temporary-directory creation, and the approval mechanism rejected both requests to run the complete `check.sh` with temporary filesystem access.

I therefore performed the substantive executable checks using anonymous in-memory build artifacts and Lean's frontend and kernel APIs.

Three limitations remain:

- I could not execute the original five-stage shell harness as one uninterrupted command.
- LeakSanitizer could not operate in this sandbox. AddressSanitizer and UndefinedBehaviorSanitizer ran successfully with leak detection disabled. I separately instrumented allocation and deallocation accounting.
- I inspected the GitHub Actions workflow and verified its release digest externally. I did not initiate a remote CI run.

These limitations concern the audit environment. I found no corresponding defect in the snapshot.

---

# 1. Lean 4 formal verification

## 1.1 Toolchain and dependency integrity

Inspected:

- `lean/CaelisSleepResolvent.lean` — 4,507 lines
- `lean/VerifyAxioms.lean` — 358 lines
- `lean/lakefile.toml`
- `lean/lake-manifest.json`
- `lean/lean-toolchain`

The installed compiler matched the requested toolchain:

```text
Lean 4.36.0
commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
```

The main file uses `prelude` and imports only `Init` modules at lines 8–13. The Lake manifest contains no external packages. Both the main library and axiom-verification library are default build targets.

## 1.2 Independent theorem inventory and axiom audit

I elaborated the actual source and inspected the resulting Lean environment, independently collecting axiom dependencies and comparing the complete public theorem inventory against `VerifyAxioms.lean`.

| Inventory | Claimed | Observed |
|---|---:|---:|
| Explicit public theorems | 234 | 234 |
| Generated public theorem constants | 123 | 123 |
| Total public theorem constants | 357 | 357 |
| Private theorem constants | 237 | 237 |
| All theorem constants | 594 | 594 |
| Theorems depending on axioms | 0 | 0 |
| Missing public axiom checks | 0 | 0 |
| Duplicate public axiom checks | 0 | 0 |

**Coverage is exactly 357/357.**

The 357 `#print axioms` commands also independently returned zero dependencies.

I replayed the declarations into an empty kernel environment together with their imported declarations. The combined environment contained 10,344 constants, including 897 belonging to the study module. Replay succeeded.

The source contains none of the prohibited proof escapes, including `sorry`, `admit`, `axiom`, `native_decide`, explicit `unsafe` or `partial` declarations, `implemented_by`, or `extern`. I found no classical-choice, propositional-extensionality, or functional-extensionality dependencies.

Lean generated ordinary internal compiler implementations such as `_unsafe_rec` for recursive definitions. These are compiler-generated execution auxiliaries. They are outside the logical theorem dependency chain and do not invalidate the axiom audit.

## 1.3 Non-vacuity and proof architecture

The important definitions are substantive:

- `EqM` compares every entry within the declared rectangle.
- `Solves` requires the actual matrix product \(AR=DI\).
- `SolvesPos` additionally requires \(D>0\).
- `PSD` quantifies over all integer vectors.
- `Nonzero` requires an actual nonzero coordinate inside the specified dimension.

See `CaelisSleepResolvent.lean:1179–1187`.

I found no disguised `True` conclusions, contradictory premises inserted to obtain arbitrary results, circular definitions of correctness, or numerical examples being substituted for the general theorem families.

The custom polynomial normalizer also has a genuine semantic soundness proof at lines 938–1120. Its use of `decide +kernel` checks the reduction through Lean's kernel.

### Family 1 — PSD ridge resolvent and variational identity

**PASS.**

Relevant source ranges:

- Ridge scaling and definiteness — `1767–1805`
- Inverse uniqueness — `1806–1929`
- Filter equivalence and normal equations — `1955–2053`
- Push-through and intertwining — `2056–2152`
- Variational optimality — `2185–2354`
- Eigenmode inequalities — `2551–2665`

For \(a=a_n/a_d>0\), define

\[
A=a_dS+a_nI.
\]

Given \(AR=DI\), \(D>0\),

\[
(S+aI)^{-1}=\frac{a_dR}{D},
\qquad
(I+\lambda S)^{-1}=\frac{a_nR}{D}.
\]

With \(\lambda=a_d/a_n\), the claimed identity follows exactly.

The variational argument is also correct. The normal equation eliminates the cross term, giving

\[
\mathcal L(V+\Delta)-\mathcal L(V)
=
\|\Delta\|_F^2+
\lambda\operatorname{tr}(\Delta S\Delta^\top).
\]

For symmetric PSD \(S\), \(\lambda\ge0\), and nonzero \(\Delta\), the expression is strictly positive.

The AM–GM ceiling reduces to

\[
(1+x)^2-4x=(1-x)^2,
\]

with the appropriate additional factor \((1-\gamma)^2\). The stated equality condition correctly excludes the degenerate \(\gamma=1\) case.

The rectangular intertwining proof also handles cleared denominators correctly.

### Family 2 — Exact Faddeev–LeVerrier identities

**PASS.**

Relevant source ranges:

- Determinants and elementary invariants — `1132–1175`
- Polynomial certificates — `1194–1373`
- Generating identities and effective dimension — `1592–1759`
- Solver normal equations — `2045–2053`
- Constructive determinant positivity — `2359–2546`

The principal-minor definitions agree with the elementary symmetric coefficients. The adjugate recurrence has the correct alternating signs.

Independently expanding

\[
(I+\lambda S)\sum_{m=0}^{d-1}\lambda^m B_m
\]

gives the required telescoping cancellation, with the final term discharged by Cayley–Hamilton.

The derivative identity is the correct polynomial identity:

\[
dD-\operatorname{tr}(R)
=\sum_{k=1}^{d}k\lambda^ke_k
=\lambda D'(\lambda).
\]

The constructive positivity arguments address both positive pivots and zero diagonal pivots. The latter case properly uses the PSD null-row property.

The complexity statement in `README.md:17` is accurate under its explicitly stated unit-cost arithmetic model:

\[
O(Nd^2+d^4+md^2).
\]

For fixed \(d\in\{3,4\}\), this reduces to the claimed \(O((N+m)d^2)\).

The README correctly excludes arbitrary-precision bit complexity and a formally mechanized machine-complexity result.

### Family 3 — Leverage, rank, monotonicity and quadrature

**PASS.**

Relevant source ranges:

- Leverage bounds and Foster identity — `2668–2909`
- Rank definitions and constructive factorization — `2914–3206`
- Monotonicity — `3212–3355`
- Grounded bond Laplacian — `3358–3497`
- Cauchy–Schwarz and variance — `3502–3714`

The strict upper bound is mathematically substantive.

Writing \(y=Ru_i\) and \(q=u_i^\top Ru_i\), the cleared energy identity gives

\[
Dq=\|y\|^2+\lambda w_iq^2+
\lambda y^\top S_{-i}y.
\]

If \(q>0\), the positive squared-norm term implies

\[
\lambda w_iq<D.
\]

The zero case is handled separately. This establishes the correct half-open interval \([0,1)\).

The rank ceiling is especially strong. The proof constructs a nonnegative outer-product factorization using fraction-free pivot elimination. The rank-drop proof at `3018–3077` extracts a genuinely nonzero factor coordinate and preserves a positive clearing multiplier.

The definitions of `HasRankLe` and `MatrixRank` faithfully encode cleared rational factorization rank. The README correctly discloses that equivalence with real matrix rank is an external mathematical observation.

Strict monotonicity is established through a sum-of-squares identity, with the required positive shift, positive weight, and nonzero-node hypotheses.

The grounded decomposition has the correct factor of two and the correct diagonal defect.

For importance sampling, `importance_unique` explicitly requires a positive common clearing multiple. This prevents a degenerate zero multiplier from destroying the equality characterization.

I independently confirmed the variance identity

\[
N\sum_i\ell_i^2-\left(\sum_i\ell_i\right)^2
=\sum_{i<j}(\ell_i-\ell_j)^2.
\]

Lean stores twice this gap over cleared denominators. The numerical conversion correctly accounts for that factor.

### Family 4 — Schmitt-trigger and Cayley frame locking

**PASS.**

Relevant source ranges:

- Quaternion multiplication and norm — `3719–3774`
- Skew generator and matrix equivalence — `3776–3878`
- Gate semantics and dwell bounds — `3883–4017`
- Chatter elimination — `4019–4071`
- Gated trajectory conservation — `4074–4126`
- Numerical trajectories — `4422–4504`

The Hamilton product has the correct component signs and orientation.

With \(r^2=\|\omega\|^2\),

\[
(h^2-r^2)^2+4h^2r^2=(h^2+r^2)^2.
\]

The denominator is positive for \(h\ne0\). The matrix factorization and the direct quaternion multiplication agree componentwise.

Threshold semantics are correct:

- An active gate remains active precisely when \(s>\theta_{\rm low}\).
- A locked gate activates precisely when \(s\ge\theta_{\rm high}\).

The dwell proof handles the sample-index convention correctly. The run over \(n+1\) samples covers indices \(0,\ldots,n\), which yields

\[
T\ge
\left\lceil
\frac{\theta_{\rm high}-\theta_{\rm low}}
{\Delta_{\max}}
\right\rceil.
\]

The supplied witness realizes the sharp value \(\lceil5/2\rceil=3\).

The companion family is appropriately separated from the three PSD-resolvent families.

---

# 2. Cross-language exact arithmetic and witness parity

## 2.1 Executable results

All three Python modes produced the canonical certificate.

| Execution | Result |
|---|---|
| `python3 -I -B` | Byte-identical |
| `python3 -I -O -B` | Byte-identical |
| `python3 -I -B -W error` | Byte-identical |
| GCC strict C11 `-O3` | Byte-identical |
| GCC strict C11 ASan/UBSan | Byte-identical |

Canonical certificate size: **1,676 bytes**

SHA-256:

```text
a5176f622b7e750b2e30ea34c4b4e72302141fe0905b52c9a9127f90d4d5369b
```

The Python AST inspection found zero bare assertions, floating-point literals, complex literals, and explicit floating-point constructors.

I additionally instrumented arithmetic evaluation during the full mutation sweep. Across 576,492 observed numeric arithmetic results, every result was an integer or `Fraction`.

## 2.2 Independent numerical reconstruction

I independently recomputed the certificate using permutation determinants, cofactor inverses, Cramer's rule, determinant deletion for leverage, a Cauchy–Binet expansion for bond energy, and squared Cayley-generator matrices for quaternion evolution.

All **57 mathematical scalar entries** agreed.

### Family 1

| Quantity | Independently verified value |
|---|---:|
| Ridge determinant | \(39\) |
| Primal determinant | \(165\) |
| Dual determinant | \(165\) |
| Optimal loss | \(3832/351\) |
| Perturbed loss | \(10852/351\) |
| Excess | \(20\) |
| AM–GM ceiling | \(1/18\) |
| Distortion at \(\mu=2\) | \(8/225\) |

The Lean objective uses a clearing factor of \(117^2\). The numerical correspondence at `4170–4181` correctly distinguishes the cleared perturbation from the physical perturbation.

### Family 2

The independently reconstructed covariance matrices were

\[
S_3=
\begin{pmatrix}
6&2&3\\
2&11&3\\
3&3&7
\end{pmatrix},
\qquad
S_4=
\begin{pmatrix}
35&8&2&2\\
8&17&0&4\\
2&0&7&0\\
2&4&0&13
\end{pmatrix}.
\]

| Quantity | Verified value |
|---|---:|
| \(d=3\) coefficients | \(24,163,317\) |
| \(D_3(2)\) | \(3237\) |
| \(d_{\rm eff,3}(2)\) | \(8960/3237\) |
| \(d=4\) coefficients | \(72,1638,14592,44001\) |
| \(D_4(2)\) | \(827449\) |
| \(d_{\rm eff,4}(2)\) | \(3179520/827449\) |
| Filter trace | \(16081565/1654898\) |
| Rank-two determinant | \(169\) |
| Rank-two effective dimension | \(24/13\) |

The full cleared \(3\times3\) and \(4\times4\) filter matrices also matched the Lean witnesses at `4263–4268` and `4298–4302`.

### Family 3

All twelve leverage scores matched.

| Node | \(\lambda=1\) | \(\lambda=3\) |
|---:|---:|---:|
| 0 | \(2124/3769\) | \(6534/11287\) |
| 1 | \(2909/3769\) | \(100665/124157\) |
| 2 | \(4365/7538\) | \(151281/248314\) |
| 3 | \(5217/7538\) | \(371223/496628\) |
| 4 | \(1534/3769\) | \(52344/124157\) |
| 5 | \(5175/7538\) | \(90045/124157\) |

Every node satisfies \(0<\ell_i(1)<\ell_i(3)<1\).

| Quantity | Verified value |
|---|---:|
| \(D_4(1)\) | \(60304\) |
| \(D_4(3)\) | \(3973024\) |
| Effective dimension at 1 | \(27891/7538\) |
| Effective dimension at 3 | \(1933497/496628\) |
| Grounded \(2x^\top Lx\) | \(194139677/14205361\) |
| Uniform second moment at 1 | \(403074573/28410722\) |
| Foster second moment at 1 | \(777907881/56821444\) |
| Skew second moment at 1 | \(599608939/28410722\) |
| Uniform maximum spike | \(17454/3769\) |
| Variance gap at 1 | \(28241265/56821444\) |
| Variance gap at 3 | \(147832832781/246639370384\) |
| Isotropic gap at 1 | \(0\) |
| Isotropic gap at 3 | \(0\) |

The isotropic leverage scores are exactly \(9/10\) and \(27/28\), respectively. I checked these individually using additional in-memory Lean propositions.

### Family 4

| Quantity | Verified value |
|---|---:|
| Clean flips | 0 |
| Clean retractions | 0 |
| Single-threshold chatter flips | 16 |
| Schmitt chatter flips | 1 |
| Chatter reduction | \(15/16\) |
| Minimum dwell | 3 |
| Dwell flips | 3 |
| Dwell retractions | 4 |

The exact final quaternion is

\[
\left(
-\frac{357472}{446865},
-\frac{11657}{148955},
\frac{255134}{446865},
-\frac{74738}{446865}
\right).
\]

Its squared norm is exactly one.

I additionally compared **all 35 trajectory prefixes** across the clean, chatter, and dwell experiments. Every gate state and quaternion matched between the independent calculation, Python, C11, and Lean.

---

# 3. Exhaustive 88-mutant audit

I inspected every mutation branch in both implementations.

Independent instrumentation established:

- Exactly 88 distinct mutation IDs in each source.
- Each ID occurs at one mutation-selection site.
- Zero surviving mutants.
- Nominal execution succeeds.
- Restored controls match.
- Every rejection occurs through a substantive verification condition.

The following inventory records the mutation performed by each ID. All listed mutations matched semantically between Python and C11 and were killed in both.

## 3.1 Family 1 — IDs 1–22

Source ranges: Python `322–456`, C11 `1215–1376`.

| ID | Mutation |
|---:|---|
| 1 | Replace reciprocal by multiplication |
| 2 | Reverse reciprocal numerator sign |
| 3 | Subtract ridge diagonal |
| 4 | Omit resolvent multiplier |
| 5 | Reverse resolvent multiplier sign |
| 6 | Replace \(1-\gamma\) by \(1+\gamma\) |
| 7 | Add inverse contribution to filter |
| 8 | Subtract signal-retention contribution |
| 9 | Omit \(\gamma\) from normal-equation identity term |
| 10 | Reverse normal-equation multiplication order |
| 11 | Omit loss multiplier \(\lambda\) |
| 12 | Subtract Frobenius loss |
| 13 | Omit \(\gamma\) from loss reference |
| 14 | Replace ceiling divisor 4 by 8 |
| 15 | Remove distortion square |
| 16 | Remove \(\lambda\) from mode denominator |
| 17 | Reverse mode residual sign |
| 18 | Reverse primal push-through shift |
| 19 | Insert \(\lambda U\) in right intertwiner |
| 20 | Insert \(2U\) in left intertwiner |
| 21 | Remove unit contribution from dreaming prefactor |
| 22 | Double final dual-operator factor |

**Result: 22/22 killed.**

IDs 19, 20 and 22 introduce coefficients inside individual matrix-product formulas. The original rectangular witness remains unchanged.

## 3.2 Family 2 — IDs 23–46

Source ranges: Python `203–313, 515–606`, C11 `1020–1135, 1438–1543`.

| ID | Mutation |
|---:|---|
| 23 | Reverse final \(d=3\) trace term |
| 24 | Reverse subtraction in first principal minor |
| 25 | Reverse determinant cofactor sign |
| 26 | Add \(S\) in \(B_1\) |
| 27 | Add \(SB_1\) in \(B_2\) |
| 28 | Omit cubic determinant term |
| 29 | Omit quadratic adjugate term |
| 30 | Reverse final \(d=4\) trace term |
| 31 | Reverse first second-order minor subtraction |
| 32 | Subtract final third-order principal minor |
| 33 | Reverse determinant cofactor at column 1 |
| 34 | Reverse \(B_1\) recurrence sign |
| 35 | Reverse \(B_2\) recurrence sign |
| 36 | Reverse \(B_3\) recurrence sign |
| 37 | Use \(B_1\) instead of \(B_2\) in \(B_3\) |
| 38 | Omit quartic determinant term |
| 39 | Reverse linear determinant coefficient |
| 40 | Omit cubic adjugate term |
| 41 | Replace cubic adjugate multiplier by quadratic |
| 42 | Reverse \(d=3\) filter sign |
| 43 | Reverse Cayley–Hamilton identity coefficient |
| 44 | Replace effective-dimension coefficient 4 by 3 |
| 45 | Replace \(1-\gamma\) by \(1+\gamma\) in \(d=4\) filter |
| 46 | Replace effective-dimension coefficient 2 by 1 |

**Result: 24/24 killed.**

ID 43 deserves explicit scrutiny. At Python `562` and C11 `1497`, the changed sign occurs while constructing the Cayley–Hamilton right-hand matrix. The computed invariant \(e_4\) remains intact. This qualifies as a formula-sign mutation.

## 3.3 Family 3 — IDs 47–68

Source ranges: Python `652–788`, C11 `1582–1795`.

| ID | Mutation |
|---:|---|
| 47 | Reverse shifted matrix sign in monotonicity identity |
| 48 | Subtract second sum-of-squares contribution |
| 49 | Omit node weight |
| 50 | Omit node shift multiplier |
| 51 | Add shift and weight |
| 52 | Add weight and quadratic form |
| 53 | Reverse leverage upper-bound comparison |
| 54 | Replace trace expression by inverse trace |
| 55 | Omit shift from second trace |
| 56 | Reverse strict leverage comparison |
| 57 | Replace shift difference by unit coefficient |
| 58 | Reverse resistance comparison |
| 59 | Omit grounding weight |
| 60 | Substitute resistance for squared solution norm |
| 61 | Reverse off-diagonal Laplacian sign |
| 62 | Reverse diagonal leverage correction |
| 63 | Remove grounding factor two |
| 64 | Remove leverage square in second moment |
| 65 | Normalize Foster proposal by node count |
| 66 | Remove squared pair difference |
| 67 | Replace maximum by minimum |
| 68 | Add squared mean in isotropic variance |

**Result: 22/22 killed.**

IDs 53, 56 and 58 are verification-guard mutations. They satisfy the requested guard-mutation category. Their detection demonstrates that the corresponding inequalities are exercised.

## 3.4 Family 4 — IDs 69–88

Source ranges: Python `823–1010`, C11 `1855–2071`.

| ID | Mutation |
|---:|---|
| 69 | Reverse Hamilton cross-product term |
| 70 | Subtract angular norm in Cayley denominator |
| 71 | Add angular norm in scalar numerator |
| 72 | Remove vector numerator factor two |
| 73 | Reverse active-gate condition |
| 74 | Change low-threshold equality semantics |
| 75 | Use high threshold on active branch |
| 76 | Change high-threshold equality semantics |
| 77 | Use low threshold on locked branch |
| 78 | Change single-gate equality semantics |
| 79 | Reverse quaternion norm component sign |
| 80 | Reverse skew-generator entry |
| 81 | Apply Cayley update while locked |
| 82 | Suppress Schmitt state update |
| 83 | Suppress single-gate state update |
| 84 | Count every sample as a flip |
| 85 | Add consecutive signals in slew computation |
| 86 | Shift angular-pool index by one |
| 87 | Add thresholds in dwell-gap computation |
| 88 | Replace positive Cayley matrix factor by negative factor |

**Result: 20/20 killed.**

ID 84 removes the conditional nature of flip counting. It changes the actual counter computation. ID 86 changes the trajectory index and is detected through the independent matrix-step comparison.

### Mutation-suite conclusion

| Family | Python killed | C11 killed |
|---|---:|---:|
| 1 | 22/22 | 22/22 |
| 2 | 24/24 | 24/24 |
| 3 | 22/22 | 22/22 |
| 4 | 20/20 | 20/20 |
| **Total** | **88/88** | **88/88** |

I found no witness-input perturbation, post-computation corruption of a completed result, or forced verification-error flag.

The suite includes both computation mutations and verification-condition mutations. Its score establishes detection of these specified faults. It provides no general guarantee of fault completeness.

---

# 4. Strict ISO C11 safety and benchmark validity

## 4.1 Compilation and arithmetic

Compiler used: GCC 16.2.1.

Both configurations compiled successfully with the specified diagnostic flags.

```text
-std=c11 -Wall -Wextra -Werror -pedantic
```

I found no `__int128`, GNU statement expressions, compiler intrinsics, or other required GNU language extensions.

The bigint implementation uses normalized little-endian 32-bit limbs and 64-bit intermediate arithmetic.

The critical multiplication bound at C11 line 389 is exact. Setting \(B=2^{32}\),

\[
(B-1)^2+(B-1)+(B-1)=B^2-1=2^{64}-1.
\]

Consequently, the accumulator fits exactly within `uint64_t`.

Other reviewed safety properties include:

| Property | Source | Assessment |
|---|---|---|
| Slab allocation overflow checks | `73–115` | Correct |
| Arena lifetime and rewind | `118–152` | Correct |
| Minimum signed integer conversion | `215–229` | Correct |
| Addition and multiplication capacity | `293–395` | Correct |
| Bit-length overflow protection | `398–411` | Correct |
| Division scratch allocation | `447–515` | Correct |
| GCD temporary lifetime | `518–545` | Correct |
| Decimal conversion capacity | `547–630` | Correct |
| Checked `snprintf` | `613–627` | Correct |
| Rational sign normalization | `633–663` | Correct |
| Zero-denominator handling | `703–710` | Correct |
| Certificate output error handling | `2706–2734` | Correct |

I also independently differential-tested 768 rational results against Python `Fraction`, including signed operands, limb boundaries and operands extending beyond 1,024 bits. All matched under ASan/UBSan.

The exact-width integer assumptions are consistent with the target described in the source and README. See [ISO C11 committee draft N1570, section 7.20.1](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf).

### Allocation accounting

Independent temporary instrumentation observed:

| Execution | Allocations | Deallocations |
|---|---:|---:|
| Complete certification | 594,152 | 594,152 |
| Benchmark execution | 2,969,512 | 2,969,512 |

No imbalance was observed.

This supplements the sanitizer results. LeakSanitizer itself remains unverified in this environment.

## 4.2 Benchmark validity

The benchmark implements genuine floating-point computations.

The matrix benchmark includes:

- 1,024 runtime-generated SPD matrices.
- Varying \(\lambda\), \(\gamma\), and weight matrices.
- Independent pivoted Gauss–Jordan reference.
- Validation of all sixteen output entries.
- Non-finite checks.
- Accumulator comparisons.
- 400,000 timed calls per kernel.

The Schmitt–Cayley benchmark includes:

- 1,024 starting offsets.
- Repeated activation and deactivation.
- Independent matrix-Cayley reference trajectories.
- Orthogonality, final-quaternion and norm checks.
- 500,000 timed trajectories.

I inspected the optimized assembly and confirmed that the timed loops retain indirect kernel calls and their intended iteration counts.

### Observed optimized execution

| Metric | Observed |
|---|---:|
| Full certificate throughput | 14.84 certificates/s |
| Faddeev–LeVerrier | 15.08 Mops/s |
| Gauss–Jordan | 16.97 Mops/s |
| FL/Gaussian throughput ratio | 0.89× |
| Matrix maximum absolute error | \(1.221\times10^{-15}\) |
| Schmitt–Cayley throughput | 4.24 M trajectories/s |
| Quaternion maximum error | \(2.331\times10^{-15}\) |
| Orthogonality maximum error | \(6.661\times10^{-16}\) |
| Norm maximum error | \(3.775\times10^{-15}\) |

All accuracy thresholds passed.

**Faddeev–LeVerrier was slower than Gauss–Jordan in this particular run.** Other runs showed modest timing variation. The README appropriately avoids claiming universal acceleration.

### Non-blocking portability observations

- `src/caelis_sleep_resolvent_cert.c:2253–2259` uses `timespec_get(TIME_UTC)`. This is ISO C11 compliant, although the clock can experience wall-clock adjustments.
- Matrix primitives at `764–956` rely on the closed verifier's fixed dimensions. They would require explicit dimension validation before reuse as a general-purpose external API.
- The floating-point kernels target the supplied well-conditioned benchmark populations. Their validation does not establish arbitrary-condition-number accuracy.

These observations are consistent with the documented scope.

---

# 5. Harness, workflow, documentation and hygiene

## 5.1 `check.sh`

The five-stage harness is structurally complete.

| Requirement | Lines | Result |
|---|---|---|
| Strict shell failure handling | `1–9` | PASS |
| Nested Lean comment stripping | `27–80, 206–259` | PASS |
| File and artifact hygiene | `82–124` | PASS |
| Python AST checks | `100–115` | PASS |
| Three Python execution modes | `131–135` | PASS |
| Explicit 88-mutant requirement | `136–146` | PASS |
| Optimized strict C11 | `148–153` | PASS |
| ASan/UBSan and benchmark | `155–160` | PASS |
| Isolated Lean build | `162–167` | PASS by inspection |
| Environment-wide axiom collection | `168–200` | PASS |
| Exact theorem inventories | `261–307` | PASS |
| Fresh kernel replay | `309` | PASS through independent kernel API |

The theorem audit compares actual elaborated declaration names against both source declarations and `VerifyAxioms.lean`. This is considerably stronger than checking the number of printed lines.

The hygiene scanners have ordinary static-analysis limitations. In particular, the Python AST rules alone cannot exclude floating-point results from every conceivable division expression, and the Lean scanner is a lexical filter. Direct source inspection, dynamic arithmetic instrumentation, and kernel checking resolved these concerns for the present snapshot.

## 5.2 GitHub Actions workflow

`.github/workflows/verify-caelis-sleep-resolvent.yml`

The workflow has:

- Push, pull-request and manual triggers.
- Relevant path filters.
- Minimal `contents: read` permissions.
- Commit-pinned checkout and cache actions.
- Disabled checkout credential persistence.
- An explicit x86-64 requirement.
- SHA-256 verification before extraction, including cached archives.
- Lean version and `leanchecker` availability checks.
- End-to-end invocation of the study harness.

The configured Linux archive digest at line 42 is

```text
2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb
```

I independently confirmed the exact digest against the [official Lean 4.36.0 release assets](https://github.com/leanprover/lean4/releases/expanded_assets/v4.36.0).

## 5.3 README mathematical precision

I found the principal mathematical statements accurate under the hypotheses supplied in the README.

In particular:

- Positive denominators are distinguished from unrestricted cleared polynomial identities.
- The strict leverage and effective-dimension results include the necessary positivity and nonzero-node conditions.
- The dimension ceiling requires positive dimension.
- The strict rank ceiling requires positive rank.
- Importance-sampling uniqueness addresses zero-leverage support explicitly.
- Isotropic equality is correctly characterized through constant leverage.
- Dwell results include positive slew bounds and the required entry conditions.
- The solver complexity is expressly identified as an arithmetic operation count.
- The \(SU(2)\) module is consistently described as a companion family.

One useful clarification for readers is that the general Lean formalization works over integers with cleared rational denominators. The real-valued mathematical interpretation requires the usual external embedding and scaling arguments. `README.md:19,30` already identifies the principal scope restrictions.

## 5.4 Prior-art attribution

I checked the cited papers directly.

| Reference | Assessment |
|---|---|
| Elmeligy, Pashine & Schwarz, `2611.22070` | Correct. Equation (7) gives the physical bond sensitivity Laplacian and equation (9) gives the trace/rank conservation identity. [Original paper](https://arxiv.org/pdf/2611.22070) |
| Stojnic, `2612.07754` | Correct. Equation (1) contains the dreaming Hopfield inverse with the stated \(t/n\) shift. [Original paper](https://arxiv.org/pdf/2612.07754) |
| Fachechi, Agliari & Barra | Correct authorship and 2019 publication year. The arXiv submission dates from 2018. [Published article](https://doi.org/10.1016/j.neunet.2019.01.006) |
| El Alaoui & Mahoney, 2015 | Appropriate ridge-leverage and effective-dimension attribution. [NeurIPS paper](https://proceedings.neurips.cc/paper/2015/hash/f3f27a324736617f20abbf2ffd806f6d-Abstract.html) |
| Pimentel et al., 2016 | Appropriate sleep-switch motivation. [Original article](https://pmc.ncbi.nlm.nih.gov/articles/PMC4998959/) |
| Raccuglia et al., 2019 | Appropriate R5 slow-wave motivation. [Original article](https://pubmed.ncbi.nlm.nih.gov/31630955/) |

The ridge-grounding extension is mathematically consistent with the unregularized physical bond-Laplacian result.

The numerical dreaming-operator example uses independently selected scalar parameters to test the algebraic push-through identity. It is an algebraic example rather than a reproduction of Stojnic's statistical experiment.

## 5.5 Repository hygiene

The snapshot contains exactly the expected study files and workflow.

I found:

- No user-specific host paths.
- No embedded credentials or private keys.
- No stray internal review markers.
- No symlinks.
- No compiled binaries.
- No Python bytecode.
- No committed `.lake` artifacts.
- No hidden dependency packages.
- No unexpected generated files.

The `.gitignore` accurately covers the relevant build artifacts.

---

# Final assessment

The study's strongest claims withstand the independent checks.

The Lean development contains substantive constructive proofs, all 594 theorem constants have empty axiom dependencies, all 357 public theorem constants are covered, and fresh kernel replay succeeded. The independently reconstructed certificate agrees across all 57 mathematical entries. Both implementations reject every one of the 88 inspected mutations.

The remaining limitations are the unavailable uninterrupted harness execution, unavailable LeakSanitizer execution, and absence of a remotely observed GitHub Actions run. None establishes a concrete defect in the supplied source.

```text
VERDICT: PASS
BLOCKERS: None
```
