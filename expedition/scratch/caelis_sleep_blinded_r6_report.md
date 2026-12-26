# Independent adversarial audit

**Overall assessment — FAIL.** The central mathematics is sound within the formalised domain, the executable certificates agree, and all 88 mutants are genuinely killed. However, the snapshot falls short of the requested standard for complete formal witness coverage, the general rank theorem, and unrestricted ISO C11 portability.

I examined all 12 files in the snapshot, including the manifest, toolchain, `.gitignore`, certificate and GitHub workflow. I made no changes to the snapshot.

## Executive summary

| Audit area | Result | Principal finding |
|---|---|---|
| Lean kernel verification | PASS | 224 explicit theorems accepted, 569 theorem constants axiom-free, successful fresh kernel replay |
| Mathematical claim coverage | PARTIAL | General rank bound requires a supplied factorisation. Three determinant witnesses lack explicit determinant equalities |
| Python exact arithmetic | PASS | All three execution modes reproduce the certificate |
| C11 exact arithmetic | PASS on tested platform | Independent arbitrary-precision tests and certificate reproduction succeeded |
| Cross-language numerical parity | PASS numerically | All 57 mathematical certificate entries agree independently |
| Mutation genuineness | PASS | 88 distinct computational mutation sites in each implementation, zero survivors |
| ISO C11 portability | FAIL | Integer-promotion edge cases permit undefined behaviour on platforms allowed by the documented requirements |
| Floating-point benchmarks | PASS with qualifications | Genuine validation and observable kernel execution |
| Harness and CI | PASS by inspection, qualified execution | Correct verification structure. The literal end-to-end shell invocation was blocked by the read-only environment |
| Documentation | PARTIAL | Prior-art references check out. Formal coverage is overstated |

---

## 1. Independent execution and verification methodology

The snapshot is mounted read-only, including `/tmp`. The execution environment rejected both requests to run the ordinary temporary-directory build.

I therefore performed the following read-only checks.

| Independent check | Observed result |
|---|---|
| Lean version | 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Direct elaboration of the Lean proof source | PASS |
| All `#print axioms` commands appended to the elaborated source | PASS |
| Independent Lean environment enumeration | PASS |
| Fresh kernel replay using Lean's `Kernel.Environment.replay` | PASS |
| Python 3.14.8, `-I -B` | Byte-identical |
| Python, `-I -O -B` | Byte-identical |
| Python, `-I -B -W error` | Byte-identical |
| Independent Python mutation failure tracing | 88/88 |
| GCC 16.2.1 strict C11 syntax and optimized assembly generation | PASS |
| GCC ASan/UBSan instrumented assembly generation | PASS |
| Clang/LLVM 23 optimized in-memory C execution | Byte-identical |
| Clang/LLVM ASan/UBSan in-memory C execution | PASS |
| Independent C mutation failure tracing | 88/88 |
| Independent arbitrary-precision arithmetic stress tests | 1,020 rational results matched |
| Independent mathematical reconstruction | All 57 numerical entries matched |
| Independent trajectory reconstruction | All 35 states and 140 quaternion coordinates matched |

The in-memory C execution used LLVM JIT compilation, with an `atexit` registration adapter for the embedded execution environment. Sanitized execution used the available sanitizer runtimes with leak detection disabled for the Python/LLVM host. An initial sanitizer JIT initialization failure was resolved by using LLVM's alternative global registration mode.

**Execution limitation:** I did not execute the literal `lake build`, serialized `.olean` import, `leanchecker --fresh` command, or GCC-linked sanitizer executable through `check.sh`. I independently exercised their principal verification operations as described above. I also did not trigger a remote GitHub Actions run.

The observed SHA-256 of `certificate.json` is:

```text
a5176f622b7e750b2e30ea34c4b4e72302141fe0905b52c9a9127f90d4d5369b
```

The certificate is 1,676 bytes.

---

# 2. Lean 4 formal verification

## 2.1 Trust boundary and theorem inventory

**Files examined**

- `lean/CaelisSleepResolvent.lean`
- `lean/VerifyAxioms.lean`
- `lean/lakefile.toml`
- `lean/lake-manifest.json`
- `lean/lean-toolchain`

The main source contains 4,180 lines. Its declaration structure is consistent with a constructive, dependency-minimal development.

The source begins with `prelude` and five `Init` imports at lines 8–13. The Lake manifest contains no external packages.

I found no prohibited proof escape or declaration mechanism in the Lean source.

| Mechanism | Found |
|---|---:|
| `sorry`, `sorryAx` | 0 |
| `admit` | 0 |
| User-defined `axiom` | 0 |
| `native_decide` | 0 |
| `unsafe` | 0 |
| `partial` | 0 |
| `implemented_by` | 0 |
| `extern` | 0 |
| Classical proof dependencies | 0 |
| Mathlib imports | 0 |

The repeated uses of `decide +kernel` are legitimate kernel reductions.

The polynomial reflection machinery at lines 935–1128 is particularly important. Its normalization is backed by evaluation-preservation proofs, followed by `sound` and `cert`. The certificate theorem proves that an empty normalized difference implies equality of evaluations. This is an actual soundness argument.

I independently obtained the following environment inventory.

```text
THEOREM CONSTANTS       569
PUBLIC CONSTANTS        343
EXPLICIT PUBLIC         224
WITH AXIOMS               0
FRESH REPLAY          10315 constants
REPLAY RESULT          PASS
```

### Coverage qualification

`VerifyAxioms.lean:2–225` contains exactly 224 distinct commands, matching the 224 explicit public theorem declarations.

However, the elaborated module contains **343 non-private theorem constants**.

Examples of additional generated constants include:

- `schmittFlips.eq_1`
- `Poly.PExpr.sub.sizeOf_spec`
- `newton4_1._proof_1_1`

Consequently:

- Explicit public theorem coverage is **224/224**.
- Literal coverage of every non-private theorem constant by `VerifyAxioms.lean` is **224/343**, approximately 65.3%.
- The separate environment-wide audit covers the generated and private constants too. All 569 were axiom-free.

The README correctly qualifies its 224 count as explicitly declared public theorems. The stronger requirement in this audit, interpreted literally, exceeds that coverage.

There is no evidence of an axiom being hidden among the omitted generated constants.

## 2.2 Foundations and non-vacuity

The mathematical representation is defined at lines 511–622, 805–812 and 1179–1187.

In particular:

- Vectors and matrices are functions over natural-number indices with integer entries.
- `finSum` sums precisely the specified finite range.
- `EqM` enforces entrywise equality within the stated rectangle.
- `PSD` is universal nonnegativity of the finite quadratic form.
- `Sym` separately expresses symmetry.
- `Nonzero` requires an actual nonzero coordinate inside the dimension.
- `Solves` represents \(AR=DI\).
- `SolvesPos` additionally requires \(D>0\).

These definitions are mathematically meaningful.

I found no public theorem whose advertised substantive result is obtained solely from an impossible hypothesis, an artificially empty indexing domain, or an assumption identical to its conclusion.

Several auxiliary results are straightforward definitional identities, such as `locked_step`. These are legitimate components of the development. They should not be treated as independent major mathematical discoveries.

The distinction between `Solves` and `SolvesPos` remains essential. `Solves` alone permits \(D=0\) and \(R=0\). The positive-denominator variants provide the necessary interpretation as rational inverses.

---

## 2.3 Family 1 — Ridge resolvent, variational optimality and push-through

**Result — mathematically sound within the cleared-integer formulation.**

Relevant locations:

| Result | Lean lines |
|---|---:|
| Ridge and pencil definitions | 1767–1775 |
| Positive definiteness | 1780–1796 |
| Cancellation and reverse solution | 1797–1815 |
| Fraction-free elimination | 1855–1919 |
| Inverse uniqueness | 1921–1929 |
| Filter equivalence | 1955–1964 |
| Rational decoding | 2011–2024 |
| Normal equation | 2026–2043 |
| Push-through | 2068–2074 |
| Inverse intertwining | 2097 onward |
| Objective and square completion | 2185–2278 |
| Global optimum and uniqueness | 2279–2354 |
| Eigenmode and distortion laws | 2551–2665 |

### Independent derivation

Let

\[
a=\frac{a_n}{a_d}>0,\qquad
\lambda=\frac{a_d}{a_n},
\]

and define

\[
A=a_dS+a_nI.
\]

If \(AR=DI\), with \(D>0\), then

\[
(S+aI)^{-1}=\frac{a_d}{D}R,
\]

and

\[
(I+\lambda S)^{-1}=\frac{a_n}{D}R.
\]

Multiplication by \(\lambda\) gives precisely the claimed relationship.

The Lean development correctly represents the common cleared operator and accompanying scaling identities. `ridge_resolvent_decode` expresses these through integer matrix equations and positivity conditions.

For the filter, writing \(B=I+\lambda S\),

\[
W_* = W\bigl(I-(1-\gamma)B^{-1}\bigr)
\]

gives

\[
W_*B=W(\gamma I+\lambda S).
\]

Expanding the objective at \(W_*+\Delta\), the normal equation cancels the linear term. The excess is

\[
\mathcal L(W_*+\Delta)-\mathcal L(W_*)
=\operatorname{tr}(\Delta B\Delta^\top).
\]

For symmetric PSD \(S\) and \(\lambda\ge0\),

\[
\operatorname{tr}(\Delta B\Delta^\top)
\ge\|\Delta\|_F^2.
\]

This is strictly positive whenever \(\Delta\ne0\).

The Lean objective uses coordinates scaled by \(Dg_d\). The scaling is internally consistent throughout the objective and the numerical witnesses.

### Distortion ceiling

With \(x=\lambda\mu\),

\[
F(\mu)=\frac{\gamma+x}{1+x},
\]

and

\[
\mu(1-F(\mu))^2
=\frac{(1-\gamma)^2}{\lambda}
\frac{x}{(1+x)^2}.
\]

The bound follows from

\[
(1+x)^2-4x=(1-x)^2.
\]

The equality characterization at \(\gamma=1\) or \(x=1\) is correct.

### Push-through

The polynomial relation

\[
(I+\lambda UU^\top)U
=U(I+\lambda U^\top U)
\]

follows by associativity. The inverse intertwining theorem correctly cross-multiplies the two independent inverse denominators.

**Qualification:** these are constructive identities over the declared integer representation. The fully general real-matrix minimisation theorem and real spectral theory are mathematical interpretations beyond the literal Lean types.

---

## 2.4 Family 2 — Faddeev–LeVerrier and zero-Cholesky solver

**Result — PASS.**

The determinant definitions use genuine Laplace expansions. The elementary symmetric coefficients are sums of principal minors.

Relevant locations:

- Definitions and characteristic polynomials — `1132–1206`
- Entrywise Cayley–Hamilton certificates — `1237–1373`
- Dimension-three generating identities — `1592–1669`
- Dimension-four generating identities — `1670–1763`
- Zero-Cholesky normal equations — `2045–2053`
- PSD determinant and denominator positivity — `2358–2546`

The recurrence

\[
B_0=I,\qquad B_p=e_pI-SB_{p-1}
\]

gives

\[
SB_{p-1}+B_p=e_pI.
\]

Consequently, multiplying

\[
R_d=\sum_{p=0}^{d-1}\lambda^pB_p
\]

by \(I+\lambda S\) makes the intermediate coefficients telescope. The terminal coefficient uses Cayley–Hamilton,

\[
SB_{d-1}=e_dI.
\]

Thus,

\[
(I+\lambda S)R_d=D_dI.
\]

The source proves both multiplication orders.

The effective-dimension polynomial identity also checks out:

\[
dD_d-\operatorname{tr}(R_d)
=\sum_{p=1}^{d}p\lambda^pe_p.
\]

### PSD positivity

The proof handles the potentially problematic zero-pivot case explicitly.

`null_row`, at lines 2402–2417, proves that a zero diagonal entry in a symmetric PSD matrix forces its entire row to vanish.

The positive-pivot branch uses a fraction-free Schur complement,

\[
T_{ij}=S_{00}S_{i+1,j+1}-S_{i+1,0}S_{0,j+1}.
\]

The corresponding determinant relationships at lines 2473 and 2490 have the correct powers of the pivot.

I found no invalid division or missing positivity hypothesis in this argument.

### Complexity

README line 17 appropriately describes an arithmetic operation count:

\[
O(Nd^2+md^2+d^4).
\]

For fixed \(d\in\{3,4\}\), this gives the advertised small-block complexity.

The complexity statement is credible under unit-cost arithmetic. Arbitrary-precision bit complexity and machine timing remain separate matters. The README acknowledges that limitation.

---

## 2.5 Family 3 — Leverage, effective dimension and quadrature

**Result — PASS for the stated factorisation and finite-sum identities, incomplete for the general rank requirement.**

### Leverage bounds

Relevant lines are `2668–2802`.

Set

\[
B=I+\lambda S,\qquad y=B^{-1}u_i,\qquad q=u_i^\top y.
\]

For nonnegative weights and \(\lambda\ge0\),

\[
q=\|y\|^2+\lambda w_iq^2+
\lambda\sum_{j\ne i}w_j(u_j^\top y)^2.
\]

When \(q>0\),

\[
q(1-\lambda w_iq)\ge\|y\|^2>0.
\]

Hence,

\[
0\le\ell_i=\lambda w_iq<1.
\]

The zero case is handled independently in `scaled_upper`.

The Lean proof correctly requires nonnegative weights for the whole covariance representation.

### Foster identity

Lines 2804–2849 establish the cleared version of

\[
\sum_i\ell_i
=\lambda\operatorname{tr}(SB^{-1})
=d-\operatorname{tr}(B^{-1}).
\]

The dimension ceiling at lines 2851–2873 is correct for positive dimension.

### General rank ceiling — formal gap

`rank_ceiling_weighted`, lines 2875–2900, assumes a supplied factorisation

\[
cS=\sum_{k=1}^{r}\alpha_kv_kv_k^\top,
\qquad c>0,\quad \alpha_k\ge0.
\]

It proves

\[
d_{\mathrm{eff}}\le r
\]

with strict inequality when \(r>0\).

This result is correct.

The source does not define matrix rank or prove that a factorisation of the permitted integer form exists with exactly \(r=\operatorname{rank}(S)\).

Independently, the desired mathematical theorem follows from the positive eigenvalues \(\mu_1,\ldots,\mu_r\):

\[
d_{\mathrm{eff}}(\lambda)
=\sum_{k=1}^{r}\frac{\lambda\mu_k}{1+\lambda\mu_k}
\le r.
\]

For finite positive \(\lambda\) and \(r>0\), the inequality is strict.

The README describes the supplied-factorisation theorem relatively carefully. Nevertheless, the requested formal verification of the unrestricted rank statement remains incomplete.

### Strict monotonicity

`leverage_squares`, `leverage_comparison`, `node_comparison_strict` and `effective_increases_strict`, lines 2927–3058, encode the correct strictness conditions.

The independent real-variable calculation is

\[
\frac{d}{d\lambda}
\left[\lambda u_i^\top(I+\lambda S)^{-1}u_i\right]
=u_i^\top(I+\lambda S)^{-2}u_i.
\]

This is positive for \(u_i\ne0\). Multiplication by \(w_i>0\) preserves strictness.

The Lean proof avoids differentiability assumptions by constructing a finite sum-of-squares comparison. That argument is valid.

### Grounded bond Laplacian

The bond and grounding definitions at lines 3117–3122 match the intended quantities.

The key identity is

\[
\ell_i-\sum_jP_{ij}^2
=\lambda w_i\|B^{-1}u_i\|^2.
\]

Combining this with symmetry gives

\[
2x^\top Lx=
\sum_{i,j}P_{ij}^2(x_i-x_j)^2+
2\sum_i\lambda w_i\|B^{-1}u_i\|^2x_i^2.
\]

The source proves the defect identity, the decomposition, PSD, and the positive grounding condition.

### Variance reduction

Lines 3205–3419 establish the weighted finite-sum identities with common-denominator arithmetic.

For positive probabilities \(p_i\), Cauchy–Schwarz gives

\[
\left(\sum_i\ell_i\right)^2
\le
\left(\sum_ip_i\right)
\left(\sum_i\frac{\ell_i^2}{p_i}\right).
\]

Equality requires proportionality. On strictly positive leverage support,

\[
p_i^*=\frac{\ell_i}{\sum_j\ell_j}.
\]

For uniform sampling,

\[
N\sum_i\ell_i^2-\left(\sum_i\ell_i\right)^2
=\sum_{i<j}(\ell_i-\ell_j)^2.
\]

The factor of two in the Lean `uniformGap` definition is correct. Lean sums over ordered pairs. The executable certificate reports the corresponding unordered-pair gap, and the numerical Lean theorem accounts for the factor of two.

The README also correctly distinguishes fully positive, mixed-zero and all-zero leverage support.

**Scope qualification:** this establishes optimality for the scalar resolvent-metric estimator. It does not independently establish optimal sampling for every matrix-valued covariance loss, spherical integration problem or downstream statistical task.

---

## 2.6 Family 4 — Schmitt trigger and rational Cayley trajectories

**Result — PASS.**

Relevant locations include:

- Quaternion algebra — `3422–3478`
- Skew matrix and Cayley equivalence — `3480–3585`
- Gate definitions — `3586–3608`
- Dwell bounds — `3651–3720`
- Chatter and latching — `3722–3775`
- Gated norm conservation — `3777–3829`
- Numerical trajectory certificates — `4095–4177`

The Hamilton product uses the correct scalar-first, right-multiplication convention.

For \(r^2=\|\omega\|^2\),

\[
(h^2-r^2)^2+4h^2r^2=(h^2+r^2)^2.
\]

The rational Cayley quaternion is therefore unit norm whenever its denominator is positive.

The matrix skew generator satisfies

\[
\Omega^\top=-\Omega,\qquad
\Omega^2=-r^2I.
\]

Thus,

\[
(hI-\Omega)(hI+\Omega)=(h^2+r^2)I,
\]

which explains the matrix numerator \((hI+\Omega)^2\) used in Lean.

The matrix factorization, both orthogonality orientations and Hamilton equivalence are genuine polynomial identities.

### Dwell and chatter

The gate transitions are:

- Locked to active when \(s\ge8\).
- Active to locked when \(s\le3\).

With \(\Delta_{\max}=2\), the threshold separation is \(5\), so the minimum transition separation is

\[
\left\lceil\frac52\right\rceil=3.
\]

Independent simulation reproduced:

| Signal | Schmitt flips | Active steps | Single-gate flips |
|---|---:|---:|---:|
| Clean, 12 steps | 0 | 0 | — |
| Boundary, 16 steps | 1 | 16 | 16 |
| Dwell, 7 steps | 3 | 4 | — |

The dwell states are exactly

```text
true true true false false false true
```

The three transition indices are \(0,3,6\).

I independently generated additional Lean propositions for every trajectory prefix. All 35 states and 140 quaternion coordinates agreed with the independent reconstruction and both executable implementations.

The chatter-elimination result is properly understood for the specified deadband and latching hypotheses. Arbitrary signals repeatedly crossing both thresholds can still produce repeated switching.

---

# 3. Exact arithmetic and cross-language witness parity

## 3.1 Python

**Result — PASS.**

The Python AST contains:

- Zero bare `assert` statements.
- Zero floating-point literals.
- Zero complex literals.
- Zero direct `float` or `complex` constructors.
- 98 calls to the explicit `require` function.

I also inspected every true-division and augmented-division expression. Their operands on the certification paths are `Fraction` values or exact integer/rational combinations.

In particular:

- Gauss–Jordan normalization at line 155 operates on rational entries.
- All reciprocal shifts and determinant divisions are exact.
- Quaternion normalization uses rational division throughout.
- The mutation harness catches `VerificationError` specifically, rather than treating arbitrary Python exceptions as successful mutation kills.

All three isolated modes reproduced the canonical certificate byte-for-byte.

## 3.2 Independent numerical reconstruction

I reconstructed the certificate separately using:

- Permutation-expansion determinants.
- Cofactor-based inverses.
- Independent covariance assembly.
- Rank-one determinant deletion for leverage scores.
- Centered second moments for variance gaps.
- Independent matrix Cayley trajectories.

These approaches avoid relying exclusively on the supplied Faddeev recurrence or supplied Gaussian elimination routines.

### Family 1

| Quantity | Independently recovered value |
|---|---:|
| \(2\times2\) shifted determinant | \(39\) |
| Dual push-through determinant | \(165\) |
| Primal push-through determinant | \(165\) |
| Optimal loss | \(3832/351\) |
| Perturbed loss | \(10852/351\) |
| Excess | \(20\) |
| AM–GM ceiling | \(1/18\) |
| Distortion at \(\mu=2\) | \(8/225\) |

All eight values agree with the certificate.

### Family 2

The independently reconstructed covariance matrices are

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

| Quantity | Independently recovered value |
|---|---:|
| \(d=3\) coefficients | \(24,163,317\) |
| \(D_3(2)\) | \(3237\) |
| \(d_{\mathrm{eff},3}(2)\) | \(8960/3237\) |
| \(d=4\) coefficients | \(72,1638,14592,44001\) |
| \(D_4(2)\) | \(827449\) |
| \(d_{\mathrm{eff},4}(2)\) | \(3179520/827449\) |
| Filter trace | \(16081565/1654898\) |
| Rank-two determinant | \(169\) |
| Rank-two effective dimension | \(24/13\) |

All 14 scalar values agree. The independently calculated cleared filter matrices also agree entry-by-entry with the Lean witnesses.

### Family 3 — every leverage score

| Node | \(\lambda=1\) | \(\lambda=3\) |
|---:|---:|---:|
| 0 | \(2124/3769\) | \(6534/11287\) |
| 1 | \(2909/3769\) | \(100665/124157\) |
| 2 | \(4365/7538\) | \(151281/248314\) |
| 3 | \(5217/7538\) | \(371223/496628\) |
| 4 | \(1534/3769\) | \(52344/124157\) |
| 5 | \(5175/7538\) | \(90045/124157\) |

Every score lies strictly between zero and one. Every score increases strictly from \(\lambda=1\) to \(\lambda=3\).

The independently calculated determinants are

\[
D_4(1)=60304,\qquad D_4(3)=3973024.
\]

The cleared leverage numerators agree exactly with `score_values`, lines 4020–4023.

| Quantity | Independently recovered value |
|---|---:|
| Effective dimension at 1 | \(27891/7538\) |
| Effective dimension at 3 | \(1933497/496628\) |
| Grounded bond energy | \(194139677/14205361\) |
| Uniform second moment | \(403074573/28410722\) |
| Foster second moment | \(777907881/56821444\) |
| Skew second moment | \(599608939/28410722\) |
| Uniform maximum spike | \(17454/3769\) |
| Variance reduction at 1 | \(28241265/56821444\) |
| Variance reduction at 3 | \(147832832781/246639370384\) |
| Isotropic gap at 1 | \(0\) |
| Isotropic gap at 3 | \(0\) |

The isotropic scores themselves are \(9/10\) and \(27/28\), respectively. I checked those additional equalities directly in Lean.

All 23 numerical certificate entries in this family agree.

### Family 4

The independently reconstructed final dwell quaternion is

\[
\left(
-\frac{357472}{446865},
-\frac{11657}{148955},
\frac{255134}{446865},
-\frac{74738}{446865}
\right).
\]

The Lean witness uses the cleared numerator

\[
(-3574720,-349710,2551340,-747380)
\]

with denominator \(5\cdot893730\). Reduction yields exactly the same quaternion.

The flip reduction is \(15/16\).

All 12 scalar entries in the family agree.

---

## 3.3 Formal witness completeness defect

**This is a substantive documentation and verification defect.**

README line 7 claims complete explicit Lean witness coverage for every numerical certificate entry.

The Family 1 certificate contains these three determinant fields:

```text
det_i_plus_lam_s_2x2
pushthrough_det_dual_3x3
pushthrough_det_primal_2x2
```

The corresponding Lean results are:

```lean
theorem sample2_solve :
    Solves 2 (resolvent 2 sample2) inverse2 39
```

and

```lean
theorem rectangular_solve :
    Solves 2 (resolvent 2 smallGram) smallInverse 165 ∧
    Solves 3 (resolvent 2 largeGram) largeInverse 165
```

See `CaelisSleepResolvent.lean:3857–3858,3892–3896`.

These establish inverse scaling equations. They do not explicitly establish the determinants.

The distinction is mathematically material. Whenever \(AR=DI\),

\[
A(kR)=(kD)I.
\]

Consequently, a successful `Solves` witness does not determine the determinant.

I independently submitted the following additional propositions to the Lean kernel, without modifying the snapshot:

```lean
example :
    minor2 (resolvent 2 sample2) 0 1 = 39 ∧
    minor2 (resolvent 2 smallGram) 0 1 = 165 ∧
    D3 2 largeGram = 165 := by
  decide +kernel
```

They all passed.

I also checked that the same \(2\times2\) shifted matrix admits the scaled `Solves` witness with denominator \(78\), while its determinant differs from \(78\). Both propositions passed.

This independently demonstrates the logical gap.

Additionally, the two numerical mutation counters in the JSON are executable test results. Lean does not formalize the Python or C mutation runner. The README should explicitly exclude operational metadata from its mathematical witness-coverage claim.

---

# 4. Complete 88-mutant adversarial audit

## 4.1 Inventory and routing

I extracted every equality and inequality comparison against a literal mutation ID.

| Property | Python | C11 |
|---|---:|---:|
| Distinct mutation sites | 88 | 88 |
| Missing IDs | 0 | 0 |
| Duplicated ID predicates | 0 | 0 |
| Nominal control passes | Yes | Yes |
| Mutants killed | 88 | 88 |
| Survivors | 0 | 0 |
| Restored control agrees | Yes | Yes |

The family routing is consistent.

- Family 1 — IDs 1–22.
- Family 2 — IDs 23–46.
- Family 3 — IDs 47–68.
- Family 4 — IDs 69–88.

I inspected both implementations individually and instrumented the first failing verification location for each mutant.

In the following tables, **P/C** identifies the corresponding Python and C source lines. The final column gives the observed first failing check in each language.

### Family 1 — IDs 1–22

| ID | Mutation | Site P/C | Kill P/C |
|---:|---|---|---|
| 1 | Reciprocal shift uses multiplication | 322–323 / 1237–1238 | 332 / 1247 |
| 2 | Negative reciprocal numerator | 324–325 / 1239–1240 | 331 / 1246 |
| 3 | Ridge shift changes addition to subtraction | 337 / 1251 | 349 / 1261 |
| 4 | Omit resolvent scaling factor | 343–344 / 1258–1259 | 349 / 1261 |
| 5 | Reverse resolvent scaling sign | 345–346 / 1260 | 349 / 1261 |
| 6 | \(1-\gamma\) becomes \(1+\gamma\) | 352 / 1263 | 367 / 1277 |
| 7 | Filter subtraction becomes addition | 356–358 / 1269 | 366 / 1277 |
| 8 | Signal-retention addition becomes subtraction | 362–364 / 1275 | 367 / 1277 |
| 9 | Omit \(\gamma\) from normal RHS | 373 / 1280 | 375 / 1282 |
| 10 | Reverse normal LHS matrix order | 370 / 1279 | 375 / 1282 |
| 11 | Omit loss trace multiplier | 381 / 1216 | 391 / 1293 |
| 12 | Subtract regularisation loss | 384 / 1220 | 391 / 1293 |
| 13 | Omit target shrinkage \(\gamma\) | 382 / 1217 | 391 / 1293 |
| 14 | Ceiling denominator 4 becomes 8 | 408 / 1300 | 412 / 1314 |
| 15 | Remove squared distortion factor | 406 / 1312 | 412 / 1314 |
| 16 | Omit \(\lambda\) in mode denominator | 400 / 1307 | 412 / 1314 |
| 17 | Mode subtraction becomes addition | 402 / 1310 | 418 / 1317 |
| 18 | Change primal push-through shift sign | 431–433 / 1336 | 435 / 1338 |
| 19 | Introduce primal intertwining multiplier | 440 / 1351–1353 | 441 / 1357 |
| 20 | Introduce dual intertwining multiplier | 439 / 1344–1346 | 441 / 1357 |
| 21 | Remove additive one from dreaming prefactor | 453 / 1370 | 456 / 1371 |
| 22 | Double right factor in dual product | 449 / 1362–1364 | 456 / 1371 |

**Assessment:** 22 genuine corresponding mutations.

IDs 19, 20 and 22 deserve scrutiny because they multiply a matrix operand by an extra factor. They change an operand within one specific formula. The original witness matrix remains unchanged and continues to be used independently elsewhere.

### Family 2 — IDs 23–46

| ID | Mutation | Site P/C | Kill P/C |
|---:|---|---|---|
| 23 | \(d=3\) trace final sign | 206–210 / 1019 | 504 / 1416 |
| 24 | Principal minor subtraction becomes addition | 211–215 / 1020–1022 | 504 / 1416 |
| 25 | \(3\times3\) cofactor sign | 224 / 1031 | 504 / 1416 |
| 26 | \(B_1\) recurrence sign | 227 / 1035 | 506 / 1420 |
| 27 | \(B_2\) recurrence sign | 228–232 / 1038 | 507 / 1420 |
| 28 | Omit cubic determinant coefficient | 234–238 / 1043 | 504 / 1416 |
| 29 | Omit quadratic adjugate term | 239–243 / 1048 | 508 / 1425 |
| 30 | \(d=4\) trace final sign | 250–254 / 1060 | 550 / 1482 |
| 31 | Selected \(2\times2\) minor sign | 258–261 / 1066 | 550 / 1482 |
| 32 | Selected principal \(3\times3\) minor sign | 265–268 / 1074–1077 | 550 / 1482 |
| 33 | Fourth-order determinant cofactor sign | 272 / 1084 | 550 / 1482 |
| 34 | Four-dimensional \(B_1\) sign | 278 / 1093 | 555 / 1486 |
| 35 | Four-dimensional \(B_2\) sign | 279–283 / 1096 | 556 / 1486 |
| 36 | Four-dimensional \(B_3\) sign | 285–289 / 1100 | 557 / 1486 |
| 37 | \(B_3\) uses \(B_1\) instead of \(B_2\) | 284 / 1098 | 557 / 1486 |
| 38 | Omit quartic determinant term | 294–295 / 1106–1107 | 550 / 1482 |
| 39 | Reverse linear determinant coefficient | 296–297 / 1108–1109 | 550 / 1482 |
| 40 | Omit cubic adjugate term | 301–302 / 1118–1119 | 566 / 1499 |
| 41 | Use quadratic power in cubic term | 303–307 / 1121 | 566 / 1499 |
| 42 | \(d=3\) filter sign | 517–519 / 1435 | 522 / 1440 |
| 43 | Cayley–Hamilton RHS coefficient sign | 562 / 1492 | 563 / 1493 |
| 44 | Fourth-order derivative coefficient 4 becomes 3 | 593 / 1525 | 600 / 1529 |
| 45 | \(d=4\) filter coefficient sign | 603 / 1531 | 606 / 1538 |
| 46 | Second-order derivative coefficient 2 becomes 1 | 528 / 1450 | 530 / 1453 |

**Assessment:** 24 genuine corresponding mutations.

ID 43 changes the scaling coefficient used to construct the Cayley–Hamilton comparison matrix. It does not overwrite the computed determinant or negate a completed output scalar.

IDs 43, 44 and 46 exercise verification-side formulas. Their inclusion is valid under the requested formula-mutation criterion, although their evidential value differs from a solver-internal recurrence mutation.

### Family 3 — IDs 47–68

| ID | Mutation | Site P/C | Kill P/C |
|---:|---|---|---|
| 47 | Change shift sign in monotonicity identity | 702 / 1643 | 707 / 1666 |
| 48 | Subtract second sum-of-squares term | 706 / 1665 | 707 / 1666 |
| 49 | Omit node weight at index 0 | 658–659 / 1583–1584 | 686 / 1639 |
| 50 | Omit \(\lambda\) at index 1 | 660–661 / 1585–1586 | 687 / 1640 |
| 51 | Replace \(\lambda w\) with \(\lambda+w\) | 662–663 / 1587–1588 | 677 / 1623 |
| 52 | Replace \(wq\) with \(w+q\) | 664–665 / 1589–1590 | 677 / 1623 |
| 53 | Reverse leverage upper-bound guard | 676 / 1622 | 677 / 1623 |
| 54 | Trace of inverse replaces effective trace | 683 / 1634 | 686 / 1639 |
| 55 | Omit second shift multiplier in trace | 685 / 1638 | 687 / 1640 |
| 56 | Reverse strict leverage comparison | 692 / 1645 | 693 / 1646 |
| 57 | Replace shift difference with coefficient one | 703 / 1662 | 707 / 1666 |
| 58 | Reverse resistance comparison | 710 / 1668 | 711 / 1669 |
| 59 | Omit grounding weight | 722 / 1679 | 728 / 1687 |
| 60 | Replace solution norm by mixed dot product | 721 / 1678 | 728 / 1687 |
| 61 | Reverse Laplacian off-diagonal sign | 737 / 1697 | 748 / 1720 |
| 62 | Reverse Laplacian diagonal sign | 735 / 1694 | 748 / 1720 |
| 63 | Grounding coefficient 2 becomes 1 | 746 / 1719 | 748 / 1720 |
| 64 | Omit leverage square in second moment | 758 / 1737 | 763 / 1743 |
| 65 | Normalize Foster probabilities by node count | 752 / 1725 | 755 / 1733 |
| 66 | Remove pair-gap square | 769 / 1749 | 770 / 1752 |
| 67 | Replace maximum by minimum | 774 / 1757–1760 | 776 / 1764 |
| 68 | Reverse isotropic variance subtraction | 787 / 1787–1789 | 788 / 1790 |

**Assessment:** 22 genuine corresponding mutations.

ID 50 is a useful nontrivial check. Omitting \(\lambda\) has no effect at \(\lambda=1\). The second witness at \(\lambda=3\) genuinely kills it.

IDs 53, 56 and 58 mutate comparison guards. They are explicitly permitted by the requested mutation criteria. They provide weaker evidence about numerical solver correctness than arithmetic mutations.

### Family 4 — IDs 69–88

| ID | Mutation | Site P/C | Kill P/C |
|---:|---|---|---|
| 69 | Hamilton \(z\)-component cross-term sign | 829–833 / 1855–1858 | 927 / 2012 |
| 70 | Cayley denominator sign | 846 / 1877 | 920 / 2002 |
| 71 | Cayley scalar numerator sign | 848 / 1883 | 920 / 2002 |
| 72 | Remove vector factor 2 | 849 / 1884 | 920 / 2002 |
| 73 | Reverse active gate logic | 870–871 / 1914 | 902 / 1982 |
| 74 | Change low-threshold equality handling | 872–873 / 1915 | 902 / 1982 |
| 75 | Use high threshold for active release | 874–875 / 1916 | 903 / 1983 |
| 76 | Strict high-threshold activation | 878–879 / 1919 | 904 / 1984 |
| 77 | Activate against low threshold | 880–881 / 1920 | 905 / 1985 |
| 78 | Change single-gate boundary equality | 886–887 / 1926 | 906 / 1986 |
| 79 | Quaternion norm component sign | 838–839 / 1864–1866 | 900 / 1980 |
| 80 | Skew-generator entry sign | 857 / 1898 | 925 / 2009 |
| 81 | Apply Cayley update while locked | 953–955 / 1959–1961 | 975 / 2023 |
| 82 | Suppress Schmitt state assignment | 941–942 / 1941–1942 | 983 / 2038 |
| 83 | Suppress single-gate state assignment | 967–968 / 2036 | 981 / 2038 |
| 84 | Remove flip-count transition condition | 939–940 / 1940 | 974 / 2021 |
| 85 | Add consecutive signals in slew calculation | 988 / 2043 | 991 / 2045 |
| 86 | Advance angular-vector index | 946 / 1947 | 951 / 1957 |
| 87 | Add thresholds in dwell bound | 1005 / 2061 | 1007 / 2063 |
| 88 | Replace positive Cayley factor by negative factor | 863–865 / 1906–1909 | 927 / 2012 |

**Assessment:** 20 genuine corresponding mutations.

Two observations merit particular attention:

- ID 69 survives the first norm check for the initial witness because the erroneous component initially differs only in sign. The independent matrix equivalence comparison catches it.
- ID 84 changes the flip-count guard to unconditional increment. This is a legitimate guard deletion. It remains an especially easy mutant to kill.

### Mutation conclusion

I found:

- No witness-array replacement masquerading as a computation mutation.
- No post-computation scalar overwrite.
- No mutant-specific forced verification failure.
- No semantic mismatch between corresponding Python and C mutations.
- No surviving mutant.

The **88/88 claim is genuine** for the included manually selected mutation catalogue.

It establishes sensitivity to those 88 faults. It does not establish general mutation adequacy or exhaustiveness.

---

# 5. Strict ISO C11 safety and portability

## 5.1 Arbitrary-precision implementation

The C implementation genuinely uses arbitrary-length signed-magnitude integers and reduced rational arithmetic.

Important locations:

| Component | C lines |
|---|---:|
| Slab allocation and rewind | 22–147 |
| Signed integer construction | 191–225 |
| Addition and subtraction | 288–365 |
| Multiplication | 367–391 |
| Bit length | 393–407 |
| Division | 410–511 |
| GCD | 513–540 |
| Decimal serialization | 542–626 |
| Rational normalization | 628–658 |
| Rational arithmetic | 660–720 |
| Large-integer self-test | 722–740 |

There is no `__int128` dependency.

### Multiplication overflow

Let \(B=2^{32}\). The maximum schoolbook limb accumulator is

\[
(B-1)^2+(B-1)+(B-1)=B^2-1.
\]

This fits exactly in an unsigned 64-bit accumulator.

The implementation correctly assigns the final carry at an index that has not previously accumulated a contribution from later rows.

### Division and GCD

The multi-limb division uses a binary shift-and-subtract algorithm. The scratch remainder capacity of one limb beyond the divisor length is adequate.

The GCD implementation copies its final result before rewinding its internal arena mark and reconstructs the persistent result afterwards. I found no dangling GCD result on the tested paths.

### Independent arithmetic stress test

I exercised 170 additional input cases with:

- One to 32 limbs per integer.
- Up to 1,024 input bits.
- Positive and negative numerators and denominators.
- Zero numerators.
- Repeated factors.
- All-one limb patterns.
- Equal operands.
- Multi-limb denominators.

For each case, I compared normalization of both input fractions and addition, subtraction, multiplication and division against Python `Fraction`.

**All 1,020 rational results matched.**

## 5.2 Memory and formatting

The following safeguards are present:

- Allocation-size multiplication is checked.
- Limb-count additions are checked.
- Slab capacity is checked before allocation.
- Scratch allocation failures are handled.
- Decimal string capacities are checked.
- Both `snprintf` calls at lines 608 and 616 verify negative returns and truncation.
- Output errors are checked through `ferror`, `fflush` and `fclose`.
- Arena destruction resets the global head and current pointers.
- Nominal certificate results are retained across mutation rewinds.
- Mutation-local allocations are discarded after each run.

The fixed-dimensional matrix helpers depend on internal dimension invariants. For example, `mat_zero`, `mat_mul` and `mat_inv_gj` do not comprehensively validate every dimension supplied by a caller. All inspected execution paths respect `MAXN=6`.

I found no demonstrated out-of-bounds access, use-after-free, double free or arithmetic division by zero on the supplied nominal or mutant paths.

## 5.3 ISO portability defect

**The documented portability envelope is too broad.**

The C source and README claim support for hosted C11 implementations providing the exact-width unsigned integer types.

That condition alone does not guarantee that arithmetic involving those types remains unsigned after C's integer promotions.

The relevant standard provisions are C11 §§6.3.1.1, 6.5, 6.5.7 and 7.20.4. [ISO C11 committee draft N1570](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf).

### Defect A — signed promoted left shift

`src/caelis_sleep_resolvent_cert.c:460–462`

```c
uint32_t next_c = rem[j] >> 31;
rem[j] = (rem[j] << 1) | carry;
```

Consider a conforming implementation where:

- `uint32_t` is an unsigned integer type of lower rank than `int`.
- `int` has 32 magnitude bits and one sign bit.
- `INT_MAX` is \(2^{32}-1\).
- `uint64_t` exists.

Every `uint32_t` value is representable as `int`, so the left operand undergoes promotion to signed `int`.

For

```text
rem[j] = 0x80000000
```

the shift mathematically produces \(2^{32}\), exceeding the signed promoted type's range. C11 makes that signed left shift undefined.

I instrumented the existing nominal verification path and observed this exact operand:

```text
rem[j] = 0x80000000
divisor limbs = 10
dividend bits = 302
bit = 270
```

This is a reachable arithmetic case on the supplied witnesses.

The current x86-64 implementation uses unsigned arithmetic for this expression and passes. The documented platform assumptions do not ensure that property universally.

A straightforward correction is to widen the operand before the shift:

```c
rem[j] = (uint32_t)(((uint64_t)rem[j] << 1) | carry);
```

### Defect B — SplitMix64 signed promoted multiplication

`src/caelis_sleep_resolvent_cert.c:2370–2374`

```c
z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
```

These expressions require modulo-\(2^{64}\) multiplication.

On an implementation with a 128-bit signed `int` and a lower-ranked exact-width 64-bit unsigned type, integer promotions can produce a signed multiplication. The constant macros are also subject to the standard's promoted-type specification.

For the supplied initial seed, the first mathematical product is

```text
0x9159c36cdb1800a18e9342c3e9272ee0
```

which exceeds \(2^{127}-1\).

The intended low-64-bit reduction occurs too late to prevent signed overflow on such an implementation.

The practical remediation is either to perform these products through an appropriately unsigned maximum-width type with explicit reduction or to enforce a narrower platform contract with compile-time assertions.

These are genuine standards-level portability defects. They do not invalidate the numerical results observed on the tested platform.

---

# 6. Floating-point benchmark audit

## 6.1 Matrix kernels

`src/caelis_sleep_resolvent_cert.c:2260–2365,2495–2589`

The Faddeev benchmark computes the Newton trace coefficients at runtime. The comparison kernel uses pivoted Gauss–Jordan inversion followed by filter application.

The benchmark generates 1,024 matrices of the form

\[
S=A^\top A+0.5I.
\]

This supplies well-conditioned positive-definite inputs. The shift and shrinkage parameters also vary.

The checks include:

- Every one of the 16 output entries.
- Finite-value checks.
- Maximum absolute disagreement bounded by \(10^{-11}\).
- Accumulator consistency across 400,000 calls.
- Positive and finite elapsed times.

The timed loops use indirect function dispatch and consume every matrix output entry. I additionally inspected the GCC `-O3` assembly and confirmed the indirect calls and the 400,000-iteration loop comparisons remain present.

My optimized in-memory execution observed:

```text
max_abs_err = 1.221e-15
```

This is comfortably inside the guard.

## 6.2 Schmitt–Cayley benchmark

`src/caelis_sleep_resolvent_cert.c:2386–2474,2591–2671`

The benchmark evaluates 64-step trajectories across all 1,024 pool offsets.

The independent reference:

- Constructs the skew matrix.
- Performs a pivoted rational-form matrix solve in floating point.
- Computes the full Cayley transform.
- Checks orthogonality at each active reference step.
- Compares final quaternion coordinates.
- Checks the final norm.
- Confirms repeated lock/unlock activity.

The timing loop executes 500,000 trajectories and consumes all four output components.

My observed errors were:

| Metric | Observed | Required |
|---|---:|---:|
| Quaternion disagreement | \(2.331\times10^{-15}\) | \(\le10^{-12}\) |
| Orthogonality error | \(6.661\times10^{-16}\) | \(\le10^{-12}\) |
| Norm error | \(3.775\times10^{-15}\) | \(\le10^{-12}\) |

### Benchmark qualifications

There are several limitations:

1. `timespec_get(TIME_UTC)` is a wall-clock source. It lacks a monotonic-clock guarantee.
2. The generated matrix population does not exercise severe ill-conditioning.
3. The matrix and quaternion benchmarks report single-run throughput without confidence intervals.
4. The floating-point trajectory reference repeats the same Schmitt decision expression as the kernel. Its geometric computation is independent, while its gating semantics are shared.
5. The floating-point trajectory comparison checks the final kernel quaternion. The exact rational implementations perform the stronger per-active-step comparison.

In my optimized JIT execution, the Faddeev kernel was slower than the pivoted comparison kernel. The observed throughput ratio was approximately \(0.43\times\). That measurement is dependent on the execution environment.

The README makes no universal speedup claim. Its single-host benchmark qualification is appropriate.

---

# 7. Harness, CI, documentation and hygiene

## 7.1 `check.sh`

The five-stage structure is sound.

| Requirement | Lines | Result |
|---|---:|---|
| Strict shell error handling | 2–7 | PASS |
| Nested Lean comment stripping | 27–80 | PASS |
| Path, credential and artifact checks | 82–99 | PASS |
| Python AST restrictions | 100–115 | PASS |
| C `__int128` rejection | 116–117 | PASS |
| Lean prohibited-token scan | 118–124 | PASS |
| Byte-identical comparison | 127–129 | PASS |
| Three isolated Python modes | 131–135 | PASS |
| Exact 88-mutant certificate assertion | 136–146 | PASS |
| GCC optimized strict C11 | 148–153 | PASS by inspection |
| ASan/UBSan | 155–160 | PASS by inspection |
| Temporary Lean project | 162–167 | PASS by inspection |
| Environment-wide axiom audit | 168–198 | PASS |
| Explicit theorem count and set matching | 259–283 | PASS |
| Fresh kernel replay command | 285 | PASS by inspection |

The two embedded Lean comment scanners are identical. I independently tested nested block comments, line comments and quoted comment markers.

The scanner correctly handles the syntax used by this snapshot.

Its limitations include incomplete handling of every potential Lean lexical construct and reliance on regexes for declaration discovery. The elaborated environment comparison is an important independent safeguard.

The harness checks the exact number of mutation kills through the certificate. It does not independently inspect the semantic genuineness or correspondence of individual mutants. That part required the separate source and runtime investigation above.

The source-hygiene stage passed independently against the snapshot.

## 7.2 GitHub workflow

`.github/workflows/verify-caelis-sleep-resolvent.yml`

The workflow has:

- Appropriate path-based push and pull-request triggers.
- Manual dispatch.
- `contents: read` as its sole declared permission.
- Disabled persisted checkout credentials.
- Full-commit action pins.
- An x86-64 architecture check.
- HTTPS-only archive download.
- SHA-256 verification after either download or cache restoration.
- A Lean version check.
- A `leanchecker` existence check.
- Invocation of the complete shell harness.

The pinned Lean hash is:

```text
2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb
```

I independently matched it to the published `lean-4.36.0-linux.tar.zst` digest in the [official Lean 4.36.0 release assets](https://github.com/leanprover/lean4/releases/expanded_assets/v4.36.0).

I also verified the two action commit references against the upstream repositories:

- [actions/checkout commit 11d5960](https://github.com/actions/checkout/commit/11d5960a326750d5838078e36cf38b85af677262)
- [actions/cache commit 0057852](https://github.com/actions/cache/commit/0057852bfaa89a56745cba8c7296529d2fc39830)

The workflow is appropriately structured for least-privilege verification. Its actual remote execution remains unobserved in this audit.

## 7.3 README mathematical precision

The README is substantially accurate about:

- The common PSD ridge-resolvent structure.
- The separation of the companion quaternion family.
- The positive shift requirements.
- The strict leverage hypotheses.
- The positive-support sampling conditions.
- The zero-leverage cases.
- Fixed-dimensional arithmetic complexity.
- The limitations on arbitrary-dimensional inverse construction.
- The distinction between exact verification and floating-point timings.

There are three places where greater precision is warranted.

### Explicit numerical coverage

Line 7 overstates the completeness of Lean's certificate witnesses, as demonstrated by the determinant fields.

### Rank

Line 19 correctly introduces a supplied factorisation, but the equivalence between minimal factorisation length and matrix rank is outside the Lean development. The formal scope should explicitly identify this missing bridge.

### Probability normalization and bond definitions

Lines 19–23 would benefit from explicitly defining

\[
P_{\lambda,ij}
=\lambda\sqrt{w_iw_j}\,u_i^\top B^{-1}u_j
\]

and

\[
L^{(\lambda)}_{ij}
=\delta_{ij}\ell_i-P_{\lambda,ij}^2.
\]

The expectation and variance discussion should introduce \(\sum_i p_i=1\) immediately when defining the sampling estimator. The normalization condition does appear later in the same paragraph.

These last two editorial clarifications do not invalidate the underlying identities.

## 7.4 Prior-art verification

I checked the cited primary papers independently.

### Elmeligy, Pashine and Schwarz

[Why do continual physical learners need sleep? — arXiv:2611.22070](https://arxiv.org/pdf/2611.22070)

The paper's equations (7) and (9) contain the physical bond-Laplacian sensitivity relationship and the projection-trace rank conservation identity, respectively.

The README's attribution is accurate. The ridge-grounding extension is distinguished appropriately from the unregularised physical projector result.

### Mihailo Stojnic

[Capacity of dreaming Hopfield dynamics — an RDT view, arXiv:2612.07754](https://arxiv.org/pdf/2612.07754)

Equation (1) uses a dreaming coupling involving the resolvent with shift \(t/n\).

The README correctly attributes the high-dimensional dreaming-Hopfield analysis.

The executable witness chooses \(\lambda=2\) and a separate prefactor parameter \(t=3\). It checks a general algebraic intertwining identity. It does not reproduce a specific high-dimensional statistical experiment from that paper.

### Other references

The earlier reinforcement/removal formulation is supported by [Fachechi, Agliari and Barra, equation (2.1)](https://arxiv.org/pdf/1810.12217).

The ridge leverage and effective-dimensionality attribution is consistent with [El Alaoui and Mahoney, NeurIPS 2015](https://proceedings.neurips.cc/paper_files/paper/2015/file/f3f27a324736617f20abbf2ffd806f6d-Paper.pdf).

The biological motivations are supported by [Pimentel et al., Nature 2016](https://pubmed.ncbi.nlm.nih.gov/27487216/) and [Raccuglia et al., Current Biology 2019](https://pubmed.ncbi.nlm.nih.gov/31630955/).

I found no material citation fabrication or misattribution among the named references.

## 7.5 Repository hygiene

The snapshot contains exactly the expected study and workflow files.

I found:

- No embedded host-specific home-directory paths.
- No exposed credentials or private keys.
- No compiled binaries.
- No `.lake` build directory.
- No Python bytecode.
- No symlinks.
- No extraneous internal task tags.
- No carriage-return or NUL contamination.

The private-key text inside the harness is part of its credential-detection regex. The workflow's repeated `X` characters belong to a `mktemp` template.

The `.gitignore`, manifest, Lake configuration and toolchain files are consistent with the study.

---

# 8. Required remediation

The following changes would address the substantive audit findings.

1. **Add explicit determinant theorems.** The three independent Lean equalities tested above are sufficient for the missing Family 1 mathematical fields. Update the theorem inventory, `VerifyAxioms.lean`, README and harness count accordingly.

2. **Complete or explicitly delimit the rank theorem.** Establish the existence of a minimal permitted weighted factorisation of length equal to matrix rank, or formally restrict the claimed result to the supplied-factorisation ceiling.

3. **Harden C arithmetic against integer promotion.** Widen the division shift before evaluation and ensure the SplitMix64 products have unsigned evaluation semantics. Alternatively, narrow and enforce the platform requirements through compile-time assertions.

4. **Clarify theorem coverage.** Preserve the existing environment-wide audit. If literal coverage by `VerifyAxioms.lean` of every non-private theorem constant is required, extend that file's audit mechanism beyond the 224 source declarations.

5. **Re-run the ordinary end-to-end harness** in a writable temporary build environment after remediation, including the serialized Lean module replay and GCC-linked sanitizer execution.

The arithmetic identities, numerical witnesses and mutation suite provide strong evidence for the study. The identified formal coverage and portability defects prevent an unconditional pass against the requested criteria.

---

VERDICT: FAIL

BLOCKERS:
1. `studies/caelis-sleep-resolvent/README.md:7` and `lean/CaelisSleepResolvent.lean:3857–3858,3892–3896` — Three certificate determinant fields have inverse-scaling witnesses without explicit determinant equalities.
2. `studies/caelis-sleep-resolvent/lean/CaelisSleepResolvent.lean:2875–2909` — The general matrix-rank ceiling lacks a formal rank definition and proof connecting rank to the required factorisation length.
3. `studies/caelis-sleep-resolvent/src/caelis_sleep_resolvent_cert.c:460–462` — Integer promotion can produce an undefined signed left shift on a platform permitted by the documented ISO C11 requirements.
4. `studies/caelis-sleep-resolvent/src/caelis_sleep_resolvent_cert.c:2370–2374` — SplitMix64 multiplication can undergo signed promotion and overflow on a permitted wide-`int` implementation.
5. `studies/caelis-sleep-resolvent/lean/VerifyAxioms.lean:2–225` and `check.sh:177–197` — The explicit audit file covers 224 of 343 elaborated public theorem constants. The separate environment audit establishes zero axioms across all 569 theorem constants, but the requested literal 100% public-constant coverage by `VerifyAxioms.lean` is incomplete.