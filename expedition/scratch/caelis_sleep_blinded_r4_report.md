# Independent adversarial audit

**Overall assessment — FAIL.** The underlying mathematics is substantially sound, and the numerical witnesses reproduce successfully. However, the snapshot does not satisfy the requested standards for mutation genuineness, unrestricted C arithmetic, or literal coverage of all public Lean declarations.

I inspected all 12 files in the snapshot, including the complete 4,096-line Lean development, both executable verifiers, the certificate, the harness, and the workflow. No snapshot files were modified.

## Executive summary

| Audit area | Result | Principal finding |
|---|---|---|
| Hand-written Lean theorems | PASS | 215/215 checked, empty axiom dependencies |
| Literal public Lean theorem coverage | FAIL | Generated theorem declarations omitted, six depend on `propext` |
| Mathematical identities | PASS with qualifications | Correct cleared-integer identities, conditional general-rank interpretation |
| Python exact arithmetic | PASS | Exact arithmetic, no bare assertions, three identical certificates |
| C11 mathematical arithmetic | FAIL against requested standard | Checked fixed 512-bit arithmetic, not arbitrary precision |
| Cross-language witnesses | PASS | All 39 numerical certificate fields independently reproduced |
| Mutant execution | PASS | All 88 IDs killed in both languages |
| Mutant genuineness | FAIL | Multiple post-computation scalar modifications and an initial-state perturbation |
| C11 compilation and runtime safety | PASS within tested scope | Strict GCC compilation and ASan/UBSan checks succeeded |
| Floating-point benchmarks | PASS with qualifications | Meaningful accuracy checks, no demonstrated performance advantage |
| Harness robustness | FAIL | Reproducible Lean declaration-scanner omission |
| CI and documentation | PASS with qualifications | Correct release digest and prior-art references, some overstatement |

## Audit methodology and execution limitations

The read-only sandbox prevented `check.sh` from creating its temporary directory. Both requests for elevated temporary filesystem access were rejected by the approval mechanism.

I therefore performed the substantive checks independently using memory-backed compilation, standard input, and Lean's kernel replay API.

| Independent execution | Result |
|---|---|
| Source hygiene stage | Passed |
| Python `-I -B` | Byte-identical certificate |
| Python `-I -O -B` | Byte-identical certificate |
| Python `-I -B -W error` | Byte-identical certificate |
| GCC 16.2.1 strict C11 `-O3` | Passed |
| Clang 23.1.1 strict syntax check | Passed |
| Optimized C certificate | Byte-identical |
| C ASan/UBSan certificate | Byte-identical |
| Optimized and sanitized benchmarks | Passed |
| Lean 4.36.0 elaboration | Passed |
| Independent empty-environment kernel replay | Passed |
| Independent numerical certificate reconstruction | 39/39 fields matched |
| Individually traced Python mutants | 88/88 killed |
| Individually traced C mutants | 88/88 killed |

LeakSanitizer encountered its documented tracing-environment limitation. I repeated the sanitizer runs with leak detection disabled while retaining AddressSanitizer and UndefinedBehaviorSanitizer.

The precise Lake build, on-disk `.olean` import, shell-driven `leanchecker --fresh` invocation, and hosted GitHub Actions run remain unexecuted. The independent kernel replay used the same underlying empty-environment replay operation as the installed Lean checker.

---

# 1. Lean 4 formal verification

## 1.1 Dependencies, source integrity and theorem inventory

The principal source imports only `Init` modules.

`lean/CaelisSleepResolvent.lean:8–13`

The project configuration is consistent.

| File | Finding |
|---|---|
| `lean/lean-toolchain:1` | `leanprover/lean4:v4.36.0` |
| `lean/lakefile.toml:1–9` | Two declared libraries, both default build targets |
| `lean/lake-manifest.json:1–6` | Empty external package list |
| `lean/VerifyAxioms.lean:1–216` | One import and 215 explicit axiom reports |

I independently counted:

- 215 explicitly declared public theorems.
- 192 explicitly declared private theorems.
- 215 distinct matching `#print axioms` commands.
- 215 reports containing no axiom dependencies.

I found no prohibited proof shortcuts in the development. In particular, the polynomial certificates use `decide +kernel`, which performs kernel reduction. It is distinct from `native_decide`.

The integer arithmetic foundation at lines 17–507, finite-sum development at lines 511–610, and polynomial reflection implementation at lines 932–1126 are substantive constructive proofs. The polynomial normalizer establishes evaluation preservation before using emptiness of a normalized difference to certify equality.

I also independently replayed **10,296 constants**, including imports and the study's declarations, into an empty kernel environment. Replay succeeded.

### Finding L1 — Explicit theorem coverage is narrower than literal declaration coverage

I enumerated the theorem-valued constants introduced by elaboration using Lean's environment API, excluding private names.

| Inventory | Count |
|---|---:|
| Explicit public theorem declarations | 215 |
| Non-private theorem-valued environment declarations | 331 |
| Additional generated declarations | 116 |
| Axiom-free among the 331 | 325 |
| Depending on `propext` | 6 |

The six generated declarations with axiom dependencies are:

```text
CaelisSleepResolvent.Poly.PExpr.lit.injEq
CaelisSleepResolvent.Poly.PExpr.var.injEq
CaelisSleepResolvent.Poly.PExpr.add.injEq
CaelisSleepResolvent.Poly.PExpr.sub.injEq
CaelisSleepResolvent.Poly.PExpr.mul.injEq
CaelisSleepResolvent.Quat.mk.injEq
```

They arise from `PExpr` at lines 1074–1079 and `Quat` at lines 3420–3424.

`propext` is propositional extensionality. It is not the axiom of choice or excluded middle, but it is an axiom, and these six dependencies are nonempty.

**Assessment:** The advertised 215/215 result is accurate for explicitly written public theorem statements. It does not establish empty axiom sets for every non-private theorem-valued declaration generated by Lean.

This distinction does not undermine the axiom-free status of the 215 mathematical theorems.

## 1.2 Family 1 — Ridge resolvent and variational identity

**Mathematical result — PASS.**

Relevant development:

- `CaelisSleepResolvent.lean:1766–1803`
- `CaelisSleepResolvent.lean:1854–2023`
- `CaelisSleepResolvent.lean:2055–2150`
- `CaelisSleepResolvent.lean:2182–2353`
- `CaelisSleepResolvent.lean:2548–2662`

### Ridge scaling

For \(a=a_n/a_d>0\), define

\[
A=a_dS+a_nI,\qquad AR=DI,\qquad D>0.
\]

Directly,

\[
(S+aI)^{-1}=\frac{a_dR}{D},
\qquad
(I+\lambda S)^{-1}=\frac{a_nR}{D},
\]

where \(\lambda=a_d/a_n\). Consequently,

\[
(S+aI)^{-1}=\lambda(I+\lambda S)^{-1}.
\]

The Lean definitions and cleared equations faithfully support this decoding.

`ridge_scaling` itself is elementary commutativity of matrix addition. The substantive content comes from `ridge_resolvent_decode`, the positive-denominator hypotheses, cancellation, and the normal-equation results.

### Variational optimum

For \(A=I+\lambda S\), expansion around the proposed optimum \(V\) yields

\[
\mathcal L_\lambda(V+\Delta)-\mathcal L_\lambda(V)
=\operatorname{tr}(\Delta A\Delta^\top).
\]

Under \(S\succeq0\) and \(\lambda\ge0\),

\[
\operatorname{tr}(\Delta A\Delta^\top)
=\|\Delta\|_F^2+
\lambda\operatorname{tr}(\Delta S\Delta^\top)
\ge\|\Delta\|_F^2.
\]

Strict positivity follows for a nonzero perturbation.

The Lean proof correctly establishes the cleared-coordinate version, including equality characterization against arbitrary integer competitors. The positive-denominator variants at lines 2340–2353 provide the appropriate rational interpretation.

### Push-through

The identity follows from associativity:

\[
(I+\lambda UU^\top)U=U(I+\lambda U^\top U).
\]

`intertwining` correctly cross-multiplies the two inverse denominators and handles even the more general singular-certificate case.

### Eigenmode distortion

The sharp ceiling reduces to

\[
(1+x)^2-4x=(1-x)^2,\qquad x=\lambda\mu.
\]

The proof correctly accounts for the exceptional equality case \(\gamma=1\). Strict transfer monotonicity has the required positive-denominator and \(\gamma<1\) hypotheses.

**Qualification:** These are finite integer and cleared-rational formalizations. The development does not formalize arbitrary real matrices, real spectral decompositions, or real optimization spaces. The README acknowledges most of this boundary.

## 1.3 Family 2 — Faddeev–LeVerrier and zero-Cholesky solver

**Mathematical result — PASS.**

Relevant source:

- Definitions and characteristic identities at lines 1131–1204.
- Cayley–Hamilton and Newton certificates at lines 1236–1370.
- Generating identities at lines 1591–1760.
- Solver identities at lines 2044–2052.
- Constructive coefficient positivity at lines 2356–2545.

The determinant definitions use genuine Laplace expansions. The principal-minor coefficients and recurrence have the proper signs.

For

\[
B_0=I,\qquad B_k=e_kI-SB_{k-1},
\]

the generating product telescopes:

\[
(I+\lambda S)\sum_{k=0}^{d-1}\lambda^kB_k
=
I+\sum_{k=1}^{d-1}\lambda^ke_kI
+\lambda^dSB_{d-1}.
\]

Cayley–Hamilton supplies the final term, yielding \(D_dI\).

The right-hand identity follows from commutation, and the trace identity correctly gives

\[
dD_d-\operatorname{tr}(R_d)=\lambda D_d'.
\]

The constructive PSD argument handles both zero pivots and positive pivots. The zero-diagonal case establishes the vanishing row, and the positive-pivot case uses a fraction-free Schur reduction.

### Additional independent testing

I tested 120 additional integer matrices against independently computed permutation determinants and cofactor adjugates. The test included nonsymmetric matrices, signed shifts, PSD matrices, and 13 singular shifted systems.

Both Python and C returned the correct determinant and adjugate throughout.

### Complexity qualification

The arithmetic operation count is

\[
O(Nd^2+d^4+md^2).
\]

For \(d\in\{3,4\}\), the README's fixed-small-dimension simplification is reasonable.

There is no formal Lean complexity theorem or operation-counting semantics. The Lean development proves the algebraic solver identity. The complexity argument is conventional external analysis under the stated unit-cost arithmetic model.

## 1.4 Family 3 — Leverage, effective dimension and quadrature

**Mathematical result — PASS with a rank qualification.**

Relevant source:

- Leverage positivity and upper bounds at lines 2667–2800.
- Foster and dimension ceilings at lines 2803–2908.
- Strict comparison at lines 2914–3057.
- Grounded bond decomposition at lines 3116–3199.
- Weighted Cauchy–Schwarz and quadrature at lines 3202–3417.

### Strict leverage upper bound

Write

\[
A=I+\lambda S,\qquad y=A^{-1}u_i,\qquad q=u_i^\top y.
\]

Deleting node \(i\) produces

\[
q=\|y\|^2+\lambda w_iq^2+
\lambda y^\top S_{-i}y.
\]

For nonnegative weights,

\[
q(1-\lambda w_iq)
=\|y\|^2+\lambda y^\top S_{-i}y.
\]

If \(q>0\), the right side is strictly positive. If \(q=0\), the leverage vanishes.

This establishes the required bound. The Lean proof at lines 2751–2800 implements its cleared, scaled version correctly.

### Foster identity and strict monotonicity

By trace cyclicity,

\[
\sum_i\ell_i
=\operatorname{tr}(\lambda SA^{-1})
=d-\operatorname{tr}(A^{-1}).
\]

Independently, differentiating the leverage expression gives

\[
\ell_i'(\lambda)
=w_i u_i^\top(I+\lambda S)^{-2}u_i.
\]

This is strictly positive when \(w_i>0\) and \(u_i\ne0\). Lean obtains the same conclusion constructively through its finite sum-of-squares comparison identity.

### Rank qualification

`rank_ceiling_weighted` at lines 2874–2899 proves a ceiling from a supplied factorization

\[
cS=\sum_{k=1}^{r}\alpha_kv_kv_k^\top.
\]

It does not define matrix rank or construct a minimal-length factorization for every PSD matrix.

The mathematical rank bound follows from standard external factorization theory. Its identification with the minimal factorization length is not independently established in this Lean development.

The README's wording at line 19 adequately signals this conditional interpretation, although the Python module's introductory description is less precise.

### Grounded bond Laplacian

The ridge defect and decomposition have the correct normalization.

With \(P\) the weighted ridge influence matrix,

\[
L=\operatorname{diag}(\ell)-P\circ P.
\]

The row deficit is

\[
\ell_i-\sum_jP_{ij}^2
=\lambda w_i\|A^{-1}u_i\|^2.
\]

The ordered-pair energy therefore has the required factor of two. The Lean, Python and C expressions agree.

### Cauchy–Schwarz and support conditions

For positive \(p_i\),

\[
\left(\sum_i p_i\right)
\left(\sum_i\frac{\ell_i^2}{p_i}\right)
\ge\left(\sum_i\ell_i\right)^2.
\]

Equality requires proportionality between the sampling weights and leverages.

The Lean development includes the necessary nonzero common-multiple condition for recovering proportionality. The README correctly distinguishes positive support, all-zero leverage, and mixed-zero support.

The uniform gap satisfies

\[
N\sum_i\ell_i^2-\left(\sum_i\ell_i\right)^2
=\sum_{i<j}(\ell_i-\ell_j)^2.
\]

The formal `uniformGap` uses twice this amount because it counts ordered pairs. The executable certificate correctly divides out that factor and the squared inverse denominator.

**Documentation improvement:** The README should explicitly define the resolvent metric in which the covariance second moment is being measured, together with \(P_{\lambda,ij}\) and \(L^{(\lambda)}_{ij}\). Their meanings can currently be reconstructed from the source.

## 1.5 Family 4 — Schmitt-trigger and rational Cayley frame lock

**Mathematical result — PASS.**

Relevant source:

- Quaternion identities at lines 3420–3475.
- Matrix factorization and equivalence at lines 3478–3579.
- Schmitt gate and dwell at lines 3584–3767.
- Trajectory conservation at lines 3770–3822.
- Concrete witnesses at lines 4018–4093.

The skew generator has the correct signs for right Hamilton multiplication of scalar-first quaternion coordinates.

For \(r^2=\|\omega\|^2\),

\[
(h^2-r^2)^2+4h^2r^2=(h^2+r^2)^2.
\]

Furthermore,

\[
(hI-\Omega)(hI+\Omega)=(h^2+r^2)I,
\]

giving the claimed matrix-quaternion correspondence after division by the positive denominator.

The active-state boundary semantics are consistent throughout:

- An inactive gate activates at \(s\ge8\).
- An active gate deactivates at \(s\le3\).
- The single gate activates at \(s\ge5\).

The slew argument is correct in both directions. For the supplied witness,

\[
T_{\min}=\left\lceil\frac{8-3}{2}\right\rceil=3.
\]

The examples establish the sharp integer dwell and deadband latching claims.

The source correctly treats this as a companion geometry/control family. Its skew-symmetric Cayley transform is mathematically distinct from the PSD resolvents.

---

# 2. Exact arithmetic and cross-language witness parity

## 2.1 Arithmetic implementation

### Python — PASS

`python/verify_caelis_sleep_resolvent.py`

I inspected the arithmetic operations and the actual division operands, in addition to checking the AST.

- No floating-point constants.
- No bare `assert` statements.
- Rational division operates on `Fraction` operands.
- The Gauss–Jordan inverse remains exact.
- Failed verification uses explicit exceptions.
- Optimization mode leaves the checks intact.

The harness's AST scan alone would not establish the absence of floating-point computation. For example, integer true division or an explicit `float()` call could escape its constant check. Neither occurs in the examined certification path.

### C11 — Exact but bounded

`src/caelis_sleep_resolvent_cert.c:20–30`

```c
#define BI_LIMBS 16
```

Each integer has precisely 16 unsigned 32-bit magnitude limbs.

This is a fixed-capacity 512-bit signed-magnitude representation with checked arithmetic. It does not provide arbitrary precision.

I directly reproduced a limitation using

\[
x=\frac{2^{300}}{2^{301}+1}.
\]

Both numerator and denominator fit individually. Computing \(x-x\) using `r_sub` nevertheless terminated with:

```text
FATAL: BigInt 512-bit multiplication overflow
```

The mathematical result is exactly zero. The intermediate cross-product exceeds the representation capacity.

This is controlled failure, not silent corruption. It nevertheless disproves the requested arbitrary-precision property.

The README accurately describes the implementation as 512-bit. The failure arises against the stronger audit criterion.

## 2.2 Independent certificate reconstruction

I reconstructed the certificate independently using permutation-based determinants, Cramer's rule, direct normal-equation solves, determinant deletion ratios for leverage, and independent matrix-based quaternion evolution.

All **39 numerical certificate fields** matched.

### Family 1

| Quantity | Independently verified value |
|---|---:|
| Shifted determinant | \(39\) |
| Optimal objective | \(3832/351\) |
| Perturbed objective | \(10852/351\) |
| Variational excess | \(20\) |
| Sharp distortion ceiling | \(1/18\) |
| Distortion at \(\mu=2\) | \(8/225\) |
| Primal determinant | \(165\) |
| Dual determinant | \(165\) |

Lean's filter numerator uses denominator \(117=39\cdot3\). The sample at lines 3860–3864 uses an increment in cleared coordinates. The second example at lines 3866–3870 correctly represents the executable verifier's unscaled perturbation.

### Family 2

| Quantity | Independently verified value |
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

The empirical four-dimensional covariance reconstructs as

\[
S=
\begin{pmatrix}
35&8&2&2\\
8&17&0&4\\
2&0&7&0\\
2&4&0&13
\end{pmatrix}.
\]

This agrees with `sample4_entries` at lines 3951–3953.

### Family 3 — Every leverage score

| Node | \(\lambda=1\) | \(\lambda=3\) |
|---:|---:|---:|
| 0 | \(2124/3769\) | \(6534/11287\) |
| 1 | \(2909/3769\) | \(100665/124157\) |
| 2 | \(4365/7538\) | \(151281/248314\) |
| 3 | \(5217/7538\) | \(371223/496628\) |
| 4 | \(1534/3769\) | \(52344/124157\) |
| 5 | \(5175/7538\) | \(90045/124157\) |

Each score lies strictly between zero and one, and all six increase strictly.

| Quantity | Independently verified value |
|---|---:|
| \(D_4(1)\) | \(60304\) |
| \(D_4(3)\) | \(3973024\) |
| Effective dimension at 1 | \(27891/7538\) |
| Effective dimension at 3 | \(1933497/496628\) |
| Grounded bond energy | \(194139677/14205361\) |
| Uniform second moment | \(403074573/28410722\) |
| Foster second moment | \(777907881/56821444\) |
| Skewed second moment | \(599608939/28410722\) |
| Uniform maximum spike | \(17454/3769\) |
| Variance reduction at 1 | \(28241265/56821444\) |
| Variance reduction at 3 | \(147832832781/246639370384\) |
| Isotropic gap at 1 | \(0\) |
| Isotropic gap at 3 | \(0\) |

The corresponding cleared Lean variance values decode exactly:

\[
\frac{3614881920}{2(60304)^2}
=\frac{28241265}{56821444},
\]

\[
\frac{18922602595968}{2(3973024)^2}
=\frac{147832832781}{246639370384}.
\]

The isotropic controls have constant leverage \(9/10\) and \(27/28\), respectively.

### Family 4

| Quantity | Verified value |
|---|---:|
| Clean flips | 0 |
| Clean retractions | 0 |
| Single-gate chatter flips | 16 |
| Schmitt chatter flips | 1 |
| Flip reduction | \(15/16\) |
| Minimum dwell | 3 |
| Dwell flips | 3 |
| Dwell retractions | 4 |

The final quaternion is

\[
\left(
-\frac{357472}{446865},
-\frac{11657}{148955},
\frac{255134}{446865},
-\frac{74738}{446865}
\right).
\]

Its norm is exactly one.

I additionally compared **all 35 trajectory prefixes** across an independent rational calculation, traced Python execution, instrumented C execution, and temporary Lean kernel-checked equalities. Every state and quaternion coordinate agreed.

### Coverage qualification

The committed Lean source does not explicitly state every serialized certificate value. For example, the individual rational losses, numerical grounded bond energy, and skewed sampling moment are not all recorded as standalone witness theorems.

I supplied additional in-memory Lean examples for those quantities and verified them successfully.

The current values therefore agree, but the committed harness does not mechanically bind every JSON numerical field to a corresponding Lean theorem.

---

# 3. Complete 88-mutant audit

## 3.1 Execution results

I inspected every mutant branch in both implementations and independently recorded the first failed verification check for every ID.

| Family | IDs | Python killed | C killed |
|---|---|---:|---:|
| Ridge and variational | 1–22 | 22/22 | 22/22 |
| Faddeev–LeVerrier | 23–46 | 24/24 | 24/24 |
| Leverage and quadrature | 47–68 | 22/22 | 22/22 |
| Schmitt–Cayley | 69–88 | 20/20 | 20/20 |
| **Total** | **1–88** | **88/88** | **88/88** |

The nominal and restored controls passed in both languages.

The C instrumentation recorded the actual failure location inside each family, independently of the aggregate `mutants_killed` field.

No inspected mutant simply returned a hard-coded verification failure.

## 3.2 Per-ID classification

The following tables account for all 88 IDs. Line references use `P` for the Python verifier and `C` for the C source.

- **G** — Genuine computation or guard mutation.
- **F** — Fails the requested mutation standard.
- **Q** — Questionable mutation requiring a more precise single-site interpretation.

### Family 1 — IDs 1–22

| ID | Mutation | P line | C line | Class |
|---:|---|---:|---:|:---:|
| 1 | Multiply by \(a\) instead of dividing | 299 | 903 | G |
| 2 | Negative reciprocal numerator | 301 | 905 | G |
| 3 | Subtract ridge shift | 313 | 916 | G |
| 4 | Omit resolvent scale | 321 | 924 | G |
| 5 | Negative resolvent scale | 323 | 925 | G |
| 6 | \(1-\gamma\to1+\gamma\) | 329 | 928 | G |
| 7 | Add inverse correction | 337 | 934 | G |
| 8 | Subtract signal-retention term | 339–342 | 940 | G |
| 9 | Omit normal-equation gamma | 350 | 945 | G |
| 10 | Reverse multiplication order | 352 | 944 | G |
| 11 | Omit loss lambda | 359 | 881 | G |
| 12 | Subtract second loss term | 362 | 885 | G |
| 13 | Omit loss-target gamma | 360 | 882 | G |
| 14 | Ceiling denominator 4 to 8 | 386 | 965 | G |
| 15 | Remove distortion square | 384 | 977 | G |
| 16 | Remove lambda from mode denominator | 378 | 972 | G |
| 17 | Reverse mode residual sign | 380 | 975 | G |
| 18 | Reverse primal shift sign | 409 | 1001 | G |
| 19 | Rescale completed intertwiner RHS | 417 | 1011 | Q |
| 20 | Double one intertwiner operand | 419 | 1009 | G |
| 21 | Remove constant from dreaming scale | 427 | 1019 | G |
| 22 | Double one dreaming operand | 429 | 1016 | G |

ID 19 modifies a completed matrix result. It is a plausible erroneous extra factor, although its implementation is weaker than an operator mutation within the original expression. The user's explicit scalar-overwrite prohibition does not directly classify matrices.

### Family 2 — IDs 23–46

| ID | Mutation | P line | C line | Class |
|---:|---|---:|---:|:---:|
| 23 | Negate completed \(e_1\) | 208 | 698 | **F** |
| 24 | Increment completed \(e_2\) | 215 | 704 | **F** |
| 25 | Negate completed \(e_3\) | 218 | 706 | **F** |
| 26 | Reverse \(B_1\) subtraction | 223 | 710 | G |
| 27 | Reverse \(B_2\) subtraction | 226 | 713 | G |
| 28 | Omit cubic determinant term | 230 | 718 | G |
| 29 | Omit quadratic adjugate term | 233 | 723 | G |
| 30 | Increment completed \(e_1\) | 242 | 735 | **F** |
| 31 | Negate completed \(e_2\) | 248 | 742 | **F** |
| 32 | Decrement completed \(e_3\) | 251 | 748 | **F** |
| 33 | Negate completed \(e_4\) | 254 | 750 | **F** |
| 34 | Reverse \(B_1\) subtraction | 259 | 754 | G |
| 35 | Reverse \(B_2\) subtraction | 262 | 757 | G |
| 36 | Reverse \(B_3\) subtraction | 265 | 760 | G |
| 37 | Exchange completed \(B_2,B_3\) | 267 | 761–765 | Q |
| 38 | Omit quartic determinant term | 274 | 772 | G |
| 39 | Reverse linear determinant sign | 276 | 774 | G |
| 40 | Omit cubic adjugate term | 283 | 784 | G |
| 41 | Replace cubic power with quadratic | 287 | 786 | G |
| 42 | Reverse \(d=3\) filter subtraction | 492 | 1084 | G |
| 43 | Reverse Cayley–Hamilton RHS sign | 535 | 1141 | G |
| 44 | Effective-dimension coefficient 4 to 3 | 566 | 1174 | G |
| 45 | Reverse \(d=4\) gamma subtraction | 579 | 1180 | G |
| 46 | Effective-dimension coefficient 2 to 1 | 499 | 1099 | G |

### Decisive mutation defect

The following Python implementation is representative:

```python
e1 = mat_trace(s)
if mutant_id == 23:
    e1 = -e1
```

Its C counterpart is:

```c
Rat e1 = mat_trace(s);
if (mid == 23) e1 = r_neg(e1);
```

Both compute the correct scalar first and negate it afterward.

IDs **23, 24, 25, 30, 31, 32 and 33** all have this structure. They are detected by valid downstream checks, but they violate the explicit prohibition against post-hoc scalar corruption.

A genuine replacement would change a particular trace summand, principal-minor sign, Laplace-expansion coefficient, or selected matrix index inside the coefficient computation.

ID 37 is a single conceptual permutation, although it exchanges two already-computed matrix outputs. Its inclusion depends on how strictly a single-site index mutation is defined.

### Family 3 — IDs 47–68

| ID | Mutation | P line | C line | Class |
|---:|---|---:|---:|:---:|
| 47 | Negative shifted matrix in comparison | 678 | 1292 | G |
| 48 | Subtract second square term | 682 | 1314 | G |
| 49 | Omit node-zero weight | 633 | 1233 | G |
| 50 | Omit node-one lambda | 635 | 1235 | G |
| 51 | Add lambda and weight | 637 | 1237 | G |
| 52 | Add weight and quadratic form | 639 | 1239 | G |
| 53 | Reverse upper-bound guard | 652 | 1271 | G |
| 54 | Use inverse trace alone | 659 | 1283 | G |
| 55 | Omit lambda from second trace | 661 | 1287 | G |
| 56 | Reverse leverage comparison | 668 | 1294 | G |
| 57 | Replace lambda difference by one | 679 | 1311 | G |
| 58 | Reverse resistance comparison | 686 | 1317 | G |
| 59 | Omit grounding weight | 698 | 1328 | G |
| 60 | Replace squared norm by bilinear form | 697 | 1327 | G |
| 61 | Reverse off-diagonal sign | 713 | 1346 | G |
| 62 | Reverse diagonal correction sign | 711 | 1343 | G |
| 63 | Grounding coefficient 2 to 1 | 722 | 1368 | G |
| 64 | Remove leverage square | 734 | 1386 | G |
| 65 | Replace Foster normalization | 728 | 1374 | G |
| 66 | Remove pair-gap square | 745 | 1398 | G |
| 67 | Maximum becomes minimum | 750 | 1406–1409 | G |
| 68 | Add isotropic correction | 763 | 1436–1438 | G |

IDs 53, 56 and 58 mutate verification predicates. I accept them under the requested allowance for guard mutations. They test the guard logic itself and provide weaker evidence about solver robustness.

An important positive result is ID 50. Removing \(\lambda\) has no numerical effect at \(\lambda=1\). The second witness at \(\lambda=3\) genuinely kills it in both languages.

### Family 4 — IDs 69–88

| ID | Mutation | P line | C line | Class |
|---:|---|---:|---:|:---:|
| 69 | Reverse Hamilton \(z\)-component cross term | 807 | 1505 | G |
| 70 | Reverse denominator sign | 822 | 1526 | G |
| 71 | Reverse scalar numerator sign | 826 | 1532 | G |
| 72 | Remove vector factor two | 829 | 1533 | G |
| 73 | Exchange gate thresholds | 850 | 1562 | Q |
| 74 | Change active equality boundary | 853 | 1564 | G |
| 75 | Use high threshold when active | 855 | 1565 | G |
| 76 | Require strict high-threshold crossing | 859 | 1568 | G |
| 77 | Use low threshold when inactive | 861 | 1569 | G |
| 78 | Require strict single-gate crossing | 867 | 1575 | G |
| 79 | Subtract quaternion \(x^2\) | 813 | 1514 | G |
| 80 | Reverse skew-matrix entry sign | 837 | 1547 | G |
| 81 | Apply Cayley update while locked | 932–934 | 1606–1608 | G |
| 82 | Invert initial gate state | 912 | 1584 | **F** |
| 83 | Suppress single-gate state update | 946 | 1683 | G |
| 84 | Count every sample as a flip | 919 | 1589 | G |
| 85 | Replace slew difference with sum | 967 | 1690 | G |
| 86 | Advance angular-vector index | 925 | 1594 | G |
| 87 | Add threshold endpoints | 984 | 1708 | G |
| 88 | Replace positive Cayley factor | 844 | 1556 | G |

ID 82 changes the specified initial condition.

Python:

```python
active = (not init_active) if mid == 82 else init_active
```

C:

```c
bool active = (mid == 82) ? true : false;
```

The clean trajectory then starts active and immediately records a transition. This is an initial-witness perturbation under the user's criterion.

ID 73 swaps local threshold inputs. It can reasonably be interpreted as a threshold-routing mutation, but it also changes both threshold roles at once. I would replace it with a more clearly localized guard-expression mutation.

ID 84 is an unconditional counter increment caused by removing the transition guard. It is a genuine guard deletion, albeit a weak one.

## 3.3 Semantic parity

I found no numerical mutation mismatch under the supplied witnesses.

All 88 IDs have equivalent effects across the Python and C runs, and the independently traced failed checks correspond.

One qualification applies to ID 82. Python negates a supplied initial state, whereas C uses a hard-coded true initial state. These agree because every supplied initial state is false. They are not equivalent general-purpose functions if other initial states are subsequently supported.

**Conclusion:** The kill count is genuine. The advertised characterization of every mutant as a qualifying single-site computation mutation fails.

---

# 4. Strict ISO C11 safety and benchmark validity

## 4.1 Integer and rational safety

The implementation passed the requested strict compiler diagnostics.

I found no `__int128`, GNU arithmetic extension, dynamic allocation, or floating-point operation in the exact certification path.

### Arithmetic bounds

The multiplication accumulator at lines 167–196 is correctly sized for ordinary 32-bit limbs.

Let \(B=2^{32}\). The maximal accumulated product is

\[
(B-1)^2+(B-1)+(B-1)=B^2-1,
\]

which fits exactly in `uint64_t`.

Other checked properties include:

- Safe conversion of `INT64_MIN` at lines 58–70.
- Addition carry overflow detection at lines 110–121.
- High-limb multiplication overflow detection at lines 185–189.
- Shift overflow detection at lines 214–224.
- Zero-divisor checking at lines 235–238.
- Rational denominator normalization at lines 312–341.

I also performed 1,260 independent rational operation and comparison checks, including signed integer endpoint cases. All matched Python's `Fraction`.

The maximum magnitude observed at the bigint normalization routine during the full certificate and mutant sweep was **219 bits**. The witnesses fit comfortably inside the configured capacity.

### Buffer management

The decimal formatter's bounds are sufficient:

- A 512-bit magnitude needs at most 155 decimal digits.
- The 200-byte intermediate buffers accommodate the sign and terminator.
- The 420-byte rational buffer accommodates numerator, denominator, separator and terminator.
- The base-\(10^9\) chunk count needs at most 18 entries, below the allocated 64.

The `snprintf` return values are checked. Output-stream failures are checked through `ferror`, `fflush`, and `fclose`.

### Portability qualifications

The matrix and vector utilities trust their caller's dimensions.

Examples include `mat_zero` at lines 438–448 and `mat_mul` at lines 498–510. They contain no general dimension or capacity enforcement.

Every examined internal call has compatible dimensions within `MAXN=6`. I found no reachable out-of-bounds access in the current workloads.

The implementation also assumes availability of exact-width 32- and 64-bit integer types and sufficiently large ordinary `int` counters. Those are reasonable assumptions for the CI target, but they limit portability across all theoretically conforming C11 implementations.

**Safety conclusion:** No undefined behavior was demonstrated in the supplied execution paths. Sanitizer success and source inspection cannot constitute a universal proof of absence of undefined behavior.

## 4.2 Floating-point benchmark

### Matrix benchmark

`caelis_sleep_resolvent_cert.c:1884–1989,2117–2211`

The benchmark performs genuine Faddeev–LeVerrier and pivoted Gauss–Jordan computations.

The implementation includes:

- A deterministic pool of 1,024 runtime-generated matrices.
- SPD construction using \(A^\top A+0.5I\).
- Varying weights, lambda and gamma.
- Validation of every output entry.
- Finite-value guards.
- A maximum absolute error tolerance of \(10^{-11}\).
- Consumption of all 16 output entries.
- Indirect dispatch and volatile output sinks.

I inspected optimized assembly and confirmed that the timed loops and indirect kernel calls remain present.

### Schmitt–Cayley benchmark

`caelis_sleep_resolvent_cert.c:2010–2095,2213–2293`

The quaternion benchmark uses an independent matrix Cayley implementation as a reference across all 1,024 starting offsets. It checks orthogonality, final quaternion agreement, squared norm, and repeated switching.

The reference and timed kernels share the same gate rule, which limits the independence of the gate validation. The matrix and quaternion update formulas themselves are independently implemented.

### Independently observed results

| Metric | Optimized result |
|---|---:|
| Complete certificate + mutant sweep | 2.81 certificates/s |
| Faddeev–LeVerrier | 16.14 Mops/s |
| Gauss–Jordan | 16.33 Mops/s |
| Speed ratio | 0.99× |
| Maximum matrix discrepancy | \(1.221\times10^{-15}\) |
| Schmitt–Cayley trajectories | 4.14 Mtraj/s |
| Maximum quaternion discrepancy | \(2.331\times10^{-15}\) |
| Maximum orthogonality discrepancy | \(6.661\times10^{-16}\) |
| Maximum squared-norm discrepancy | \(3.775\times10^{-15}\) |

The accuracy checks passed by wide margins.

**There was no observed Faddeev speed advantage on this run.** The README appropriately avoids guaranteeing one.

Further benchmark limitations include the non-monotonic `TIME_UTC` clock, one timing order, no confidence intervals, and a deliberately well-conditioned SPD pool. These are acceptable for the stated single-host reference benchmark.

---

# 5. Harness, CI, documentation and hygiene

## 5.1 `check.sh`

### Correctly implemented checks

| Feature | Lines | Result |
|---|---|---|
| Strict shell error handling | 1–7 | Pass |
| File and source hygiene | 19–111 | Pass for present files |
| Three isolated Python runs | 118–122 | Pass |
| Exact aggregate mutant count | 123–133 | Pass |
| Strict optimized C compilation | 135–140 | Pass |
| Byte-identical C certificate | 138–139 | Pass |
| ASan/UBSan build and comparison | 142–146 | Pass with execution qualification |
| Temporary Lean source copy | 148–153 | Correct construction |
| Explicit theorem count | 210–222 | Pass for current source |
| Exact axiom inventory comparison | 217–227 | Pass for explicit declarations |
| Fresh kernel replay | 229 | Correct invocation |

### Finding H1 — Lean comment scanner can hide declarations

The two scanner implementations at lines 27–76 and 159–208 are identical. They handle nested block comments and ordinary strings.

However, block comments are deleted without preserving token separation.

I independently tested this valid Lean declaration:

```lean
theorem/- doc -/extraHidden : 1 + 1 = 2 := rfl
```

Lean accepted it and reported the theorem as axiom-free.

The harness scanner produced:

```lean
theoremextraHidden : 1 + 1 = 2 := rfl
```

The inventory regex at lines 212–216 cannot recognize that declaration.

Consequently, the exact 215-theorem assertion can succeed while a further explicitly declared public theorem goes unexamined.

The regex also does not generally handle arbitrary Lean identifiers, Unicode theorem names, escaped identifiers, or every declaration syntax.

I found no concealed explicit theorem using this mechanism in the current snapshot. The defect is in the claimed robustness of the audit mechanism.

**Recommended correction:** Enumerate declarations from Lean's elaborated environment, distinguish intentionally generated declarations through an explicit coverage policy, and compare the resulting inventory against `VerifyAxioms.lean`. Retain the text scanner as a preliminary hygiene check.

### Finding H2 — Aggregate mutation counts do not establish mutation quality

The shell harness checks 88 total and 88 killed, and the executable implementations genuinely iterate the IDs.

It does not check:

- Whether each mutation is localized within the original computation.
- Whether any mutation alters an input witness.
- Whether scalar corruption is substituted for an operator mutation.
- Whether the expected check kills each specific ID.

The current seven scalar modifications and ID 82 demonstrate why the aggregate result is insufficient.

### Further harness limitations

- The sanitizer stage does not invoke `--bench`. I independently exercised the sanitized benchmark.
- The Python AST check forbids float literals but does not generally reject all possible routes to floating-point arithmetic.
- Workflow existence is optional in the source hygiene stage.
- No automated comparison binds every numerical JSON field to Lean witness statements.

## 5.2 GitHub Actions workflow

`.github/workflows/verify-caelis-sleep-resolvent.yml`

The workflow has appropriate baseline controls:

- Path-filtered push and pull-request triggers.
- Manual dispatch.
- `contents: read` permissions.
- Disabled persisted checkout credentials.
- Commit-pinned checkout and cache actions.
- Ubuntu 24.04.
- A 25-minute timeout.
- SHA-256 verification before extraction on cache misses.
- Lean version and `leanchecker` executable checks.
- Invocation of the complete five-stage harness.

The pinned official Linux archive digest is correct:

```text
2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb
```

I independently matched it against the [official Lean 4.36.0 release assets](https://github.com/leanprover/lean4/releases/expanded_assets/v4.36.0).

The pinned [checkout action](https://raw.githubusercontent.com/actions/checkout/11d5960a326750d5838078e36cf38b85af677262/action.yml) and [cache action](https://github.com/actions/cache/commit/0057852bfaa89a56745cba8c7296529d2fc39830) resolve to the expected upstream projects.

### Cache integrity qualification

Lines 39–40 skip archive verification when the extracted toolchain is restored from cache.

The cache-hit path checks the reported Lean version and existence of `leanchecker`, but does not re-establish the complete toolchain's cryptographic integrity.

This is a material distinction for a formal-verification trust chain. Caching the original archive and verifying its full digest on every run would provide stronger reproducibility.

I cannot attest to an actual hosted workflow execution from this snapshot.

## 5.3 README and prior-art attribution

### Mathematical presentation

The README correctly distinguishes the three PSD-resolvent families from the companion quaternion family.

The principal hypotheses are generally stated correctly, including:

- Positive ridge and reciprocal parameters.
- Nonnegative covariance weights.
- Positive denominators for rational interpretation.
- Nonzero active nodes for strict monotonicity.
- Positive sampling probabilities.
- Exceptional zero-leverage cases.
- Nonzero Cayley parameter.
- Strictly separated Schmitt thresholds.

The principal documentation defects are the unrestricted mutant-quality claim and ambiguity concerning the inventory counted by the empty-axiom statement.

Additional improvements would be to state explicitly that the rank result needs a supplied factorization, define the covariance metric, and distinguish the operation-count argument from formalized complexity.

### Prior art

I verified the two requested recent references against their full mathematical texts.

| Reference | Finding |
|---|---|
| [Elmeligy, Pashine & Schwarz, arXiv:2611.22070](https://arxiv.org/html/2611.22070v1) | Equation 7 contains the physical bond-Laplacian sensitivity law. Equation 9 establishes the conserved dominance sum through projector rank. Attribution is accurate. |
| [Stojnic, arXiv:2612.07754](https://arxiv.org/html/2612.07754v1) | Equation 1 contains the dreaming-Hopfield inverse with shift \(t/n\) and prefactor \(1+t\). Attribution is accurate. |
| [Fachechi, Agliari & Barra, arXiv:1810.12217](https://arxiv.org/abs/1810.12217) | Supports the earlier dreaming-network interpolation and sleep-related learning motivation. |
| [El Alaoui & Mahoney, NeurIPS 2015](https://proceedings.neurips.cc/paper/2015/hash/f3f27a324736617f20abbf2ffd806f6d-Abstract.html) | Supports the ridge-leverage and effective-dimension attribution. |
| [Pimentel et al., Nature 2016](https://pubmed.ncbi.nlm.nih.gov/27487216/) | Supports the biological sleep-switch motivation. |
| [Raccuglia et al., Current Biology 2019](https://pubmed.ncbi.nlm.nih.gov/31630955/) | Supports the R5 slow-wave synchronization motivation. |

The biological references support motivation. They do not independently establish the study's quaternion controller, and the README appropriately presents it as a mathematical companion construction.

The study's broader novelty claims were not established by these attribution checks.

### Hygiene

I inspected every file, including `.gitignore` and the manifest.

- No user-specific home paths in the snapshot.
- No apparent credentials or private keys.
- No committed `.lake` build products.
- No Python bytecode artifacts.
- No symlinks.
- No unexpected binary files.
- No obvious stray internal tags in the README.
- No external Lean package dependencies.

The temporary lock path in `check.sh` is an intentional generic Unix runtime path.

---

# 6. Required remediation

I recommend the following order.

1. **Replace the disqualified mutation implementations.** Change individual coefficient-producing arithmetic operations for IDs 23–25 and 30–33, and replace ID 82 with an internal state-transition mutation that preserves the supplied initial condition.
2. **Resolve the C precision requirement.** Either implement dynamically extensible exact integers and rationals or explicitly adopt bounded 512-bit arithmetic as the accepted specification.
3. **Define and enforce the Lean coverage boundary.** If coverage means explicitly authored mathematical theorems, state that precisely. If it means all non-private theorem-valued declarations, include generated declarations and address their axiom dependencies.
4. **Replace regex-based theorem discovery with Lean environment enumeration.** At minimum, preserve whitespace when removing block comments.
5. **Commit the additional witness checks.** Bind every numerical certificate field to a checked Lean equality or a documented decoding relation.
6. **Strengthen CI reproducibility.** Revalidate toolchain integrity on cache hits and exercise the benchmark under sanitizers.

The mathematical development and numerical certificate are strong enough to retain. The failures concern specific assurance claims and verification mechanisms.

---

VERDICT: FAIL

BLOCKERS:

1. `python/verify_caelis_sleep_resolvent.py:206–218,240–254` and `src/caelis_sleep_resolvent_cert.c:697–706,734–750` — Mutants 23–25 and 30–33 corrupt already-computed scalar coefficients, violating the requested mutation standard.
2. `python/verify_caelis_sleep_resolvent.py:912` and `src/caelis_sleep_resolvent_cert.c:1584` — Mutant 82 changes the initial witness state.
3. `src/caelis_sleep_resolvent_cert.c:20–30,167–189,360–390` — Fixed 512-bit arithmetic fails the requested arbitrary-precision requirement. Intermediate overflow was independently reproduced.
4. `lean/CaelisSleepResolvent.lean:1074–1079,3420–3424`, `lean/VerifyAxioms.lean:2–216`, and `check.sh:210–227` — Literal public theorem coverage omits generated declarations, including six depending on `propext`.
5. `check.sh:51–68,183–200,212–216` — Comment removal merges Lean tokens and can conceal valid public theorem declarations from the coverage assertion.
6. `README.md:7,40–41` — The unrestricted single-site mutation and complete empty-axiom coverage claims exceed what the audited implementation establishes.