# Independent read-only audit report

**Final verdict: FAIL**

The committed mathematical witnesses, Lean proofs, canonical certificate, and published default empirical results survived independent verification. However, I reproduced a numerical correctness defect in the Stage-1 evaluator and identified gaps in verification coverage and mathematical documentation.

| Severity | Count |
|---|---:|
| CRITICAL | 0 |
| MAJOR | 1 |
| MINOR | 4 |
| NIT | 2 |

No tracked files were modified. Final Git status remained clean.

## 1. Release snapshot

| Property | Verified result |
|---|---|
| Commit | `696875d259b7e6f2a10593b667ef98e5e96a48be` |
| Parent / `origin/main` | `5483bcc55d7a7264bc3e923153d75f2ccd187078` |
| Tracked study files | 14/14 |
| Changes relative to `origin/main` | 14 additions, zero modifications or deletions |
| Total lines inspected | 5,476 |
| Working tree | Clean |
| `git diff --check` | Clean |
| Certificate size | 3,435 bytes |

Verified certificate SHA-256:

```text
c5b19feb421b277e2249cdf7ee29e2e060d0f9f74ffd967da748b8633b599370
```

All 14 requested files were inspected, including the manifest, toolchain, build configuration, ignore rules, and complete axiom driver.

---

# 2. Findings by severity

## CRITICAL

**None identified.**

I found no false Lean theorem, hidden axiom dependency, signed overflow on the committed witness inputs, fabricated certificate field, or discrepancy in the published default numerical results.

## MAJOR

### M1. Premature floating-point symmetrisation can silently invalidate the commuting-gap diagnostic

**References:** `python/stage1_cpu_probes.py:403–432`, `:452–471`, `STUDY.md:109`

The SPD evaluator symmetrises before normalising:

```python
A_sym = 0.5 * A_f + 0.5 * A_f.T
scale = float(np.max(np.abs(A_sym)))
A_norm = A_sym / scale
```

For subnormal floating-point inputs, multiplying by `0.5` can destroy representable information before the scale is extracted.

I reproduced the defect with

\[
t=2^{-1074},\qquad
A_1=t\begin{pmatrix}3&1\\1&3\end{pmatrix},
\qquad
A_2=\begin{pmatrix}2&0\\0&1\end{pmatrix}.
\]

Both inputs are positive definite, both have condition number 2, and they do not commute.

Independent positive scalar rescaling preserves all three gap diagnostics. Nevertheless, the implementation returned:

| Diagnostic | Unscaled \(A_1\) | Scaled \(tA_1\) |
|---|---:|---:|
| Raw uncoupled gap | 0.117783 | 0.405465 |
| Coupled gap | 0.320801 | 0.405465 |
| \(\Gamma-M\) | 0.00480385136 | **0.0** |

The same defect allowed the indefinite matrix

\[
t\begin{pmatrix}3&5\\5&7\end{pmatrix}
\]

to pass positive-definiteness validation and produce numerical results. Its unscaled determinant is \(-4\).

This violates the evaluator's input-validation and numerical-accuracy claims even for well-conditioned valid inputs.

**Remediation**

1. Extract the maximum absolute entry from the original finite input.
2. Divide by that scale before symmetrising.
3. Perform the SPD and conditioning checks on the normalised symmetric matrix.
4. Add regression tests for subnormal SPD matrices, indefinite matrices, and independent positive rescaling invariance.

The published default samples are unaffected because their eigenvalue draws remain far above the subnormal range.

---

## MINOR

### m1. The projector checks are disconnected from the parametric blowup construction

**References:** `python/verify_hollow_mixed_disc.py:543–559,569–587`, `src/hollow_mixed_disc_cert.c:681–707,709–734`

Both exact verifiers check the supplied projectors, then construct the scaled blowup matrices independently through manually expanded entries.

I replaced \(R_4\), in memory, with the nonsymmetric matrix

\[
R'_4=\begin{pmatrix}3&3\\1&1\end{pmatrix}.
\]

It satisfies the currently tested identities:

\[
(R'_4)^2=4R'_4,\quad
\det R'_4=0,\quad
(R'_4-P_4)^2=4I.
\]

It is not an orthogonal projector after division by four.

Both mutated verifiers still produced the original byte-identical certificate. Python `--verify` returned zero.

The committed projector itself is correct. The problem concerns the strength of the verification chain.

**Remediation:** Check symmetry explicitly and construct both scaled matrices from the validated projectors using

\[
A_{1,s}=(d-1)P_4+4I,\qquad
A_{2,s}=(d-1)R_4+4I.
\]

Retain the expanded coordinates as independent cross-checks. Add this surviving mutation to the regression suite.

Lean already uses the structurally connected construction at `lean/HollowMixedDisc/Basic.lean:1538–1547`.

### m2. The witness sections reuse unscaled block notation for scaled matrices

**References:** `STUDY.md:19–22,34,45`

The study initially defines \(A,B,D\) as blocks of the normalised involution \(M\), for which

\[
A^2+BB^\top=I.
\]

The icosahedral and FWHT witness sections subsequently state equations with right-hand sides \(5I_3\) and \(4I_4\), respectively, without explicitly redefining those blocks.

Those equations hold for blocks of \(C_{\rm ico}=\sqrt5M\) and \(K_8=2M\).

**Remediation:** Introduce distinct scaled block notation, or explicitly redefine the blocks locally before stating each scaled identity.

### m3. The advertised computation budget omits formation of the dense coherence matrix

**References:** `python/stage1_cpu_probes.py:8–14,179–190,280,291–316`, `STUDY.md:79`

The greedy partition sweep genuinely costs \(O(n^2)\) once \(M\) is available. Its selection uses two Gram eigendecompositions, matching the random baseline's count.

However, forming

\[
M=2UU^\top-I
\]

costs \(O(n^2r)\) with dense multiplication. The random baseline does not intrinsically require this matrix.

The experiment also performs eight additional block eigendecompositions per frame to audit spectral reflection. These are shared diagnostic costs.

**Remediation:** Describe the comparison as matched by the number of candidate Gram eigendecompositions. Separately report coherence-matrix construction, partitioning, selection, and diagnostic costs. Avoid claiming complete computational equivalence without timings or an explicit preprocessing assumption.

### m4. The documented exact mutation-diagnostic matching is stronger than the implementation

**References:** `python/run_mutation_suite.py:43–51,104–111`, `python/verify_hollow_mixed_disc.py:788–797`, `STUDY.md:11,134`

The source harness checks a fixed exception prefix and an invariant-specific substring of the final nonempty line:

```python
final_line.startswith("ValueError: Verification failed:")
and expected_diag in final_line
```

This correctly rejects arbitrary nonzero exits and unrelated traceback text. Nevertheless, it permits additional or altered diagnostic text containing the expected substring.

The inline suite also uses substring matching.

**Remediation:** Either document the mechanism accurately as final-line invariant-specific substring matching or use anchored full matches with explicit patterns for coordinates and paths.

All 36 current mutants genuinely triggered their intended diagnostics.

---

## NIT

### n1. README should state the factorial normalisation of identity polarisation

**References:** `README.md:3`, `STUDY.md:51–56`

Under the coefficient convention used throughout the certificate,

\[
D_n(\underbrace{I,\ldots,I}_{n-p},
\underbrace{S,\ldots,S}_{p})
=(n-p)!\,p!\,e_p(S).
\]

The README's abbreviated description can suggest direct equality with \(e_p(S)\). The detailed study gives the correct dimension-three factors.

**Remediation:** Add the general factorial factor to the README.

### n2. Clarify the precise Lean eigenvector-transport statement

**References:** `lean/HollowMixedDisc/Basic.lean:529–532`, `STUDY.md:25,117`, `README.md:9`

The Lean theorem proves a ring-valued right-eigenrelation under `BlockRing.Tight`. It does not formalise real vector norms, scalar eigenvalues, or nonvanishing of the transported element.

The mathematical explanation on line 25 correctly supplies the additional real argument. The coverage table could distinguish these two layers more explicitly.

**Remediation:** State that Lean verifies the algebraic transport identity, with the real nonzero-transport implication supplied by the external norm calculation.

---

# 3. Verification summary by axis

## Axis 1 — Lean mathematical soundness and anti-vacuity

**Result: PASS, with documentation clarification n2.**

### Executed checks

| Check | Result |
|---|---|
| Lean version | 4.36.0 |
| Direct source elaboration | PASS |
| Public theorem declarations | 152 |
| Private theorem declarations | 2 |
| Unique `#print axioms` targets | 152 |
| Missing public theorems | 0 |
| Duplicate targets | 0 |
| Extra targets | 0 |
| Public theorem axiom dependencies | All empty |
| Private theorem axiom dependencies | Both empty |
| `leanchecker --fresh HollowMixedDisc.Basic` | RC 0 |
| Forbidden proof tokens | 0 |
| Trailing whitespace | 0 |

The only direct imports in `Basic.lean:1–4` are:

```lean
Init.Data.Int.Basic
Init.NotationExtra
Init.RCases
```

I also independently matched the existing compiled module and source against Lake's recorded hashes, and reran the complete public axiom queries directly against freshly elaborated source through standard input.

### Mathematical inspection

| Lean references | Verified substance |
|---|---|
| `Basic.lean:15–41,230–269` | Ring assumptions and concrete integer-ring implementation |
| `:284–446` | Polynomial normalisation and soundness proof |
| `:452–532` | Tightness-dependent block identities, intertwining and transport |
| `:664–750` | Quadratic extensions and quartic tower |
| `:945–949,1034–1038` | Correct even/odd characteristic-polynomial reflection signs |
| `:1042–1084` | Paired determinant identity and complementary cubic invariants |
| `:1232–1245` | Congruence covariance, including singular transformations |
| `:1301–1345` | Permanent, polarisation and algebraic variance identities |
| `:1379–1440` | Icosahedral frame and representative complementary pair |
| `:1492–1520` | FWHT representative calculations and Pythagorean blocks |
| `:1568–1619` | Parametric mixed discriminant and cleared positive-integer blowup inequality |
| `:1626–1689` | Householder witnesses, minors, hierarchy and congruence |

I found no contradictory premise, vacuous universal theorem, opaque proof bypass, or misuse of `decide +kernel`.

The universal blowup inequality is conditional on the external analytic identification of the Bethe functional, as documented.

## Axis 2 — Strict ISO C11 and dynamic JSON

**Result: PASS for the committed arithmetic and output, with verification gap m1.**

The source compiled cleanly under the requested strict flags and the additional `-Wvla` check.

No `__int128`, variable-length arrays, GNU statement expressions, or floating-point verification arithmetic were found.

### Signed-overflow audit

The relevant conservative bounds are:

| Arithmetic family | Bound or safety argument |
|---|---|
| Absolute value and fraction normalisation, `:45–83` | Explicit `INT64_MIN` rejection and nonzero denominator |
| Fraction arithmetic, `:85–116` | Actual operands bounded by \(10^9\) in magnitude, conservative addition/subtraction bound \(2\times10^{18}\) |
| Quartic multiplication, `:177–191` | Small fixed coefficients and bounded three-step reduction |
| Icosahedral and FWHT arithmetic, `:352–468,540–678` | Small bounded matrix entries and dimensions |
| Rational brackets, `:497–525` | Largest raw square \(223606798^2=50000000111812804\) |
| Paired determinant, `:527–537` | Conservative determinant bound \(24\cdot13^4=685464\) |
| Blowup sweep, `:709–790` | \(k\le16,\ d\le1024\), including transformed quadratic-ring products safely below \(2\times10^9\) |
| Householder arithmetic, `:794–903` | Conservative transformed inclusion–exclusion bound \(42\cdot270^3=826686000\) |
| CLI, `:1074–1104` | Checked `strtol`, range validation before narrowing and safe bounded iteration |

All are below `INT64_MAX`.

The fraction helpers are safe for their committed call sites. They are not general-purpose overflow-checked rational arithmetic routines for arbitrary future inputs.

### Dynamic output integrity

I traced every mathematical JSON field to its corresponding computed quantity.

- Conference, FWHT and Pythagorean scales come from matrix squares.
- Counts come from exhaustive enumeration.
- Residuals come from ring computations.
- Conditioning values come from checked eigenvectors or verified zero blocks.
- Pooled determinant comes from the computed matrix sum.
- Both congruence factors come from squared determinants.
- Headline quantities come from the \(k=8\) sweep iteration.
- Bracket endpoints are verified integer witness inputs.
- \(2e^M=1/k\) uses the documented analytic identification.

No hardcoded mathematical result was found in the JSON emitter.

### Runtime results

| Execution | Result |
|---|---|
| Optimised C11, 2,000 iterations | PASS |
| Canonical certificate byte comparison | PASS |
| Invalid, overflowing and malformed benchmark arguments | Correctly rejected |
| ASan + UBSan, leak detection disabled | PASS, empty stderr |
| Default LeakSanitizer execution | Environment blocked |

The original sanitizer run produced correct certificate bytes but exited unsuccessfully because LeakSanitizer could not inspect threads under sandbox tracing. The outside-sandbox approval request was rejected with `approval request failed`. I subsequently verified address and undefined-behaviour sanitisation with leak detection disabled.

I therefore cannot independently certify the complete default sanitizer invocation in this environment.

## Axis 3 — Exact Python and mutation integrity

**Result: PASS for all specified mutants, with findings m1 and m4.**

| Check | Result |
|---|---|
| Bare assertions across all three Python files | 0 |
| Float literals in exact verifier | 0 |
| Float literals in source mutation harness | 0 |
| Exact proof-path division | Fraction arithmetic |
| Isolated Python execution | Byte-identical |
| Optimised isolated Python execution | Byte-identical |
| Warnings-as-errors execution | Byte-identical |
| Canonical `--verify` | PASS |
| Additional trailing space | Rejected |
| Missing final newline | Rejected |
| CRLF conversion | Rejected |
| Conflicting CLI modes | Rejected |
| Inline mutants | 16/16 killed |
| Source mutants | 20/20 killed |
| Negative control | Correctly rejected |

The source mutations were executed through anonymous in-memory descriptors to preserve the read-only constraint. Every mutant produced its expected final-line exception diagnostic.

The 16 inline faults are injected into live production verification functions. The 20 source mutations each have exactly one matched replacement region.

The additional projector mutation described in m1 demonstrates a coverage limitation beyond the supplied 36 tests.

## Axis 4 — Stage-1 CPU probes

**Result: FAIL due to M1. Published default experiments reproduced.**

I ran both complete probes using NumPy 2.5.5 and independently reconstructed the FWHT greedy selection and the 100-seed correlation experiment.

### Probe 1

| Regime | Published lift | Reproduced lift | Greedy nonsingular |
|---|---:|---:|---:|
| GHA \(r=3\) | 61.93% | 61.93% | 100% |
| GHA \(r=4\) | 116.07% | 116.07% | 100% |
| GHA \(r=8\) | 223.04% | 223.04% | 100% |
| GHA \(r=16\) | 272.71% | 272.71% | 100% |
| FWHT \(r=4\) | 288.71% | 288.71% | 100% |
| FWHT \(r=8\) | 278.56% | 278.56% | 25% |
| FWHT \(r=16\) | 157.48% | 157.48% | 2% |

An independent implementation using Python integer coherence costs and fraction-free Bareiss elimination reproduced:

| FWHT rank | Contiguous | Random best-of-two | Greedy | Greedy zero principal blocks |
|---|---:|---:|---:|---:|
| 4 | 27/100 | 81/100 | 100/100 | 100 |
| 8 | 1/100 | 50/100 | 25/100 | 25 |
| 16 | 0/100 | 30/100 | 2/100 | 2 |

There were zero mismatches in the independently reconstructed greedy partitions.

The integer overflow guard at `stage1_cpu_probes.py:202–207` correctly bounds squared accumulation. The partition tie rule at `:219–224` is deterministic. The separate floating-point half-selection tolerance at `:243–245` is accurately documented.

The reported bimodal behaviour is genuine.

### Residual bounds

| Quantity | Reproduced maximum | Published upper bound |
|---|---:|---:|
| Frame and involution | \(1.9968471320908066\times10^{-12}\) | \(2.00\times10^{-12}\) |
| Direct hollowness | \(1.9968471320908066\times10^{-12}\) | \(2.00\times10^{-12}\) |
| Spectral reflection | \(1.2434497875801753\times10^{-14}\) | \(1.25\times10^{-14}\) |
| Commuting \(\Gamma-M\) | \(4.440892098500626\times10^{-15}\) | \(4.45\times10^{-15}\) |
| Commuting pinching | \(1.7687699507778975\times10^{-14}\) | \(1.77\times10^{-14}\) |

All published enclosing bounds are valid for the reproduced run.

### Probe 2

I independently calculated the sweep using scalar eigenvalue and relative-angle formulas, avoiding the verifier's matrix-logarithm and generalised singular-value evaluation route.

| Diagnostic | Pearson DRQ | Spearman DRQ | Pearson pooled | Pearson commutator | Three-gate passes |
|---|---:|---:|---:|---:|---:|
| Raw uncoupled | 0.1242 | 0.0678 | 0.3891 | −0.0147 | 0/100 |
| Coupled | 0.4359 | 0.3993 | 0.2563 | 0.5533 | 73/100 |
| Congruence duality | 0.5344 | 0.6383 | 0.4068 | 0.6263 | 100/100 |

The primary commuting null returned:

- Raw absolute gap maximum **5.7752181631**
- Coupled absolute gap maximum **0.6859611306**
- Congruence-duality absolute gap maximum **\(4.4408921\times10^{-15}\)**

The sample-by-sample matching at `:662–676` correctly reuses both eigenvalue draws and aligns the eigenbases.

The sweep at `:734–777` correctly aggregates unrounded correlations. Its reported enclosing intervals and medians agree with the independent calculation.

Average-rank Spearman tie handling at `:582–602` is correct, including tests involving integers above \(2^{53}\).

The standard malformed-input, nonfinite, nonsymmetric, indefinite and excessive-conditioning tests passed, subject to the subnormal counterexample in M1.

## Axis 5 — Cross-artifact consistency and mathematical precision

**Result: PASS for the numerical witnesses, with documentation findings m2, m3, n1 and n2.**

### Independently recomputed exact quantities

| Quantity | Verified value |
|---|---:|
| Icosahedral positive / negative triples | 10 / 10 |
| Icosahedral complementary pairs | 10 |
| FWHT complementary pairs | 35 |
| FWHT zero principal blocks | 2 |
| Paired \(4\times4\) determinant | 12364 |
| FWHT conditioning witnesses | \(0,\ 1/2\) |
| Pythagorean conditioning witnesses | \(1/5,\ 1/2\) |
| Headline \(D_2\) | \(67073/262144\) |
| Headline gap | \(34305/262144\) |
| Headline ratio | \(67073/32768\) |
| Congruence determinant squares | 9, 4 |
| Householder pooled value | \(2/9\) |
| Householder pinched value | \(67/243\) |
| Householder exact value | \(1/3\) |
| Variance quantities | \(2/3,\ 4/3,\ 2\) |
| Stability sufficient-condition value | \(74/225\) |
| Transformed scaled \(D_3\) | 7776 |
| Identity polarisations | 24, 76, 96 |
| Diagonal permanent | 3746 |

I independently reconstructed the Householder matrices from the reflection, computed mixed discriminants through multilinear row expansion, and checked all six blowup parameters.

### Mathematical claims

The following statements are correct:

- Strict complementary conditioning separation is equivalent to \(\lambda_{\min}(A)+\lambda_{\max}(A)\ne0\).
- For hollow symmetric \(3\times3\) blocks, this is equivalent to nonzero determinant.
- Trace zero forces full spectral symmetry in dimension four when the extreme eigenvalues balance.
- The sharp GTZ result concerns the best triple within each equal-norm frame and the worst such frame across the restricted class.
- Both icosahedral spectral classes and their distinct conditioning values are correctly reported.
- The congruence optimisation domain requires \(S\succ0\) and \(\det S=1\).
- The integer congruence matrices are invertible over \(\mathbb Q\).
- The unbounded approximation ratio concerns the coupled functional \(M\).
- The dimension-two closed forms and the stated commuting equivalence for \(\Gamma-M\) are correct.
- The resolvent-based converse proof in `STUDY.md:99` is valid.
- The distinction between cited global sharpness and locally certified algebraic witnesses is materially accurate.

## Axis 6 — Release script and public hygiene

**Result: PASS on source inspection and isolated control-flow tests. Full end-to-end execution remains unverified.**

| Requirement | References | Result |
|---|---|---|
| Missing Lake fails closed | `check.sh:104,316–322` | PASS |
| Missing leanchecker fails closed | `:295–308` | PASS |
| Partial mode cannot print full-success banner | `:324–330` | PASS |
| Nonrecovering sanitizers | `:87–89` | PASS |
| Sanitizer stderr rejection | `:90–100` | PASS |
| Elaborated theorem extraction | `:166–225` | PASS |
| Duplicate and omission rejection | `:240–287` | PASS |
| Private helper audit | `:182–190,248–255` | PASS |
| Regular-file lock verification | `:125–145` | PASS |
| Lock spans build, audit and replay | `:145–311` | PASS |
| Bash syntax | Entire script | PASS |

I exercised the missing-tool and final-status branches separately, including duplicate, omitted and unexpected theorem-name cases. They behaved as intended.

The default locking arrangement is appropriate on the inspected Linux platform under the documented trusted-directory assumption.

### Attribution

I retrieved the pinned upstream material and confirmed that all three citations identify the corresponding merged pull requests.

| Upstream | Verified attribution |
|---|---|
| [#1586](https://github.com/1337isnot1337/solved-conjectures/pull/1586) | [Sharp equal-norm six-row GTZ result](https://github.com/1337isnot1337/solved-conjectures/blob/38d72eefac0782c1bb152d478cb554e1c6a89399/results/gtz-real-submatrices/sharp.md) |
| [#1702](https://github.com/1337isnot1337/solved-conjectures/pull/1702) | [Dimension-free Bapat–Gurvits stability](https://github.com/1337isnot1337/solved-conjectures/blob/03084149a16cc3adbdf74ca211de0dcc5cf89b0b/results/bapat-gurvits-stability/stability.md) and [reflected-basis construction](https://github.com/1337isnot1337/solved-conjectures/blob/03084149a16cc3adbdf74ca211de0dcc5cf89b0b/results/bapat-gurvits-stability/check_stability.py#L215-L231) |
| [#1707](https://github.com/1337isnot1337/solved-conjectures/pull/1707) | [Quantum Schrijver and Bethe bounds, Theorems 2 and 3](https://github.com/1337isnot1337/solved-conjectures/blob/86d81b14a0c01e4d42e9693406113836e0678f85/results/quantum-schrijver/bounds.md) |

The attribution is honest. The local Householder specialisation is appropriately distinguished from the upstream general construction.

No leaked absolute local filesystem paths or internal tracking identifiers were identified in the 14 tracked files.

---

# 4. Verification limitations

The strict read-only requirement prevented running the unmodified `check.sh` end to end because it creates temporary files, a lockfile and Lake build products.

I instead executed the substantive checks individually, using existing hash-matched Lean build products and anonymous in-memory compilation and mutation facilities. The full default LeakSanitizer execution remains environment-blocked as described above.

The cited upstream analytic theorems were checked for correct attribution, scope, assumptions and application. Their complete upstream proofs were outside this local formal verification boundary.

# 5. Final verdict

| Axis | Assessment |
|---|---|
| Lean soundness and anti-vacuity | PASS |
| Strict C11 arithmetic and output | PASS with minor finding |
| Exact Python and mutation integrity | PASS with minor findings |
| Stage-1 empirical probes | **FAIL** |
| Cross-artifact mathematical consistency | PASS with documentation findings |
| Release script and hygiene | PASS on inspected controls |

**FAIL** — the reproducible SPD-validation and scale-invariance defect in M1 prevents an unconditional release approval under the requested adversarial standard.

The mathematical core is sound within its stated algebraic scope, and all published default numerical results were reproduced. The priority is to correct M1, strengthen the projector verification chain, address the documentation discrepancies, and rerun the complete default release gate in an environment supporting LeakSanitizer.