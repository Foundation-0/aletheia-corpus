# Independent adversarial audit report

**Final verdict: `FAIL`**

The exact mathematical certificate, Lean proofs, and published default empirical results survived independent verification. The failure concerns numerical correctness on accepted inputs in the Stage-1 implementation and an overstated empirical residual bound.

I found **0 critical, 1 major, 3 minor, and 3 nit-level findings**.

## 1. Release snapshot integrity

| Check | Result |
|---|---|
| Commit | `c7ffa4fb597414c58395fda564dcb652d43c8c89` |
| Parent / `origin/main` | `5483bcc` |
| Branch divergence | 0 behind, 1 ahead |
| Tracked study files | 14 |
| Added files | 14 |
| Modified, deleted, renamed files | 0 |
| Total tracked lines | 5,397 |
| Working tree | Clean before and after audit |
| Tracked files byte-identical to HEAD | 14/14 |
| Trailing whitespace | 0 occurrences |
| `git diff --check` | PASS |

All 14 requested files were inspected, including the Lean configuration, manifest, and `.gitignore`.

The canonical certificate is 3,435 bytes with SHA-256:

```text
c5b19feb421b277e2249cdf7ee29e2e060d0f9f74ffd967da748b8633b599370
```

No study files were modified.

---

# 2. Findings by severity

## CRITICAL

**None found.**

I found no unsound Lean proof, false exact certificate quantity, reachable signed integer overflow in the committed C witnesses, or fabricated default empirical result.

## MAJOR

### M1 — The numerical Bethe evaluator can report substantial noncommutativity gaps on exactly commuting inputs

**References**

- `python/stage1_cpu_probes.py:426–437`
- `python/stage1_cpu_probes.py:453–474`
- `python/stage1_cpu_probes.py:481–483`
- `STUDY.md:97–99`

**Evidence**

The implementation computes the determinant of \(A_1\) explicitly before multiplying by the largest generalized eigenvalue.

```python
det_A1 = float(w1[0] * w1[1])
```

Its logarithmic fallback handles zero and nonfinite products, but misses severely rounded, positive subnormal products.

I reproduced the following counterexample using the committed function.

```python
A1 = 2e-162 * np.eye(2)
A2 = np.eye(2)
exact_n2_bethe_quantities(A1, A2)
```

Both matrices are positive definite, exactly commuting, and individually have condition number one.

| Quantity | Expected | Observed |
|---|---:|---:|
| \(M\) | −372.32563788447544 | −372.32563788447544 |
| \(\Gamma\) | −372.32563788447544 | −372.11443403690583 |
| \(\Gamma-M\) | **0** | **0.21120384756960675** |

All three internal inequality checks pass despite the incorrect result.

A second reproducer uses trace-one inputs.

```python
A = rot_pd_2x2(1e-15, 0.73)
exact_n2_bethe_quantities(A, A)
```

This returned:

- \(\Gamma-M = 0.032552448157545655\)
- \(\log D_2-M = 0.7230001437096263\)

The exact answers are zero and \(\log 2\), respectively.

**Impact**

The published default experiment remains reproducible because its sampled eigenvalues lie between approximately \(10^{-3}\) and \(0.45\). The general-purpose evaluator nevertheless silently returns materially incorrect results for accepted positive definite inputs.

**Remediation**

1. Normalize both matrices independently before evaluating scale-sensitive expressions.
2. Compute generalized eigenvalues using a numerically stable symmetric-definite formulation.
3. Evaluate determinant-related logarithms directly in log space.
4. Establish a supported conditioning range and explicitly reject inputs outside it when accurate evaluation cannot be guaranteed.
5. Add regression tests covering the two commuting counterexamples above.

---

## MINOR

### m1 — The published complementary spectral-reflection residual covers only contiguous splits

**References**

- `python/stage1_cpu_probes.py:290–293`
- `python/stage1_cpu_probes.py:302–311`
- `python/stage1_cpu_probes.py:387–389`
- `STUDY.md:79`

The implementation computes its reported maximum reflection error exclusively for `blk` and `blkc`.

The study reports a bound of \(1.13\times10^{-14}\) without explicitly restricting the statement to that partition.

I regenerated the same 700 frames and independently evaluated additional partitions.

| Partition | Maximum observed reflection residual |
|---|---:|
| Contiguous | \(1.1213252548714081\times10^{-14}\) |
| First random candidate | \(1.2434497875801753\times10^{-14}\) |
| Second random candidate | \(1.0547118733938987\times10^{-14}\) |
| Greedy selected partition | \(1.1324274851176597\times10^{-14}\) |

The first random candidate exceeds the published bound at GHA \(r=16\), zero-based trial 21. The greedy partition exceeds it at zero-based trial 59.

These are ordinary floating-point residuals. The exact reflection theorem remains valid.

**Remediation**

Either explicitly qualify the existing residual as applying to contiguous half-splits or measure every evaluated partition and report an outward-rounded bound covering all of them. For this run, \(1.25\times10^{-14}\) encloses all four measured maxima.

### m2 — Pearson correlation loses accuracy for valid, nearly equal observations

**References**

- `python/stage1_cpu_probes.py:487–502`
- `python/stage1_cpu_probes.py:505–511`

The normalization and centering procedure can destroy significant information.

Reproducer:

```python
x = np.array([np.nextafter(1.0, 0.0), 1.0])
y = np.array([0.0, 1.0])
pearson_r(x, y)
```

Expected correlation is exactly \(1\). Observed correlation is approximately \(0.7071067812\).

I also observed:

```python
x = np.array([2**53, 2**53 + 1, 2**53 + 2])
y = np.array([0, 1, 2])
```

The function returns approximately \(0.8164965809\) instead of \(1\).

**Impact**

The default experiment's correlations independently agree with the published results. The helper has a broader numerical correctness limitation.

**Remediation**

Subtract a carefully selected origin before centering and scaling. Preserve integer differences before float64 conversion, and reject inputs whose distinctions cannot be represented reliably.

### m3 — Real and integer dtype validation admits NumPy timedeltas

**References**

- `python/stage1_cpu_probes.py:49–65`
- `python/stage1_cpu_probes.py:77–86`
- `python/stage1_cpu_probes.py:193–206`

NumPy classifies `timedelta64` as a subtype of both `np.number` and `np.integer`.

Consequently, the current validation admits non-mathematical array types.

Observed examples:

```python
sigma_min_sq(
    np.eye(2).astype("timedelta64[ns]"),
    [0, 1]
)
```

Returns `1.0`.

```python
is_full_rank_int(
    np.eye(2).astype("timedelta64[D]")
)
```

Raises an incidental `TypeError` during integer conversion.

The Bethe evaluator also accepts timedelta matrices.

**Remediation**

Use explicit dtype-kind allowlists.

```python
arr.dtype.kind in "iuf"
```

For exact integer matrices, restrict the allowed kinds to `"iu"`. Add timedelta rejection tests to each public numerical entry point.

---

## NIT

### N1 — Tightness and equal row norms should be distinguished in the hollowness explanation

**References**

- `STUDY.md:17–19`
- `lean/HollowMixedDisc/Basic.lean:901–912`
- `lean/HollowMixedDisc/Basic.lean:983–996`

The prose attributes symmetry, involutivity, and hollowness collectively to \(U^\top U=I\).

Hollowness additionally uses the equal-row-norm premise. The Lean statements correctly express the required diagonal conditions.

**Remediation**

State explicitly that orthonormal columns imply involutivity, while the squared row norms of \(1/2\) imply hollowness.

### N2 — `VerifyAxioms.lean` is credited with the private theorem audit

**References**

- `README.md:9`
- `README.md:23`
- `lean/VerifyAxioms.lean:1–153`
- `check.sh:158–203`
- `check.sh:237–244`

The axiom driver audits exactly 152 public theorems. The two private helpers are independently audited by the elaborated-environment query embedded in `check.sh`.

The combined coverage claim is correct. The README's attribution at line 9 is imprecise.

**Remediation**

Credit the public audit to `VerifyAxioms.lean` and the private audit to `check.sh`'s `collectAxioms` query.

### N3 — Sanitizer diagnostics can disappear on a failing execution

**References**

- `check.sh:2`
- `check.sh:80–88`
- `check.sh:31–32`

With `set -e`, a nonzero sanitizer execution exits the script at line 83 before its captured stderr is printed. The exit trap then removes the temporary directory.

The gate correctly fails closed, but useful diagnostic information can be lost.

**Remediation**

Capture the executable's exit status explicitly, print captured stderr when nonempty, and reject either a nonzero status or any stderr output.

---

# 3. Verification summary by audit axis

## Axis 1 — Lean mathematical soundness and coverage

**Result: PASS**

I independently elaborated `Basic.lean` using Lean 4.36.0, ran the axiom driver, queried the elaborated environment, and compared the results against declarations extracted directly from the source.

| Check | Result |
|---|---:|
| Public theorem declarations | 152 |
| Unique public axiom-driver entries | 152 |
| Missing public theorems | 0 |
| Extra public theorems | 0 |
| Duplicate public entries | 0 |
| Private helper theorems | 2 |
| Public theorem axiom dependencies | 0 |
| Private theorem axiom dependencies | 0 |
| Forbidden tokens | 0 |
| Trailing whitespace | 0 |
| Fresh kernel replay | RC 0 |

The module imports only:

```lean
prelude
import Init.Data.Int.Basic
import Init.NotationExtra
import Init.RCases
```

No Mathlib dependency, opaque proof escape, `sorry`, `admit`, `axiom`, `native_decide`, `Classical`, or unsafe implementation was found.

### Anti-vacuity review

| Mathematical component | Lean references | Assessment |
|---|---|---|
| Ring operations and laws | `Basic.lean:15–89` | Genuine algebraic premises |
| Concrete integer ring | `Basic.lean:229–269` | Explicit implementation and proofs |
| Polynomial normalization | `Basic.lean:284–445` | Soundness proved, actual normalized expressions compared |
| Block involution | `Basic.lean:452–504` | Explicit tightness premise |
| Eigenvalue transport | `Basic.lean:529–532` | Correct conditional intertwining equality |
| Rank-two reflection | `Basic.lean:945–949` | `Mat2.Tight` required |
| Rank-three reflection | `Basic.lean:1034–1038` | `Mat3.Tight` required |
| Congruence covariance | `Basic.lean:1232–1245` | Universal, including singular \(T\) |
| Permanent and polarization | `Basic.lean:1301–1327` | Correct coefficients |
| Variance algebra | `Basic.lean:1329–1345` | Explicit symmetry and trace premises |
| Parametric blowup | `Basic.lean:1568–1605` | Genuine universal cleared-denominator inequality |

`eigen_reflection` proves an algebraic transport equality. It does not establish that the transported vector is nonzero. `STUDY.md:25` correctly supplies the additional real-matrix argument requiring \(v\ne0\) and \(\lambda^2\ne1\).

The coverage matrix at `STUDY.md:115–125` accurately distinguishes representative Lean witnesses from Python/C exhaustive enumeration and externally established analytic results.

The fresh replay used the existing ignored `.olean` artifact. Separately, direct elaboration of the committed source with the public axiom queries appended in memory also passed all 152 checks.

---

## Axis 2 — Strict ISO C11 and overflow safety

**Result: PASS for the committed mathematical inputs**

I inspected all 1,105 lines of the C implementation.

### Signed arithmetic bounds

| Operation family | Source references | Conservative magnitude bound |
|---|---|---:|
| Rational bracket products | `src/hollow_mixed_disc_cert.c:497–508` | \(50,000,000,111,812,804\) |
| Fraction arithmetic and comparisons | `:85–119,510–525` | \(2\times10^{18}\) |
| Quartic arithmetic | `:153–192,470–495` | \(<10^5\) |
| Four-dimensional determinant | `:224–239,527–537` | \(24\cdot13^4=685,464\) |
| FWHT and Pythagorean arithmetic | `:539–678` | \(<10^4\) |
| Quadratic-extension sweep and congruence | `:680–790` | \(<2^{33}\) |
| Householder commutator Frobenius sums | `:824–835` | \(3,240,000\) |
| Three-dimensional inclusion–exclusion | `:257–265,793–903` | \(<5.30\times10^{10}\) |

All bounds are below:

\[
\operatorname{INT64\_MAX}=9,223,372,036,854,775,807.
\]

The fraction routines are safe for their current bounded call sites. They do not implement general overflow-checked rational arithmetic for arbitrary future `int64_t` inputs.

Additional checks passed:

- `i64_abs` rejects `INT64_MIN` before negation.
- `frac_make` guards zero denominators and minimum signed values.
- `i64_isqrt_exact` avoids overflow-prone squaring.
- `strtol` checks conversion, range, trailing characters, and `errno`.
- The benchmark loop remains safe at `INT_MAX`.
- No VLAs, `__int128`, GNU statement expressions, or other required nonstandard extensions were found.
- Compilation passed with additional `-pedantic-errors -Wvla` checking.

### Dynamic JSON output

Every mathematical field was traced to computed arithmetic.

| Output family | Computation references |
|---|---|
| Icosahedral scalar and enumeration counts | `:404–468` |
| Quartic residuals | `:470–495` |
| Rational brackets and lifts | `:497–525` |
| Paired determinant | `:527–537` |
| FWHT scores and scales | `:564–639` |
| Pythagorean scores and scales | `:647–678` |
| Blowup sweep and headline | `:709–789` |
| Squared congruence determinants | `:756–758,876–878` |
| Householder denominator and variance | `:799–844` |
| Pooled determinant | `:860–864` |
| Polarization and permanent | `:888–903` |
| Result transfer and serialization | `:905–1072` |

No hardcoded mathematical JSON result was found. Fixed witness parameters, rational bracket candidates, and independently checked expected values serve legitimate verification purposes.

### Runtime results

Using anonymous in-memory compilation and linking:

| Execution | Result |
|---|---|
| Optimized `-O3`, 2,000 replays | PASS |
| Optimized output byte comparison | PASS |
| Invalid CLI counts | Correctly rejected |
| ASan + UBSan with leak detection disabled | PASS |
| Sanitizer JSON byte comparison | PASS |
| Sanitizer stderr with leak detection disabled | Empty |

**Verification limitation:** The sandbox prevented LeakSanitizer's normal termination inspection. The default sanitizer execution produced matching JSON but exited with a LeakSanitizer environment error. I therefore cannot independently certify the unrestricted default sanitizer execution as clean.

---

## Axis 3 — Exact-Q Python and mutation integrity

**Result: PASS**

| Check | Result |
|---|---:|
| Bare assertions across all three Python files | 0 |
| Floating literals in exact verifier | 0 |
| Floating literals in mutation harness | 0 |
| Normal isolated output | Byte-identical |
| Optimized isolated output | Byte-identical |
| Warnings-as-errors output | Byte-identical |
| Inline mutants killed | 16/16 |
| Source mutants killed | 20/20 |
| Negative diagnostic control | PASS |

Every true division in the mathematical verifier was inspected. The divisions operate on `Fraction` values.

The byte comparison at `python/verify_hollow_mixed_disc.py:834–837` correctly rejects:

- Missing terminal newline.
- CRLF substitution.
- Additional trailing whitespace.

The inline fault selectors enter the production verification routines at `python/verify_hollow_mixed_disc.py:210–751`.

The source mutation harness at `python/run_mutation_suite.py:43–51,89–112` checks the final nonempty exception line, requires the verification-specific `ValueError` prefix, and matches the expected invariant substring.

I replayed all 20 source transformations in memory, preserving the committed matching function. Every mutation raised its intended diagnostic. The deliberately unrelated exception was rejected even though its traceback contained the expected invariant text.

---

## Axis 4 — Stage-1 empirical probes

**Result: FAIL for general numerical robustness; published default results reproduced**

### Probe 1 — Conditioning

An independent implementation reconstructed the Sylvester columns, evaluated greedy costs using Python integers, and checked ranks using fraction-free elimination.

| Regime | Block nonsingular | Random-best nonsingular | Greedy nonsingular | Greedy lift |
|---|---:|---:|---:|---:|
| GHA 3 | 100% | 100% | 100% | +61.93% |
| GHA 4 | 100% | 100% | 100% | +116.07% |
| GHA 8 | 100% | 100% | 100% | +223.04% |
| GHA 16 | 100% | 100% | 100% | +272.71% |
| FWHT 4 | 27% | 81% | 100% | +288.71% |
| FWHT 8 | 1% | 50% | 25% | +278.56% |
| FWHT 16 | 0% | 30% | 2% | +157.48% |

All values agree with `STUDY.md:83–93`.

The exact FWHT implementation correctly:

- Constructs \(K=VV^\top-rI\).
- Guards integer accumulation using \(r\max|K_{ij}|^2\).
- Resolves equal partition costs toward the side containing row zero.
- Separates integer partition decisions from the final floating-point Gram comparison.

Every nonsingular greedy FWHT selection independently satisfied the exact orthogonal ceiling condition.

The reported Gram eigendecomposition costs are accurate for the selection routines. Diagnostic reflection eigendecompositions and exact rank checks occur additionally.

Direct hollowness was independently reproduced:

\[
\max_i |M_{ii}|=1.9968471320908066\times10^{-12}.
\]

The published \(2.00\times10^{-12}\) enclosure is valid.

The spectral reflection qualification is addressed in finding m1.

### Probe 2 — Mixed discriminants

I independently derived and evaluated the two-dimensional formulas using the relative-angle representation and the quadratic generalized-eigenvalue equation.

For positive definite \(A,B\),

\[
e^\Gamma=
\frac{D_2+\sqrt{D_2^2-4\det(A)\det(B)}}{2}.
\]

The independent implementation reproduced the published correlations and all 100 seed classifications.

| Diagnostic | DRQ Pearson | DRQ Spearman | Pooled Pearson | Commutator Pearson | All-three passes |
|---|---:|---:|---:|---:|---:|
| Raw uncoupled | 0.1242 | 0.0678 | 0.3891 | −0.0147 | 0/100 |
| Coupled | 0.4359 | 0.3993 | 0.2563 | 0.5533 | 73/100 |
| Congruence duality | 0.5344 | 0.6383 | 0.4068 | 0.6263 | 100/100 |

Matched commuting-null results:

| Quantity | Maximum observed absolute value |
|---|---:|
| Raw gap | 5.775218163109169 |
| Coupled gap | 0.6859611305525488 |
| \(\Gamma-M\) | \(8.881784197001252\times10^{-15}\) |
| Relative DRQ pinching error | \(1.1777512991854616\times10^{-14}\) |

The sample-by-sample null correctly reuses eigenvalue draws and aligns eigenbases. The distinction between \(\Gamma-M\) and \(\log D_2-M\) is mathematically correct.

The default sweep intervals are outward enclosing. Midrank Spearman handling also passed tied-data tests.

Findings M1, m2, and m3 concern the implementation's behavior beyond those successful default samples.

---

## Axis 5 — Cross-artifact mathematical consistency

**Result: PASS with the documentation qualifications above**

Independent exact recomputation confirmed:

| Certified quantity | Value |
|---|---:|
| Icosahedral positive/negative triples | 10 / 10 |
| Icosahedral complementary pairs | 10 |
| FWHT complementary pairs | 35 |
| FWHT zero principal blocks | 2 |
| FWHT contiguous / even score | \(0,\ 1/2\) |
| Pythagorean selected scores | \(1/5,\ 1/2\) |
| Paired determinant | 12,364 |
| Headline \(D_2\) | \(67073/262144\) |
| Headline gap | \(34305/262144\) |
| Headline ratio | \(67073/32768\) |
| Householder variance | \(4/3\) |
| Householder deviation | \(2/3\) |
| Pooled / pinched / exact \(D_3\) | \(2/9,\ 67/243,\ 1/3\) |
| Stability sufficient-condition value | \(74/225\) |
| Congruence determinant squares | 9 and 4 |
| Scaled transformed \(D_3\) | 7,776 |
| Polarization values | 24, 76, 96 |
| Diagonal permanent | 3,746 |

I additionally reconstructed the Householder triple directly from the reflected basis and independently enumerated the determinant polynomial's monomial distribution. It has mass \(1/3\) on \((1,1,1)\) and mass \(1/9\) on each permutation of \((2,1,0)\), giving the claimed total variance.

### Mathematical precision

The following claims passed review:

- Strict complementary separation is equivalent to \(\lambda_{\min}(A)+\lambda_{\max}(A)\ne0\).
- For hollow symmetric \(3\times3\) blocks, this is equivalent to nonzero determinant.
- Both icosahedral spectral classes and their respective conditioning values are correct.
- The GTZ sharpness claim has the correct equal-row-norm restriction and best-submatrix quantifier.
- The pentagram quartic, circle identity, cubic factorization, and rational brackets are correct.
- The congruence optimization domain correctly requires \(S\succ0\) and \(\det S=1\).
- The integer congruence matrices are correctly described as invertible over \(\mathbb Q\).
- The coupled Bethe blowup is distinguished from the uncoupled diagnostic.
- The dimension-two converse establishing \(\Gamma=M\) only for commuting pairs is mathematically valid.

---

## Axis 6 — Release script and public hygiene

**Result: PASS by source inspection, subject to N3 and the execution limitation**

| Release requirement | Assessment |
|---|---|
| Default missing Lake failure | PASS |
| Default missing leanchecker failure | PASS |
| Explicit partial mode | PASS |
| Partial mode cannot print full-success message | PASS |
| Nonrecovering sanitizer flags | PASS |
| Empty sanitizer stderr enforced | PASS |
| Public theorem exact-set comparison | PASS |
| Duplicate theorem rejection | PASS |
| Both private helpers audited | PASS |
| Atomic lock acquisition | PASS |
| Regular-file lock validation | PASS |
| Lock spans build, audit, and replay | PASS |
| Leaked absolute local paths in tracked files | None found |
| Internal task-tracking identifiers | None found |
| Final Git status | Clean |

The lock implementation at `check.sh:114–136,298–300` is appropriately scoped for a trusted parent directory. The default lock resides under ignored Lean build storage.

### Upstream attribution

I retrieved the pinned upstream sources and independently confirmed that their commit IDs match the corresponding merged pull requests.

- [#1586 — Sharp GTZ bound for six equal-norm rows](https://github.com/1337isnot1337/solved-conjectures/pull/1586), including the [sharp bound and Evko attribution](https://github.com/1337isnot1337/solved-conjectures/blob/38d72eefac0782c1bb152d478cb554e1c6a89399/results/gtz-real-submatrices/sharp.md).
- [#1702 — Dimension-free Bapat–Gurvits stability](https://github.com/1337isnot1337/solved-conjectures/pull/1702), including the [stability theorem](https://github.com/1337isnot1337/solved-conjectures/blob/03084149a16cc3adbdf74ca211de0dcc5cf89b0b/results/bapat-gurvits-stability/stability.md) and [reflected-basis construction](https://github.com/1337isnot1337/solved-conjectures/blob/03084149a16cc3adbdf74ca211de0dcc5cf89b0b/results/bapat-gurvits-stability/check_stability.py#L215-L231).
- [#1707 — Quantum Schrijver and Bethe bounds](https://github.com/1337isnot1337/solved-conjectures/pull/1707), including [Theorems 2 and 3](https://github.com/1337isnot1337/solved-conjectures/blob/86d81b14a0c01e4d42e9693406113836e0678f85/results/quantum-schrijver/bounds.md).

The provenance and novelty boundaries at `STUDY.md:5–11` are honest and materially accurate.

---

# 4. Verification limitations

The strict read-only requirement precluded executing `check.sh` wholesale because it creates temporary files, a lockfile, and Lean build artifacts.

I instead exercised its verification components independently, using direct Lean elaboration, existing compiled Lean artifacts, in-memory source mutations, anonymous in-memory C compilation, and an existing NumPy 2.5.5 environment.

The default LeakSanitizer termination check remains independently unverified due to the sandbox restriction. ASan and UBSan passed with leak detection disabled.

# 5. Final verdict

| Axis | Verdict |
|---|---|
| 1. Lean soundness and coverage | PASS |
| 2. C11 arithmetic and output integrity | PASS |
| 3. Exact-Q Python and mutations | PASS |
| 4. Stage-1 empirical implementation | **FAIL** |
| 5. Cross-artifact consistency | PASS_WITH_NITS |
| 6. Release script and public hygiene | PASS_WITH_NITS |

**Overall verdict: `FAIL`**

The exact certification core is sound within the audited scope. The published default empirical conclusions are reproducible. The blocking issue is the Stage-1 evaluator's demonstrated ability to silently produce materially false congruence-duality gaps on valid commuting positive definite inputs.

Correct M1 and the residual reporting discrepancy before treating the complete study as having passed this strict audit.