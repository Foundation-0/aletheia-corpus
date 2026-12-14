# Independent verification report

**Final verdict: FAIL**

The exact mathematical certificates are sound on the committed witnesses. I found no false Lean theorem, incorrect certificate value, reachable C11 signed overflow, or surviving mutation. However, the release contains two material verification defects and several discrepancies between the documented guarantees and the implemented checks.

| Severity | Findings |
|---|---:|
| CRITICAL | 0 |
| MAJOR | 2 |
| MINOR | 5 |
| NIT | 3 |

## 1. Release snapshot

| Check | Result |
|---|---|
| Commit | `3c2c1487355e77cef297f6935722eabf91af3c54` |
| Tracked study files | 14/14 |
| Lines inspected | 5,208 |
| Changes against `origin/main` | 14 additions, zero modifications or deletions |
| `git diff --check` | Clean |
| Initial and final `git status --porcelain` | Clean |
| Certificate SHA-256 | `c5b19feb421b277e2249cdf7ee29e2e060d0f9f74ffd967da748b8633b599370` |

All 14 requested files were inspected. No study files were modified.

---

## 2. Findings by severity

### CRITICAL

**None.** I found no evidence of unsound kernel proofs, fabricated certificate results, or undefined signed arithmetic on the committed C verification paths.

### MAJOR

#### M1. Private Lean theorem audit silently skips both private theorems

**References:** `check.sh:138–143`, `lean/HollowMixedDisc/Basic.lean:1580–1588`, `STUDY.md:138`

The release script uses the following condition.

```lean
if isPrivateName name then
  if !name.isInternalDetail then
    let axs ← collectAxioms name
```

I queried the actual Lean 4.36.0 elaborated environment.

| Private theorem | `isPrivateName` | `isInternalDetail` | Independently collected axioms |
|---|---|---|---|
| `nat_add_assoc_pure` | true | true | `#[]` |
| `nat_lt_add_succ` | true | true | `#[]` |

Consequently, neither private theorem enters the script's `collectAxioms` branch.

Both were independently verified as axiom-free. The defect is in the release gate and its explicit claim to audit private theorems.

**Remediation:** Identify user-authored private declarations using their recovered user names, or explicitly audit all relevant private theorem declarations. Add a regression test requiring both existing private helpers to appear in the audited set.

#### M2. Probe 2 can issue a false `VERIFIED` verdict

**References:** `python/stage1_cpu_probes.py:550–562,609–617,650–654`, `STUDY.md:95–109`

The documented gate requires all three Pearson correlations to reach `0.25`. The raw uncoupled verdict checks only `clears_025_drq_gate`.

I reproduced the discrepancy with `run_probe_2(seed=4, trials=10, seed_sweep=1)`.

| Metric | Result |
|---|---:|
| DRQ Pearson | 0.3929 |
| Pooled determinant Pearson | 0.4398 |
| Commutator Pearson | **−0.0673** |
| `clears_025_all_three` | `False` |
| All-three sweep passes | 0/1 |
| Reported raw verdict | **`VERIFIED`** |

The coupled and repaired verdicts also depend exclusively on the primary seed, irrespective of the stability sweep.

The published default-seed results remain reproducible.

**Remediation:** Apply the same three-metric criterion to every candidate. Report primary-seed and sweep verdicts separately, with explicit criteria for each. Add the counterexample above as a regression test.

### MINOR

#### m1. The coverage matrix overstates concrete verification

**References:** `STUDY.md:117–125,145`, `python/verify_hollow_mixed_disc.py:283–305,442–499`, `src/hollow_mixed_disc_cert.c:435–461,602–678`, `lean/HollowMixedDisc/Basic.lean:1660–1672`

Several coverage claims need narrower wording.

- Python and C check block identities, but do not directly test the eigenvector transport equation across every witness.
- The FWHT enumeration checks complementary Frobenius norms and determinants, without directly checking the complete characteristic-polynomial reflection identity.
- The Pythagorean witness checks selected blocks rather than enumerating all three complementary pairs.
- Lean proves the Householder discriminant values and the integer comparison `1296 < 1608 < 1944`. It does not explicitly compute the pooled determinant from the matrix sum or connect that determinant to `1296` in the hierarchy theorem.

I independently verified full spectral reflection for all 3 Pythagorean, 10 icosahedral and 35 FWHT pairs.

**Remediation:** Distinguish directly checked identities from mathematical consequences in each coverage cell. Alternatively, add the missing characteristic-polynomial checks, transport checks and Lean pooled-determinant bridge.

#### m2. Integer-cost helper accepts overflow-prone NumPy dtypes

**References:** `python/stage1_cpu_probes.py:154–176,184–185`

The interface accepts any integer ndarray. Squaring happens in the input dtype before accumulation.

```python
C2_int = M_cost_int * M_cost_int
```

An `int8` entry of `12` therefore overflows when squared.

I reproduced a changed selection using an `r=16` generated FWHT frame with RNG seed `82`, followed by a row permutation from the same generator.

| Cost dtype | Selected squared minimum singular value |
|---|---:|
| `int64` | 0.1464466094 |
| `int8` | 0 |

The shipped probe generates `int64` costs and remains safe.

**Remediation:** Require signed `int64`, or perform a checked conversion before multiplication. Validate that the maximum possible squared-cost accumulation fits the chosen dtype.

#### m3. Numerical helper input validation is incomplete

**References:** `python/stage1_cpu_probes.py:124–144,361–379,436–463`

The existing shape, finite-entry, distinct-index, symmetry and positive-definiteness checks cover the normal generated inputs. Some accepted inputs still produce incorrect results.

- `sigma_min_sq(12 * I₂, [0,1])` with `int8` storage returns `0.0` instead of `144` because the Gram calculation overflows.
- A complex matrix is accepted despite use of ordinary transpose and a real-matrix mathematical domain.
- Spearman ranking accepts NaN values. I obtained approximately `1.0` for a vector containing NaN against a suitably ordered finite vector.

**Remediation:** Require finite, real-valued numerical inputs, convert Gram calculations to `float64`, and validate one-dimensional finite paired observations before either correlation calculation.

#### m4. Lockfile guarantees are conditional and the override can truncate files

**References:** `check.sh:31,91–100,224–241`, `STUDY.md:139`

The default lock correctly spans build, axiom inspection and kernel replay when `flock` is available. Child descriptor closure is appropriately scoped.

Two weaknesses remain.

- Missing `flock` silently disables locking.
- `exec 9>"$LEAN_LOCK_FILE"` truncates the selected file before acquiring the lock. An incorrectly configured `LEAN_BUILD_LOCK` can therefore truncate an unrelated file.

**Remediation:** Require `flock` for the release gate, use a project-controlled lock path and open it without truncation. If retaining the override, validate its destination and document its trust boundary.

#### m5. The explanation of congruence invariance is mathematically misleading

**References:** `STUDY.md:109`, `README.md:3`

The study attributes loss of special-linear congruence invariance to dropping the coupling constraint. The coupled functional \(M\) itself also lacks general congruence invariance.

For example, take

\[
A_1=I,\qquad A_2=\operatorname{diag}(2,1),\qquad
S=\begin{pmatrix}2&1\\1&1\end{pmatrix}.
\]

Here \(S\succ0\) and \(\det S=1\). The original pair commutes. Its transformed pair

\[
SA_1S=\begin{pmatrix}5&3\\3&2\end{pmatrix},
\qquad
SA_2S=\begin{pmatrix}9&5\\5&3\end{pmatrix}
\]

has a nonzero commutator. By the study's correct dimension-two equality criterion, the transformed \(M\) is strictly smaller than the invariant \(\Gamma\).

The opening description also suggests that noncommutation necessarily breaks diagonal pinching. A diagonal first matrix and a noncommuting symmetric second matrix provide an immediate dimension-two counterexample to that universal reading.

**Remediation:** State that both unoptimised functionals can depend on coordinates, that congruence optimisation restores the invariant guarantee, and that noncommutation *can* produce pinching errors. Avoid assigning a mathematical cause to an observed empirical correlation without further evidence.

### NIT

#### N1. Scaled and unscaled icosahedral eigenvalues share ambiguous notation

**References:** `STUDY.md:34–39`

The determinants \(\pm2\) and displayed characteristic polynomials belong to the integer conference blocks. The reported minimum eigenvalues belong to the blocks divided by \(\sqrt5\).

All numerical values are correct.

**Remediation:** Explicitly distinguish \(C[S,S]\) from \(M[S,S]=C[S,S]/\sqrt5\) in both class descriptions.

#### N2. Correlation intervals are rounded summaries rather than enclosing bounds

**References:** `STUDY.md:109`, `python/stage1_cpu_probes.py:626–635`

Independent full-precision aggregation gave the following extrema.

| Metric | Observed minimum | Observed maximum | Published interval |
|---|---:|---:|---|
| Coupled pooled | 0.17394938 | 0.36286514 | [0.1739, 0.3629] |
| Duality DRQ | 0.47515805 | 0.60837820 | [0.4752, 0.6084] |
| Duality pooled | 0.33213079 | 0.47693134 | [0.3321, 0.4769] |

The last two published intervals exclude an observed endpoint when interpreted literally. The phrase “unrounded median `0.4471`” also describes a rounded displayed value.

**Remediation:** Mark the extrema as approximate, or outward-round the two affected intervals to `[0.4751, 0.6084]` and `[0.3321, 0.4770]`.

#### N3. Theorem citation for the analytic blowup identification

**References:** `STUDY.md:145`

The upstream variational identity is Theorem 2. The explicit evaluation \(M=\frac12\log\varepsilon\) for the noncommuting projector family is derived in the proof of Theorem 3.

**Remediation:** Cite both theorem numbers in the trust-boundary paragraph. [Upstream bounds and proofs](https://github.com/1337isnot1337/solved-conjectures/blob/86d81b14a0c01e4d42e9693406113836e0678f85/results/quantum-schrijver/bounds.md).

---

## 3. Verification summary across all six axes

### Axis 1 — Lean mathematical soundness and anti-vacuity

**Result: Mathematical PASS. Release audit defect M1.**

| Check | Result |
|---|---|
| Lean version | 4.36.0 |
| Pure `Init` imports | Confirmed |
| Mathlib dependencies | 0 |
| Forbidden constructs | 0 |
| Opaque or unsafe proof shortcuts | 0 |
| Trailing whitespace | 0 |
| Public theorem declarations | 152 |
| Unique `VerifyAxioms.lean` entries | 152 |
| Missing / duplicate / extra | 0 / 0 / 0 |
| Public theorems with nonempty axiom sets | 0 |
| Private theorems independently checked | 2/2 axiom-free |
| Direct source elaboration | RC=0 |
| `leanchecker --fresh --verbose HollowMixedDisc.Basic` | RC=0 |

The custom polynomial checker has an actual evaluation-soundness proof at `Basic.lean:416–445`. Its sorting key cannot independently establish a false identity because the comparison checks the resulting monomial lists.

The principal premises are sound.

- `Basic.lean:452–532` requires block-ring tightness for involution and transport.
- `Basic.lean:945–949,1034–1038` requires `Mat2.Tight` and `Mat3.Tight` for characteristic reflection.
- `Basic.lean:529–532` proves algebraic transport. The nonzero-vector argument is supplied separately in `STUDY.md:25`.
- `Basic.lean:1568–1605` proves the scaled discriminant formula and cleared positive-integer inequality. The analytic Bethe identification remains external.

I found no vacuous principal theorem or inconsistent ring premise. The algebraic formalisation does not establish the general real-analytic results independently.

### Axis 2 — Strict ISO C11 and overflow safety

**Result: PASS for the committed witness domain.**

I inspected the arithmetic helpers, all call sites, array dimensions, loop bounds, conversions, output assignments and stream checks.

Conservative intermediate bounds are as follows.

| Arithmetic region | Conservative magnitude bound |
|---|---:|
| Quadratic icosahedral operations | \(<10^3\) |
| Quartic convolution and reduction | \(<10^5\) |
| FWHT and Pythagorean block arithmetic | \(<10^4\) |
| Paired \(4\times4\) determinant expansion | \(24\cdot13^4=685{,}464\) |
| Householder commutator squared norm | \(\le3{,}240{,}000\) |
| Transformed \(3\times3\) mixed discriminant | \(\le826{,}686{,}000\) |
| Quadratic blowup and congruence calculations | \(<1.4\times10^9\) |
| Bracket squaring | \(50{,}000{,}000{,}111{,}812{,}804\) |
| Fraction arithmetic and comparisons | \(<2\times10^{18}\) |
| `INT64_MAX` | \(9{,}223{,}372{,}036{,}854{,}775{,}807\) |

Key safety checks:

- `src/hollow_mixed_disc_cert.c:45–82` guards `INT64_MIN`, zero denominators and sign normalisation.
- Lines `50–57` use division-based integer square-root comparisons.
- Lines `85–116` use GCD reduction and cross-cancellation. Their safety follows from the fixed reachable operands.
- Lines `1074–1099` correctly reject invalid, overflowing, negative and out-of-range benchmark counts. The loop remains defined at `INT_MAX`.
- No `__int128`, VLAs or GNU statement expressions were found. The strict compilation check additionally passed `-Wvla`.

Every emitted mathematical result was traced to arithmetic or a verified input parameter. This includes the pooled determinant, congruence factors, Rayleigh quotients, headline sweep values, counts and algebraic residuals.

The `1/k` expression is an externally justified analytic formula evaluated at runtime, consistent with the stated trust boundary.

| Execution | Result |
|---|---|
| GCC 16.2.1 strict C11 `-O3`, 2,000 iterations | RC=0, byte-identical |
| ASan + UBSan, nonrecovering, leak detection disabled | RC=0, byte-identical, empty stderr |
| Default sanitizer execution | Correct JSON, followed by sandbox LeakSanitizer failure |

The last limitation prevents an unqualified independent confirmation of the complete default sanitizer invocation.

### Axis 3 — Exact Python and adversarial mutation integrity

**Result: PASS.**

| Check | Result |
|---|---|
| Float literals in exact verifier and mutation harness | 0 |
| Bare assertions across all three Python files | 0 |
| Three isolated execution modes | Byte-identical |
| Canonical certificate length | 3,435 bytes |
| Missing final newline | Rejected |
| Added whitespace | Rejected |
| CRLF conversion | Rejected |
| Inline mutants | 16/16 killed |
| Source mutants | 20/20 killed |
| Wrong-diagnostic negative control | Correctly rejected |

All 16 inline faults enter production verification functions through `build_certificate(fault=...)`.

All 20 source replacements have exactly one matching source site. I executed the mutated sources in isolated Python processes using in-memory source material. Each produced its expected invariant-specific final `ValueError`.

`run_mutation_suite.py:43–51` uses a fixed exception prefix plus a diagnostic substring on the final nonempty line. This correctly rejects arbitrary unsuccessful exits and traceback-body-only matches.

`verify_hollow_mixed_disc.py:834–837` performs genuine byte comparison.

### Axis 4 — Stage-1 empirical probes

**Result: Published default observations reproduced. General verdict and input-validation defects remain.**

I reran the complete empirical script with NumPy 2.5.5 and independently reconstructed the Walsh matrices, greedy partitions and exact ranks using integer fraction-free elimination.

| FWHT rank | Contiguous nonsingular | Random nonsingular | Greedy nonsingular | Greedy mean | Lift |
|---:|---:|---:|---:|---:|---:|
| 4 | 27% | 81% | 100% | 0.500000 | +288.71% |
| 8 | 1% | 50% | 25% | 0.125000 | +278.56% |
| 16 | 0% | 30% | 2% | 0.010000 | +157.48% |

Every nonsingular selected FWHT block in the published sample attained the exact orthogonal ceiling. The bimodal caveat is accurate.

All four GHA rows also reproduced. The stated number of Gram eigendecompositions per selector is accurate. The greedy selector additionally incurs its documented partition cost, assuming the coherence matrix is available.

#### Residual verification

| Quantity | Reproduced maximum | Published upper bound | Result |
|---|---:|---:|---|
| Frame/involution | \(1.9968471320908066\times10^{-12}\) | \(2.00\times10^{-12}\) | PASS |
| Direct hollowness | \(1.9968471320908066\times10^{-12}\) | \(2.00\times10^{-12}\) | PASS |
| Contiguous spectral reflection | \(1.1213252548714081\times10^{-14}\) | \(1.13\times10^{-14}\) | PASS |
| Commuting duality null | \(8.881784197001252\times10^{-15}\) | \(8.89\times10^{-15}\) | PASS |
| Commuting DRQ null | \(1.1777512991854616\times10^{-14}\) | \(1.18\times10^{-14}\) | PASS |

All stated residual upper bounds are outward-rounded correctly.

#### Independent dimension-two verification

The closed forms for \(\beta\), \(M\) and \(\Gamma\) are correct on positive-definite real symmetric pairs. The resolvent argument in `STUDY.md:99` establishes the dimension-two converse correctly.

I independently reproduced the 30,000 sampled pairs using scalar eigenvalue and angle formulas, including

\[
e^\Gamma=
\frac{D_2+\sqrt{D_2^2-4\det(A_1)\det(A_2)}}{2}.
\]

| Diagnostic | DRQ Pearson | DRQ Spearman | Pooled Pearson | Commutator Pearson | All-three passes |
|---|---:|---:|---:|---:|---:|
| Raw uncoupled | 0.1242 | 0.0678 | 0.3891 | −0.0147 | 0/100 |
| Coupled Bethe | 0.4359 | 0.3993 | 0.2563 | 0.5533 | 73/100 |
| Congruence duality | 0.5344 | 0.6383 | 0.4068 | 0.6263 | 100/100 |

The primary commuting null reuses both eigenvalue draws sample by sample. Its maximum coupled gap is `0.6859611305525488`, and its maximum absolute uncoupled gap is `5.775218163109169`.

The null is evaluated on the primary seed only. The 100-seed sweep evaluates correlations.

Average-rank Spearman tie handling is correct for finite one-dimensional observations. Invalid trial counts, duplicate indices, boolean indices, noninteger rank matrices, asymmetric matrices, nonpositive-definite matrices and constant correlation vectors were rejected in testing.

### Axis 5 — Cross-artifact consistency and mathematical precision

**Result: Certificate values PASS. Documentation corrections required.**

Independent determinant expansions, coefficient calculations and rational comparisons confirmed the following.

| Quantity | Verified result |
|---|---:|
| Icosahedral determinant classes | 10 positive, 10 negative |
| Positive-class conditioning | \(0.276393202250021\ldots\) |
| Negative-class conditioning | \(0.052786404500042\ldots\) |
| Sharp pentagram constant | \(0.206107373853763\ldots\) |
| Paired determinant | 12,364 |
| FWHT complementary pairs | 35 |
| FWHT zero blocks | 2 |
| Pythagorean scores | \(1/5,\ 1/2\) |
| Headline \(D_2\) | \(67073/262144\) |
| Headline gap | \(34305/262144\) |
| Headline ratio | \(67073/32768\) |
| Congruence determinant squares | 9, 4 |
| Householder commutator norms squared | 7776, 7776, 7776 |
| \(V,\ \sum\operatorname{Var},\ V+\sum\operatorname{Var}\) | \(2/3,\ 4/3,\ 2\) |
| Pooled, pinched, exact \(D_3\) | \(2/9,\ 67/243,\ 1/3\) |
| Stability certificate | \(74/225\) |
| Polarisation witnesses | 24, 76, 96 |
| Diagonal permanent | 3,746 |

The extreme-eigenvalue criterion, dimension-three determinant equivalence, dimension-four trace argument, tight-frame reflection premise, positive-definite congruence domain, and terminology for integer matrices invertible over \(\mathbb Q\) are correct.

The unbounded ratio concerns the coupled \(e^M\) estimate. Its lower-bound direction remains valid.

I also retrieved and inspected the pinned upstream sources.

- [#1586 sharp GTZ result](https://github.com/1337isnot1337/solved-conjectures/blob/38d72eefac0782c1bb152d478cb554e1c6a89399/results/gtz-real-submatrices/sharp.md) confirms the restricted equal-norm minimax quantifier and Evko's normalised \(9/50\) bound.
- [#1702 stability result](https://github.com/1337isnot1337/solved-conjectures/blob/03084149a16cc3adbdf74ca211de0dcc5cf89b0b/results/bapat-gurvits-stability/README.md) and [Householder construction](https://github.com/1337isnot1337/solved-conjectures/blob/03084149a16cc3adbdf74ca211de0dcc5cf89b0b/results/bapat-gurvits-stability/check_stability.py#L215-L231) support the stated attribution and local specialisation.
- [#1707 quantum Schrijver bounds](https://github.com/1337isnot1337/solved-conjectures/blob/86d81b14a0c01e4d42e9693406113836e0678f85/results/quantum-schrijver/bounds.md) confirms the congruence duality, coupled lower estimate and unbounded upper approximation ratio.

The attribution is substantively honest.

### Axis 6 — Release script and public hygiene

**Result: Partial PASS, with M1 and m4 outstanding.**

I checked shell syntax and exercised the missing-tool decision branches using isolated, non-writing shell harnesses.

| `lake` | `leanchecker` | Mode | Exit | Reported status |
|---|---|---|---:|---|
| Missing | Missing | Default | 1 | Error |
| Missing | Missing | Partial | 0 | Partial |
| Present | Missing | Default | 1 | Error |
| Present | Missing | Partial | 0 | Partial |
| Present | Present | Default | 0 | Full success |
| Present | Present | Partial | 0 | Partial-mode completion |

Additional checks confirmed:

- `--allow-partial` never reaches the full-success message.
- Sanitizer compilation includes `-fno-sanitize-recover=all`.
- Nonempty sanitizer stderr is rejected.
- Public theorem set comparison rejects duplicates, omissions and extras.
- No leaked absolute local paths or identifiable internal tracking codes were found in the tracked files.
- The manifest contains zero external packages.
- The Lean toolchain is pinned to `leanprover/lean4:v4.36.0`.
- `.gitignore` excludes generated Lean, Python and compiled artifacts.

## 4. Audit limitations

The strict read-only requirement precluded executing `check.sh` unchanged because it creates temporary files, builds Lean outputs and opens a lockfile. I independently executed its substantive checks using read-only source elaboration, existing Lean build artifacts, in-memory C compilation and in-memory mutation execution.

Fresh kernel replay succeeded against the existing `.olean`. Direct elaboration of the committed source and an independent source-level audit of all 154 public and private theorem declarations also succeeded.

The default LeakSanitizer exit check encountered a sandbox restriction. ASan and UBSan completed successfully with leak detection disabled.

---

## 5. Final verdict

# FAIL

**The mathematical certificate is credible and independently reproducible.** The release nevertheless fails the requested strict acceptance standard because the private-theorem audit silently omits its intended targets and the empirical verdict logic can report success despite failure of the documented gate.

Correct M1 and M2 before release, address the coverage and validation discrepancies, and repeat the complete unmodified release script in an environment supporting normal sanitizer operation.