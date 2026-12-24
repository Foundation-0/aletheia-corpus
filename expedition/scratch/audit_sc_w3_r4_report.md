# Independent adversarial audit

**Final verdict: FAIL**

The exact certificate, Lean proofs, C11 arithmetic, mutation results, and published empirical results withstand independent verification. However, I found a reproducible silent arithmetic error in the empirical verifier for accepted integer inputs, additional statistical validation defects, and an overgeneralised mathematical statement.

None of these findings invalidates the committed certificate or changes the reported default-seed empirical results.

## 1. Release snapshot

| Check | Result |
|---|---|
| Commit | `fcc2f214764268b6b5358d68db9d53f92a48e20e` |
| Tracked files | **14/14 inspected** |
| Total lines | 5,338 |
| Changes against `origin/main` | 14 additions, 0 modifications, 0 deletions |
| Working tree | Clean before and after audit |
| `git diff --check` | PASS |
| Certificate SHA-256 | `c5b19feb421b277e2249cdf7ee29e2e060d0f9f74ffd967da748b8633b599370` |

All 14 requested files were inspected, including the Lean configuration, manifest, toolchain pin, and `.gitignore`.

The audit was strictly read-only. No files were created, edited, or deleted.

---

## 2. Findings by severity

| Severity | Count |
|---|---:|
| CRITICAL | 0 |
| MAJOR | 1 |
| MINOR | 4 |
| NIT | 3 |

### CRITICAL

No critical findings.

### MAJOR

#### M1. Silent integer overflow corrupts accepted positive-definite inputs

**Location:** `python/stage1_cpu_probes.py:49-57,384-388,423-428`

The input validator accepts real integer arrays. The symmetry validator converts them to `float64` locally, but the caller subsequently performs arithmetic in the original dtype.

```python
A1_sym = 0.5 * (A1 + A1.T)
A2_sym = 0.5 * (A2 + A2.T)
```

The addition can overflow before multiplication by `0.5`.

I reproduced this using two valid SPD matrices:

```python
A = np.diag([130, 5]).astype(np.uint8)
B = np.array([[6, 2], [2, 3]], dtype=np.uint8)
```

Both inputs pass validation. The first diagonal entry of the symmetrised `A` becomes `2` because `130 + 130` wraps to `4`.

| Quantity | Accepted `uint8` input | Correct `float64` input |
|---|---:|---:|
| \(D_2\) | 36 | 420 |
| \(\log D_2\) | 3.583519 | 6.040255 |
| \(M\) | 3.443765 | 5.907706 |
| \(\Gamma-M\) | 0.008273 | 0.076439 |
| Raw uncoupled gap | +0.028171 | −0.773190 |

Every subsequent inequality check passes on the corrupted matrices.

**Remediation:** Convert inputs to `float64` before any arithmetic, validate the converted arrays, and use those arrays throughout. Add regression tests covering signed and unsigned narrow integer types, `float16`, and nonrepresentable conversions.

The default probes generate `float64` matrices, so their published results remain valid.

### MINOR

#### m1. Pearson correlation validation is scale-dependent and can accept constant vectors

**Location:** `python/stage1_cpu_probes.py:464-475`

The absolute denominator threshold `1e-15` is unsuitable for identifying constant vectors.

I reproduced three failures.

| Input | Observed behaviour | Correct behaviour |
|---|---|---|
| Identical `[1,2,3] × 10⁻⁸` vectors | Raises constant-vector error | \(r=1\) |
| Constant `np.full(300, 0.1)` against `np.arange(300)` | Returns `0.0` | Undefined correlation |
| Identical `[1,2,3] × 10²⁰⁰` vectors | Returns `NaN` | \(r=1\) |

**Remediation:** Detect constant inputs directly before centring, independently rescale each vector before norm computation, and require a finite result.

#### m2. Spearman ranking introduces false ties for large integers

**Location:** `python/stage1_cpu_probes.py:478-499`

The average-rank algorithm is correct for the published floating-point samples. Its unconditional conversion to `float64` can nevertheless merge distinct integer observations.

Reproduced with:

```python
x = np.array([2**53, 2**53 + 1, 2**53 + 2])
y = np.arange(3)
```

Observed ranks were `[0.5, 0.5, 2.0]`, producing \(\rho=0.8660254\). The correct ranks are `[0,1,2]` and \(\rho=1\).

**Remediation:** Sort and compare values in their original supported numeric dtype. Store the resulting midranks in `float64`.

#### m3. The Sylvester symmetry statement omits the column-cardinality hypothesis

**Location:** `STUDY.md:91`

The statement begins with “For any column subset \(J\)” and concludes that the corner spectrum is symmetric about zero.

The lower-half sign identity holds for arbitrary \(J\). Spectral reflection in this argument requires \(|J|=r\).

For example, take \(H_4\), \(r=2\), and \(J=\{0\}\). Normalising the selected column gives

\[
A=D=
\begin{pmatrix}
-1/2&1/2\\
1/2&-1/2
\end{pmatrix}.
\]

Its spectrum is \(\{-1,0\}\), which is asymmetric.

**Remediation:** Replace the opening quantifier with “For any \(r\)-element column subset \(J\) of the Sylvester Hadamard matrix \(H_{2r}\).”

All implemented FWHT regimes satisfy this missing hypothesis.

#### m4. The lockfile override accepts unsuitable filesystem objects

**Location:** `check.sh:31,94-106`

The default lock is appropriately scoped, and append-mode opening avoids truncating existing contents. However, the override rejects only symlinks and directories.

An existing FIFO can block the shell during `exec 9>>`, before `flock` runs. The separate path inspection and opening also leave a race if an untrusted process controls the lock directory.

**Remediation:** Require an existing override target to be a regular file. Document that its parent directory must be trusted. For stronger guarantees, use an atomic no-follow open and validate the opened descriptor.

### NIT

#### n1. The Probe 2 Markdown table has inconsistent column counts

**Location:** `STUDY.md:103-107`

The header contains unescaped vertical bars in `Max $|\cdot|$`, yielding ten Markdown cells against eight separator and data cells.

**Remediation:** Use `Max $\lvert\cdot\rvert$` to preserve the eight-column table.

#### n2. The variance identity needs a more precise upstream citation and definition

**Location:** `STUDY.md:8,67`

The cited Python lines establish the reflected-basis construction. The upstream variance theorem appears in the accompanying mathematical proof. The local text also uses \(K_i\) without defining its probability distribution.

**Remediation:** Cite the [upstream stability proof](https://github.com/1337isnot1337/solved-conjectures/blob/03084149a16cc3adbdf74ca211de0dcc5cf89b0b/results/bapat-gurvits-stability/stability.md) alongside the construction, define \(K_i\) as the corresponding monomial exponent, and distinguish the upstream exponential bound from the stronger rational sufficient condition checked locally.

#### n3. The FWHT column-order terminology is inaccurate

**Location:** `python/stage1_cpu_probes.py:124-130`

The first Sylvester columns are described as “low-sequency.” Natural Sylvester ordering differs from Walsh sequency ordering. Column 1, for example, alternates signs on every row.

**Remediation:** Describe them as the first natural-order Sylvester columns. Preserve the existing sampling procedure to retain reproducibility.

---

## 3. Verification summary across all six axes

### Axis 1 — Lean mathematical soundness and coverage

**Result: PASS**

I checked the committed source directly with Lean 4.36.0, inspected its elaborated environment, and performed independent kernel replay.

| Verification | Result |
|---|---:|
| Public source theorems | 152 |
| Private source theorems | 2 |
| Unique public elaborated theorems | 152 |
| Unique public axiom-driver entries | 152 |
| Missing public theorems | 0 |
| Duplicate entries | 0 |
| Public theorems depending on axioms | 0 |
| Private helpers depending on axioms | 0 |
| Module declarations inspected | 706 |
| Locally declared axioms or opaque declarations | 0 |
| Forbidden tokens | 0 |
| Trailing-whitespace lines | 0 |
| Direct source elaboration | PASS |
| `leanchecker --fresh HollowMixedDisc.Basic` | **RC=0** |

The existing compiled module and committed source both matched their recorded Lake hashes.

#### Mathematical anti-vacuity assessment

- `Basic.lean:15-41,230-269` defines meaningful ring structures and constructs the integer instance.
- `Basic.lean:284-446` proves soundness of its polynomial normalisation procedure. Equality compares actual normalised monomial lists, so sorting-key collisions cannot manufacture false proofs.
- `Basic.lean:452-504` derives the block equations from `BlockRing.Tight`.
- `Basic.lean:529-532` proves the eigenvector transport equation. It does not prove that the transported vector is nonzero. `STUDY.md:25` correctly supplies the additional real-variable argument.
- `Basic.lean:945-949,1034-1038` proves the characteristic-polynomial evaluation identities under the explicit `Tight` premises.
- `Basic.lean:1232-1245` proves congruence scaling without requiring an invertible transformation.
- `Basic.lean:1568-1578,1590-1605` proves the parametric scaled discriminant formula and cleared natural-number blowup inequality.

I found no inconsistent premises, vacuous principal theorems, hidden axioms, or opaque proof substitutions.

The coverage matrix at `STUDY.md:113-125` accurately separates representative Lean witnesses, finite exhaustive computation, and external analytic identifications.

### Axis 2 — ISO C11 safety and output integrity

**Result: PASS**

Both GCC and Clang accepted the source under strict C11 diagnostics, including an additional `-Wvla` check.

No `__int128`, VLAs, GNU statement expressions, or floating-point verification arithmetic were found.

#### Signed-overflow analysis

The following are conservative absolute bounds for the committed fixed witnesses.

| Operation family | Source lines | Bound |
|---|---|---:|
| Icosahedral quadratic-ring accumulations | `370-401` | \(<10^3\) |
| Conference and FWHT block products | `404-468,539-639` | \(<10^3\) |
| Quartic convolution and reduction | `177-191,470-495` | \(<2.2\times10^4\) |
| Rational bracket arithmetic | `497-525` | \(50,000,000,111,812,804\) |
| Paired \(4\times4\) determinant | `527-537` | \(24\cdot13^4=685,464\) |
| Pythagorean products | `641-678` | \(<10^3\) |
| Quadratic-ring blowup and congruence | `680-791` | \(<1.4\times10^9\) |
| Householder congruence and \(D_3\) | `793-903` | \(<8.3\times10^8\) |
| Fraction intermediate cross-products and sums | `85-116` | \(<2\times10^{18}\) |

All lie below `INT64_MAX = 9,223,372,036,854,775,807`.

Additional checks:

- `45-48` guards `INT64_MIN` before negation.
- `50-58` uses division-based integer square-root comparisons.
- `71-83` protects fraction sign normalisation.
- `1074-1099` validates `strtol`, range, consumption, and iteration limits.
- `1069-1071` checks stream errors and flush failure.

The generic arithmetic helpers depend on these fixed-input bounds. They are unsuitable as unrestricted arbitrary-input checked arithmetic routines.

#### Dynamic JSON integrity

I traced the emitted mathematical fields back through `CertResults` to their computations.

| Field group | Computation lines |
|---|---|
| Conference scalar and triple counts | `404-468` |
| Quartic residuals and constants | `474-495` |
| Brackets and lifts | `497-525` |
| FWHT scales and conditioning values | `564-639` |
| Pythagorean scales and conditioning values | `647-678` |
| Headline and parametric quantities | `709-789` |
| Squared congruence determinants | `756-758,876-878` |
| Variance and commutators | `824-844` |
| Pooled determinant | `860-864` |
| Polarisation and permanent | `888-903` |

**No hardcoded mathematical JSON result was found.** Fixed witness inputs, bracket endpoints, and expected-value checks are appropriately distinguished from emitted results.

The in-memory C execution produced byte-identical JSON at `-O3`, including 2,000 iterations, and under ASan/UBSan instrumentation with empty stderr.

### Axis 3 — Exact-Q Python and mutation suites

**Result: PASS**

The verifier contains zero floating-point literals and zero bare assertions. All arithmetic divisions in the proof path operate on `Fraction` values.

| Test | Result |
|---|---|
| `-I -B` | Byte-identical |
| `-I -O -B` | Byte-identical |
| `-I -B -W error` | Byte-identical |
| Original certificate verification | PASS |
| Missing final newline | Rejected |
| Extra trailing whitespace | Rejected |
| CRLF substitution | Rejected |
| Inline mutants | **16/16 killed** |
| Source mutants | **20/20 killed** |
| Unrelated-diagnostic negative control | Correctly rejected |

The inline faults at `python/verify_hollow_mixed_disc.py:258-262,321-352,380,408-410,473-475,545-546,606-620,631-708` alter live verification paths.

The source mutation harness at `python/run_mutation_suite.py:43-79,92-112` requires both a failing subprocess and an invariant-specific final `ValueError` line. It checks the diagnostic prefix and expected substring, rather than requiring complete string equality.

I independently executed all 20 source mutations in isolated subprocesses using in-memory source copies. Every mutant produced its intended diagnostic.

### Axis 4 — Stage-1 CPU probes

**Result: FAIL on input robustness. Published numerical results reproduced.**

#### Probe 1

I independently regenerated the FWHT column selections, implemented the greedy costs with Python integers, and checked nonsingularity using fraction-free Bareiss determinants.

| \(r\) | Contiguous nonsingular | Random-best-two nonsingular | Greedy nonsingular | Greedy exact orthogonal blocks |
|---:|---:|---:|---:|---:|
| 4 | 27/100 | 81/100 | 100/100 | 100/100 |
| 8 | 1/100 | 50/100 | 25/100 | 25/100 |
| 16 | 0/100 | 30/100 | 2/100 | 2/100 |

All 300 independently selected greedy halves agreed with the implementation.

The integer accumulation guard at `python/stage1_cpu_probes.py:181-194` is sufficient. The largest possible accumulated cost in the tested regimes is bounded by \(r^3\le4096\).

The reported bimodal behaviour is genuine. Every nonsingular greedy FWHT block in these samples achieves the exact \(1/2\) ceiling.

All seven published mean lifts reproduced:

| Regime | Independent lift |
|---|---:|
| GHA \(r=3\) | +61.93% |
| GHA \(r=4\) | +116.07% |
| GHA \(r=8\) | +223.04% |
| GHA \(r=16\) | +272.71% |
| FWHT \(r=4\) | +288.71% |
| FWHT \(r=8\) | +278.56% |
| FWHT \(r=16\) | +157.48% |

The reported Gram eigendecomposition counts are accurate for the individual selection methods. The greedy method additionally incurs its partition computation.

#### Probe 2

I independently verified the closed forms and recomputed the 100-seed sweep using scalar formulas derived from the sampled eigenvalues and relative rotation angles.

| Diagnostic | Pearson pinching | Spearman pinching | Pearson pooled | Pearson commutator | All-three pass |
|---|---:|---:|---:|---:|---:|
| Raw uncoupled | 0.1242 | 0.0678 | 0.3891 | −0.0147 | 0/100 |
| Coupled Bethe | 0.4359 | 0.3993 | 0.2563 | 0.5533 | 73/100 |
| Congruence duality | 0.5344 | 0.6383 | 0.4068 | 0.6263 | 100/100 |

The matched commuting null reuses the same sampled eigenvalues and aligns the eigenbases, as claimed.

The distinction between the two coupled diagnostics is mathematically correct:

\[
\Gamma-M=0
\]

on commuting pairs, while

\[
\log D_2-M
\]

can attain \(\log 2\), including at \(A_1=A_2=I/2\).

The resolvent-based converse proof at `STUDY.md:99` is valid for real symmetric positive-definite \(2\times2\) inputs.

#### Residual bounds

| Residual | Reproduced maximum | Published upper bound | Result |
|---|---:|---:|---|
| Frame/involution | \(1.9968471321\times10^{-12}\) | \(2.00\times10^{-12}\) | PASS |
| Direct hollowness | \(1.9968471321\times10^{-12}\) | \(2.00\times10^{-12}\) | PASS |
| Spectral reflection | \(1.1213252549\times10^{-14}\) | \(1.13\times10^{-14}\) | PASS |
| Commuting duality | \(8.8817841970\times10^{-15}\) | \(8.89\times10^{-15}\) | PASS |
| Commuting pinching | \(1.1777512992\times10^{-14}\) | \(1.18\times10^{-14}\) | PASS |

The documented four-decimal sweep intervals enclose the independently computed extrema.

### Axis 5 — Cross-artifact consistency and mathematical precision

**Result: PASS for certificate arithmetic, with documentation corrections required.**

Independent determinant-permutation calculations, Householder reconstruction, and rational evaluations confirmed the following values.

| Witness | Verified result |
|---|---|
| Icosahedral triple classes | 10 positive, 10 negative |
| Positive-class minimum squared singular value | \((5-\sqrt5)/10\) |
| Negative-class minimum squared singular value | \((5-2\sqrt5)/10\) |
| Paired determinant | 12,364 |
| FWHT complementary pairs | 35 |
| FWHT zero blocks | 2 |
| Pythagorean conditioning | \(1/5,\ 1/2\) |
| Headline \(D_2\) | \(67073/262144\) |
| Headline gap | \(34305/262144\) |
| Headline ratio | \(67073/32768\) |
| \(D_3\) hierarchy | \(2/9<67/243<1/3\) |
| Variance identity | \(2/3+4/3=2\) |
| Stability expression | \(74/225\) |
| Commutator squared norms | 7,776 each |
| Congruence determinant squares | 9 and 4 |
| Polarisation values | 24, 76, 96 |
| Permanent | 3,746 |

The extreme-eigenvalue separation criterion, hollow \(3\times3\) determinant equivalence, \(4\times4\) trace argument, positive-definite congruence domain, and integer transformation terminology are correct.

The coupled Bethe blowup is correctly distinguished from the uncoupled empirical diagnostic.

The remaining mathematical correction is finding m3.

### Axis 6 — Release script, attribution and public hygiene

**Result: PASS for release-gate logic, with lockfile hardening recommended.**

| Requirement | Result |
|---|---|
| Shell syntax | PASS |
| Default missing `lake` | Exit 1 |
| Default missing `leanchecker` | Exit 1 |
| Partial missing-tool mode | Explicit partial status |
| Partial mode with all tools available | No full-success banner |
| Nonrecovering sanitizers | Present |
| Empty sanitizer stderr enforcement | Present |
| Elaborated public theorem-set comparison | Present |
| Duplicate rejection | Present |
| Private-helper axiom inspection | Present |
| Default lock spans build, audit and replay | Present |
| Nontruncating lock acquisition | Present |
| Absolute local paths in tracked artifacts | None found |
| Internal tracking codes | None identified |
| Final Git status | Clean |

The upstream pull-request titles and merge commits were independently confirmed against GitHub.

- [#1586 — Sharp GTZ bound for six equal-norm rows](https://github.com/1337isnot1337/solved-conjectures/pull/1586) matches the cited restricted minimax theorem and Evko normalisation.
- [#1702 — Dimension-free Bapat–Gurvits stability](https://github.com/1337isnot1337/solved-conjectures/pull/1702) matches the general stability theorem and reflected-basis construction.
- [#1707 — Quantum Schrijver and Bethe bounds](https://github.com/1337isnot1337/solved-conjectures/pull/1707) matches the congruence-duality and coupled blowup results.

Attribution is substantively honest.

---

## 4. Read-only verification limitations

The read-only requirement prevented executing the unmodified `check.sh` end to end because it creates temporary files, a build lock, and build artifacts.

I instead performed the following independent checks:

- Direct Lean source elaboration and kernel replay against the existing hash-matched compiled module.
- In-memory execution of source mutations.
- Strict GCC compilation checks and in-memory LLVM execution of the C verifier.
- ASan/UBSan-instrumented in-memory execution using JIT-compatible global registration and disabled leak detection.
- Isolated shell control-flow tests for missing-tool and partial-mode behaviour.
- Full NumPy empirical execution and independent numerical reconstruction.

Consequently, the exact on-disk sanitizer executable and complete release-script invocation remain independently untested in their original execution form.

## 5. Final assessment

| Axis | Assessment |
|---|---|
| Lean soundness and anti-vacuity | **PASS** |
| C11 safety and computed outputs | **PASS** |
| Exact-Q Python and mutations | **PASS** |
| Stage-1 empirical implementation | **FAIL** |
| Cross-artifact mathematical consistency | **PASS WITH CORRECTIONS** |
| Release script and hygiene | **PASS WITH NITS** |

**Final verdict: FAIL.**

The release-blocking finding is M1, which silently produces incorrect mathematical results for accepted SPD inputs. The certificate itself and the reported default empirical results remain independently corroborated.

No files were modified.