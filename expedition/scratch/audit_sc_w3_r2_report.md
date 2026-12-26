# Independent read-only audit

**Final verdict: FAIL**

The exact certificate is numerically consistent, the Lean kernel checks succeed, and the default empirical results reproduce. However, several material mathematical coverage claims are inaccurate, and the verification infrastructure contains demonstrable false-positive paths.

No tracked or untracked files were modified.

## 1. Release snapshot

| Property | Verified result |
|---|---|
| Commit | `d97507f25a0a8b78b7b92bc799cba36ed9c456f5` |
| Parent | `5483bcc55d7a7264bc3e923153d75f2ccd187078` |
| Parent equals `origin/main` | Yes |
| Tracked study files | 14/14 inspected |
| Total lines | 5,047 |
| Added / modified / deleted files | 14 / 0 / 0 |
| Initial and final Git status | Clean |
| `git diff --check` | **FAIL** — extra blank line at EOF |

The certificate is 3,435 bytes with SHA-256:

```text
c5b19feb421b277e2249cdf7ee29e2e060d0f9f74ffd967da748b8633b599370
```

---

## 2. Findings by severity

### CRITICAL

**None identified.**

I found no invalid Lean proof, reachable signed integer overflow in the committed C calculations, fabricated certificate value, or incorrect headline numerical witness.

### MAJOR

#### M1. README reverses the direction of the disproved Bethe inequality

**Location:** `README.md:3`

The README states that noncommuting inputs break the coupled Bethe **lower bound**.

The actual established inequalities are

\[
e^{M(A)}\le e^{\Gamma(A)}\le D(A).
\]

The divergent ratio

\[
D(A)e^{-M(A)}\longrightarrow\infty
\]

disproves a dimension-dependent **upper approximation bound** on \(D(A)\) in terms of \(e^{M(A)}\). It is entirely consistent with the lower bound.

This contradicts both `STUDY.md:9,99` and the [upstream Theorems 2 and 3](https://github.com/1337isnot1337/solved-conjectures/blob/86d81b14a0c01e4d42e9693406113836e0678f85/results/quantum-schrijver/bounds.md).

**Remediation:** State that the coupled Bethe lower estimate remains valid, while its proposed upper approximation factor is unbounded. Explain that congruence optimization restores a dimension-dependent approximation guarantee.

#### M2. The coverage matrix overstates the algebraic generality of Lean

**Locations:** `STUDY.md:118,123`; `lean/HollowMixedDisc/Basic.lean:21–33,798–799,945–949,1034–1038,1110–1111,1232–1245`

The coverage matrix claims reflection and mixed-discriminant laws over **any `RingOps`**.

The actual declaration hierarchy distinguishes:

- `RingOps`, which permits noncommutative multiplication.
- `CommRing`, which additionally requires multiplication to commute.

Both reflection theorems and the mixed-discriminant congruence theorems are parameterized by `CommRing`.

This distinction is mathematically essential. For example, take noncommuting elements \(a,b\) and diagonal matrices

\[
X=\operatorname{diag}(a,1),\qquad
Y=\operatorname{diag}(b,1).
\]

Then the implemented determinant gives \(\det(XY)=ab\) and \(\det(YX)=ba\), which can differ.

**Remediation:** Replace both occurrences of “any `RingOps`” with “any `CommRing`”. Retain separate `BlockRing` coverage for the noncommutative block identities.

#### M3. Source mutation harness can accept incorrect exception diagnostics

**Locations:** `python/run_mutation_suite.py:59–71`; `STUDY.md:11,134`; `README.md:7`

The harness independently searches the entire stderr stream for:

```python
"ValueError: Verification failed:"
expected_diag
```

Python tracebacks reproduce the offending source line, which frequently contains the expected diagnostic string. Consequently, the actual exception message can be unrelated.

I tested this adversarially in memory by replacing the exception message with a generic unrelated diagnostic while retaining the original mutation sites.

| Test | Harness accepts | Actual correct diagnostics |
|---|---:|---:|
| Original 20 source mutants | 20/20 | 20/20 |
| Deliberately incorrect diagnostic | **19/20** | **0/20** |

For example, the S03 traceback contains the expected string in the displayed `require(...)` call even when the final exception is:

```text
ValueError: Verification failed: unrelated diagnostic
```

The current mutants genuinely fail as intended. The harness does not reliably enforce that property.

**Remediation:** Validate the final exception line itself, requiring the expected exception type, verification prefix and invariant-specific message in that line. Add a negative-control mutation that deliberately raises an unrelated `ValueError`.

#### M4. Strict `--verify` can be bypassed through accepted CLI combinations

**Location:** `python/verify_hollow_mixed_disc.py:803–830`

Ordinary `--verify certificate.json` correctly performs a raw byte comparison. However, several accepted invocations bypass meaningful verification.

| Invocation | Observed behavior |
|---|---|
| `--verify ""` | Exits zero without reading a certificate |
| `--mutate --verify README.md` | Exits zero after mutations, ignoring verification |
| `--write X --verify X` | Writes the expected bytes before comparing them |

The third behavior was confirmed using mocked filesystem operations without modifying any file.

**Remediation:** Make `--write`, `--verify`, `--mutate` and output modes mutually exclusive where appropriate. Reject empty paths and test argument presence using `is not None`.

#### M5. Axiom coverage extraction silently ignores valid Lean theorem declarations

**Location:** `check.sh:121–148`

The theorem extractor recognizes an ASCII-only subset of Lean identifiers.

I tested the extractor in memory with the additional valid Lean declaration:

```lean
theorem π : True := True.intro
```

Lean accepted this declaration. The extraction logic still reported `152/152` with zero omissions against the unchanged driver.

The committed source itself has complete coverage. The release gate cannot guarantee that coverage for all valid future declarations.

**Remediation:** Obtain declarations through Lean's parser or elaborated environment, filtering the module's public theorem declarations. Alternatively, make unsupported declaration syntax a hard failure and add regression tests for Unicode identifiers, modifiers and multiline declarations.

---

### MINOR

#### m1. Partial mode can print the full-success banner

**Location:** `check.sh:184–207`

I exercised the release script's control flow with in-memory tool stubs.

| Available tools | Mode | Result |
|---|---|---|
| Neither | Default | Exit 1 |
| Only Lake | Default | Exit 1 |
| Neither | Partial | Partial success |
| Only Lake | Partial | Partial success |
| Both | Partial | **`ALL CHECKS PASSED.`** |

The final branch checks only `SKIPPED_CHECKS`.

This violates the requested unconditional guarantee that `--allow-partial` never prints the full-success banner.

**Remediation:** Include `ALLOW_PARTIAL` in the final reporting condition and distinguish explicitly requested partial mode from a default full release run.

#### m2. Default Lean lock does not serialize concurrent releases

**Location:** `check.sh:29–31,90–100,154–157,186`

The default lock resides inside a newly created per-invocation temporary directory. Concurrent invocations therefore acquire distinct locks while operating on the same `lean/.lake` build tree.

The temporary path is isolated safely, but the lock does not provide cross-process exclusion by default.

**Remediation:** Use a stable lock path scoped to the canonical Lean project directory, or give each invocation a separate build directory. Prefer holding the same lock across build, axiom audit and replay.

#### m3. Empirical median is distorted by premature rounding

**Locations:** `python/stage1_cpu_probes.py:501–513,549–575`; `STUDY.md:109`

The script rounds individual correlations to four decimal places before computing sweep statistics.

An independent calculation using unrounded correlations produced:

| Coupled DRQ statistic | Value |
|---|---:|
| Unrounded median | 0.44714336… |
| Correct four-decimal median | **0.4471** |
| Reported median | **0.4472** |

All three sweep pass counts remain correct.

**Remediation:** Preserve full precision throughout aggregation and round only the final serialized statistics. Update the reported median.

#### m4. Residual serialization uses nearest rounding rather than outward rounding

**Locations:** `python/stage1_cpu_probes.py:316–320,525–530`; `STUDY.md:79`

The independently reproduced maxima were:

| Residual | Actual observed maximum | Serialized value |
|---|---:|---:|
| Direct hollowness | \(1.9968471320908066\times10^{-12}\) | \(1.9968\times10^{-12}\) |
| Spectral reflection | \(1.1213252548714081\times10^{-14}\) | \(1.1213\times10^{-14}\) |

Both serialized values underestimate the actual observed maxima.

The broader bounds in `STUDY.md:79`, namely \(2.00\times10^{-12}\) and \(1.13\times10^{-14}\), are valid outward bounds. The shorter observations should use approximate equality.

**Remediation:** Serialize full-precision maxima or apply directed upward rounding when presenting upper bounds. Use `≈` for rounded empirical observations.

#### m5. Spectral asymmetry exception starts at dimension five

**Location:** `STUDY.md:29`

The text introduces the interior-asymmetry obstruction at \(r\ge4\).

For a hollow symmetric \(4\times4\) matrix with ordered eigenvalues, trace zero implies

\[
\lambda_1+\lambda_4=0
\quad\Longrightarrow\quad
\lambda_2+\lambda_3=0.
\]

Consequently, balanced extreme eigenvalues already force full spectral symmetry in dimension four.

The stated obstruction becomes possible at dimension five.

**Remediation:** Change the threshold to \(r\ge5\) and explicitly record the dimension-four exception.

#### m6. Incorrect transcendental identification in the trust boundary

**Location:** `STUDY.md:145`, compared with `STUDY.md:41`

The trust boundary describes \(\sin(\pi/5)\) as matching the positive root of

\[
\alpha^4-5\alpha^2+5=0.
\]

The correct identification is

\[
\alpha=2\sin(\pi/5)
=\sqrt{\frac{5-\sqrt5}{2}}.
\]

The polynomial also has two positive roots. The intended one is the smaller positive root.

**Remediation:** Correct the factor of two and specify the root interval or smaller-positive-root condition.

#### m7. Upstream attribution needs finer witness-level distinctions

**Locations:** `STUDY.md:5–9`; `README.md:5`

I verified all three upstream merge commits against the available local Git history of `1337isnot1337/solved-conjectures`.

- [#1586](https://github.com/1337isnot1337/solved-conjectures/blob/38d72eefac0782c1bb152d478cb554e1c6a89399/results/gtz-real-submatrices/sharp.md) establishes the restricted sharp GTZ result and paired-block analysis.
- [#1702](https://github.com/1337isnot1337/solved-conjectures/blob/03084149a16cc3adbdf74ca211de0dcc5cf89b0b/results/bapat-gurvits-stability/check_stability.py#L215-L231) contains the general Householder-based construction.
- [#1707](https://github.com/1337isnot1337/solved-conjectures/blob/86d81b14a0c01e4d42e9693406113836e0678f85/results/quantum-schrijver/bounds.md) contains the stated Bethe family and variational results.

I could not substantiate the attribution of the specific icosahedral witness to the cited #1586 result directory. Likewise, the fixed real Householder vector \((1,1,1)\) is a valid specialization of the upstream construction, while the upstream checker generates randomized vectors.

The cited Theorem 2 establishes equality for commuting inputs. Its converse in dimension two requires an additional argument.

**Remediation:** Distinguish upstream theorems, upstream constructions and locally selected specializations. Add direct immutable links and a short proof of the dimension-two converse.

#### m8. Standalone C emitter ignores output failures

**Locations:** `src/hollow_mixed_disc_cert.c:950–1068,1099–1100`

Every JSON field is dynamically populated, but the emitter never checks `fprintf`, `fflush` or `ferror`.

An in-memory execution with an unwritable stdout descriptor returned exit code zero and empty stderr.

The release script's subsequent byte comparison catches truncated output, but standalone execution can incorrectly indicate success.

**Remediation:** Check final flushing and stream error status, returning nonzero if certificate emission fails.

#### m9. Empirical helper validation is incomplete

**Locations:** `python/stage1_cpu_probes.py:56–60,128–145,329–374`

Trial-count validation works. Individual mathematical helpers nevertheless accept inputs outside their documented domains.

For example, `exact_n2_bethe_quantities` accepted both:

- A pair of \(3\times3\) identity matrices.
- A nonsymmetric \(2\times2\) matrix paired with the identity.

The rank helper also converts entries using `int(...)`, potentially truncating noninteger inputs.

These issues do not affect the committed default generators.

**Remediation:** Validate shape, finiteness, symmetry, integer dtype and compatible dimensions at helper boundaries.

#### m10. FWHT tie-breaking guarantee is narrower than the overall selector

**Locations:** `python/stage1_cpu_probes.py:143–175`; `STUDY.md:79`

The integer greedy partition is genuinely exact and deterministic. The subsequent selection between complementary halves uses floating-point Gram scores.

In the reproduced \(r=4\) trials, the two halves were mathematically tied at the optimal ceiling, yet the floating comparison selected the second half in 38 of 100 trials.

This does not alter the reported conditioning means or nonsingularity rates.

**Remediation:** Describe deterministic tie-breaking specifically as a partition property. If deterministic selected indices are promised, introduce an exact comparison or certified tie rule for the final selection.

---

### NIT

#### N1. Extra blank line at EOF

**Location:** `lean/HollowMixedDisc/Basic.lean:1692`

`git diff --check HEAD^ HEAD` reports:

```text
new blank line at EOF.
```

No trailing spaces or tabs were found.

**Remediation:** Remove the surplus final blank line.

#### N2. Integer helpers have unstated bounded-input assumptions

**Location:** `src/hollow_mixed_disc_cert.c:50–57,71–76`

`i64_isqrt_exact` squares `r + 1` without a general overflow guard. `frac_make` can negate `INT64_MIN` before reaching the guarded absolute-value helper.

Neither case is reachable with the committed witnesses. Square-root inputs are exclusively 4 and 25, and the executed fraction denominators are safely bounded.

**Remediation:** Document the restricted domain or harden these helpers with division-based square-root comparisons and explicit minimum-integer guards.

#### N3. Clarify the algebraic scope of the blowup theorem

**Locations:** `STUDY.md:124,145`; `lean/HollowMixedDisc/Basic.lean:1568–1578,1590–1605`

Lean separately proves the scaled mixed-discriminant formula and the cleared natural-number inequality. The logarithmic variational evaluation and its identification with \(2e^M=1/k\) remain external analytic arguments.

The trust boundary generally acknowledges this, but the coverage row could be more precise.

**Remediation:** Describe the Lean result as the cleared polynomial inequality conditional on the analytic Bethe identification.

---

## 3. Verification summary across all six axes

### Axis 1 — Lean mathematical soundness

**Result: Kernel PASS, coverage claims FAIL**

| Check | Result |
|---|---|
| Lean version | 4.36.0 |
| Pure `Init` imports | PASS |
| Mathlib dependencies | None |
| Forbidden proof tokens | None |
| Opaque or unsafe shortcuts | None found |
| Public theorems | 152 |
| Private theorems | 2 |
| Unique axiom-driver entries | 152 |
| Missing public theorems | 0 |
| Duplicate driver entries | 0 |
| Axiom-free public theorems | 152/152 |
| Direct source elaboration | RC 0 |
| Fresh source elaboration with appended axiom queries | 152/152 |
| `leanchecker --fresh HollowMixedDisc.Basic` | RC 0 |

I inspected the polynomial normalization and soundness proof, integer ring construction, extension-ring multiplication, matrix operations, determinant definitions, polarisation and concrete witness declarations.

No vacuous theorem or inconsistent premise was identified.

In particular:

- `Basic.lean:452–504` genuinely derives the block involution equations from tightness.
- `Basic.lean:529–532` proves the algebraic transport equation. It does not assert that transport is nonzero.
- `Basic.lean:945–949,1034–1038` correctly proves dimension-two and dimension-three reflection with tightness.
- `STUDY.md:23–28` correctly explains tightness and the real nonzero-transport condition.
- `Basic.lean:1379–1440` establishes the representative icosahedral frame and complementary characteristic polynomials.
- `Basic.lean:1472–1520` provides representative FWHT and Pythagorean arithmetic, without exhaustive pair enumeration.

The formal mathematics is substantially sound. The identified problems concern descriptions and release-gate robustness.

### Axis 2 — Strict ISO C11 and signed arithmetic

**Result: Arithmetic PASS, output-error handling deficient**

Strict GCC compilation succeeded with the requested warning flags, pedantic checking and additional VLA rejection.

No `__int128`, VLA, GNU statement expression or floating-point verification arithmetic was found.

#### Signed-overflow analysis

Conservative magnitude bounds for the committed execution paths are:

| Calculation | Conservative maximum magnitude |
|---|---:|
| Integer bracket products | 50,000,000,111,812,804 |
| Fraction cross-products | \(<10^{18}\) |
| Quartic convolution and reduction | \(<10^4\) |
| Four-dimensional determinant expansion | 685,464 |
| Congruence-transformed quadratic-ring mixed discriminant | 1,358,954,496 |
| Three-dimensional inclusion–exclusion | 826,686,000 |
| Householder commutator Frobenius accumulation | 3,240,000 |
| Square-root loop product | 36 |
| Signed `int64_t` maximum | 9,223,372,036,854,775,807 |

The largest direct bracket calculation is

\[
223606798^2=50000000111812804.
\]

All committed inputs fit comfortably within signed 64-bit arithmetic.

`i64_abs` explicitly rejects `INT64_MIN`. The CLI's `strtol` validation rejects empty input, invalid suffixes, zero, negatives, values above `INT_MAX` and conversion overflow. Those rejection paths were exercised successfully.

#### Dynamic JSON provenance

| Field group | C source | Result |
|---|---|---|
| Conference scalar and counts | `403–467` | Computed |
| Quartic residuals and square | `469–494` | Computed |
| Rational brackets and lifts | `496–524` | Computed from checked endpoints |
| Paired determinant | `526–536` | Computed |
| FWHT scales, counts and conditioning | `538–638` | Computed |
| Pythagorean scales and conditioning | `640–677` | Computed |
| Parametric sweep and headline | `708–789` | Computed |
| Pooled determinant | `859–863` | Computed |
| Congruence determinant squares | `755–757,875–877` | Computed |
| Variance and stability | `836–867` | Computed |
| Polarisation and permanent | `887–902` | Computed |

No hardcoded mathematical JSON result was found. Fixed witness inputs, checked bracket endpoints and expected regression constants are appropriately distinct from emitted results.

#### Execution evidence

- Optimized C11 build, 2,000 iterations — byte-identical certificate.
- ASan and UBSan with `-fno-sanitize-recover=all` — byte-identical certificate and empty stderr **with leak detection disabled**.

The ordinary sanitizer run encountered a sandbox restriction in LeakSanitizer. The request to rerun outside the sandbox failed approval. Consequently, I cannot independently certify the completely unmodified sanitizer invocation under this environment.

### Axis 3 — Exact Python and mutations

**Result: Exact arithmetic PASS, harness integrity FAIL**

| Check | Result |
|---|---|
| Float constants in exact verifier | 0 |
| Bare assertions across three Python files | 0 |
| Isolated Python parity | 3/3 |
| Ordinary exact-byte verification | PASS |
| Missing final newline rejected | PASS |
| CRLF conversion rejected | PASS |
| Extra trailing byte rejected | PASS |
| Inline live-path mutations | 16/16 killed |
| Original source mutations | 20/20 correct diagnostics |
| Wrong-diagnostic negative control | **19 false acceptances** |

The arithmetic division operations in the exact verifier operate on `Fraction` values. The remaining integer divisions are exact or explicitly checked.

All 16 inline mutants reach the production verification functions. All 20 source replacements matched exactly one target.

The demonstrated diagnostic and CLI bypasses prevent a full integrity pass.

### Axis 4 — Stage-1 empirical probes

**Result: Numerical reproduction PASS, precision and validation issues**

I reproduced the default probes using NumPy 2.5.5 and independently checked the FWHT ranks using fraction-free integer determinant elimination.

#### Probe 1

| Regime | Greedy mean | Random mean | Lift | Greedy nonsingular |
|---|---:|---:|---:|---:|
| GHA 3 | 0.325167 | 0.200811 | +61.93% | 100% |
| GHA 4 | 0.233745 | 0.108178 | +116.07% | 100% |
| GHA 8 | 0.097323 | 0.030127 | +223.04% | 100% |
| GHA 16 | 0.019338 | 0.005188 | +272.71% | 100% |
| FWHT 4 | 0.500000 | 0.128630 | +288.71% | 100% |
| FWHT 8 | 0.125000 | 0.033020 | +278.56% | 25% |
| FWHT 16 | 0.010000 | 0.003884 | +157.48% | 2% |

Independent exact FWHT counts:

| \(r\) | Contiguous | Random best-of-two | Greedy | Exact greedy ceiling |
|---:|---:|---:|---:|---:|
| 4 | 27 | 81 | 100 | 100 |
| 8 | 1 | 50 | 25 | 25 |
| 16 | 0 | 30 | 2 | 2 |

All counts are out of 100.

The bimodal caveat is honest. Every observed nonsingular greedy FWHT outcome attained the exact orthogonal ceiling.

The integer partition costs are safe and independent of floating-point rotations. With \(r\le16\), even a coarse cost bound \(r^3\le4096\) is sufficient.

The Gram eigendecomposition counts in `STUDY.md:79` are accurate for conditioning evaluation. The \(O(n^2)\) cost describes the partition sweep after the matrix has been constructed.

#### Probe 2

I independently recomputed the correlations from scalar eigenvalue and relative-angle formulas, including the alternative expression

\[
\Gamma=\log\left(
\frac{D_2+\sqrt{D_2^2-4\det(A_1)\det(A_2)}}{2}
\right).
\]

| Diagnostic | Pearson DRQ | Spearman DRQ | Pearson pooled | Pearson commutator | All-three sweep |
|---|---:|---:|---:|---:|---:|
| Raw | 0.1242 | 0.0678 | 0.3891 | −0.0147 | 0/100 |
| Coupled | 0.4359 | 0.3993 | 0.2563 | 0.5533 | 73/100 |
| Duality | 0.5344 | 0.6383 | 0.4068 | 0.6263 | 100/100 |

The spectrum-matched null correctly reuses both eigenvalue draws and aligns the eigenbases. The observed null maxima reproduce:

- Raw gap — 5.7752.
- Coupled gap — 0.6860.
- Congruence-duality gap — \(2.8422\times10^{-14}\).
- Diagonal-pinching error — \(1.1778\times10^{-14}\).

For commuting positive-definite pairs, write the two cross-products of their eigenvalues as \(x,y>0\). Then

\[
\Gamma=M=\log\max(x,y),
\qquad
\log D_2-M=\log\frac{x+y}{\max(x,y)}.
\]

The coupled residual is therefore strictly positive and at most \(\log 2\).

I also confirmed that the dimension-two converse is mathematically valid. Equality in the maximal logarithmic comparison forces a common eigenvector, which implies simultaneous diagonalization for two-dimensional Hermitian matrices.

Average-rank Spearman tie handling works correctly. The sweep uses 100 distinct seeds, with the primary result reused for offset zero.

### Axis 5 — Cross-artifact mathematical consistency

**Result: Exact witnesses PASS, documentation FAIL**

| Mathematical quantity | Independently verified |
|---|---:|
| Icosahedral triples | 20 |
| Positive / negative determinant classes | 10 / 10 |
| Icosahedral complementary pairs | 10 |
| FWHT complementary pairs | 35 |
| FWHT zero blocks | 2 |
| Paired determinant | 12,364 |
| Headline \(D_2\) | \(67073/262144\) |
| Headline \(2e^M\) | \(1/8\) |
| Headline gap | \(34305/262144\) |
| Headline ratio | \(67073/32768\) |
| Householder unscaled discriminant | 1,944 |
| Pinched unscaled discriminant | 1,608 |
| Congruence-transformed discriminant | 7,776 |
| Pooled determinant expression | \(2/9\) |
| Variance identity | \(2/3+4/3=2\) |
| Stability expression | \(74/225\) |
| Polarisation values | 24, 76, 96 |
| Diagonal permanent | 3,746 |

The following substantive statements are correct:

- Strict complementary separation is equivalent to \(\lambda_{\min}(A)+\lambda_{\max}(A)\ne0\).
- For hollow symmetric three-dimensional blocks, this is equivalent to nonzero determinant.
- The restricted GTZ minimax quantifiers and Evko normalization are correct.
- Both icosahedral spectral classes and their distinct conditioning values are correct.
- The two integer congruence matrices are correctly described as invertible over \(\mathbb Q\).
- The congruence optimization domain correctly requires \(S\succ0\) and \(\det S=1\).
- The blowup family concerns the coupled objective \(M\).
- Sharp global optimality is appropriately identified as upstream mathematics.

The exceptions are documented in findings M1, M2 and m5–m7.

### Axis 6 — Release script and public hygiene

**Result: FAIL**

| Requirement | Result |
|---|---|
| Bash syntax | PASS |
| Missing Lake fails closed | PASS |
| Missing leanchecker fails closed | PASS |
| Explicit partial fallback | PASS |
| Partial flag never prints full success | **FAIL** |
| Nonrecovering sanitizer flags | PASS |
| Empty sanitizer stderr enforcement | PASS |
| Current theorem-set equality | PASS |
| Duplicate theorem rejection | PASS |
| General theorem extraction completeness | **FAIL** |
| Concurrent default lock exclusion | **FAIL** |
| Absolute local paths in tracked files | None found |
| Internal tracking identifiers | None identified |
| Valid pinned Lean toolchain | PASS |
| Dependency-free Lake manifest | PASS |
| Git status | Clean |
| Git whitespace validation | **FAIL** |

The `.gitignore`, toolchain, Lake configuration and manifest are appropriately self-contained.

I did not execute `check.sh` end to end because it creates temporary files and invokes a potentially writing Lake build. Its individual verification stages were audited and replayed through read-only or memory-backed equivalents.

---

## 4. Release disposition

**FAIL — five major findings, ten minor findings and three nits.**

The algebraic witnesses and kernel-checked proofs provide a sound foundation. The release should remain blocked until the incorrect Bethe-bound statement, overstated Lean generality, mutation diagnostic false positives, verification-mode bypasses and incomplete theorem extraction are corrected.

The certificate itself does not require numerical correction based on this audit.