# Independent audit report

**Final verdict — `FAIL`**

The exact arithmetic and Lean proofs are substantially sound. However, the study contains false mathematical statements, an incorrect empirical conclusion, overstated formal verification coverage, hardcoded certificate fields, and verification-script weaknesses that preclude a strict public-release pass.

I inspected all 13 requested files, plus the additional `lean/lake-manifest.json`. No files were modified.

| Severity | Findings |
|---|---:|
| CRITICAL | 0 |
| MAJOR | 7 |
| MINOR | 9 |
| NIT | 4 |

## 1. Findings by severity

### CRITICAL

**None identified.**

I found no unsound Lean kernel dependency, fabricated proof, reachable signed overflow in the fixed mathematical witnesses, or incorrect numerical value in the canonical certificate.

### MAJOR

#### M1. The commuting-null conclusion is mathematically false

**References:** `STUDY.md:95–98`, `README.md:10`, `python/stage1_cpu_probes.py:344–360,393–399`.

The study claims that both repaired diagnostics collapse to floating-point zero on commuting inputs. Only \(\Gamma-M\) does.

For the commuting positive definite pair \(A_1=A_2=I/2\),

\[
D_2=\frac12,\qquad M=\Gamma=\log\frac14.
\]

Consequently,

\[
\log D_2-M=\log 2\ne0.
\]

I independently replayed the actual 300 commuting samples.

| Diagnostic | Maximum absolute value |
|---|---:|
| Raw uncoupled gap | 5.98234062 |
| Coupled \(\log D_2-M\) | **0.69239408** |
| Congruence duality \(\Gamma-M\) | \(2.39808\times10^{-14}\) |

The implementation never records or tests the coupled null gap. The dash in the table conceals the missing measurement, while the following paragraph makes the incorrect claim.

**Remediation.** Record `max_abs_coupled_gap`, publish its measured value, and restrict the vanishing-null conclusion to \(\Gamma-M\). Distinguish correlation success from null specificity.

#### M2. Spectral asymmetry does not generally imply strict conditioning improvement

**References:** `README.md:3`, `STUDY.md:23–25`.

The complementary reflection identity is valid for tight frames. The claimed consequence for arbitrary \(r\) is false.

Consider the hollow symmetric contraction

\[
A=
\begin{pmatrix}0&3/4\\3/4&0\end{pmatrix}
\oplus
\begin{pmatrix}
0&-1/4&-1/4\\
-1/4&0&-1/4\\
-1/4&-1/4&0
\end{pmatrix}.
\]

Its spectrum is

\[
\{-3/4,-1/2,1/4,1/4,3/4\}.
\]

This spectrum is asymmetric, yet its extreme eigenvalues have equal magnitudes.

Set \(B=(I-A^2)^{1/2}\) and construct

\[
M=\begin{pmatrix}A&B\\B&-A\end{pmatrix}.
\]

This is a real symmetric hollow involution, and its positive eigenspace produces an admissible equal-norm tight frame. Both complementary blocks give

\[
\sigma_{\min}^2=\frac18.
\]

**Remediation.** Replace the general asymmetry criterion with the necessary and sufficient condition

\[
\lambda_{\min}(A)+\lambda_{\max}(A)\ne0.
\]

#### M3. Lean verification coverage is overstated

**References:** `STUDY.md:11,23,30–38,118`, `lean/HollowMixedDisc/Basic.lean:529–532,945–949,1034–1038,1423–1440,1456–1467,1485–1520`.

The reflection theorems are genuine and correctly signed. Their actual premise is `Mat2.Tight` or `Mat3.Tight`, with corners constructed from Gram matrices.

They do not establish the advertised implication from arbitrary block involution equations alone. Indeed, \(M=I_{2r}\) satisfies \(M^2=I\) and fails complementary reflection. The frame construction supplies additional structure.

Furthermore, the Lean witness coverage falls short of the blanket triple-verification claim.

| Claim | Actual Lean coverage |
|---|---|
| All 20 icosahedral triples | One explicit complementary pair |
| All 35 FWHT complementary pairs | No exhaustive enumeration |
| FWHT even/odd decomposition | Hadamard identity for a supplied cross-block |
| FWHT contiguous singularity | Four literal eigenvector equations |
| Pythagorean involution | Partial block equations and determinants |
| Sharp conditioning floor | Polynomial identities and integer comparisons |
| Universal blowup | Cleared polynomial formula and inequality |

The `eigen_reflection` theorem also allows the transported vector to vanish. It cannot independently establish a nonzero eigenvector correspondence.

**Remediation.** Publish an artifact-by-artifact coverage table, describe the precise tight-frame premise, and either formalize the missing enumeration and construction bridges or narrow the certification claims.

#### M4. Multiple JSON fields are hardcoded

**References:** `src/hollow_mixed_disc_cert.c:769,844–855,864–884,900–906,918–926`, `python/verify_hollow_mixed_disc.py:460–491,618,653–674`.

The C emitter contains literal mathematical results, including:

- All four FWHT/Pythagorean squared singular values.
- Conference and involution scale constants.
- Triple count, quartic residuals and circle identity.
- Both congruence factors.
- Headline epsilon and \(2e^M\).
- Variance sum and denominator.

Many are supported indirectly by earlier checks. Nevertheless, the emitted values are disconnected from the computed quantities.

A stronger example is `pooled_caelis_q`, assigned directly as \(2/9\) in both implementations. Neither computes it from the pooled matrix.

Byte-identical output therefore establishes agreement between two partially hardcoded representations.

**Remediation.** Populate every mathematical JSON field from computed results. Derive the pooled determinant, squared determinant factors, normalized spectral values and headline quantities explicitly. Add mutations targeting output generation.

#### M5. The sharp GTZ and prior-bound descriptions overstate the established scope

**References:** `STUDY.md:7,30–36,118`.

The cited upstream result concerns the **best triple** of an equal-norm \(6\times3\) frame. Its upstream documentation explicitly distinguishes this restricted problem from the unrestricted conjecture and credits Evko's \(9/50\) improvement. [Upstream GTZ result](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/gtz-real-submatrices)

The local wording conflates these distinctions.

Additionally, the icosahedral value \(0.2763932\) applies to the ten positive-determinant triples. The other ten attain

\[
\frac{1-2/\sqrt5}{2}\approx0.0527864.
\]

The quartic and cubic witnesses alone also do not certify global optimality of the pentagram constant. The upstream proof uses substantial additional arguments. [Sharp bound and attainment proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gtz-real-submatrices/sharp.md)

**Remediation.** State the optimization quantifiers explicitly, distinguish Evko's bound from the conjectured baseline, report both icosahedral spectral cases, and attribute global sharpness to the upstream proof.

#### M6. FWHT greedy results depend materially on floating-point tie-breaking

**References:** `python/stage1_cpu_probes.py:67–82,99–115,145–163`, `STUDY.md:80–84`.

The random right-orthogonal rotation leaves \(UU^\top\) unchanged in exact arithmetic. Floating-point roundoff perturbs mathematically equal greedy costs.

I replayed the same generated frames, restoring the exact integer-scaled matrix \(rM\) before comparing greedy costs.

| FWHT regime | Published greedy mean | Exact-tie greedy mean | Trials with changed conditioning |
|---|---:|---:|---:|
| \(r=4\) | 0.306328 | 0.500000 | 44/100 |
| \(r=8\) | 0.101766 | 0.125000 | 29/100 |
| \(r=16\) | 0.006994 | 0.010000 | 9/100 |

I also checked nonsingularity using integer elimination. Only **9/100** of the published greedy \(r=16\) selections were nonsingular.

The default mean-lift gate survives this experiment, but the reported FWHT magnitudes depend substantially on numerical tie-breaking.

**Remediation.** Compute FWHT greedy costs from the original integer Hadamard columns. Specify deterministic ties and publish nonsingular-selection rates alongside means.

#### M7. `check.sh` can announce complete success with incomplete verification

**References:** `check.sh:56–60,71–72,89–97,99–114`.

Three independent problems exist.

- Missing Lake skips all Lean verification.
- Missing `leanchecker` skips independent replay.
- The axiom audit accepts any nonempty collection of successful outputs and prints its observed count as both numerator and denominator.

Additionally, UBSan diagnostics can be recoverable. The script does not require sanitizer stderr to be empty or enable fatal recovery behavior.

The unconditional final `ALL CHECKS PASSED` can therefore misrepresent what ran.

**Remediation.** Require all advertised release tools by default, provide an explicitly labeled partial mode, compare exact theorem-name sets, reject duplicates, and enable `-fno-sanitize-recover=all`.

---

### MINOR

| ID | References | Finding and remediation |
|---|---|---|
| m1 | `src/hollow_mixed_disc_cert.c:950–955` | `atoi` has undefined behavior when its result exceeds the representable `int` range. Replace it with checked `strtol`, including `errno`, end-pointer and `INT_MAX` validation. [C11 §7.22.1](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=359) |
| m2 | `python/run_mutation_suite.py:44–61`, `python/verify_hollow_mixed_disc.py:703–709` | Any nonzero subprocess exit or inline `ValueError` counts as a kill. Unexpected failures can inflate the score. Require the expected invariant-specific exception and diagnostic. |
| m3 | `python/verify_hollow_mixed_disc.py:698–868` | The inline mutants execute miniature independent checks instead of injecting faults into the primary verifier. They can continue passing after production checks disappear. Inject corruptions into shared verification functions. |
| m4 | `python/stage1_cpu_probes.py:295–311,344–357`, `STUDY.md:90` | The commuting null draws fresh eigenvalues. It is distribution-matched, not sample-by-sample spectrum-matched. Reuse the original eigenvalue pairs and align their eigenvectors. |
| m5 | `python/stage1_cpu_probes.py:369–399`, `STUDY.md:94–98` | The coupled pooled correlation of 0.2563 barely clears 0.25. Across 100 consecutive seeds beginning at 20261213, the coupled diagnostic cleared all three gates **73/100** times, versus **100/100** for duality. Report seed sensitivity and uncertainty. |
| m6 | `python/stage1_cpu_probes.py:85–115,154–185`, `STUDY.md:72,84` | The code uses Gram eigendecompositions, not SVDs. The complement operation requires another spectral evaluation, so its implemented cost is not \(O(1)\). Greedy selection also incurs additional matrix and partition costs. Correct the complexity terminology. |
| m7 | `python/stage1_cpu_probes.py:142–152,205–206`, `STUDY.md:72` | The reported residual omits direct hollowness. I measured \(\max_i|M_{ii}|=1.99685\times10^{-12}\). The actual aggregate and spectral residuals were \(9.984\times10^{-13}\) and \(1.121\times10^{-14}\), slightly exceeding the printed upper bounds. Include hollowness and round bounds outward. |
| m8 | `STUDY.md:56,62`, `python/verify_hollow_mixed_disc.py:562,626`, `lean/HollowMixedDisc/Basic.lean:1612` | The concrete matrices have determinants 3 and 2. They are not elements of \(GL_2(\mathbb Z)\) or \(GL_3(\mathbb Z)\), which require determinant \(\pm1\). Describe them as integer matrices invertible over \(\mathbb Q\). |
| m9 | `README.md:3`, `STUDY.md:9,98` | The variational congruence domain omits \(S\succ0\). The README also conflates the coupled Bethe blowup with the uncoupled surrogate. State the positive-definite constraint and explicitly identify the unbounded ratio as \(D e^{-M}\). [Upstream Theorems 2–3](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quantum-schrijver/bounds.md) |

### NIT

| ID | References | Finding and remediation |
|---|---|---|
| N1 | `python/stage1_cpu_probes.py:81` | The comment claims a row permutation that never occurs. Remove it. The unpermuted construction is appropriate for the stated obstruction. |
| N2 | `python/stage1_cpu_probes.py:280–292,405–419` | Double `argsort` mishandles tied Spearman ranks. Constant vectors return zero correlation, and nonpositive trial counts are accepted. Implement average ranks and validate sample sizes. |
| N3 | `python/verify_hollow_mixed_disc.py:893–896` | `read_text()` normalizes line endings, so `--verify` is not strictly byte-identical. Compare `read_bytes()` against encoded canonical output. |
| N4 | `check.sh:64,91`, `lean/HollowMixedDisc/Basic.lean:1202,1204,1218,1220` | The script uses a shared absolute `/tmp/lean_build.lock`, and four Lean lines contain trailing whitespace. Use a suitably scoped lock and trim whitespace. |

## 2. Verification summary by axis

### Axis 1 — Lean 4.36.0 soundness and anti-vacuity

**Result — PASS for kernel soundness, FAIL for advertised coverage.**

I independently checked the Lean source using the installed 4.36.0 executable, including fresh source elaboration through standard input.

| Check | Result |
|---|---|
| Direct imports | Three `Init` modules |
| Mathlib dependencies | 0 |
| Forbidden declarations or tactics | 0 |
| Explicit public theorems | 152 |
| Private theorems | 2 |
| Unique axiom-audit targets | 152 |
| **Omitted public theorems** | **0** |
| Duplicate audit targets | 0 |
| Axiom-free results | 152/152 |
| Fresh kernel replay of existing module | RC=0 |

The two privately declared helpers at `Basic.lean:1580,1585` are appropriately absent from the public declaration list.

The polynomial checker at `Basic.lean:287–446` proves semantic preservation. Its sorting key cannot turn unequal monomials into equal monomials because it compares the actual resulting lists.

**Reflection.** Lines `927–949,1011–1038` correctly use

\[
U^\top U+V^\top V=I
\]

and invariance of the characteristic polynomial under exchanging \(XY\) with \(YX\). The resulting determinant signs are correct for dimensions two and three. No invertibility assumption on the cross-block is needed.

**Congruence.** Lines `1095–1100,1210–1245` implement \(TXT^\top\) correctly. Both mixed-discriminant scaling laws hold over the supplied commutative rings, including singular \(T\).

**Blowup.** Lines `1568–1605` correctly establish the scaled discriminant and universal cleared inequality. Independently,

\[
\frac{D_2}{2e^M}
=\frac{k}{4}+\frac{3}{8k}+\frac{1}{64k^3}
>\frac{k}{4}.
\]

The analytic identification of \(M\) remains external, as expected.

I found no contradictory premise or trivial `True` conclusion masquerading as a substantive theorem.

### Axis 2 — Strict ISO C11 safety and overflow

**Result — PASS for fixed witness arithmetic, FAIL for complete safety and computed-output requirements.**

GCC strict syntax checking passed with `-pedantic-errors -Wvla`. I found no VLAs, `__int128`, GNU statement expressions or nonstandard arithmetic extensions.

The following are conservative bounds for the actual verification call graph.

| Arithmetic | References in C | Maximum or conservative bound |
|---|---|---:|
| Fraction products and subtraction | `43–99` | \(2\times10^{18}\) |
| Icosahedral quadratic arithmetic | `313–427` | \(<10^3\) |
| Quartic convolution and reduction | `131–171,429–453` | \(<10^4\) |
| Radical bracket products | `455–466` | **50,000,000,111,812,804** |
| Paired \(4\times4\) determinant | `203–218,485–495` | \(24(13)^4=685464\) |
| FWHT and Pythagorean products | `497–602` | \(<10^3\) |
| Quadratic blowup and congruence | `604–706` | \(16(9216)^2=1358954496\) |
| Householder commutator squared norm | `736–746` | \(9(600)^2=3240000\) |
| Congruence and mixed \(3\times3\) determinants | `755–807` | \(42(270)^3=826686000\) |

These remain below \(2^{63}-1\). In particular, the fraction operands stay within \(10^9\) in magnitude, and their reductions cannot enlarge those operands.

`i64_abs(INT64_MIN)` would overflow generically, but that input is unreachable in the fixed verification data.

I also executed the C verifier through in-memory Clang/LLVM compilation, preserving the read-only constraint.

- Optimized 2,000-replay output matched the certificate byte-for-byte.
- UBSan trap-mode output matched.
- ASan/UBSan instrumentation matched after adjusting LLVM JIT global registration settings.

The last check is not an exact reproduction of the script's linked sanitizer executable.

### Axis 3 — Exact-Q Python and mutation integrity

**Result — PASS for present arithmetic and observed mutations, with harness weaknesses.**

| Check | Result |
|---|---:|
| Bare assertions across all Python files | 0 |
| Float literals in exact verifier | 0 |
| Float literals in mutation harness | 0 |
| Isolated Python parity | 3/3 |
| Inline mathematical failures | 16/16 |
| Source mathematical failures | 18/18 |
| Source mutation targets occurring exactly once | 18/18 |
| Syntax-error kills | 0 |

Both arithmetic divisions in the exact verifier, at lines `546,622`, operate on `Fraction` values.

I independently executed all source replacements through isolated Python standard input and inspected each failure. All 18 produced genuine mathematical verification errors. The current mutation score is reproducible, although the harness does not guarantee this property for future changes.

### Axis 4 — Stage-1 CPU probes

**Result — FAIL for interpretation and robustness. The closed-form formulas are correct.**

#### Independent verification of the \(n=2\) formulas

For a trace-one PSD matrix \(P\) with eigenvalues \(p,1-p\),

\[
\operatorname{tr}h(P)=h(p)+h(1-p)=0.
\]

Maximizing the remaining linear functional gives

\[
\beta(X)=\log\lambda_{\max}(X).
\]

The coupling forces \(Q_2=I-Q_1\), yielding

\[
M=\operatorname{tr}\log A_2+
\lambda_{\max}(\log A_1-\log A_2).
\]

For congruence duality, determinant-normalized whitening of \(A_1\) attains the lower bound

\[
\Gamma=\log\left(\det A_1\,
\lambda_{\max}(A_1^{-1}A_2)\right).
\]

All three implementations at `stage1_cpu_probes.py:233–267` are mathematically correct.

#### Equality criterion

Let \(c=\lambda_{\max}(A_2^{-1}A_1)\). Then \(A_1\preceq cA_2\), and operator monotonicity of the logarithm implies

\[
\log A_1-\log A_2\preceq(\log c)I.
\]

Hence \(\Gamma-M\ge0\).

Equality gives a nonzero vector in the kernel of \(\log(cA_2)-\log A_1\). The resolvent-integral representation implies that this vector generates a common invariant subspace on which \(A_1\) and \(cA_2\) agree. In dimension two, either the matrices are proportional or they share an eigenvector and therefore an orthonormal eigenbasis.

Thus the claimed equivalence is correct:

\[
\boxed{\Gamma-M=0\iff[A_1,A_2]=0.}
\]

This equivalence does not extend to \(\log D_2-M\).

#### Sylvester half-split obstruction

The recursion

\[
H_{2r}=
\begin{pmatrix}
H_r&H_r\\
H_r&-H_r
\end{pmatrix}
\]

implies, for any selection of \(r\) columns,

\[
V_{\mathrm{bottom}}=V_{\mathrm{top}}E,
\qquad E^2=I.
\]

Therefore the two row Gram matrices are identical, including after the common right-orthogonal rotation used in the code.

Consequently \(A=D\). Complementary reflection then forces

\[
\operatorname{spec}(A)=-\operatorname{spec}(A).
\]

The absolute complement improvement is exactly zero. The reported percentage is undefined when the baseline is zero, although line `177` assigns it `0.0` by convention.

**The obstruction itself is verified.**

### Axis 5 — Cross-artifact consistency

**Result — PASS for numerical agreement, incomplete independent coverage.**

I independently recomputed the determinant counts, complementary identities, blowup sweep, Householder data and polarization values.

| Quantity | Independently verified result |
|---|---:|
| Icosahedral positive/negative triples | 10 / 10 |
| Icosahedral complementary pairs | 10 |
| FWHT complementary pairs | 35 |
| FWHT zero principal blocks | 2 |
| Paired determinant | 12364 |
| Headline \(D_2\) | \(67073/262144\) |
| Headline gap | \(34305/262144\) |
| Headline ratio | \(67073/32768\) |
| Householder commutator norms squared | 7776 each |
| Variance quantities | \(2/3,\ 4/3\) |
| Scaled \(D_3\), pinched \(D_3\) | 1944, 1608 |
| Stability expression | \(74/225\) |
| Congruence-scaled \(D_3\) | 7776 |
| Polarization values | 24, 76, 96 |
| Permanent | 3746 |

All six parametric sweep rows agree exactly.

The canonical SHA-256 is correct across the supplied certificate, all three Python modes, and the in-memory C executions.

```text
c5b19feb421b277e2249cdf7ee29e2e060d0f9f74ffd967da748b8633b599370
```

### Axis 6 — Public release and hygiene

**Result — Partial pass.**

I verified the three cited upstream contributions directly.

| Reference | Attribution assessment |
|---|---|
| [#1586](https://github.com/1337isnot1337/solved-conjectures/pull/1586) | Correct source for the sharp equal-norm GTZ result and paired calculations. Scope needs correction. |
| [#1702](https://github.com/1337isnot1337/solved-conjectures/pull/1702) | Correct source for dimension-independent stability and the rational Householder construction. |
| [#1707](https://github.com/1337isnot1337/solved-conjectures/pull/1707) | Correct source for quantum Schrijver bounds, congruence duality and the blowup example. |

The novelty disclaimer at `STUDY.md:5–11` is appropriate. I found no attempt to claim discovery of those underlying results.

Additional release observations:

- No leaked personal absolute filesystem paths.
- No identifiable private tracking codes.
- No stray temporary source files.
- `.gitignore` appropriately excludes the observed Lean build directory.
- `lean/lean-toolchain` correctly specifies 4.36.0.
- `lean/lakefile.toml` and the generated manifest contain no external package dependencies.
- `check.sh` passes Bash syntax validation.

**Repository-state exception.** Git reports zero tracked files under this directory. All 13 requested files and `lean/lake-manifest.json` are currently untracked. I audited the available working-tree contents. A committed release snapshot cannot yet be verified.

## 3. Final verdict

**`FAIL`**

The study has a credible exact-arithmetic foundation and genuinely axiom-free Lean proofs. The release blockers are primarily incorrect mathematical interpretations and excessive certification claims.

The highest-priority corrections are:

1. Retract the coupled commuting-null claim.
2. Correct the strict spectral-improvement criterion.
3. Align the claimed Lean coverage with the actual theorem statements.
4. Eliminate hardcoded mathematical certificate outputs.
5. Make the FWHT greedy comparisons numerically reproducible.
6. Make the release verification script fail closed.

The existing exact numerical certificate does **not** require correction based on this audit. Its verification coverage and surrounding mathematical claims do.