# Independent referee report

**Recommendation: FAIL pending a provenance clarification.**

The mathematical results survived the audit. The supplied rational verifier passed, and the embedded certificates agree with the published hashes. I found one material ambiguity concerning what is actually embedded in the certificate payloads and two minor presentation issues.

The audit was confined to the six authorized files. No files were modified.

## 1. Findings by severity

### P0 — Blockers

None identified.

### P1 — Major

**P1.1 — The description of embedded certificate data conflates stored inputs, derived quantities and separate Lean artifacts.**

Locations: `paper.tex` §§1.2, 6.1, 7.3 and 10, corresponding passages in `paper.md`, and `METADATA.json` under `artifact_note`.

The manuscript describes the complete rational payloads as including stability vectors embedded in the verifier and the Lean files. It also states that the eight trade-off values \(L_t/a_t\) are part of the certificate payload.

Direct decoding of the four embedded payloads establishes the following.

| Quantity | Actual representation |
|---|---|
| Matrices \(R,P\) | Stored in the applicable payloads |
| Cut rules and multipliers | Stored |
| Pentagon multiplier \(\nu\) | Stored explicitly |
| Stability vector \(w\) | Computed by `solve_exact` |
| Stability vector \(P^{-1}w\) | Computed by `solve_exact` |
| Eight trade-off ratios \(L_t/a_t\) | Computed from cut multipliers and root types |
| Minimum \(\ell_0\) | Computed by `tradeoff()` |

In particular, neither `K3` nor `K4` has a stored stability-vector field. The `TR` payload has no field containing the eight derived ratios.

There is also an avoidable ambiguity about whether PR #309 contains the complete PR #310 payload collection. The manuscript elsewhere explicitly distinguishes the Lean certificate from the second rational certificate for \(k=3\).

The calculations are reproducible, and this issue does not invalidate the proofs. It is nevertheless a material reproducibility and artifact-description mismatch.

**Required correction:** State consistently in all three affected publication files that PR #310 embeds the rational certificate inputs and derives the stability vectors and normalized trade-off weights by exact arithmetic. Describe PR #309 separately as containing its own Lean proof artifacts and the order-six verifier.

### P2 — Minor

**P2.1 — Ambiguous numerical-search targets in §8.4.**

The text lists four-point search targets \(1/81\) for \(k=5\) and \(1/121\) for \(k=6\). These agree with the verifier's `NUMERIC_ONLY` records, but differ from the conjectured targets \(1/121\) and \(1/169\), respectively.

Clarify that these were weaker exploratory search targets. The manuscript already correctly labels the numerical results inconclusive.

**P2.2 — Parenthesize the edit-distance falsifier in §9.**

Replace

\[
\mathrm{ed}(G)/\varepsilon N^2\to\infty
\]

with

\[
\frac{\mathrm{ed}(G)}{\varepsilon N^2}\to\infty.
\]

The intended meaning is clear from context, but the current notation permits an unintended reading.

## 2. Mathematical soundness

### Theorems 1 and 2 — Verified

The closed-walk colouring argument is sound, including repeated sampled vertices, isolated vertices and coincident roots.

I checked the following proof components.

- The forbidden triples follow from shortest positive walk lengths and odd-girth restrictions.
- The random-cut inequality has the correct factor of \(8\), accounting for ordered edge sampling and the quarter-probability normalization.
- The conditional independence argument establishes nonnegativity of the one-root and three-root quadratic forms.
- Exchangeability justifies using the sum over all \(120\) orderings.
- The repeated root triple \((v,v,v)\) establishes \(Z(G)>0\) whenever the contradiction argument requires it.
- The twin blow-up reduction correctly extends the divisible statement to every \(N\).
- The sharpness construction produces \(m^2\) edge-disjoint odd cycles. Each consecutive label pair recovers both parameters, including the two pairs involving \(a+b\). Composite \(m\) causes no difficulty.

The empty graph is handled separately, and the manuscript explicitly restricts normalized statements to \(N\ge1\).

### Theorem 3 — Verified

The stability deduction correctly uses

\[
Q\le8L\varepsilon,\qquad
u^\mathsf Td_v=2n\left(\frac{d(v)}N-\frac2n\right)
\]

and Cauchy–Schwarz in the positive-definite \(P\)-inner product.

I independently decoded the matrices and recomputed the rational linear solves using exact fraction arithmetic.

| \(n\) | Recomputed \(2LK_0/n^2\), truncated | Published constant |
|---|---:|---:|
| 7 | 649.674310295 | 650 |
| 9 | 2941.048854241 | 2942 |

Both published decimal enclosures and both upward roundings are correct.

The result controls the mean square about the specified target degree. The distinction from variance about the actual mean is correctly maintained.

### Corollary 1 — Verified

The equality classification is complete.

The shortest odd cycle is induced, every vertex has at most two neighbours on it, and two such neighbours must be at cyclic distance two. The incidence count forces the cycle length to equal \(n\) and every vertex to have exactly two cycle neighbours.

The residue restriction in Step 5 leaves precisely the differences \(\pm1\) for both \(n=7\) and \(n=9\).

The final degree summation forces complete joins between consecutive classes. The recurrence \(a_i=a_{i+4}\), together with \(\gcd(4,n)=1\), forces equal class sizes. Consequently \(n\mid N\).

The non-bipartiteness hypothesis follows from positive equality for \(N\ge1\).

### Corollary 2 — Verified

I checked the exceptional-set argument and rebuilding estimate individually.

| Step | Verified bound or implication |
|---|---|
| Zero gap | \(\varepsilon=0\) gives edit distance zero by Corollary 1 |
| Integrality | \(\varepsilon>0\Rightarrow\varepsilon\ge N^{-2}\Rightarrow tN\ge1\) |
| Degree exceptions | \(|B|\le CtN\) |
| Remaining minimum degree | \(\delta(H)\ge(2/n-a)N\), \(a=(1+C)t\) |
| Non-bipartiteness | \(Ct+t^3<1/n^2\) suffices for the contradiction |
| Shortest odd cycle | \(\ell\ge n+2\) would force \(a\ge4/[n(n+2)]\) |
| Cycle-incidence deficit | At most \(naN\) |
| Additional exceptions | \(|E|\le naN\) |
| Combined exceptions | \(|T|\le[C+n(1+C)]tN\) |
| Remaining minimum degree | \(\delta(H')\ge(2/n-a')N\), \(a'=(n+1)a\) |
| Consecutive class sums | Absolute error at most \(\beta N\), \(\beta=(n-1)a'\) |
| Class-size comparison | \(|a_i-a_j|\le2(n-1)\beta N\) |
| Rounding | The additive \(1\) is absorbed by \(tN\ge1\) |
| Moved vertices | \(m=O_n(tN)\) |
| Edit cost | At most \(2mN+(\beta+a')N^2\) |

For completeness, an admissible choice for the implicit class-size constant is

\[
\gamma=
2(n-1)^2(n+1)(1+C)
+\frac{C+n(1+C)}n.
\]

Thus the proof genuinely yields a constant depending only on \(n\). No missing dependence on \(N\) or \(\varepsilon\) occurs.

The large-gap branch and the exact equality branch complete the argument.

### Theorem 4 — Verified

The pentagon normalization is correct:

\[
W_5=\frac{10\#C_5}{N^5}.
\]

The threshold certificate contains exactly \(\nu=3672335\). The verifier checks its integer type, explicitly rejects negative values and additionally requires strict positivity.

The signed correction has the correct direction. The strictly negative maximum symmetrized score gives the claimed strict conclusion for nonempty graphs.

The trade-off calculation also checks out.

- The dedicated certificate has 96 cut rows, nine blocks and eight three-root types.
- The correction is checked over all 279 triangle-free orbits.
- The normalization \(\mathbb E[n_{122}]=30S\) is correct.
- Direct reconstruction from the payload gives \(\ell_0=3,400,719\).
- Replacing \(Z(G)\) by its lower bound is valid in the specified positive-excess branch.
- The resulting threshold is \(S\le12/245\).
- The balanced pentagon blow-up gives \(S=2/25\), forcing slope at least \(12/49\).

The \(1/60000\) predecessor and the \(1/50500\) rational improvement are distinguished correctly in the result-status table.

## 3. Certificate and verifier consistency

I executed the authorized command:

```text
python3 -I -B probe_erdos23_neighbors.py --check-only
```

The verifier completed successfully.

```text
receipt on disk matches (read-only)
receipt sha256 f9c071eb5f8baacfbff3a9734a401fd57ef956f83948a254e85d8a53372cc947
ALL CHECKS PASSED
```

### Principal certificate parameters

| Parameter | \(k=3\) | \(k=4\) |
|---|---:|---:|
| Labelled patterns | 7,159 | 59,417 |
| Orbits | 127 | 777 |
| Tight orbits | 32 | 73 |
| Cut rows | 28 | 79 |
| Blocks | 8 | 14 |
| Raw multiplier sum | 5,597,318,920 | 51,413,414,640 |
| Largest nonzero symmetrized score | −4,270,657,376 | −10,123,179,192 |
| Stability constant | 650 | 2942 |

The block dimensions, single-ordering maxima, tight-orbit checks and pentagon certificate parameters agree with the manuscript.

### Digest verification

| Artifact | Result |
|---|---|
| `paper.tex` | Matches metadata |
| `paper.md` | Matches metadata |
| `references.bib` | Matches metadata |
| `probe_erdos23_neighbors.py` | Matches metadata, bibliography and Table 7 |
| `ERDOS23_NEIGHBORS_CERT.json` | Matches metadata, bibliography and Table 7 |
| `K3` embedded payload | Matches verifier, manifest and Table 7 |
| `K4` embedded payload | Matches verifier, manifest and Table 7 |
| `B25` embedded payload | Matches verifier, manifest and Table 7 |
| `TR` embedded payload | Matches verifier, manifest and Table 7 |

All four payload hashes refer to the decompressed certificate data. The verifier checks these hashes before validation.

The verifier's exact arithmetic, structural validation, positive-definiteness checks, orbit enumeration and score evaluation support the stated certificate conclusions.

The negative-\(\nu\) tamper case is present. Under the specified execution restriction, I ran `--check-only` and inspected the tamper implementation. I did not separately execute the `--self-test` or writing modes.

## 4. Obstructions and computational scope

### Three-point colour barrier

The barrier is correct within the stated shortest-walk colour semantics.

| \(k\) | Cycle | Minimum positive-colour ceiling | Witness | Detected at \(k-2\)? |
|---|---|---:|---|---|
| 3 | \(C_5\) | 2 | \((1,2,2)\) | No |
| 4 | \(C_7\) | 3 | \((2,2,3)\), \((1,3,3)\) | No |
| 5 | \(C_9\) | 3 | \((3,3,3)\) | Yes |
| 6 | \(C_{11}\) | 4 | \((3,4,4)\) | Yes |

In particular, \(k=4\) needs four total colours including zero. The manuscript correctly avoids extending this necessity to \(k=5\) and \(k=6\).

### Order-six obstruction

The account distinguishes the 38 positive graph weights in `samples` from the derived conditional tables supplied to `checkcuts`.

The stated arithmetic is correct:

\[
2000(3728561333)-93(80150983996)
=3081154372>0.
\]

The conclusion is appropriately restricted to the implemented row family.

The underlying PR #309 verifier is outside the authorized file set. Its 38 weights and implementation therefore remain externally unverified in this audit.

### Screening

The supplied verifier successfully checks the 19-graph screening.

The closest non-cycle example is correctly reported as \(C_{13}(1,5)\), with \(D_2=6\), odd girth five and normalized ratio

\[
\frac{6}{169}\cdot25=\frac{150}{169}.
\]

The manuscript correctly limits the screening conclusions to uniform vertex weights.

## 5. Provenance and prior-art honesty

The principal commit identities are internally consistent across the manuscript, bibliography and applicable metadata.

| Artifact group | Commit | Verification category |
|---|---|---|
| PR #309 | `1b0c483` | Reported Lean proofs and separate order-six computation |
| PR #310 | `92341fd1` | Exact rational certificates, stability solves and screening |

Table 1 correctly distinguishes kernel checking, exact rational computation, written deductions and open questions. The artifact-description ambiguity identified in P1.1 should be corrected to make the surrounding prose equally precise.

The following remain explicitly open throughout the manuscript:

- Erdős Problem 23, \(k=2\).
- Every \(k\ge5\).
- Sufficiency of four or five colours at \(k=5\).
- Linear edit-distance stability.
- The optimal edit-distance exponent.
- Optimality of the trade-off slope \(12/49\).

The manuscript appropriately qualifies priority and numerical solver evidence.

**Audit boundary:** The six supplied files do not contain the PR #309 Lean development, its separate verifier, the published PDF or the cited external literature. I could check the internal consistency of these attributions and hashes, but could not independently establish the external build history, source-file contents, PDF digest, literature priority or reported independent replications.

## 6. Markdown parity and cleanliness

The Markdown manuscript preserves the principal theorem statements, numerical constants, verification categories, open questions and artifact hashes.

I found:

- No unresolved LaTeX `\ref`, `\eqref` or `\label` commands.
- No unresolved Pandoc citation placeholders.
- No raw `\begin{equation}` environments in fenced mathematics.
- Correct representation of the numbered trade-off inequality and its subsequent reference.
- Matching Table 7 hashes and commit identifiers.
- Consistent theorem and corollary numbering.

The Markdown reproduces the substantive artifact-description ambiguity and the two minor issues already counted above. These are shared findings, counted once each.

## Final assessment

The mathematical arguments and supplied exact certificates support the principal results. The outstanding major finding concerns accurate representation of the reproducibility artifacts. Correcting that description should not require a new mathematical argument, certificate or verifier.

P0 COUNT: 0
P1 COUNT: 1
P2 COUNT: 2
VERDICT: FAIL
