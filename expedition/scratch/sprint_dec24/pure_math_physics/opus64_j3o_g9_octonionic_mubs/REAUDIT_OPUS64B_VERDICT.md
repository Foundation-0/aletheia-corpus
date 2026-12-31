# Blinded independent re-audit — `j3o_g9_mubs_reaudit`

## 1. Executive assessment

**Two release-blocking defects remain.** The completeness gate admits fresh mutations that survive the entire verification and mutation pipeline. The sealed R4 success record is also inconsistent with the supplied R4 driver.

The principal mathematical results independently reproduce, subject to a genuine multidegree error in the higher-degree counterexample.

| Target | Assessment |
|---|---|
| B1 — Low-degree uniqueness | Theorem and ranks verified. Counterexample degree incorrect |
| B2 — Stabiliser hierarchy and moduli | **PASS** |
| B3 — Fail-closed completeness | **FAIL** — surviving adversarial edits |
| B4 — R4 parity and sealing | **FAIL** — unreproducible success certificate |
| W1 — Phase law | **PASS** |
| W2 — Reduction and sharp bound | **PASS** |
| W3 — Check-label accuracy | Additional corrections required |
| W4 — Mutation quality | Listed results reproduced. Coverage weaknesses remain |
| W5 — Quaternionic prior art | **PASS** |

## 2. Audit protocol and integrity

- Initial `sha256sum -c SHA256SUMS.txt` passed **9/9**.
- Final `sha256sum -c SHA256SUMS.txt` passed **9/9**.
- All eight embedded sealed-file digests match their on-disk files.
- No snapshot files were modified.
- Temporary-file execution approval was unavailable. All independent calculations and mutations were performed in memory, with no temporary files left behind.
- Independent mathematical computations used fresh arithmetic implementations without importing the supplied verifier. These included an oriented Fano-plane multiplication table, Hermitian matrix multiplication, exact rational arithmetic, polynomial coefficient arithmetic, and modular ranks.

## 3. B1 — Low-degree uniqueness

### 3.1 Theorem 4 and divisibility proof

**Verified**, interpreting the stated degrees as multihomogeneous degrees.

I checked all eight steps in `MANUSCRIPT.md:179–188`.

| Step | Finding |
|---|---|
| 1 | The colour invariant dimensions are \(1,0,9,2\). |
| 2 | Rank-one Hermitian Gram matrices span the required nine-dimensional real space. |
| 3 | The specified quaternionic example eliminates the real determinant coefficient for real \(A\). |
| 4 | Reversing \(e_1\) gives the required conjugation parity. |
| 5 | The diagonal phases provide the required divisibility by \(stv\). |
| 6 | Coincident eigenvalues allow the corresponding slot to be eliminated, giving divisibility by \(\Delta(C)\). |
| 7 | Degree exhaustion and parity leave precisely the \(Q_8\) line. |
| 8 | Sign symmetry eliminates the slot-linear terms, and cyclic symmetry leaves precisely the trace multiplier. |

The argument also establishes the two permuted degree-\((4,3,3)\) conclusions.

I recommend explicitly saying *multihomogeneous* in `MANUSCRIPT.md:162–165`. Otherwise, an interpretation allowing lower-degree summands admits examples such as \((1+\operatorname{tr}A)Q_8\).

### 3.2 Independent exact-rank proof

I recomputed the character dimensions using a Weyl denominator expansion and direct symmetric-power weight enumeration. This produced the 1,152-term Weyl denominator and all 30 symmetry-reduced dimension entries independently.

I then evaluated independently generated Jordan trace contractions on **137 Albert triples and 137 quaternionic triples**, using the different prime \(1009\) and the quaternionic subalgebra \(\operatorname{span}(1,e_2,e_4,e_6)\).

| Multidegree | Character dimension | Albert rank | Quaternionic rank | Loss |
|---|---:|---:|---:|---:|
| \((3,3,3)\) | 77 | 77 | 76 | 1 |
| \((4,3,3)\) | 126 | 126 | 126 | 0 |
| Remaining 78 cases | 674 | 674 | 674 | 0 |
| **All 80 cases** | **877** | **877** | **876** | **1** |

The complete independently computed deficiency dictionary is

```text
{(3, 3, 3): 1}
```

The modular lower bounds, character upper bounds and nonzero kernel witness establish the claimed rational ranks. The second proof in `MANUSCRIPT.md:192–198` is sound.

### 3.3 Incorrect counterexample degree

**Confirmed mathematical error.**

`MANUSCRIPT.md:169–177` and `verify_j3o_g9_mubs.py:1464–1466` describe

\[
f(A,B,C)=Q_8(A,[L_A,L_C]B,C)
\]

as having multidegree \((4,3,4)\).

The bracket has multidegree \((1,1,1)\), and the middle argument of \(Q_8\) is cubic. Consequently,

\[
\boxed{\deg f=(6,3,6)}.
\]

Independent exact evaluation gives

| Evaluation | Result |
|---|---:|
| \(Q_8(A,B,C)\) | \(0\) |
| \(f(A,B,C)\) | \(-1/4\) |
| \(f(2A,B,C)\) | \(-16\) |
| \(f(A,2B,C)\) | \(-2\) |
| \(f(A,B,2C)\) | \(-16\) |

The counterexample still disproves unrestricted uniqueness for invariants cubic in \(B\). Its claimed degree must be corrected in both files.

## 4. B2 — Stabiliser hierarchy, moduli and rigidity

**Verified.**

Using the independently established grading multiplication law, I enumerated the relevant invertible linear transformations of \(\mathbb F_3^3\), solved their phase compatibility equations, and counted the character lifts.

| Preserved structure | Independent order |
|---|---:|
| Nine individually labelled idempotents | **1** |
| Three distinguished, cyclically oriented frames | **27** |
| Three distinguished frames with unlabelled idempotents | **108** |
| Unordered triple of unlabelled frames | **648** |
| Unordered maximal quadruple | **648** |
| Unordered base triple with distinguished extension | **162** |

The last two rows clarify the distinction between the manuscript's unordered-triple statement and the requested quadruple convention.

The order-108 action reaches each of the four extensions through exactly 27 elements. Each extension has isotropy 27.

### Tangent calculation

I independently linearised the grading equations for a frame \(u_d\). The orbit tangent has 24 real dimensions. The unbiasedness constraints eliminate the degrees corresponding to the six signed base axes and their translates by \(-d\).

| Points | Number | Constraint rank | Tangent dimension |
|---|---:|---:|---:|
| Mixed | 4 | 12 | 12 |
| Side | 6 | 10 | 14 |

At \([1:1:1]\), the surviving weights are exactly

\[
\{\pm e_i,\ \pm(e_i-e_j):i<j\}.
\]

The fixed-space codimension distribution independently reproduces

\[
6\mapsto8,\qquad8\mapsto6,\qquad10\mapsto12.
\]

The local 12-manifold assertion for a labelled base and the finite-isotropy qualification for the unlabelled quotient are justified.

### Rigidity

`MANUSCRIPT.md:129–138` now gives a valid Step 1. Applying the equality condition to two cyclic labellings places the entire traceless plane in the colour space. The verified cyclic automorphism transfers this to the other two exponents.

All 512 mixed-degree combinatorial tests reproduce. I also obtained exactly 234 four-arcs and zero five-arcs.

## 5. B3 — Completeness gate and adversarial replay

### 5.1 Baseline and previously surviving edits

The literal table contains 20 sections and 111 distinct expected check names. Its ordered name/count digest independently reproduces

```text
956b60b181deb94fdd2e02c38dbc9c1868c9bcfce2a9c413f204a6c623bab1ab
```

I replayed all 160 supplied mutation cases and all 335 sweep cases in isolated in-memory verifier processes. Every case produced its assigned first failure.

| Previously surviving edit | Re-audit |
|---|---|
| Omit triple 2 from enumeration or loop | Killed |
| Zero the diagonal of \(B\) during slice construction | Killed |
| Omit a moduli point | Killed |
| Drop an off-diagonal coordinate of \(B\) during slice construction | Killed |
| Conjugate the explicit fourth frame | Killed |
| Add the specified spurious polynomial | Killed |
| Replace the character section | Killed |

These particular repairs work.

### 5.2 Release blocker — omitted evaluation survives the complete suite

At `verify_j3o_g9_mubs.py:981–985`, replace line 983 with

```python
if t != index[2]:
    ok = ok and q8_sixth(*[X[g] for g in t]) == [d, 0, 0, 0]
```

The verifier still increments the determinant histogram and appends the omitted triple to `seen`.

**Actual replay results**

| Test | Result |
|---|---|
| Full mutated verifier | Exit 0 |
| Reported checks | 111/111 |
| Stdout | Byte-identical to sealed baseline |
| JSON | Byte-identical to sealed baseline |
| Listed mutants against the modified verifier | 160/160 killed |
| Sweeps against the modified verifier | 335/335 killed |

This is a concrete surviving attack against both the completeness gate and the entire supplied mutation suite.

The existing checksum manifest would detect the initial source alteration. The verification pipeline itself accepts the shortened computation and produces the original successful report.

### 5.3 Further surviving mutations

Each of the following fresh edits returned exit 0 and an exact manifest for its affected section.

| Source location | Surviving alteration |
|---|---|
| `verify_j3o_g9_mubs.py:607–608` | Make the innermost trace-associativity domain empty. |
| `:954–955` | Evaluate the same pair of frames 78 times while retaining 702 overlaps. |
| `:1085–1096` | Repeat the zero phase tuple 27 times during candidate enumeration. |
| `:1154–1162` | Compute only one mixed and one side tangent, reusing each for its class. |
| `:1169–1181` | Substitute the grading element `u[(2,2,0)]` for the claimed non-grading frame. |
| `:1216–1219` | Zero `B[:3]` immediately after the domain check. |
| `:1222–1223` | Test one diagonal derivative while retaining the recorded count of nine. |
| `:1239–1240` | Repeat the first gradient component 27 times. |
| `:1269–1272` | Replace `E(k)` by `E(0)` throughout the gradient oracle. |
| `:1586` | Reduce the advertised 130 rank points to 127. |
| `:1679–1682` | Set `B[3] = 0` immediately after the Jordan formula domain check. |
| `:1822–1824` | Replace the 30 character comparisons with repetitions of the trivial invariant calculation. |

The fundamental problem is that the manifest checks recorded names and counts. Those records need stronger connections to the identities and inputs actually evaluated.

### 5.4 CLI and registry behaviour

`verify_j3o_g9_mubs.py:1979–2006` uses permissive argument extraction.

| Invocation or edit | Observed behaviour |
|---|---|
| `--only hygiene --bogus` | Exit 0 |
| `--only hygiene --only bad` | Exit 0 |
| `--only algebra --input fake-data.json` | Exit 0, ignored input |
| `--only bad` | Exit 1 through `KeyError` |
| Missing `--jobs` value | Exit 1 through `IndexError` |
| Registry section removed | Rejected |
| Expected count changed | Rejected |
| Check call omitted | Rejected |

A supported partial run also emits `"all_pass": true` with only its local expected count. The external R4 count pin would reject such a report as a full certificate.

**Required repair:** strict argument parsing, explicit partial-report status, independent evaluation-domain checks, and fresh mutants targeting actual evaluation operands and post-validation substitutions.

## 6. B4 — R4 parity and sealed digests

### 6.1 Verifier parity independently reproduced

| Interpreter mode | Exit | Stderr | Checks | Output match |
|---|---:|---:|---:|---|
| `-I -B` | 0 | 0 bytes | 111/111 | Exact |
| `-I -O -B` | 0 | 0 bytes | 111/111 | Exact |
| `-I -B -W error` | 0 | 0 bytes | 111/111 | Exact |

All three runs independently reproduced the stored SHA-256 values.

```text
stdout
f91b0fd6d3129e34b7211661a9bec38dc796c153ae4a8fb9d0fdf7f24931d5a2

verify_report.json
a29fc91845f295327cc82764e21bb655e122c125403192a24dd0a851a2a1f974
```

The verifier, mutation script and R4 driver each have zero bare assertions, zero floating-point or complex literals and zero true-division operators.

### 6.2 Release blocker — impossible R4 success condition

`run_r4.py:29–30` defines the first two sealed files as `MANUSCRIPT.md` and `verify_j3o_g9_mubs.py`.

Line 103 then executes

```python
ok = ok and read(SEALED[0]) == read(SEALED[1])
```

This requires the manuscript and Python verifier to be byte-identical.

Their verified lengths are 31,380 and 87,001 bytes respectively, and their hashes differ. The condition is false.

Consequently, the supplied driver cannot produce the successful `"all_ok": true` record at `R4_PARITY.json:85` from this snapshot.

There is a second independent inconsistency. `run_r4.py:47–53,96–97` constructs a dictionary of hygiene counts for every Python source. `R4_PARITY.json:70` instead contains a SHA-256 string for the driver's hygiene entry.

**The current sealed success certificate is internally inconsistent.** Correct the driver and regenerate all reports and seals from a clean run.

## 7. W1–W5 and additional mathematical checks

### W1 — Explicit phase law

Verified all 729 products exactly over \(\mathbb Q(\sqrt3,i)\), using the independently constructed Albert product.

\[
-2u_g\circ u_h
=\omega^{(g_1h_2-g_2h_1)(h_3-g_3)}u_{g+h}
\]

holds for independent pairs.

| Product class | Count |
|---|---:|
| Dependent | 105 |
| Independent, phase \(1\) | 336 |
| Independent, phase \(\omega\) | 144 |
| Independent, phase \(\omega^2\) | 144 |

All 702 overlaps equal \(1/3\). The determinant law reproduces 52 zero, 108 positive and 126 negative triples.

### W2 — Reduction and bound

Independent exact calculations establish the octonion derivation dimension 14, the stabiliser dimension 8, and all 512 symbolic triality basis identities.

The independently expanded 39-variable polynomial has 576 nonzero monomials and satisfies

\[
Q_8=2\Delta(C)\operatorname{Im}(a_1a_2a_3)
       \operatorname{Im}\det M_B.
\]

The discriminant, Hadamard and arithmetic-geometric mean arguments give the sharp \(4/27\) bound and the stated equality conditions.

### W3 — Check labels

The claimed non-grading witness is genuine. Independent computation shows nonzero grading components at \((2,2,0),(2,2,1),(2,2,2)\).

However, `verify_j3o_g9_mubs.py:1170–1181` accepts the grading frame \(u_{(2,2,0)}\), which has the same signed values. The check must explicitly exclude all grading frames.

Additional label corrections are needed at `:1524–1546`, where the step numbering no longer matches the eight-step manuscript proof, and `:1432–1433`, where the numerical inequality does not establish uniqueness of a maximising orbit.

### W4 — Mutation quality

The categorisation of 128 mathematical and 32 guard cases reproduces. There are 155 distinct textual replacements among the 160 named cases, with several reused across different sections.

`mutate_j3o_g9_mubs.py:256–257` also reduces the independence predicate to the identically false comparison \(ab\ne ba\).

The suite checks unique names, while permitting redundant changes under different names. I confirmed that duplicating the first algebra mutant under the second mutant's name retains its assigned successful kill. See `mutate_j3o_g9_mubs.py:383–393,409–412`.

### W5 — Prior-art framing

The revised wording is appropriately qualified. The original [Chterental–Đoković paper, Problem 6.3](https://arxiv.org/pdf/0708.4051#page=28) asks for classification and reports the three-parameter family. [MacGregor's preprint](https://hexagonmath.org/pdf/2612.01010v1#page=1) makes the four-basis maximum claim, declares AI generation and explicitly leaves classification unsettled.

The attribution of the thirteen-frame construction is supported by [Cohn–Kumar–Minton, Theorem 8.3](https://arxiv.org/pdf/1308.3188#page=49).

I did not independently certify MacGregor's Lean formalisation.

### Additional exact results

Independent symbolic computation on the full slice verifies all 27 components of the gradient and \(G_9\) structure formulas, together with all four pairings.

Both coordinate-free formulas hold on the independently constructed 137-point integer evaluation set of full invariant rank 77, establishing the polynomial identities by injectivity.

I also independently recovered

\[
\|\!G_8\!\|^2_{\rm canonical}=\frac{32}{81},
\qquad
\|\!G_9\!\|^2_{\rm canonical}=\frac{160}{243},
\]

and the explicit witness value

\[
v=\frac{50053+95489\sqrt{2329}}{6718464}.
\]

All four critical derivatives vanish exactly in the corresponding independently parametrised family. Global optimality remains conjectural, as stated.

## 8. Final disposition

The mathematical core is substantially supported by independent exact calculations. Release remains blocked by the surviving completeness attacks and the inconsistent R4 certificate. The counterexample multidegree and check-label issues also require correction.

Both snapshot integrity checks passed. No files were changed.

VERDICT: FAIL
