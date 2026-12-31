VERDICT: PASS_WITH_FIXES | P0:0 | P1:2 | P2:4

I read all 18 files, including the complete certificate data, receipts, mutation records and manifest. I re-derived the mathematical arguments, independently recomputed the quantum gaps and classical contractions, executed both verifiers, the mutation suite and orchestrator, and checked the cited literature.

All execution used Python 3.14.8 with bytecode generation disabled. Tampering and exception-injection experiments were performed in memory. Filesystem entry rejection was checked through the inventory implementation and its controls, without creating actual symlinks or additional files. All 17 manifest digests matched before and after the audit. **No bundle file was modified.**

An important scope clarification: the quantum theorems concern **distance two**. The constant \(D=4\) bounds a fourth moment.

## P0

**None found.** The stated mathematical upper bounds survive independent reconstruction.

### Quantum proof

I checked the derivation in `MANUSCRIPT.md:7–318`, including the following potential failure points.

| Argument | Audit result |
|---|---|
| Detection, normalization and MacWilliams identities, lines 7–37 | Correct, including the factor \(4h\). |
| Reduced projectors and bias-dependent norm identities, lines 41–76 | Correct, including the singular case \(r_*=1\). |
| Shell Gram inequalities and recentering, lines 78–135 | Correct signs, incidence factors and discarded-term directions. |
| Operator equation and residual estimates, lines 139–164 | Correct coefficients and budget inequalities. |
| Cubic and quartic locality estimates, lines 168–217 | Correct triangle multiplicities, determinant contribution, cofactor normalization and cross-term estimate. |
| Paired operator contradiction, lines 221–292 | Correct noncommutative trace manipulation, weighted Cauchy–Schwarz, Young inequalities and square completion. |
| Rank exclusion and subspace inheritance, lines 294–318 | Correct for arbitrary detecting subspaces. |

In particular, the fourth-moment calculation genuinely gives
\[
\|H^2\|_2^2
\le 1+8(1-z)+\frac43z+(1-z)+\frac{32}3z+6(1-z)
=16-3z\le16.
\]

The refinement therefore legitimately uses \(D=4\).

My separate exact-rational calculation reproduced every original certificate gap, every refined multiplier vector, and the following endpoint floors.

| Length | Excluded rank | Refined floor | Ceiling | Floor at ceiling |
|---:|---:|---:|---:|---:|
| 19 | 121736 | 10468718 | 121735 | −17959373 |
| 21 | 490505 | 1849697 | 490504 | −6990064 |
| 23 | 1973811 | 611144 | 1973810 | −2095868 |
| 25 | 7934894 | **42876** | 7934893 | −774492 |

At length 25, I independently obtained the following.

| Rank | \(L=115453/200000\) | \(L=29/50\) |
|---:|---:|---:|
| 7934895 | 714923 | 860237 |
| 7934894 | −102429 | **42876** |
| 7934893 | −919788 | −774492 |

At rank \(7934894\), the refined gap is exactly
\[
\frac{13354913380953092023467813806769964610484775475984051}
{311470917225958092380070027373458202845000000000000000000}.
\]

The recorded \(u,\sigma,\mu\) and all 31 reconstructed Gram blocks check correctly.

### Classical proof

The orbit normalization, permutation invariance, complementary matrix, signed-pair compression, character-square constraints, odd-cardinality restriction, balanced-distance caps and fiber recursion in `MANUSCRIPT.md:322–392` are valid.

I independently accumulated the signed blocks by counting agreements and disagreements on paired coordinates, evaluated the distance caps, checked PSD by rational Schur complements, and reconstructed every contracted slack.

| Certificate | PSD blocks | Total rank | Orbit slacks | Spectral LP | Contracted upper |
|---|---:|---:|---:|---:|---:|
| Length 17, odd | 18 | 159 | 101 | \(32768/77\) | 340 |
| Length 18, base | 20 | 20 | 127 | \(2048/3\) | 682 |

All 228 slacks matched exactly and were nonnegative. The length-17 contracted value lies below 341 by exactly
\[
\frac{1040998706590904398945}{3333333330793616206433}.
\]

The restriction to cardinality 341 is logically sufficient because every larger code contains a 341-word subcode. Splitting on one coordinate then proves \(A(18,6)\le680\).

## P1

### 1. The literal zero-shared-code independence claim fails

**Locations**

- `independent_oracle.py:4–11,135–136,375–379,489–492`
- `verify_quantum_d4_and_a18_6.py:148–149,310–313,525–528`
- `independent_oracle.py:509–534,728–747`
- `verify_quantum_d4_and_a18_6.py:531–558,880–904`

An AST comparison identified three exactly identical function bodies, disregarding function names and source locations.

| Primary | Oracle |
|---|---|
| `C` | `binom` |
| `dual_keys` | `dual_keys` |
| nested `rnd` | nested `rnd` |

The reduction regression and classical monotonicity routines also contain substantial structurally matching logic.

The mathematical algorithms nevertheless demonstrate meaningful independence. The oracle uses a Krawtchouk recurrence, characteristic coefficients, coordinate-polynomial expansion, rational root bisection and separate coefficient elimination. Neither verifier imports the other.

The absolute claim of zero shared code or duplicated helpers is unsupported by the source. Identical bodies establish duplication, although source inspection alone cannot establish their authorship history.

**Exact repair:** independently replace the duplicated oracle helpers. Generate its schema from a separately organized field specification, replace the shared pseudorandom recurrence with deterministic indexed Givens choices, and implement its binomial handling independently. Alternatively, qualify the independence claim to describe separate implementations of the substantive mathematical algorithms and disclose the common auxiliary routines.

### 2. Mutant m17 is killed by canonical encoding before gap comparison

**Locations**

- `mutate_records.py:108–109,320`
- `verify_quantum_d4_and_a18_6.py:116–122,358`
- `independent_oracle.py:105–109,419`
- `MUTATION_REPORT.json:414–425`

The mutation increments the numerator of the recorded length-19 gap without reducing the resulting fraction.

For the stored numerator \(a\) and denominator \(b\), I computed
\[
\gcd(a+1,b)=324.
\]

Consequently both routes reject the mutant during canonical rational parsing. The reasons recorded in the report are both `gap`. Neither reaches the actual computed-versus-recorded gap comparison.

The mutant does change a genuine certificate value. Its recorded kill provides evidence of representation validation but does not establish that the numerical gap comparison rejects this particular change.

I repeated the experiment with the mutated fraction reduced. Both routes then correctly rejected it through their gap comparisons.

**Exact repair:**

```python
def m17(raw):
    cell = det(raw, 19)["gap"]
    value = Fr(cell[0] + 1, cell[1])
    cell[:] = [value.numerator, value.denominator]
```

Require the expected comparison-stage rejection for this mutant and regenerate the mutation receipt and seal.

## P2

### 1. Endpoint failure and negative numerical gap are conflated

**Locations:** `verify_quantum_d4_and_a18_6.py:411–422,459–474`, `independent_oracle.py:435–442`.

The primary returns `Q(-1)` when a required hypothesis fails. Its endpoint checks subsequently accept nonpositive values.

For example, with the shipped length-19 original multipliers at rank 121470, I obtained
\[
A=-75137/1639440100.
\]
The primary returns \(-1\), while the oracle returns an unavailable gap. There is no valid radical tangent evaluation at that rank.

The oracle also checks `fixed_floor <= 0`, which alone would allow a strictly positive gap smaller than \(10^{-9}\).

Neither issue affects the shipped endpoints, which I independently verified.

**Repair:** distinguish an unavailable evaluation from a rational gap. Require a defined exact gap satisfying \(G\le0\) before computing or checking its floor.

### 2. Two docstrings misdescribe the meaning of \(D\)

**Locations:** `verify_quantum_d4_and_a18_6.py:13–14,267,317`.

The expressions “distance constant” and “squared HS norm constant” are misleading. The proof establishes
\[
\|H^2\|_2\le D,\qquad \|H^2\|_2^2\le D^2.
\]

**Repair:** consistently describe \(D\) as the fourth-moment norm bound. Preserve \(d=2\) as the quantum distance parameter.

### 3. The spectral LP description should explicitly retain forbidden distances

**Location:** `MANUSCRIPT.md:383`.

The phrase describing the LP as having “just” nonnegativity, normalization and spectral constraints relies on the earlier forbidden-distance convention.

Read literally without that convention, \(x_i=1\) for every distance is feasible and gives objective \(2^n\), contradicting the displayed LP optima.

The implementations correctly restrict the distance inventory.

**Repair:** explicitly state \(x_1=\cdots=x_5=0\), or define the variable domain as \(i\in\{0,6,\ldots,n\}\) in the LP description.

### 4. Minimum Python version is unspecified

**Locations:** `README.md:18`, `independent_oracle.py:116`.

The oracle requires `str.removeprefix`, introduced in Python 3.9.

**Repair:** specify Python 3.9 or newer, and optionally record the interpreter version used for the released receipts.

## Additional verification findings

### Mutation and crash accounting

All 60 registered mutations produce distinct, nonempty changes to certificate or theorem data. I found no dummy or purely descriptive mutants.

| Check | Observed |
|---|---:|
| Primary semantic rejections | 60/60 |
| Oracle semantic rejections | 60/60 |
| Survivors | 0 |
| Unexpected crashes | 0 |
| Boundary rejections | 12/12 |
| Injected crashes correctly classified | 10/10 |
| `crash_as_kill` | 0 |

`mutate_records.py:384–401,451–486` correctly reserves semantic rejection for each verifier's dedicated `CertificateRejected` exception. Both routes are required to reject every registered mutant.

I additionally injected `ValueError`, `TypeError`, `KeyError`, `RuntimeError` and `ZeroDivisionError` inside each verifier's execution path. All ten were classified as crashes.

The m17 qualification above remains applicable.

### Exact arithmetic, receipts and inventory

- No bare assertions or floating-point literals were found in the four Python files. I inspected the division expressions and confirmed rational operands on the active mathematical paths.
- Both verifiers enforce the shipped theorem parameters, identifiers, levels, block inventories, rational encodings, witness policies and complete orbit slack inventories.
- Default and `--check` executions passed. All three orchestrated interpreter modes produced identical component outputs.
- All four receipts were reconstructed successfully. In-memory changes to each receipt and the manifest were rejected.
- Individually modified component receipts remained rejected after rebuilding the outer receipt and checksum manifest around them.
- The orchestrator's `lstat` inventory rejects unlisted entries, nonregular files and symlinks. Standalone component checkers rely on the orchestrator for whole-directory enforcement.
- No residual host paths or unexplained internal tracking identifiers were found.

The seal is a reproducibility and local consistency mechanism. Authenticity against coordinated replacement of verifier source and corresponding generated material requires an independently trusted digest or signature. The README describes a local seal, so I do not count that limitation as a defect.

### Literature and attribution

The substantive numerical comparisons checked out.

- [Xiang, Theorem 2 and equation (10)](https://aixiv.online/pdf/2612.03867) supplies the stated cubic and interpolation coefficients. Exact substitution at each claimed cubic ceiling and the next integer reproduced all four ceilings.
- [Nie, version 2.0](https://raw.githubusercontent.com/GhoulRabbit/odd-distance-two-variance/d1613a8854/README.md) explicitly reports 120669 at length 19.
- [Smolin–Smith–Wehner](https://arxiv.org/pdf/quant-ph/0701065), [Rigby–Olivier–Jarvis, equation (40)](https://arxiv.org/pdf/1907.04537), and [Yu–Chen–Oh, Figure 1(c) and the accompanying construction](https://arxiv.org/pdf/0709.1780) support the construction dimensions.
- [Schrijver's signed-block formulation](https://homepages.cwi.nl/~lex/files/codes.pdf), [Brouwer's odd-cardinality explanation](https://aeb.win.tue.nl/codes/lpdetail.html), [Brouwer's binary code table](https://aeb.win.tue.nl/codes/binary-1.html), and the [four-point SDP paper](https://arxiv.org/abs/1005.4959) support the classical comparisons.
- The [general quantum Singleton bound](https://arxiv.org/pdf/2010.07902) confirms the manuscript's distinction concerning actual distance-four codes.

I found no material citation error. I verified the cited statements and relevant numerical comparisons, without independently establishing exhaustive worldwide priority.

**Bottom line:** The mathematical certificates and stated upper bounds are sound on this audit. The two material fixes concern the absolute independence claim and the mutation suite's evidence for numerical gap rejection. Neither changes the certified bounds.
