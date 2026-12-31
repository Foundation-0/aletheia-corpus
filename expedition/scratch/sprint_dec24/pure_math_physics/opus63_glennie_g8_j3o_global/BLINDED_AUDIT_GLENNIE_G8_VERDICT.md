# Blinded adversarial audit

## VERDICT — `PASS_WITH_FIXES`

**The sharp bound \(4/27\) survives the audit.** I found no counterexample to the master identity, either universal inequality, the claimed Hessian spectrum, or the uniqueness of the maximizing orbit for each sign.

I did find several gaps in the written proof and concrete weaknesses in the verification infrastructure. All the mathematical gaps identified below are repairable without changing the theorem.

| Claim | Audit result |
|---|---|
| Master identity, including constant and sign | PASS |
| Step 1 — diagonalization | PASS |
| Step 2 — simultaneous reduction | **FIX REQUIRED** |
| Step 3 — polynomial certification | PASS |
| Step 4 — sharp bound | PASS |
| Corollary 1 — universal inequality | PASS |
| Corollary 2 — total antisymmetry | PASS |
| Corollary 3 — frame inequality | PASS, add the omitted constant calculation |
| Corollary 4 — unique free orbit | **FIX REQUIRED** |
| Exact witness and Hessian | PASS |
| Verification and mutation integrity | **FIX REQUIRED** |
| Floating-point exploration | Values reproduced, diagnostic caveats |

The workspace remained unchanged. All independent calculations were performed through stdin without creating files.

---

## 1. BLOCKERS / GAPS

### G1. Step 2 contains undefined operations

**Location:** `MANUSCRIPT.md:40–42`, `S3`.

Both prescriptions

\[
u=\frac{\bar x_1}{|x_1|},
\qquad
v^3=\frac{\bar x_2}{|x_2|}
\]

are undefined when the corresponding slot vanishes.

Moreover, when either slot vanishes, the full remaining stabilizer need not have dimension 14.

**Required repair:** Specify that the corresponding transformation is skipped when a slot is zero. Use the subgroup fixing the two real **unit slot vectors**, regardless of whether the actual entries vanish. That subgroup has the required 14-dimensional Lie algebra and suffices throughout.

This repairs all seven nonempty zero-slot masks.

### G2. Corollary 4 omits essential group-action details

**Location:** `MANUSCRIPT.md:65–68`, `verify_glennie_global_j3o.py:1075–1081`.

The inference from an eight-dimensional orbit to transitivity needs additional justification. The optimal matrices form **two** components distinguished by determinant sign.

Furthermore, infinitesimal freeness does not establish global freeness. A finite nontrivial stabilizer could have zero Lie algebra.

The written proof needs to establish the gauge choice, preservation of the determinant component, transitivity within that component, and triviality of the full stabilizer.

I supply a complete repair in §3 below.

### G3. The verifier can silently omit checks or inflate their count

**Location:** `verify_glennie_global_j3o.py:1118–1146`.

The worker returns the entire accumulated `RESULTS` list. A process reused for subsequent sections consequently returns previous results again.

I reproduced this with `--jobs 2`.

```text
SUMMARY 149/149 checks passed, 0 failed
```

There were only **61 distinct check IDs**.

Additional in-memory mutations produced the following results.

| Adversarial mutation | Observed result |
|---|---|
| Remove the entire `s4_definition` section | **59/59 passed** |
| Remove every verifier section | **0/0 passed** |
| Discard all off-diagonal coordinates of the computed \(G_8\) | **61/61 passed** |
| Remove all 40 S9 test points | Correctly rejected |
| Change Hessian metric scaling | Correctly rejected |

The third survivor is particularly informative. At line 910, replacing the computed vector by its diagonal projection escapes S4 because the contraction uses diagonal \(C\).

The original scalar identity remains valid. The test suite cannot independently certify arbitrary modifications of the full \(G_8\) implementation.

**Required repair:** Reset results per worker invocation, require an exact expected set of unique check IDs, reject empty suites, and test the full \(G_8\) expression on general off-slice triples.

### G4. Reproduction manifest is absent

**Location:** `MANUSCRIPT.md:126`.

`SHA256SUMS.txt` does not exist in the supplied directory. The prescribed manifest verification cannot be performed.

The two JSON report hashes recorded in `R4_PARITY.json` do match the supplied reports.

### G5. The conceptual explanation overstates the obstruction

**Location:** `MANUSCRIPT.md:108–111`.

Noncommutativity alone does not characterize a nonzero first factor. A nonzero commutator can have zero determinant.

Likewise, three complex-linearly independent transverse directions can have a nonzero real determinant with zero imaginary part.

I independently checked both phenomena. For example,

\[
B=\frac1{\sqrt6}(0\mid 1+e_2,1+e_4,1+e_6)
\]

is spin-1 and has an invertible \(M_B\) with real determinant. Nevertheless, \(Q=0\) on the slice.

The explanation should explicitly describe the two **imaginary determinant factors**. The invariant-theoretic discussion also needs justification if intended as a separate proof.

---

## 2. INDEPENDENT ZERO-SHARED-CODE CHECK RESULTS

I constructed an independent implementation using:

- Oriented Fano-plane multiplication, without Cayley–Dickson recursion.
- Upper-triangular Hermitian matrix coordinates and direct matrix-unit multiplication.
- Exact rational Jordan products.
- The polarized quadratic representation to construct \(G_8\).
- An independent uncentered cubic discriminant calculation.
- Second-order Taylor polynomials over \(\mathbb Q(\sqrt2)\) for the Hessian.

No supplied Python module was imported or executed as part of these independent mathematical calculations.

The \(G_8\) normalization agrees with the published [Jordan algebra implementation of Glennie's identities](https://cran.r-project.org/web/packages/jordan/vignettes/jordan.html).

### Randomized and adversarial rational tests

Exact stdout:

```text
seed 20261230
slice 160/160, Q nonzero 160
zero-slot masks 7/7
dense off-slice 192/192, Q nonzero 192 permutations 120/120, shifts 20/20
repeated 48/48, near collision 48/48, scalar 48/48
off-slice non-spin exact frame equality 48/48
canonical signed Q -4/27 B negated 4/27
```

All 192 dense triples had nonzero diagonal coordinates, distinct spectra, and non-spin-1 centered spectra.

The near-collision tests used rational perturbations of size \(10^{-24}\). The frame-equality tests independently varied the three spectra through quadratic polynomials of the maximizing matrices and applied a common non-diagonal rational orthogonal transformation.

**The 48 non-spin exact frame equalities constitute a particularly strong test of Corollary 3.**

### Independent symbolic expansion

I additionally constructed a different polynomial representation using sorted tuples of variable indices, avoiding packed exponents entirely.

```text
formal variables 39 permutation supports [576, 576, 576, 576, 576, 576]
multidegrees {(3, 3, 3)} coefficients of Q {-2: 288, 2: 288}
direct operator order True
```

All six permutations agreed with the claimed signed polynomial.

### Triality and Lie algebra

```text
phi symbolic sphere reduction 378/378
cyclic cube step 24/24
rational Leibniz rank 677 Der 52
fix C 28 frame 28 two real units 14 third real 14 third i 8
fix C,A 8 fix C,A,B 0
all bracket rank 52
```

I solved the complete derivation equations over \(\mathbb Q\), independently recovering the rank 677. This also removes reliance on the verifier's modular lower-bound calculation.

### Exact witness and Hessian

```text
scaled Q 32 Q* 4/27 spin 3/3, frame overlaps 27/27
G8 and U forms agree through order two, radial gradient 81/81
full (0, 20, 52) -4/3(1) -10/9(3) -8/9(6) -2/3(7) -4/9(3) 0(52)
C fixed (0, 20, 28) -8/9(3) -2/3(6) -4/9(7) -2/9(4) 0(28)
```

I obtained this Hessian without the verifier's derivation-coordinate construction.

At the rescaled witness, with \(s=(3,2,6)\), I checked the ambient gradient

\[
\nabla_{X_j}Q=\frac{48}{s_j}X_j.
\]

I then restricted the corrected ambient Hessian to the orthogonal complement of

\[
I,\quad X_j,\quad X_j^2-\frac{2s_j}{3}I
\]

in each slot. Exact matrix powers, Newton identities and polynomial factorization recovered the spectrum without supplying the expected eigenvalues.

**Every reported Hessian multiplicity agrees.**

---

## 3. ADVERSARIAL PROOF AUDIT

### Step 1 — Compactness and diagonalization

**PASS.**

Compactness follows directly from preservation of the positive-definite trace metric. Indeed,

\[
\operatorname{Tr}_{\mathrm{End}(J)}L_X=9\operatorname{tr}X,
\]

so algebra automorphisms preserve the trace and therefore the metric. The automorphism group is a closed subgroup of an orthogonal group.

Consequently, the orbit is already compact and equals its closure.

Once a nonzero off-diagonal entry is made real, a real plane rotation diagonalizes the corresponding real symmetric \(2\times2\) block. Its contribution to the diagonal-square sum increases by exactly

\[
2|x_s|^2>0.
\]

This remains true when the original diagonal entries coincide. Repeated eigenvalues cause no difficulty.

The identification of the automorphism group with compact \(F_4\) is also standard and independently documented in [Baez, The Octonions, §4.2](https://math.ucr.edu/home/baez/octonions/node15.html).

### Step 2 — Triality and simultaneous reduction

**PASS after G1.**

The essential Moufang identity is

\[
(ux)(yu)=u(xy)u.
\]

After conjugation, this gives the required transformation of the third Peirce slot. The remaining product relations follow from trace-form associativity and orthogonality. My separate symbolic sphere reduction verified all 378 basis pairs.

For a real \(x_1\) and unit \(v\),

\[
\bar v(x_1v^2)\bar v
=x_1\bar vv^2\bar v
=x_1.
\]

This calculation occurs in the associative subalgebra generated by \(v\).

Similarly, choosing \(v\in\mathbb R[x_2]\) gives

\[
v(x_2v^2)=v^3x_2=|x_2|.
\]

Negative real \(x_2\) admits \(v=-1\). Zero entries are handled by skipping the corresponding step.

For the final reduction, take the compact subgroup fixing the diagonal frame and both real unit slot vectors. Its identity component is compact, with tangent orbit dimension six on \(S^6\). Its orbit is therefore open and closed in connected \(S^6\).

The orbit is all of \(S^6\). Connectedness of the entire stabilizer is unnecessary.

### Step 3 — Master identity

**PASS. No exponent aliasing found.**

`S4` performs exact coefficient arithmetic. It does not use interpolation.

Each variable belongs to precisely one of the three argument blocks, and the separately homogeneous degree is \((3,3,3)\). Thus every individual exponent is at most three throughout the relevant expressions.

The three-bit exponent packing at lines 46–109 accommodates exponents through seven. No carry can occur in S4.

The support count also follows independently:

\[
6\cdot4\cdot24=576.
\]

These factors come respectively from the Vandermonde, the imaginary complex triple product, and the imaginary complex determinant.

The complex-coordinate convention

\[
z=(b_2+ib_3,\ b_4+ib_5,\ b_6-ib_7)
\]

is correct because \(e_1e_6=-e_7\).

Consequently,

\[
\boxed{Q=\operatorname{Im}\det[A,C]\operatorname{Im}\det M_B}
\]

has exactly the claimed sign and normalization.

The equality between the two definitions of \(Q\) also admits a direct trace-form proof using

\[
\langle Z,\{D,Z,W\}\rangle
=\langle D,U_ZW\rangle.
\]

Applying this to both antisymmetrized terms produces the factor three.

### Step 4 and Corollary 1 — Universal inequality

**PASS.**

The AM–GM certificate at lines 53–54 expands correctly.

For traceless \(C\), its characteristic polynomial is

\[
t^3-\frac{\operatorname{tr}C^2}{2}t-\det C.
\]

Its discriminant is exactly

\[
V(C)^2=\frac{(\operatorname{tr}C^2)^3}{2}
-27(\det C)^2.
\]

Hence at \(\operatorname{tr}C^2=2\),

\[
V(C)^2=4-27(\det C)^2\le4.
\]

Translation invariance follows from the master identity and reduction. Separate cubic homogeneity then yields the claimed universal inequality.

If any traceless part vanishes, translation invariance gives \(Q=0\) immediately, avoiding division by zero during normalization.

### Corollary 2 — Total antisymmetry

**PASS.**

The three transpositions are checked as polynomial identities on the same slice. Simultaneous automorphism invariance extends them to arbitrary triples. My independent polynomial expansion verified all six permutations.

### Corollary 3 — Frame bound

**PASS. The constant is correct for every spectrum.**

Fix three ordered Jordan frames and write

\[
A=\sum_i a_ip_i,\qquad
B=\sum_i b_iq_i,\qquad
C=\sum_i c_ir_i.
\]

The resulting polynomial \(P(a,b,c)\) has multidegree \((3,3,3)\).

Whenever two \(c_i\) coincide, the master identity gives \(P=0\). Antisymmetry gives the identical conclusion for each pair of \(a_i\) and \(b_i\).

The nine distinct linear factors therefore divide \(P\). Their product exhausts its multidegree, giving

\[
P=\Phi(F_A,F_B,F_C)V(a)V(b)V(c).
\]

Now evaluate at \(a=b=c=(1,0,-1)\) **in those same arbitrary frames**. Each Vandermonde equals two. Therefore

\[
8|\Phi|\le\frac4{27},
\qquad
|\Phi|\le\frac1{54}.
\]

Hence

\[
\boxed{|Q|\le\frac{|V(A)V(B)V(C)|}{54}}.
\]

Repeated eigenvalues give zero on both sides. Frame nonuniqueness is harmless because no division by a vanishing Vandermonde is required.

The manuscript should include the displayed evaluation explicitly.

### Corollary 4 — Equality and free-orbit classification

**PASS after the following repair.**

Hadamard and AM–GM give

\[
|\operatorname{Im}\det M|
\le|\det M|
\le\prod_i\|z_i\|
\le\frac1{3\sqrt3}.
\]

Equality requires:

- All three rows have norm \(1/\sqrt3\).
- The rows are Hermitian-orthogonal.
- The determinant is purely imaginary.
- There is no unused norm in diagonal or complex components of \(B\).

Equivalently,

\[
\sqrt3M\in U(3),\qquad
\det(\sqrt3M)=\pm i.
\]

The equality conditions for \(A\), together with Step 2, allow the gauge

\[
A=\frac1{\sqrt3}(0\mid1,1,e_1).
\]

The first two slots can be chosen positive. The residual \(G_2\) action moves either imaginary direction of the third slot to \(e_1\).

An automorphism fixing the ordered diagonal frame preserves the three Peirce slots. Once it fixes both real unit slot vectors, the slot-product identities force the three orthogonal slot maps to agree and define a common octonion automorphism. Fixing \(A\) additionally fixes \(e_1\).

This subgroup acts complex-linearly and unitarily on \(\mathbb C^\perp\). Preservation of the alternating determinant form forces complex determinant one. Its dimension is eight, so its compact image is all of \(SU(3)\).

For two normalized matrices \(N_1,N_2\) with the same determinant,

\[
N_1^{-1}N_2\in SU(3).
\]

Thus the action is transitive within each determinant component and free because the matrices are invertible.

Finally, fixing the canonical triple forces the common octonion automorphism to fix \(e_1,e_2,e_4\), which generate \(\mathbb O\). The full stabilizer is trivial.

**Sign check:** The canonical slice witness printed in the manuscript has \(Q=-4/27\). Negating \(B\) gives \(+4/27\). The manuscript's absolute-value assertion is correct.

---

## 4. VERIFICATION & MUTATION INTEGRITY AUDIT

### Execution results

The requested direct command completed successfully.

```text
SUMMARY 61/61 checks passed, 0 failed
```

The sandbox denied temporary-directory execution. I therefore replayed the mutation harness with in-memory source and report handling, preserving its mutation definitions, subprocess flags and classification logic.

| Interpreter mode | Verifier | Mutations | Archived stdout and JSON |
|---|---:|---:|---|
| `-I -B` | 61/61 | 51/51 killed | Match |
| `-I -O -B` | 61/61 | 51/51 killed | Match |
| `-I -B -W error` | 61/61 | 51/51 killed | Match |

All three mutation replays returned zero with empty stderr.

### Line-by-line assessment

| Section | Finding |
|---|---|
| S0 | No floats, true division or bare asserts detected. The static hygiene check is appropriate for this source. |
| S1 | Correct octonion and Jordan arithmetic. The internal matrix oracle shares its octonion multiplication implementation with the primary calculation. |
| S2 | Derivation equations, modular rank argument and commutator basis are sound. |
| S3 | Symbolic automorphism checks are substantive. The written zero-slot cases require repair. |
| S4 | Genuine coefficient-level identities. The \(G_8\) test covers its scalar contraction on the slice. |
| S5 | Polynomial certificates are correct. The final bound check at line 935 verifies numerical constant arithmetic only. |
| S6 | Exact field arithmetic, witness values and overlaps agree independently. |
| S7 | Hessian and spectrum calculations are correct. The directional gradient comparison has limited diagnostic power at a stationary point. |
| S8 | Correct infinitesimal ranks. Global classification requires the additional argument above. |
| S9 | Both squared inequalities have correct constants. The 40 tested inputs are nonzero after centering. |
| Mutation harness | All 51 transformations are distinct and have unique source targets. They exercise 28 distinct first-failing check IDs. |

**I cannot certify zero vacuity or zero tautology.** The empty-suite survivor, omitted-section survivor, projected-\(G_8\) survivor and duplicated worker results directly contradict such a certification.

Several supplied mutations also alter expected answers themselves. Those demonstrate assertion sensitivity, but provide weaker evidence of implementation correctness than independent computational mutations.

### Floating-point exploration

I reproduced the archived exploration summary exactly using the designated Python environment and in-memory report capture.

| Diagnostic | Reproduced result |
|---|---:|
| Riemannian runs | 96 |
| Maximum first-basin absolute error | \(1.6931\times10^{-14}\) |
| Maximum best-value absolute error | \(1.6182\times10^{-14}\) |
| L-BFGS-B final values within \(10^{-9}\) | 400/400 |
| Largest excess over \(4/27\) | \(5.4956\times10^{-15}\) |
| Abnormal internal L-BFGS-B terminations | 197/2400 |

`explore_f4_global.py:251–254` does not inspect optimizer success flags. Twenty Riemannian runs also reported final gradient norms above the requested tolerance.

The numerical value claims survive. Claims of universal optimizer convergence would require qualification.

---

## 5. Final disposition

The principal theorem is mathematically sound under the stated unit spin-1 normalization, and the independent exact calculations provide substantial corroboration.

Before treating this as a finished certificate, I would require:

1. Explicit zero-slot branches in Step 2.
2. The fixed-frame constant calculation in Corollary 3.
3. The determinant-component and full-stabilizer argument in Corollary 4.
4. Verifier completeness checks and worker-result isolation.
5. Independent off-slice \(G_8\) coverage.
6. Correction of the conceptual explanation and restoration of the missing manifest.

**Final verdict: `PASS_WITH_FIXES`.** No change to the sharp constant, master identity, frame inequality, or Hessian spectrum is indicated.
