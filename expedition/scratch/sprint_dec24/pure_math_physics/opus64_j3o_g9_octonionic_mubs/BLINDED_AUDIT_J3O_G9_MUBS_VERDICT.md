# Independent adversarial audit

**VERDICT: PASS_WITH_FIXES**

The principal mathematical results survived independent exact-arithmetic testing. I found **one counterexample to an overgeneralized invariant-theory statement, a genuine qualification concerning the moduli space, several surviving adversarial mutations, and a certificate hash discrepancy**.

The exact lower bound for \(\|G_9\|^2\), both coordinate-free formulas, the structural identities, the invariant dimensions, and the four-frame rigidity result are all supported by my independent calculations.

I made no changes to the snapshot.

## BLOCKERS:

### B1. The unrestricted invariant-uniqueness statement is false

**Location:** `REPORT.md:56–59`.

The argument begins with an arbitrary \(F_4\)-invariant of degree three in \(B\) vanishing on \(H_3(\mathbb H)^3\), then concludes that
\[
f(A,B,C)=\beta(A,C)Q_8(A,B,C).
\]

This conclusion requires additional degree restrictions.

Here is an explicit counterexample to the unrestricted version. Define
\[
f(A,B,C)=Q_8\bigl(A,[L_A,L_C]B,C\bigr).
\]

This is \(F_4\)-invariant, cubic in \(B\), and vanishes on every quaternionic subalgebra because that subalgebra is closed under Jordan products.

Using the report's octonion indexing, take
\[
A=(0\mid1,1,e_1),\qquad
B=(0\mid e_2,e_4,e_6),\qquad
C=\operatorname{diag}(1,0,-1).
\]

My independent exact evaluation gives
\[
\boxed{Q_8(A,B,C)=0,\qquad f(A,B,C)=-\frac14.}
\]

Consequently, no everywhere-defined scalar multiplier \(\beta(A,C)\) can give the stated factorization in that generality.

**The intended low-degree uniqueness claims survive.** The report should explicitly restrict the argument to the relevant multidegrees and supply the missing divisibility argument. I give a repair below.

### B2. The stabilizer assertion depends on frame labelling

**Location:** `REPORT.md:32–46`.

The assertion that the maximal triple has trivial stabilizer is correct when all its primitive idempotents are individually labelled.

For unlabelled frames, the grading immediately supplies nontrivial automorphisms. Every character
\[
\chi:\mathbb F_3^3\longrightarrow\mu_3
\]
defines
\[
u_g\longmapsto\chi(g)u_g.
\]

The grading makes this multiplicative, and compatibility with complex conjugation makes it a real Jordan automorphism. It cyclically permutes the idempotents within each grading frame.

Thus a subgroup of order \(27\) stabilizes every grading frame setwise.

The distinction affects the moduli assertion.

- The fixed-base solution manifold really is smooth of dimension 12.
- The moduli problem with individually labelled base idempotents also has the asserted local dimension.
- The quotient by unlabelled-frame symmetries has nontrivial finite isotropy at the grading solutions.

I independently computed the character action on the tangent space at \([1:1:1]\). Its complex weights are
\[
\{\pm e_i,\ \pm(e_i-e_j):1\leq i<j\leq3\}.
\]
The 26 nonidentity characters have fixed-space codimensions \(6,8,10\), with frequencies \(8,6,12\), respectively.

This is a genuine quotient singularity issue. The smooth-manifold claim needs to specify the moduli convention.

Likewise, the count of four extensions concerns **four unlabelled frames**. There are 24 orderings of those four frames collectively when the base is fixed.

### B3. The verification certificate does not establish complete coverage

I introduced nine additional adversarial edits and ran the full verifier against them through stdin.

Seven survived, including the following.

| Adversarial edit | Result |
|---|---|
| Omit noncollinear triple number 2 from the determinant test | **71/71 PASS** |
| Set all three symbolic diagonal coordinates of \(B\) to zero | **71/71 PASS** |
| Omit one of the four maximal moduli points | **71/71 PASS** |
| Remove one symbolic off-diagonal coordinate of \(B\) from the coordinate-free slice | **71/71 PASS** |
| Conjugate the explicit nongrading frame, reversing its two nonzero signed values | **71/71 PASS** |
| Add a spurious polynomial to the reduced critical-value expression | **71/71 PASS** |
| Replace the entire character-check section with another wedge check | **66/66 PASS** |

The clearest defects are:

- `verify_j3o_g9_mubs.py:699–715` accepts any determinant block containing more than 60 triples. It does not require the exact expected index set.
- Lines 745–754 never check that all seven intended moduli points were visited.
- Line 767 checks absolute values where the report asserts a specific signed result.
- Lines 894–910 check the critical-family substitution at only one rational point.
- The final success condition requires a nonempty collection of passing checks, with no required manifest of checks.

These are **certificate-strength defects**. I independently verified the omitted mathematical content on the original, unchanged snapshot.

### B4. The supplied parity manifest has an incorrect verifier JSON hash

The actual SHA-256 digest of `verify_report.json` is

```text
9eaf9a4a009277880b21df676531240f5d3d00c8ba6a20c1536e440fba00bda4
```

`R4_PARITY.json:13,20,27` records

```text
8823701747ddc089753ce2c62d3234435b31b95824cfb142939129207dc0033d
```

Fresh execution in all three interpreter modes reproduced the **actual snapshot JSON**, including its first digest above.

The stdout hashes agree with the stored parity manifest, as does the mutation-report hash.

The snapshot also lacks the `SHA256SUMS.txt` referenced by `REPORT.md:135`.

The parity evidence should be regenerated and resealed before release.

---

## WARNINGS:

### W1. The construction rule needs a phase convention

`REPORT.md:27` writes
\[
u_{g+h}=-2u_g\circ u_h.
\]

This is valid as a prescribed generation procedure. It is false as a universal multiplication rule, even for independent degrees.

With the representative choices used by the verifier, I obtained
\[
-2u_{100}\circ u_{011}=\omega u_{111},
\]
whereas
\[
-2u_{001}\circ u_{110}=u_{111}.
\]

Among the 624 ordered independent pairs, the phase frequencies were

| Phase multiplying \(u_{g+h}\) | Count |
|---|---:|
| \(1\) | 336 |
| \(\omega\) | 144 |
| \(\omega^2\) | 144 |

The grading is valid. The phases rotate the frame labels cyclically and preserve the determinant law.

### W2. The parent-study dependency is avoidable

The report explicitly acknowledges that the parent certificate was undergoing repair.

I independently recovered the slice factorization and the sharp bound needed for the present results. The current report could incorporate that short argument and remove much of this dependency.

### W3. The verifier checks fewer generalities than some labels suggest

- The coordinate-free symbolic test uses traceless inputs.
- Its generic integer tests also forcibly remove traces.
- The off-slice \(G_9\) test omits the \(B\)-pairing.
- The numerical gradient oracle checks four coordinates.
- The wedge check tests the commutator on diagonal \(Y\) only.
- The character check for \(52\oplus273\) checks dimensions and remaining weight positivity, which alone do not establish irreducibility.

My independent checks address these limitations. The shipped checks should be strengthened correspondingly.

### W4. Some mutation tests are weak

Several supplied mutants simply replace an expected numerical constant with an incorrect one. Such tests verify that a comparison is active, but provide limited evidence about the mathematical derivation.

The reported 71 checks also include four partitions of one determinant calculation and three source-hygiene checks. The count is accurate as a count of recorded predicates. It should not be interpreted as 71 independent mathematical certificates.

### W5. The quaternionic prior-art statement needs updating

The cited Chterental–Đoković paper does list the classification problem in quaternionic dimension three as open. [Problem 6.3](https://arxiv.org/pdf/0708.4051#page=28)

However, a December 9, 2026 proof note claims the sharp upper bound of four, with an accompanying Lean repository. [MacGregor, *At most four mutually unbiased bases in quaternionic dimension three*](https://hexagonmath.org/pdf/2612.01010v1)

I did not independently audit that external proof. Its existence warrants qualification of the report's current open-problem statement.

---

## INDEPENDENT_CHECKS:

### 1. Independent octonion and Jordan algebra implementation

I implemented octonion multiplication using the oriented Fano triples
\[
123,\quad145,\quad176,\quad246,\quad257,\quad347,\quad365.
\]

I represented full Hermitian matrices explicitly and computed the Jordan product by taking the Hermitian part of the full octonionic matrix product.

This implementation uses no imported verifier code, no verifier structure constants, and no verifier polynomial or number-field classes.

The independent arithmetic included rational numbers, multiquadratic extensions, sparse symbolic polynomials, and free associative words.

#### Generic off-slice tests

I tested ten generic octonionic triples, with five traceless and five non-traceless cases, including genuine rational input.

| Test | Result |
|---|---:|
| Direct Glennie \(G_8\) normalization | 10/10 |
| First coordinate-free formula | 10/10 |
| Freudenthal coordinate-free formula | 10/10 |
| Gradient identity in every coordinate | 270/270 |
| Direct \(G_9\) structural identity | 10/10 |
| Four \(G_9\) pairings | 40/40 |
| Scalar-shift invariance of \(Q_8\) | 10/10 |
| Scalar-shift invariance of \(G_8\) | 10/10 |

All equalities were exact.

For example, one generic integer triple with traces \((7,3,-10)\) gave
\[
Q_8=714429178.
\]

A generic traceless integer triple gave
\[
Q_8=-162774584.
\]

Neither is a special-algebra zero test.

For the gradient check I used independent cubic coefficient extraction:
\[
\langle G_8(A,B,C),H\rangle
=
Q_8(A,B,C+H)-Q_8(A,B,C-H)-2Q_8(A,B,H).
\]

This tests the full trace-form gradient, including the off-diagonal metric weights.

### 2. Both coordinate-free formulas

**PASS.**

I independently expanded the first coordinate-free expression on the full **39-variable, non-traceless slice**. Its polynomial difference from the direct \(Q_8\) definition was identically zero.

The final alternating sums contained 20,160 and 19,584 monomials before combination.

The second formula also follows algebraically from the first. Writing the three alternating contractions as \(T,D,N_{\rm alt}\), expansion of the Freudenthal products gives
\[
N_{\rm alt}=16T+2D.
\]

The other terms cancel under alternation because
\[
[L_x,L_{(x^2)_0}]=0.
\]

Therefore
\[
\frac18N_{\rm alt}+\frac12D
=2T+\frac34D.
\]

The coefficients, signs, and unnormalized eight-term alternation are correct.

The scalar shifts cause no discrepancy. For a particularly transparent test, the unscaled canonical triple had \(Q_8=4\). Replacing it by
\[
(A+I,B-2I,C+3I)
\]
preserved \(Q_8=4\) and \(G_8\), while the four \(G_9\) pairings became
\[
(24,48,-96,0),
\]
exactly as predicted.

### 3. Glennie and McCrimmon identities

**PASS.**

I independently evaluated the definitions using
\[
U_xy=2x\circ(x\circ y)-x^2\circ y
\]
and polarization of \(U\).

The normalization agrees with the associative expansion and Albert-algebra computation in [McCrimmon, §B.5](https://galileoandeinstein.phys.virginia.edu/Elec_Mag/17_7410_Lectures/mccrimmon_jordan.pdf#page=496).

The free associative expansions were exactly
\[
H_8=xyzyxzxy+yxzxyzyx,
\]
\[
H_9=xzxxzyyzy+yzyyzxxzx.
\]

Both are symmetric under exchanging \(x,y\). Hence
\[
G_8=G_9=0
\]
in the free associative algebra.

I also tested twelve independent special-algebra triples, four each in \(H_3(\mathbb R)\), \(H_3(\mathbb C)\), and \(H_3(\mathbb H)\). Both Glennie polynomials vanished, while \(H_9\) itself remained nonzero.

The exceptional-algebra structural equality and all four pairings passed.

There is also a short direct proof of the gradient identity. Put
\[
S=[U_A,U_B],\qquad W=A\circ B.
\]
Self-adjointness of the quadratic representations gives
\[
Q_8=\langle SC,U_CW\rangle.
\]

Differentiation yields
\[
\nabla_C Q_8=-S U_CW+U_{SC,W}C.
\]

Expanding McCrimmon's \(G_8\) gives precisely twice this expression.

### 4. The independent slice factorization and sharp bound

**PASS.**

My symbolic calculation recovered exactly 576 monomials, with zero coefficient differences from
\[
\boxed{
Q_8=2\Delta(C)\,
\operatorname{Im}(a_1a_2a_3)\,
\operatorname{Im}\det M_B
}
\]
where
\[
\Delta(C)=(c_1-c_2)(c_1-c_3)(c_2-c_3).
\]

Here \(C\) is diagonal, \(A\) is complex Hermitian, and the complex color coordinates of \(B\) use the pairs
\[
(e_2,e_3),\quad(e_4,e_5),\quad(e_6,-e_7).
\]

The reduction is justified by diagonalization and triality. The required transitivity of \(\operatorname{Spin}(8)\) on two unit octonions is established in the [triality argument here](https://arxiv.org/pdf/1312.4246#page=31). The remaining \(G_2\) action sends an imaginary direction to \(e_1\), with stabilizer \(SU(3)\).

For normalized traceless inputs,
\[
\Delta(C)^2=4-27\det(C)^2\leq4,
\]
\[
|\operatorname{Im}(a_1a_2a_3)|
\leq\frac1{3\sqrt3},
\qquad
|\operatorname{Im}\det M_B|
\leq\frac1{3\sqrt3}.
\]

The last two inequalities follow from AM–GM and the singular-value determinant inequality.

Consequently,
\[
|Q_8|\leq
2\cdot2\cdot\frac1{27}
=\frac4{27}.
\]

Equality requires:

- \(C\) has eigenvalues \(1,0,-1\).
- \(A\) has zero diagonal, equal off-diagonal magnitudes, and purely imaginary off-diagonal product.
- \(B\) lies entirely in the color component, with \(M_B\) a scaled unitary matrix having purely imaginary determinant.

Triality and the remaining \(SU(3)\) normalize these data to the canonical witness for each fixed sign.

This supplies the equality information needed for rigidity and the orbit comparison.

### 5. The thirteen-frame grading

**PASS, subject to the phase clarification.**

I independently reconstructed all elements over \(\mathbb Q(\sqrt3,i)\), then recovered the real frame idempotents over \(\mathbb Q(\sqrt3)\).

| Property | Independent result |
|---|---:|
| Homogeneous elements | 27 |
| Grading products | 729/729 |
| Hermitian orthogonality relations | 729/729 |
| Real primitive idempotents | 39/39 |
| Pairwise frame overlaps | 702/702 |
| Traceless span rank | 26 |
| Determinant-law triples | 286/286 |
| Collinear triples | 52 |
| Positive maximal triples | 108 |
| Negative maximal triples | 126 |

I used direct \(G_8\) evaluation for the determinant law, with
\[
X_g=q_{g,0}-q_{g,2},\qquad
54\Phi_8=\frac{27}{4}Q_8
=\frac98\langle G_8(X_g,X_h,X_k),X_k\rangle.
\]

The signs agree with the specified degree representatives. Reversing a frame orientation reverses the corresponding sign.

I additionally verified the special multiplication tables on all 13 projective lines, after choosing phases consistently within each line.

The dimension upper bound is correct. The previously published existence and maximality result is accurately attributed to [Cohn–Kumar–Minton, Theorem 8.3](https://arxiv.org/pdf/1308.3188#page=49).

The nine-frame \(H_2(\mathbb O)\) correction also passed independently.

### 6. Rigidity and five-frame impossibility

**PASS after spelling out Step 1 and the labelling convention.**

**Step 1.** The equality characterization above puts the relevant spin representative of \(D\) entirely in the color component. Applying the same argument to cyclic reorderings of its primitive idempotents puts its entire traceless plane there.

The degrees with zero \(B\)-exponent span the nine-dimensional \(H_3(\mathbb C)\) component. I checked this directly.

I also explicitly constructed the map induced by cycling
\[
(A,B,C)\longmapsto(B,C,A)
\]
on the homogeneous basis and checked all 729 multiplication relations, including their phases and conjugation compatibility.

Thus the required cyclic automorphism exists. No unproved reflection or orientation-reversing automorphism is necessary.

**Steps 2–4.** The common support is precisely the eight degrees in \(\{\pm1\}^3\). The coordinatewise combinatorics of
\[
h+k=-g
\]
forces \(h=k=g\).

Hence
\[
z_g^2=\overline{z_g}.
\]
Every nonzero coefficient is a cube root of unity. Orthogonality gives
\[
\sum_g|z_g|^2=1.
\]

Exactly one degree survives. Identifying opposite degrees and cyclic relabellings leaves exactly four frames.

For the corollary, I independently enumerated every four- and five-point subset of \(\mathrm{PG}(2,3)\).

- There are 234 four-point subsets with no collinear triple.
- There are zero five-point subsets with no collinear triple.

Every pair of the four possible extensions is collinear with a base point. The five-frame impossibility follows.

### 7. Smoothness and tangent ranks

**PASS for the fixed-base solution space.**

I used real spin coordinates, independently of the verifier's derivation matrices.

The spin manifold is defined by
\[
\operatorname{tr}D=0,\qquad
\operatorname{tr}D^2=2,\qquad
\operatorname{tr}D^3=0.
\]

Its three independent normal directions are spanned by
\[
I,\ D,\ D^2.
\]

For each fixed frame \(X\), take
\[
V\in\{X,(X^2)_0\}.
\]

The four real unbiasedness equations are
\[
\langle D,V\rangle=0,\qquad
\langle D^2,V\rangle=0
\]
for those two choices of \(V\). Their normals are \(V\) and \(2D\circ V\).

Exact real row reduction gave:

| Points tested | Orbit dimension | Constraint rank | Tangent dimension |
|---|---:|---:|---:|
| All four mixed-degree points | 24 | 12 | 12 |
| All six side points | 24 | 10 | 14 |

The implicit-function theorem applies at all four mixed-degree points.

The verifier correctly separates real and imaginary coordinates before taking ranks. Its use of the larger coefficient field does not inflate the rank of these real matrices.

I also independently recovered the explicit nongrading frame's signed values \((0,1,-1)\).

### 8. Banach's theorem and \(\sup\|G_8\|^2\)

**PASS. There is no symmetry gap once the correct polarization is stated.**

The question about symmetry is important. \(Q_8(A,B,C)\) is alternating in its three arguments and is not itself a symmetric trilinear form.

Fix \(A,B\), however, and consider the homogeneous cubic
\[
p(C)=Q_8(A,B,C).
\]

Its polarization is a symmetric trilinear form \(T_{A,B}\) satisfying
\[
p(C)=T_{A,B}(C,C,C).
\]

Banach's theorem applies to this polarization on the real traceless Hilbert space. See [Friedland and Wang, Lemma 1](https://arxiv.org/pdf/1808.03864#page=6).

The sharp scalar bound gives
\[
\|T_{A,B}\|
\leq \frac4{27}2^{-3/2}.
\]

For \(\|C\|^2=2\),
\[
\|\nabla_CQ_8\|
\leq 3\|T_{A,B}\|\|C\|^2.
\]

Therefore
\[
\|G_8\|^2
\leq4\left(6\frac4{27}2^{-3/2}\right)^2
=\boxed{\frac{32}{81}}.
\]

The canonical witness attains equality independently.

This argument requires the scalar bound on the full normalized traceless sphere. The slice calculation above establishes that requirement.

### 9. The algebraic \(G_9\) lower-bound witness

**PASS. Independently realized and evaluated exactly.**

Write
\[
y=\frac{123-\sqrt{2329}}{192},\quad
x=\frac{1-y}{2},\quad
w=\frac{50-\sqrt{2329}}{19},
\]
and
\[
s=\sqrt{x},\quad t=\sqrt y,\quad
m=\frac{1-10w^2}{9}.
\]

I constructed an explicit real factor using
\[
\ell=\sqrt{1-w^2},\quad
n=-\frac{w(1+m)}{\ell},\quad
k=\sqrt{1-m^2-n^2},
\]
\[
R=
\begin{pmatrix}
s&0&0\\
wt&\ell t&0\\
sm&sn&sk
\end{pmatrix}.
\]

Its Gram matrix is exactly
\[
RR^\mathsf T=
\begin{pmatrix}
x&stw&xm\\
stw&y&-stw\\
xm&-stw&x
\end{pmatrix}.
\]

The three leading principal minors are approximately
\[
0.3053638387,\quad
0.1178724382,\quad
0.0352513680.
\]

I certified their signs using rational bounds on \(\sqrt{2329}\). The Gram matrix is positive definite.

I then constructed the actual Hermitian octonionic \(B\) using the rows of \(R\) in the prescribed color directions and evaluated the original McCrimmon polynomial.

| Element | \(\operatorname{tr}X\) | \(\operatorname{tr}X^2\) | \(\operatorname{tr}X^3\) | \(X^3=X\) |
|---|---:|---:|---:|---|
| \(A\) | 0 | 2 | 0 | Yes |
| \(B\) | 0 | 2 | 0 | Yes |
| \(C\) | 0 | 2 | 0 | Yes |

The resulting exact norm was
\[
\boxed{
\|G_9\|^2=
\frac{50053+95489\sqrt{2329}}{6718464}
}.
\]

Direct substitution gave exactly zero for
\[
272097792v^2-4054293v-128000000.
\]

I also obtained
\[
Q_8\approx0.143084420436781,
\qquad
v\approx0.693361583054503.
\]

The non-MUB property follows already from
\[
\langle(A^2)_0,(C^2)_0\rangle
=y-\frac13\ne0.
\]

As an additional check, I implemented exact reverse-mode differentiation of the direct \(G_9\) expression. All three projected gradients vanished on the **full normalized traceless spheres**, which is stronger than stationarity inside the four-parameter family.

I also formally checked the verifier's complete reduced polynomial substitution. All 40 resulting monomials matched.

At the canonical \(Q_8\) maximizer I independently obtained
\[
\langle G_9,I\rangle=\frac89,\qquad
\|G_8\|^2=\frac{32}{81},\qquad
\|G_9\|^2=\frac{160}{243}.
\]

Since \(v>160/243\), the orbit distinction is valid.

**Global equality \(\sup\|G_9\|^2=v\) remains unproved.**

### 10. \(F_4\) invariant dimensions

**PASS.**

I used the standard 26-dimensional weight system and an independent Weyl-denominator calculation. I expanded the product over the 24 positive roots directly and constructed symmetric and exterior powers through weight-multiset generating functions.

This avoids the verifier's Weyl-orbit traversal and its cubic Adams-operation formulas.

The independent denominator contained exactly 1,152 signed monomials.

| Representation | Dimension | Tensor-cube invariants | Alternating | Symmetric |
|---|---:|---:|---:|---:|
| \(S^3(26)\) | 3276 | **77** | **8** | 23 |
| \(\Lambda^2(26)-52\) | 273 | **2** | **2** | 0 |

I additionally obtained
\[
\dim\operatorname{End}_{F_4}(273)=1,
\]
confirming irreducibility of the complementary representation.

These are \(F_4\)-invariant dimensions computed by Weyl character theory. They should not be described as dimensions of invariants under the finite Weyl group alone.

### 11. Repair of the low-degree uniqueness proof

The claimed low-degree result can be recovered.

After the usual reduction, write
\[
C=\operatorname{diag}(c_1,c_2,c_3),\qquad
A=(d\mid s,t,u+iv).
\]

For an invariant cubic in \(B\), color \(SU(3)\) invariant theory allows complex-sector terms, Gram terms, and the two real determinant components.

Vanishing on quaternionic triples eliminates the complex-sector and Gram terms by testing arbitrary complex-sector coordinates and rank-one color matrices.

For real \(A\), quaternionic color directions eliminate the real determinant coefficient. An octonion automorphism reversing \(e_1\) while fixing the quaternionic directions eliminates the imaginary determinant coefficient.

The remaining coefficients vanish whenever \(s=0\), \(t=0\), or \(v=0\), because triality can then make \(A\) real. They also vanish whenever two eigenvalues of \(C\) coincide, because the enlarged stabilizer can diagonalize the corresponding \(2\times2\) block of \(A\).

Polynomial divisibility therefore forces the factor
\[
stv\,\Delta(C).
\]

At multidegree \((3,3,3)\), no further degree in \(A,C\) is available. Conjugation selects the imaginary determinant component.

At multidegree \((4,3,3)\), diagonal sign symmetries exclude linear off-diagonal factors, and simultaneous coordinate permutations leave only a multiple of \(\operatorname{tr}A\).

This supplies the narrow uniqueness result required by the report while avoiding the counterexample in B1.

### 12. Execution and mutation audit

| Execution | Result |
|---|---|
| `python3 -I -B verify_j3o_g9_mubs.py` | **71/71**, RC 0 |
| Verifier, optimized mode | Identical stdout and JSON |
| Verifier, warnings-as-errors | Identical stdout and JSON |
| Independent replay of supplied mutants | **57/57 killed**, all recorded first failures reproduced |
| In-memory mutation driver, three modes | Identical stdout and JSON |
| Bare asserts across four Python files | 0 |
| Additional adversarial mutations | **7 survived, 2 killed** |

The literal mutation command required temporary filesystem writes and its escalation request was rejected. I therefore used the user-authorized stdin alternative, adapting only the mutation driver's file transport to memory. All three runs reproduced the stored mutation JSON byte for byte.

I did not execute the parity wrapper itself because it writes reports into the snapshot.

---

## SUMMARY:

| Major claim | Audit disposition |
|---|---|
| 13 exact mutually unbiased frames | **PASS** |
| Determinant law on all 286 triples | **PASS** |
| Smooth 12-dimensional fixed-base solution space | **PASS** |
| Trivial stabilizer without labelling qualification | **FIX REQUIRED** |
| Four-frame rigidity and five-frame impossibility | **PASS** |
| \(G_8\) gradient identity | **PASS** |
| \(G_9\) structural identity and four pairings | **PASS** |
| Special-algebra vanishing | **PASS** |
| Both coordinate-free formulas | **PASS** |
| Sharp \(32/81\) bound | **PASS** |
| Exact lower bound \(v\) and Hermitian witness | **PASS** |
| Invariant dimensions \(77,8,2\) | **PASS** |
| Unrestricted invariant factorization | **FALSE** |
| Intended low-degree uniqueness | **PASS with proof repair** |
| Verifier coverage and artifact integrity | **FIX REQUIRED** |

**Final verdict: PASS_WITH_FIXES.**

The main discoveries withstand this audit. The unrestricted uniqueness sentence, frame-labelling conventions, grading phase convention, verification coverage, and mismatched parity digest should be corrected before treating the study as a sealed mathematical certificate.
