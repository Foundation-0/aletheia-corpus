# What flat Fourier spectra imply for designs, quantum frames and Cayley graphs

**The strongest exclusion concerns order 732.** No proper circulant weighing matrix of weight 169 can have its support project injectively modulo 183. The proof classifies the possible projected rows, then eliminates every lift by a fourth-root character. A solution with collisions in the projection remains possible. The same calculation constructs a proper order-366 row and exposes a spectral failure that survives perfect signed autocorrelation.

| Exact experiment | Result | Scope |
|---|---|---|
| Qutrit frame and six-dimensional Fourier phases | 1,728 perfect words of length 54, in 333 sequence classes | Every circulant has essential phase order 36 |
| Algebraic frame in dimension 199 | 198 nonzero shifts each supply a scaled unitary circulant of order 199 | Two entry magnitudes. No claim of 198 inequivalent matrices |
| Eight-block arrays of order 184 | All four full Grams pass. 30 of 32 individual supports pass the Ramanujan test | Counts include repeated and isomorphic graphs |
| Six signed cyclic rows | Six connected Ramanujan Cayley graphs, of orders 52 through 348 | A seventh row of length 366 gives 14 strict violations on each side |
| Projected circulant rows of weight 169 | 40 normalized hole sets, one up to dilation, two normalized real signings on a representative, zero proper fourfold lifts | Applies also to every multiple of 732 under the same injectivity condition |
| Character norms | Four unrestricted Butson exclusions, four symmetry exclusions at order 30, two field restrictions for overlaps | No unrestricted resolution of \(BH(30,5)\) |

These are exact witnesses, counts for specified families, and necessary conditions. The sequence classification and projection obstruction are results of this calculation. I have not established publication priority, a previously unknown unrestricted existence parameter, or a new degree–diameter record.

## 1. The common operator and its limits

Let \(G\) be finite, \(N=|G|\), and let \(R\subset\mathbb C\) be closed under conjugation. For a phase alphabet of order \(q\) take \(R=\mathbb Z[\zeta_q]\) and adjoin the character values when evaluating. Rational denominators may be cleared at the outset. Set
\[
 f=\sum_x f_x[x],\qquad f^*=\sum_x\bar f_x[x^{-1}],\qquad
 C_f=ff^*,\qquad \tau(f)=[1_G]f .
\]
Here \(\tau\) extracts the identity coefficient. On an abelian group in additive notation,
\[
 C_f(t)=\sum_x f(x+t)\bar f(x),\qquad
 \widehat f(\chi)=\sum_x f(x)\chi(x),\qquad
 \widehat{C_f}(\chi)=|\widehat f(\chi)|^2.
\]
The last equality follows by substituting \(y=x+t\). Character orthogonality gives inversion and the unnormalized formulas
\[
 \sum_\chi\widehat f(\chi)\overline{\widehat g(\chi)}
   =N\sum_x f_x\bar g_x,\qquad
 \sum_\chi|\widehat f(\chi)|^4=N\sum_t|C_f(t)|^2.
\]
Consequently \(C_f=w\delta_0\) iff every squared Fourier modulus equals \(w\). With \(w=C_f(0)\), subtract the mean to obtain the sharper diagnostic
\[
 \sum_\chi (|\widehat f|^2-w)^2=N\sum_{t\ne0}|C_f(t)|^2 .
\]
For several rows replace \(C_f\) by \(\sum_i f_i f_i^*\) and the power by \(\sum_i|\widehat f_i|^2\) **before** squaring. The cross terms are essential.

**Why the same expression recurs.** Translation makes a Gram entry depend on a difference. Taking that difference in the group algebra produces \(ff^*\). A character turns convolution into multiplication and the involution into conjugation. Measuring the squared size of the resulting quadratic error introduces the fourth power. The apparent degree changes when the input to this operation is itself quadratic.

The shared setting is a finite group algebra with involution, including matrices and suitable coefficient extensions. For an arbitrary group the exact fourth moment is
\[
 N\tau((ff^*)^2)
 =\sum_{\rho} \dim(\rho)\operatorname{tr}\!\left[(\rho(f)\rho(f)^*)^2\right]
\]
over all unitary irreducibles, by decomposition of the regular representation. This measures fourth powers of singular values. For \(f=f^*\) these are fourth powers of eigenvalues. A general Butson matrix may require the trivial group and a matrix coefficient. Weyl displacements multiply with a scalar cocycle, or linearly on a central extension. Their overlaps can still be tested by an ordinary cyclic Fourier transform at each fixed shift.

Three facts prevent a literal reduction to one flat element of a cyclotomic integer ring. First, some actual phase units leave every cyclotomic field (Section 3). Second, a Ramanujan bound is a maximum constraint on a restricted spectrum. Third, the league calculation extracts one coefficient, with no flatness requirement. These distinctions determine which conclusions transfer.

## 2. From correlations to real designs and energy

**Four and eight blocks.** Write \(C(u)_{ij}=u(j-i)\) and let \(R\) here denote the index reversal matrix. In the real circulant algebra, \(RC(u)R=C(u^*)\). Represent \(C(x)+C(y)R\) by \((x,y)\). Its product with the transpose of \((u,v)\) has coefficients \((xu^*+yv^*,xv+yu)\). With \(A,B,C,D\) real circulants, use
\[
 \begin{pmatrix}
 A&BR&CR&DR\\
 -BR&A&D^TR&-C^TR\\
 -CR&-D^TR&A&B^TR\\
 -DR&C^TR&-B^TR&A
 \end{pmatrix}.
\]
The two coefficients cancel separately in every off-diagonal Gram block. Every diagonal is \(AA^T+BB^T+CC^T+DD^T\). For eight symmetric commuting blocks the eight-square array in `Blocks.oct` has Gram \((\sum_i A_i^2)I_8\) over the block ring. The formal proofs check all ordered pairs. Applying the latter identity to eight even ternary rows of length 23 proves \(W(184,w)\) for \(w=95,127,143,159\). The independent replay also expands all 184 rows at each weight and counts common support and sign disagreements for every pair. Those four input designs were already supplied.

**Legendre pairs.** For length \(n\) the required correlation sum is \((2n+2)\delta_0-2\mathbf 1\). The trivial frequency has power 2 and each other frequency has power \(2n+2\). Both row sums are \(+1\) in the six inputs of lengths 85, 87, 117, 129, 133 and 147. The constant residual gives a rank-one correction when passing to a bordered construction. A periodic complementary pair instead has zero residual off the origin. An aperiodic Golay identity uses linear lags before any reduction modulo the period.

**Binary energy.** Pad \(x\in\{\pm1\}^n\) with zeros to length \(M\ge 2n-1\). Its positive and negative aperiodic lags occupy disjoint residues. For \(c_t=\sum_{j=0}^{n-1-t}x_{j+t}x_j\) and \(E=\sum_{t=1}^{n-1}c_t^2\),
\[
 M^{-1}\sum_\chi|\widehat x(\chi)|^4=n^2+2E
 =\sum_k\left(\sum_{i+j=k}x_ix_j\right)^2 .
\]
The last expression independently checks the identity with ordinary convolution. At fixed length, minimizing energy **maximizes** merit \(n^2/(2E)\). All 64 words of lengths 67 through 130 agree with their saved energies, including \((67,241),(108,666),(119,771),(130,945)\). This checks the witnesses. The source's 8,237,613,056 neighboring moves were search activity, and are neither replayed nor an optimality argument.

## 3. Quantum overlaps, phase restrictions and new derived words

For an unnormalized vector \(v\) of length \(d\), let \(h=\sum|v_j|^2\), \(u_s(j)=v_{j+s}\bar v_j\). Apart from a harmless choice of signs and scalar phase, the displacement overlap is \(\widehat u_s(b)/h\). Invert its power spectrum in \(b\). The following conditions are equivalent.
\[
\begin{aligned}
 (d+1)|\widehat u_s(b)|^2 &= h^2(1+d\delta_{s0}\delta_{b0}),\\
 (d+1)\sum_j v_j v_{j+s+t}\bar v_{j+s}\bar v_{j+t}
    &=h^2(\delta_{s0}+\delta_{t0}).
\end{aligned}
\]
The second sum is \(C_{u_s}(t)\). It is quartic in \(v\). Applying the fourth-moment formula to \(u_s\) itself would give degree eight in \(v\). The order-three symmetry reduces work when present. Fourier inversion needs no such symmetry. Summing normalized orbit projectors over clocks kills off-diagonal entries, and summing over shifts then gives \(dI\). Scaling the projectors by \(1/d\) gives the measurement.

### Rational replay in dimension 199

[The prime-dimensional construction](https://arxiv.org/abs/2112.05552) motivates the coordinates. The calculation below uses the multiplication table in [normal.json](normal.json). It gives a direct algebraic check independent of the discovery procedure and of analytic conjectures.

* Work over \(\mathbb Q(\sqrt2)\) with 22 formal basis elements \(z_i\). The 12 rows give \(82018 z_0 z_j\) for \(0\le j\le11\). Translate and commute to obtain the entire table. Check commutativity, translation covariance, the identity \(196^{-1}\sum_i(-8-9\sqrt2)z_i\), and associativity on triples with one index zero. Translation covers the rest.
* Put \(\rho=2+10\sqrt2\). Then \(z_i z_{i+11}=\rho\). Set \(U=-z_0^2/\rho\). The first 44 powers are independent over \(\mathbb Q\), by rank 44 modulo 1009 after multiplying column \(k\) by \(196(196\cdot82018^2)^k\). The verifier checks the supplied monic polynomial at \(U\) by clearing denominators through power 44. Thus the algebra as a rational algebra is exactly the quotient by this degree-44 polynomial, without needing irreducibility.
* The real sign test below supplies a root on the unit circle. Evaluating the quotient there gives a complex realization. Translation by 11 takes \(U\) to \(U^{-1}\), so it acts as complex conjugation on the whole realization. The chosen image of \(\sqrt2\) is positive because \(z_0\bar z_0=\rho\) cannot be negative.
* Use \(v_0=-\rho\) and \(v_{41^j\bmod199}=z_{j\bmod22}\). Multiplication of labels by 41 translates the basis, negation translates by 11 and multiplication by \(41^{66}=92\bmod199\) fixes the vector. The latter has order three with \(92^2+92+1=0\bmod199\). The squared norm is \(h=600+2020\sqrt2\).
* For \(s=1\) the verifier forms all 199 values of \(82018u_1\). It correlates their 44 integer columns, multiplies basis elements using the table and checks all 22 coefficient pairs vanish at each lag 1 through 99. Negating the lag conjugates. The packing radix strictly exceeds twice \(199\) times the square of the largest absolute column entry, so signed cyclic convolution unpacks exactly. The axes follow separately from the squared magnitudes. Multiplication by powers of 41 transports the identities to every nonzero shift.

It follows that for each \(s\ne0\), \(C(u_s)C(u_s)^*=h^2 I/200\). Exactly two entries of the generating row have squared modulus \(\rho^3\), and 197 have squared modulus \(\rho^2\). This gives a direct flat-spectrum output.

**Phase extraction actually fails.** The two exceptional positions are \(0,-s\). Up to overall scale, flattening the entries multiplies those two by \(r=1/\sqrt{\rho}\). At lag \(s\) there is just one product between exceptional entries because \(2s\ne0\). Call it \(P\), and let \(L\) sum the two products with exactly one exceptional endpoint. The change in that lag is
\[
 (r-1)((r+1)P+L),\qquad |P|=\rho^3,\qquad |L|\le2\rho^{5/2}.
\]
It cannot vanish, since \((1+r)\sqrt{\rho}=1+\sqrt{\rho}>2\). Thus the entrywise phases of these rows cannot give a circulant complex Hadamard.

### A field obstruction from the five phase polynomials

For each reciprocal polynomial \(P\) of degree \(2m\) in [seeds.json](seeds.json), write \(P(X)=X^m R(X+X^{-1})\). The recurrence \(s_0=2,s_1=y,s_{j+1}=ys_j-s_{j-1}\) evaluates \(R\). These strict sign brackets certify the existence of a unit-modulus root. Endpoints are given as numerators over 16.

| Source dimension | Degree | Left | Right |
|---|---:|---:|---:|
|39|32|−32|−31|
|52|24|−30|−29|
|67|44|−20|−19|
|103|136|−29|−28|
|199|44|−32|−31|

For degree \(D\), a root of unity of order \(b\) would satisfy \(\varphi(b)\le D\), so each prime power dividing \(b\) is at most \(2D\). Put \(L=\operatorname{lcm}(1,\ldots,2D)\). In every case the gcd of \(P\) and \(X^L-1\) modulo 1,000,003 is 1. A monic common cyclotomic factor would survive reduction. Hence **none** of the roots are roots of unity. The chosen unit-modulus root is an algebraic integer. If it lay in a cyclotomic field, all its conjugates would have modulus one because complex conjugation commutes with the Galois group. The monic polynomials of its powers would have uniformly bounded degree and coefficients, forcing repetition and torsion. This excludes every cyclotomic field for these particular phases. It neither identifies a full ray class field nor excludes a SIC in any dimension. For the even-dimensional motivation see [Bengtsson, Grassl and McConnell](https://arxiv.org/abs/2403.02872). Only the dimension-199 table is reconstructed here.

### A finite-phase construction and a test for essential phase order

The SIC squared-Gram Hadamard construction is known from [Appleby, Bengtsson, Flammia and Goyeneche](https://arxiv.org/abs/1903.06721). For a normalized SIC Gram \(G\), \(G\circ G\) is the Gram of tensor squares with rank at most \(d(d+1)/2\). Its trace is \(d^2\) and the trace of its square is \(2d^3/(d+1)\). Equality in the trace-rank bound forces all nonzero eigenvalues to be \(2d/(d+1)\). Thus \(H=(d+1)(G\circ G)-dI\) has unit-modulus entries and \(H^2=d^2I\).

Take \(v=(0,1,-\eta)\), \(|\eta|=1\), with orbit \(\omega^{bj}v_{j-a}\) and \(\omega=\zeta_3\). Distinct translates share one support point, while unequal clocks at a fixed shift sum two cube roots. This proves the SIC condition. The nine-by-nine matrix \(H\) is checked as pairs of exponents of \(\omega,\eta\) by grouping each off-diagonal Gram sum by its Laurent power of \(\eta\) and reducing modulo \(\Phi_3\). At \(\eta=1\) it gives \(BH(9,3)\). The cross ratio on rows \((0,0),(1,0)\) and columns \((0,0),(2,0)\) has \(\eta\)-exponent of absolute value six. Substituting any of the five non-torsion phases gives a Hadamard matrix that no row or column rephasing and permutation can turn into a Butson matrix.

For the finite-phase branch take the entries of row \((0,0)\) at columns \((a,a)\) when \(\eta=1\). Their exponents are \(c=(0,1,1)\). The cyclic derivative \(\pi_a=c_{a+1}-c_a\bmod3\) is the permutation \((1,0,2)\). The twelve phase rows from the ordinary Fourier pair in dimension six have exponents \(m_i\) in row-major order on \(C_2\times C_3\). Map \(t\) to \(3(t\bmod2)+(t\bmod3)\), and call the corresponding twelfth root \(u_i(t)\). Each six-word is perfect by exact reduction modulo \(\Phi_{12}\). These are the root-of-unity candidates used here, a subset of the 48 common unbiased lines in the supplied study.

Choose \(i_0,i_1,i_2\) independently in \(\{0,\ldots,11\}\). The following 54-word is periodic and perfect.
\[
 f(3t+a)=\omega^{c_a}\zeta_{18}^{\pi_a t} u_{i_a}(t),\qquad 0\le t<18,\quad 0\le a<3 .
\]
For a shift changing \(a\) to \(b\ne a\), sum over \(t=r+6k\). The carry to the next column is independent of \(k\) and the three terms have ratio \(\omega^{\pi_b-\pi_a}\). For a shift \(3h\) the six-word correlations vanish unless \(6\mid h\). In that case summing over \(a\) kills the residual unless \(18\mid h\). This is an instance of [array orthogonality](https://arxiv.org/abs/2603.13914).

All \(1,728\) words are distinct and pass all 53 off-peak tests by direct division by \(\Phi_{36}=X^{12}-X^6+1\). For every word the gcd of 36 and all cyclic second differences of the exponents is 1. These second differences are exponents of adjacent two-by-two cross ratios of the circulant, up to sign. They force every equivalent Butson alphabet to have order divisible by 36.

For classification, take all index maps \(j\mapsto rj+b\) with \(r\) a unit modulo 54, optional complex conjugation, global phase and modulation by a character. Cyclic second differences remove exactly the constant and linear phases on comparing two words. Minimize over rotations and enumerate every decimation and conjugation. The family intersects **333** orbits. The intersection sizes \(1,2,3,4,6,12\) occur respectively \(6,81,18,12,189,27\) times. These are sequence orbits, with no assertion of inequivalence under arbitrary monomial matrix operations. The `phases.orbit_index` array in [certificates.json](certificates.json) is indexed by \(144i_0+12i_1+i_2\). The same section supplies a full example in exponents modulo 36.

## 4. Which supports give Ramanujan graphs?

For an inverse-closed connection set \(S\) omitting the identity, \(A=\sum_{s\in S}[s]\) is self-adjoint. For a connected \(k\)-regular graph remove \(+k\), and also \(-k\) in the bipartite case. The test is \(|\lambda|\le 2\sqrt{k-1}\) on what remains, or \(\lambda^2\le 4(k-1)\). The fourth moment counts closed walks of length four. It gives necessary inequalities such as \(\sum_{\rm nt}\lambda^4\le 4(k-1)\sum_{\rm nt}\lambda^2\). Summing loses the individual inequalities. Also, replacing signs by supports is nonlinear and discards cancellation.

For each length-23 block take \(S=\{j\ne0:f(j)\ne0\}\). All are symmetric. The pass counts by parent weight are \(6/8,8/8,8/8,8/8\) in increasing weight order. Three examples from weight 95 show the distinction particularly clearly. Positions below are one-based within the eight-word list.

| Block | Positive representatives of \(\pm S\) | BFS layers | Strict lower, upper counts |
|---:|---|---|---|
|3|3, 6, 9, 11|1, 8, 8, 6|0, 2|
|4|2, 3, 4, 10, 11|1, 10, 12|2, 0|
|5|3, 4, 7, 9|1, 8, 14|0, 0|

### A sign-preserving Cayley construction

For a ternary perfect word \(f\) on \(C_n\) of weight \(w>1\), put \(S=\operatorname{supp} f\) and \((-1)^{b_s}=f_s\) there. Use the group \((C_n\rtimes C_2)\times C_2\), the first \(C_2\) acting by inversion, with the \(w\) involutions
\[
 (s,1,b_s),\qquad s\in S.
\]
A zero base index is allowed because each generator is a reflection. The graph is simple and bipartite. Splitting by the last bit gives two bipartite adjacency blocks with off-diagonal matrices \(C(|f|)\) and \(C(f)\), respectively. The signed branch has eigenvalues \(\pm\sqrt w\), each \(n\) times. They always pass. The unsigned branch contributes the positive and negative singular values of \(C(|f|)\). For a connected graph this proves the exact equivalence
\[
 \text{Ramanujan}\ \Longleftrightarrow\
 |\widehat{\mathbf 1_S}(\chi)|^2\le4(w-1)\quad(\chi\ne1).
\]
In particular a cyclic difference set of size \(w\) and multiplicity \(\lambda\) has nontrivial squared magnitudes \(w-\lambda\). Nonconstant multiplicities require a separate test.

| Seed \(n,w\) | Nonzero-lag overlap values | Vertices | Layers of the lifted graph | Directed support layers on \(C_n\) |
|---|---|---:|---|---|
|13, 9|6|52|1, 9, 24, 17, 1|1, 9, 3|
|21, 16|12|84|1, 16, 40, 26, 1|1, 15, 5|
|31, 16|8|124|1, 16, 60, 46, 1|1, 15, 15|
|33, 25|18, 20|132|1, 25, 64, 41, 1|1, 25, 7|
|73, 64|56|292|1, 64, 144, 82, 1|1, 63, 9|
|87, 49|26, 28|348|1, 49, 172, 125, 1|1, 49, 37|

Every lift has zero strict tails. All six directed tests use \(S\setminus\{0\}\) without symmetrizing. Their diameters are two, with relatively large degrees. No degree–diameter improvement follows.

For comparison, the supplied three right Cayley digraphs were rebuilt by closing their generating permutations. Left translation makes one BFS sufficient. Projection merges opposite arcs and forgets orientation.

| Out-degree, diameter | Directed layers | Projection degree | Strict lower, upper counts |
|---|---|---:|---|
|3, 4|1, 3, 9, 25, 34|6|0, 0|
|3, 6|1, 3, 9, 27, 78, 150, 92|6|0, 0|
|4, 3|1, 4, 15, 52|7|4, 0|

These replay three of the source's 51 spectral certificates. The original tally of 38 passing cases is background. Scalar characters would miss parts of the nonabelian spectra. No directed Ramanujan claim is inferred from these projections.

**Exact spectral certificate.** For a convolution kernel compute successive return coefficients and multiply by the number of vertices for the traces. For a cyclic support subtract the known trivial-mode powers before Newton reconstruction. For a reflection graph work on \(C(|f|)C(|f|)^T\), subtract \(w^{2j}\) in moment \(j\), and test the remaining roots against \(4(w-1)\). For the permutation examples the verifier compares the product of the supplied factors with the characteristic polynomial from all \(n\) traces. All Newton divisions must be exact.

Polynomial coefficients in the graph data are ascending. Sturm remainders use rational division and only positive rescaling. At a threshold \(\pm\sqrt Q\) reduce each polynomial to \(a+b\sqrt Q\). Opposite signs are resolved by comparing squares. An exact zero uses the first nonzero derivative with the outward direction, which excludes equality from the strict tails. Repeat on the final gcd to restore multiplicities. A test polynomial \((x^2-8)^2(x^2-9)^2\) at \(Q=8\) verifies both endpoint handling and repeated roots.

## 5. A group-ring character-norm obstruction theorem

Let \(F\in M_r(R[G])\) and let \(\rho\) be a unitary representation of degree \(e\) over a conjugation-stable number field \(L\) containing the coefficients and representation entries. Extend it blockwise. If \(FF^*=B\), then
\[
 \det\rho(B)=\alpha\bar\alpha,\qquad \alpha=\det\rho(F).
\]
At every prime ideal \(\mathfrak p\) of \(L\) fixed by conjugation, a nonzero determinant must have **even** valuation. Indeed, the valuation of the product is twice that of \(\alpha\). For \(B=cI_r[1_G]\) this gives \(re\,v_{\mathfrak p}(c)\equiv0\bmod 2\). The statement also holds with fractional coefficients. For integral coefficients, reduction gives a particularly short certificate.

Take \(R=\mathbb Z[\zeta_q]\), \(p\nmid q\), \(p^j=-1\bmod q\). Reduction modulo \(p\) is reduced because \(\Phi_q\) divides the square-free \(X^q-1\) there. Conjugation becomes the \(p^j\)-power map. Thus \(p\mid\alpha\bar\alpha\) implies \(\alpha^{1+p^j}=0\bmod p\), forcing \(p\mid\alpha\). Dividing by \(p\) removes two factors from the norm. An odd valuation is impossible. The same proof works in the integral group algebra modulo \(p\) of a cyclic group of order prime to \(p\) whenever the involution is the indicated power there.

| Application | Character or representation | Consequence |
|---|---|---|
| \(BH(n,5)\), \(n=15,35,65,85\) | Ordinary determinant, respectively \(p=3,7,13,17\) with \(p^2=-1\bmod5\) | The exponent in \(n^n\) is respectively 15, 35, 65, 85. Each is impossible |
| \(BH(30,5)\) in square arrays of group-developed blocks | Augment blocks of order \(30/r\), \(r=1,3,5,15\). Take \(p=2\) | The smaller determinant has norm \(30^r\). These symmetries are impossible |
| Real group-developed \(W(n,w)\) | Augmentation | The integer row sum squares to \(w\). No single group-developed row realizes any of the four weights at 184 |
| Normalized SIC overlap in \(\mathbb Q(\zeta_d)\), \(d=5,13\) | Invert one nonidentity overlap. Its norm would be \(d+1\) | \(2^2=-1\bmod5\), \(2^6=-1\bmod13\), and \(v_2(d+1)=1\) in both cases. A larger field is necessary |

The fifth-root check also exhausts all 81 residue classes modulo 3 and verifies that only zero has vanishing norm. At order 30 the ordinary determinant has **even** valuation. The restricted test includes simultaneous fixed-point-free order-two row and column permutation symmetry with matched cycles, after grouping their orbits. It does not settle arbitrary \(BH(30,5)\). A sum of several norms has no general even-valuation requirement of this kind.

**Where the graph obstruction fits.** A diameter-two Moore graph at degree \(k\) has \(k^2+1\) vertices and \(A^2+A=(k-1)I+J\) by unique shortest paths. On the orthogonal complement of constants, \((2A+I)(2A+I)^*=(4k-3)I\). For a Cayley realization this is a group-ring norm equation on each nontrivial irreducible. For instance a nontrivial sign character would require \(4k-3\) to be an odd square. For general graphs, trace zero and integral multiplicities \(a,b\) additionally force
\[
 a+b=k^2,\quad (4k-3)(a-b)^2=k^2(k-2)^2.
\]
Since \(16k(k-2)+15=(4k-3)(4k-5)\), the discriminant divides 225. Testing the resulting finite range leaves \(2,3,7,57\). At 12 the putative square is 320. The trace argument adds information beyond the determinant.

There is a further elementary **Cayley** exclusion for all three odd surviving degrees. The group has even order, hence an involution \(t\). Every involution lies in the generators \(S\), since a unique length-two expression \(ab\) for one outside \(S\) would equal \(b^{-1}a^{-1}\), forcing \(ab=1\). For \(s\in S\setminus\{t\}\), the involution \(s^{-1}ts\) also belongs to \(S\). Now \(ts=s(s^{-1}ts)\) has two distinct non-returning two-step expressions, impossible at equality. This leaves the unrestricted degree-57 Moore problem untouched.

**Limits of unification.** A spectral interval alone prescribes no determinant norm. A Stark-unit recipe alone prescribes no forbidden valuation. The theorem applies when the candidate supplies the indicated equality and coefficient field. The sign brackets and non-torsion tests above give separate field obstructions, with no assumption of a general Stark conjecture.

## 6. A restricted nonexistence certificate at order 732

The [circulant weighing catalog](https://dmgordon.org/circulant-weighing-matrices/) uses *proper* to mean that the support is contained in no translate of a proper subgroup. [Sitjar's even-cofactor study](https://www.alphaxiv.org/abs/2612.circulant-weighing-matrices-even-cofactor) supplies the comparison point, including the order-366 construction and the residual order-732 case. Neither publication priority nor a current global open-status classification is needed below.

**Theorem.** A ternary \(D\in\mathbb Z[C_{732}]\) with \(DD^*=169[0]\) and 169 distinct occupied residues modulo 183 is improper. In particular a proper solution must use a repeated residue. The same necessary collision holds for any order divisible by 732, since injectivity modulo 183 would preserve the alphabet, weight and properness under projection to 732.

### Step 1. Force the multiplier without assuming it

Put \(p=13\). Write \(D^{(p)}\) for dilating indices by \(p\), and \(D^p\) for the convolution power. Frobenius gives \(D^{(p)}=D^p+pT\). Then \(C=D^{(p)}D^*/p\) is integral and \(C\equiv TD^*\bmod p\), since \(DD^*=p^2[0]\). Also
\[
 C(D^*)^p\equiv C(D^*)^{(p)}=pD^*\equiv0\bmod p .
\]
Thus \(C^{p+1}=0\bmod p\). The reduction is reduced because \(p\nmid732\). Hence \(B=D^{(p)}D^*/p^2\) is integral, \(BB^*=[0]\) and its augmentation is 1. The identity coefficient is a sum of squares, so \(B=[a]\), giving \(D^{(p)}=[a]D\).

The signed mass \(m=\pm13\) is invertible modulo 732. Let \(b=m^{-1}\sum_x xD_x\bmod732\). First moments give \(a=(p-1)b\). Translating by \(-b\) makes \(D\) multiplier-invariant. This normalization needs the first moment, since the order of the multiplier alone would not suffice.

### Step 2. Classify the projection supports

Write \(C_{732}=C_{183}\times C_4\). Let \(S\) be the projected support and \(Z=C_{183}\setminus S\). By injectivity the augmented projection is a ternary perfect row. At any nonzero lag, its overlap size
\[
 |S\cap(S+t)|=155+|Z\cap(Z+t)|
\]
must be even. Each hole overlap is therefore positive and odd. Their sum is \(14\cdot13=182\), forcing every value to be 1.

Multiplication by 13 fixes \(0,61,122\) and has 60 triples elsewhere. Fourteen holes require two fixed points and four triples. Translate by a fixed residue to make the fixed holes \(61,122\). Enumerate the triples in order, rejecting a partial set as soon as an ordered nonzero difference repeats. This is exhaustive because a repeated difference cannot disappear on extension. The 40 resulting sets equal all unit dilates of
\[
 Z_0=\{1,13,61,79,83,96,112,119,120,122,150,164,169,175\}.
\]
Each dilation lifts to a unit on the product by leaving the \(C_4\) coordinate alone.

### Step 3. Classify real signs

On \(S=C_{183}\setminus Z_0\) there are 57 multiplier orbits. For a normalized real projection put the sign at 0 equal to \(+1\). The signed sum is 13 since it is \(\pm13\) and is 1 modulo 3. The residue classes modulo 3 have sizes \(58,54,57\). Their signed sums \(x,y,z\) satisfy
\[
 x+y+z=13,\quad x^2+y^2+z^2=169,\quad
 (x,y,z)\equiv(4,0,3)\pmod6.
\]
The middle identity is the zero coefficient after group-ring projection. There is only \((4,12,-3)\) in the allowed range. Consequently the negative triple counts must be \(9,7,10\).

Write a real sign on orbit \(j\) as \((-1)^{u_j}\). At lag \(t\) let \(i,k=i+t\) range over occupied pairs. Each product is \(1-2(u_{[i]}+u_{[k]})\bmod4\), with brackets denoting orbit indices. Summing gives a binary linear equation after division by 2. The 91 lags give rank 30 on 57 bits. Projection of the solution space to the 18 bits of residue class 1 and the fixed bit has rank 19. Enumerate \(\binom{18}{7}\) choices with fixed sign positive and all \(2^8\) kernel choices per choice. After the other two counts, 507,033 signings remain. Testing exactly 78 disagreements on every overlap of size 156 leaves **two**. Both are stored in `lift.projected` and checked again by ordinary integer sums.

### Step 4. Obstruct the fourth-root lift

For the unique occupied fibre position \(h_i\in C_4\) and sign \(a_i\) at \(i\in S\), evaluate the fibre at \(1,-1,\mathrm i\). This gives three perfect rows
\[
 A_i=a_i,\qquad B_i=(-1)^{h_i}a_i,\qquad F_i=\mathrm i^{h_i}a_i .
\]
Adjust the common sign and translate in \(C_4\) to make \(A_0=B_0=1\). If \(A=B\), every occupied position has even fibre index, violating properness. Otherwise the two real rows have just been determined, and exchanging their order leaves the same parity \(b_i=(1-A_iB_i)/2\). Since \(13=1\bmod4\), \(F_i=\mathrm i^{b_i}(-1)^{u_{[i]}}\) is constant on each projected orbit.

Separate the real and imaginary terms of \(F_i\overline{F_{i+t}}\). For each component let \(e_{ik}=\pm1\) be the component of \(\mathrm i^{b_i-b_k}\) when nonzero. Reduction modulo 4 gives
\[
 \sum_{(i,k)}(u_{[i]}+u_{[k]})\equiv \tfrac12\sum_{(i,k)}e_{ik}\pmod2.
\]
The system has rank 53, leaving 16 candidates. **All fail already at lag 1.** The exact nonzero component pairs in the convention \(F_{i+1}\overline{F_i}\) are among \((8,\pm4),(\pm4,0),(0,\pm4)\). Each bit mask, lag and pair is in `lift.rejected`. This completes the restricted exclusion.

### A positive control and a counterexample

Reducing the fibre to \(C_2\) makes \(A,B\) sufficient. Put \(A_i\) at the index congruent to \(i\bmod183\) and \(b_i\bmod2\). The resulting proper \(CW(366,169)\) passes all shifts and a support-difference gcd test. The signed reflection construction then gives a graph on 1,464 vertices. Its unsigned even-fibre branch comes from \(\mathbf1_S\) and has nontrivial squared values 13. The unsigned odd-fibre branch comes from the **pointwise** product \(AB\). Its squared Fourier values at \(0,\pm61\) are respectively \(1,829,829\), already exceeding the allowed 672 at the latter two labels.

The other 180 labels fall into 30 six-element orbits under negation and multiplication by 13. Remove the three special contributions and divide the remaining traces by six. Sturm counting on the resulting degree-30 polynomial adds two orbits above 672, giving \(2+6\cdot2=14\) failures per side. Connectivity also follows from the support-difference gcd for the unsigned branch and the strict bound \(\sqrt{169}<169\) for the signed one. Thus exact signed flatness, even with a difference-set projection, does not guarantee the undirected Ramanujan envelope.

## 7. Equal-score tournaments and the boundary of the method

For \(n\) labelled teams with two fixtures per unordered pair the score polynomial is
\[
 F_n=\prod_{i<j}(x_i^3+x_ix_j+x_j^3)^2 .
\]
Put \(M=6(n-1)+1\) for \(n\ge2\). Send an exponent vector \(a\) to \((a_1-a_n,\ldots,a_{n-1}-a_n)\bmod M\) in \(G=C_M^{n-1}\). Every score lies between 0 and \(6(n-1)\), so the identity coefficient of the image counts exactly the equal-score outcomes. Equivalently this is the average over all characters of \(G\). It is a **linear** Fourier projection. Squaring the coefficients would count pairs of outcomes with matching score differences, a different problem. Direct group-ring multiplication yields \(3,27,1083\) at \(n=2,3,4\).

For the larger archived calculation the starting data are the [31-bin sums](bins.txt) for six primes, four scales and eleven team counts. For a target common score \(2(n-1)\le s\le3(n-1)\), take the Fourier coefficient at \(s\) in each variable, dividing by \(31^n c^{ns}\) and restoring the archived \(n!\) factor. At each scale \(c\) this keeps exponents \(s+31j_i\) with \(j_i\ge0\). Their total excess satisfies
\[
 31\sum_i j_i\le n(3(n-1)-s)\le110.
\]
Consequently the result is a polynomial of degree at most three in \(c^{31}\). Its constant term is the desired score coefficient. The four distinct nodes permit Newton interpolation. The verifier checks prime witnesses, root orders, degree bounds, all 66 score coefficients and their sums. Each disjoint triple of primes has product above \(3^{110}\), so agreement determines the bounded integer uniquely. The 11-team total is
\[
 \boxed{16892685077134956432626821285067206614729}.
\]
This verifies extraction from the supplied bins, not their original enumeration. [A380592](https://oeis.org/A380592) gives the counting convention.

The surrounding research has two further boundaries. Symmetry averaging in spherical designs projects polynomial moments to invariant subspaces. On a cyclic orbit this kills nontrivial azimuthal characters, leaving separate radial and height equations. It cannot by itself certify the reported 51 spherical improvements. Likewise one may Fourier analyze a finite elliptic torsion subgroup, but the free-point rank evidence in the supplied study uses separate arithmetic and independence tests. No new spherical-design or elliptic-rank claims follow.

## 8. Proof and replay guide

**Input provenance.** Six supplied texts were read directly. The determinant and orthogonal-design report supplied the arrays, pairs and energy targets. The degree–diameter and cage report supplied the right Cayley benchmarks and spectral convention. The equiangular-lines and bases report supplied the qutrit and dimension-six phase rows. The spherical-design report and its algebraic frame supplement supplied the five reciprocal polynomials and dimension-199 table. The equal-point league report supplied the scoring convention and grid archive. The [compact inputs](seeds.json) omit unrelated catalog metadata. All required inputs are local.

**Formal verification.** [CyclotomicAutocorrBridge.lean](CyclotomicAutocorrBridge.lean) imports only `Init`. Version 4.37.1 accepted the source with `-j1 -M 1500 -DwarningAsError=true` under the prescribed resource guard. The build exited successfully with no diagnostics. The source has no added axioms, unfinished proof terms, native decision shortcuts or unsafe declarations.

| Theorem names within `Bridge` | Proved content | Explicit inputs |
|---|---|---|
| `Table.invert`, `inject`, `parseval` | Unnormalized inversion, injectivity and bilinear Parseval | Finite lists, star laws, character orthogonality and cancellation of the degree for injectivity |
| `Table.power`, `quartic`, `flat_iff` | Correlation transform, fourth moment and both directions of off-peak vanishing with a specified zero lag | Translation invariance and character ratios |
| `Blocks.goethals_seidel`, `eight_square` | All block Gram entries in the reversal algebra and the commuting eight-square identity | Commutative coefficient ring, reversal involution for the four-block case |
| `Table.amb_paf`, `wh_fourier`, `wh_iff` | Explicit quartic expansion, its transform and two-way scaled overlap equations | In the equivalence take \(a=d+1,b=h^2,c=h^2\delta_{s0}\) |
| `Descent.norm_div`, `odd_obstruction` | Divisibility by \(p\) and impossibility of norm \(p^{2r+1}u\) for nonzero residue of \(u\) | Reduction with kernel \((p)\), no nilpotents, power action of conjugation, \(p\) fixed and cancellable |

A separate dependency inspection of the eight central results found only the standard foundations `propext`, `Classical.choice` and `Quot.sound`. The divisibility lemma `norm_div` needed none of them. The table laws are hypotheses on a character system. The file does not construct arbitrary splitting fields or formalize the analytic realization, the determinant argument, Sturm theory or the finite classification at order 732. The proof above and the finite verifier supply those parts at their stated levels of evidence.

**Offline replay.** The standard-library verifier is the unique `verify_*_exact.py` file. Run [run_r4.py](run_r4.py) from this directory with an isolated Python 3 interpreter and bytecode writes disabled. It launches the verifier serially in isolated, optimized-isolated and warnings-as-errors modes, compares stdout byte for byte, requires empty stderr and unchanged files, and checks the [published receipt](R4.txt) when present. Verify the [SHA-256 manifest](SHA256SUMS) from the same directory. Any recompilation must use the specified host guard with the Lean pool, 8 GiB admission threshold and 600-second timeout. The threshold is available host memory, not an allocation.

Arithmetic uses integers and exact rational operations. The source audit excludes bare assertions, true division and inexact literals. One CPU was selected, numerical thread limits were set to one and GPU visibility disabled. The guarded build of the delivered file recorded 379,260 KiB peak child RSS. The three-mode runner recorded 24,500 KiB. Both are below 1 GiB.

**Mutation coverage.** Each mode rejected 5,024 changes. Of these, 4,009 change individual scalar values in the canonical result, 12 change pinned input or certificate bytes and 1,003 exercise semantic checks. The latter include all 736 individual support toggles in the four octets, sign reversals, wrong phases, the norm-preserving central sign reversal at 199, erroneous valuations, modified spectral factors, scores and bins. Digest pinning protects the specified bytes even when another input might be mathematically equivalent. The tests make no claim to enumerate every possible program or file corruption.

The three common verifier transcripts have SHA-256 `0ec66dcff29777799957dffc00ef23dc2dcd6aef371c49e7d675cd413c88f36b` before the parity footer. The manifest covers the report, both programs, formal source, inputs, computed certificates and complete receipt. It omits itself and the pre-existing changing session log.

