# Baez’s first post-millennium problem

## Test plan fixed before computation

```text
Astra-PMP1-v1
F3 monic squarefree quintics, all 3^5 inputs, expect 162 smooth models.
For n=1..4 compare direct extension counts with closed base points and norm characters.
Use counts 1,2 and reciprocity to predict counts 3,4. Reject any mismatch.
Check q-reciprocal quartic purity by all principal minors and independent real-root inequalities.
Require agreement also on all integer (a,b) in [-8,8] x [-20,20] for X^4-aX^3+bX^2-3aX+9.
Seek false positives for a truncated Gram test. Retain full-rank and singular controls.
Check the simple-or-double moment bound on all histograms of total mass 1..16.
Kill on failed equality, missed singularity, acceptance of an impure full form or a violated bound.
```

Plan SHA-256 `a9ff922c8587a0436cf398757a592cfa2613022ef344422d57a89e368d02ba57` covers the eight lines inside the fence including the final LF. Here “reciprocity” in the count prediction means the reciprocal polynomial identity. This is a local pre-run record, without an external timestamp. The field extension experiment was added after seeing the first ranks.

## 1. A human guide

**Why count the same circle over and over?** Take the equation \(x^2+y^2=1\). With arithmetic modulo 3 there are four solutions. Modulo 5 there are also four. Modulo 7 there are eight. With arithmetic in the nine-element field there are eight. These are different questions, even when the answers coincide. One zeta function keeps the whole ledger of answers. In the very simplest case, a single point, every count is one and the ledger is Riemann’s zeta function.

What plays the role of a prime on the circle? Fix a prime \(p\). Some solutions already have coordinates modulo \(p\). Others need a larger field. Group a solution with all the ones obtained by repeatedly raising its coordinates to the \(p\)th power. A group of size \(d\) contributes \(d\) solutions over the field with \(p^r\) elements exactly when \(d\) divides \(r\). Such a group is one closed point, the analogue of a prime, with size \(p^d\). This explains both the exponential and the division by \(r\) in Baez’s last formula.

**Why look at zeros?** A logarithmic derivative turns the product over primes into a sum. Integrating that sum against a chosen weight gives a second description in terms of zeros and poles. In prime counting a zero with real part \(\beta\) can contribute a wave on the scale \(x^\beta\). A line at \(1/2\) restricts the size of these waves to the square-root scale. Summing many of them still costs work. For ordinary primes, RH gives \(\sum_{p^j\le x}\log p=x+O(\sqrt{x}\log^2 x)\). Knowing a line says little about how often a particular zero repeats.

**Why two problems?** Imagine receiving two lists of numbers, one entry at each prime.

* In the first list you count solutions. To organize their deviations from a simple baseline, record how symmetries of algebraic numbers act on pieces of a shape. A matrix for each symmetry is a **Galois representation**. The pieces, ideally cut out in a way that works in different theories of measurement, are called **motives**. The relevant number \(k\) is the cohomology degree. Even a one-dimensional projective curve has degrees 0, 1 and 2.
* In the second list you look for patterns that repeat under rational changes of coordinates. You use the ordinary real numbers together with arithmetic at every prime. Averaging a pattern over specified changes at \(p\) can return the same pattern multiplied by a number. These averages are Hecke operators. The numbers they produce describe a common family of waves, an **automorphic representation**. A cuspidal family has vanishing averages in specified directions towards infinity.

**Reciprocity** predicts that every irreducible piece in Baez’s arithmetic class has one such family giving the same local data, after a change of scale. Its function then inherits the analytic continuation and reflection law known for those families. **Grand RH** controls where the completed function vanishes for *every* cuspidal family, including ones outside the proposed arithmetic source. The first assertion tells us which function to study. The second tells us what its zeros can do. Reflection alone permits two zeros at equal distances on opposite sides.

An elliptic curve illustrates the change of scale. At a good prime its deviation is \(a_p=p+1-\#E(\mathbb F_p)\). The wave uses \(a_p/\sqrt p\). Dividing by \(\sqrt p\) moves the center from 1 to \(1/2\). The equality of the lists here is an established theorem. The general equality and the universal zero statement remain open. Baez proposes a successor problem, not an official change to [Clay’s question](https://www.claymath.org/millennium/riemann-hypothesis/).

## 2. What the portal says and what has to be supplied

I read all 445 lines of `post_text.txt` and 136 of `post_links.txt`. References below use **T** and **L** for their one-based lines. The extract loses mathematical images, including the sign of the shift. I restored the displays from [Baez, 25 December 2026](https://johncarlosbaez.wordpress.com/2026/12/25/post-millennium-problem-1/). The circle calculation, explicit operators, qualifications and experiments below are my analysis. The post does **not** name the Selberg class, Rankin–Selberg method, Arthur–Selberg formula, Weil positivity criterion, Li coefficients, Woodbury identity or Ramanujan bounds.

| Source | Content and disposition |
|---|---|
| T6–16, 45–51, 202–222, L17–21 | [Series rationale](https://johncarlosbaez.wordpress.com/2026/12/21/post-millennium-problems/), RH, BSD and Hodge as related problems. His standard of human understanding is editorial. The order of a central zero and the origin of algebraic classes involve extra questions. Neither follows just from where zeros lie. |
| T17–44, 138–176, L37–38 | Point, circle, finite-type schemes, finite fields, point counts, motives and completion. The counting definition is unconditional. Extending the smooth projective conclusion to all integral models needs corrections. Serre’s 1965 paper is the named source. The [Dirichlet species link](https://arxiv.org/abs/2502.01833) is further motivation. |
| T52–61, 129–133, L22–25, 35–36 | Recent proof reports have different scopes. See §3. |
| T63–101, 134–137, L26–31 | Standard unitary cuspidal functions and the two conjectures. [Cogdell](https://people.math.osu.edu/cogdell.1/lff-www.pdf) and [Sarnak, opening equations](https://ems.press/content/book-chapter-files/27116?nt=1) supply context. “Broadest” is informal. Arbitrary linear combinations of modular forms need not have an Euler product. |
| T102–128, L32–34 | Analytic consequences, parity, modularity, Artin and restricted functoriality. These have different logical inputs, detailed below. |
| T190–250, L41–64 | T237–242 contain speculation about P versus NP. T248–249 link a [scope objection](https://www.reddit.com/r/mathematics/comments/1ytirju/comment/19uo8n7183p7l/?context=1) about reductive groups. The full program includes them. Restricting the target to standard \(GL_n\) functions is a meaningful conjecture in its own right. Remaining material is conversation, navigation, metadata and writing instructions. |

### 2.1 From solutions to local factors — established

For \(X/\mathbb Z\) of finite type, \(X(R)=\operatorname{Hom}(\operatorname{Spec}R,X)\) over the base is finite for finite commutative \(R\). In the affine case use finitely many coordinates and equations. In general decompose a finite ring into finitely many local rings and use a finite affine cover. Finite fields are unique up to isomorphism for each size \(p^r\), \(r\ge1\). Baez’s uncompleted expression and its closed-point form are

\[
 Z_p(T)=\exp\sum_{r\ge1}\#X(\mathbb F_{p^r})T^r/r,\qquad
 \zeta_X(s)=\prod_p Z_p(p^{-s})=\prod_{x\in |X|_{\rm cl}}(1-|\kappa(x)|^{-s})^{-1}.
\]

Indeed \(N_r=\sum_{d\mid r}dB_d\) for \(B_d\) closed points of degree \(d\) in that fiber. Interchange the sums in \(\log Z_p\) to obtain \(-\sum_d B_d\log(1-T^d)\). Recover \(N_r\) as the coefficient of \(T^r\) in \(TZ'_p/Z_p\). This works formally locally and in the right half-plane of absolute convergence globally. The arithmetic “point” is \(\operatorname{Spec}\mathbb Z\) or the standard model of \(\operatorname{Spec}\mathbb Q\). Its global functions are integers. Thus
\[
 \zeta(s)=\sum_{n\ge1}n^{-s}=\prod_p(1-p^{-s})^{-1}\quad(\Re s>1),\quad
 \Lambda_0(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s)=\Lambda_0(1-s).
\]
The completion has simple poles at 0 and 1. Its zeros are the nontrivial ones. The gamma poles cancel the negative even trivial zeros. The entire function \(\xi(s)=s(s-1)\Lambda_0(s)/2\) removes those two poles.

**Return to the circle.** For odd \(q\) the projective conic is a projective line with \(q+1\) points. Its points at infinity number \(1+\chi_q(-1)\) by solving \(x^2+y^2=0\) on the line at infinity. For even \(q\) the affine equation reduces on points to \(x+y=1\), giving \(q\) points. Therefore with \(\chi=\chi_{-4}\) including \(\chi(2)=0\),
\[
 N_{p^r}=p^r-\chi(p)^r,\qquad Z_p(T)=\frac{1-\chi(p)T}{1-pT},\qquad
 \zeta_{\rm circle}(s)=\frac{\zeta(s-1)}{L(s,\chi)}.
\]
This gives an exact abelian reciprocity example. The denominator comes from removing the two geometric points at infinity after the trivial factor cancels. Zeros of the completed character factor on \(\Re s=1/2\) give **poles** of the quotient of completions there. This affine example already prevents exporting Baez’s projective parity table unchanged to his opening class.

### 2.2 Which matrices and which normalization?

For a number field \(K\), \(\zeta_K=\sum_{\mathfrak a\ne0}N\mathfrak a^{-s}=\prod_\mathfrak p(1-N\mathfrak p^{-s})^{-1}\) over nonzero integral ideals and prime ideals respectively. For a finite-image complex representation \(\rho\) of \(G_K=\operatorname{Gal}(\bar K/K)\), write
\[
 L(s,\rho)=\prod_v\det(1-(Nv)^{-s}\rho(\mathrm{Frob}_v)\mid V^{I_v})^{-1}
\]
over finite places. Use geometric Frobenius consistently, dualizing the Artin convention if necessary. Inertia invariants make the lift immaterial. Direct sums give products, induction preserves L-functions, and the permutation representation on embeddings of \(K\) gives \(\zeta_K\) over \(\mathbb Q\). For a finite Galois extension \(K/F\) the regular representation yields \(\zeta_K=\prod_{\rho\in\widehat G}L_F(s,\rho)^{\dim\rho}\). Brauer induction and Hecke theory give meromorphic continuation and the completed functional equation. Entirety for all nontrivial irreducibles is Artin’s holomorphy conjecture. See [Emerton, Reciprocity and L-functions](https://www.math.uchicago.edu/~emerton/pdffiles/reciprocity.pdf).

A pure piece \(M\subset H^k(X)\) has realizations in cohomology, including an \(\ell\)-adic Galois representation. At a good \(p\ne\ell\) its inverse Euler polynomial is \(\det(1-TF_p\mid M_\ell)\), interpreted with a coefficient embedding. At bad places the Weil–Deligne prescription uses \((\ker N)^{I_p}\) with monodromy \(N\). Matching good primes alone leaves the missing factors, conductor and infinity to be justified. The abstract decomposition into cohomological projectors, simple summands and compatible realizations depends on the motivic framework. Numerical motives have a semisimplicity theorem. Identifying numerical and homological equivalence and obtaining the desired algebraic projectors in general are separate issues. A semisimplified Galois representation by itself does not supply those projectors. See [Calegari’s survey](https://math.uchicago.edu/~fcale/papers/Survey.pdf) and [Buzzard–Gee on normalization](https://www.ma.ic.ac.uk/~buzzard/maths/research/papers/bgagsvn.pdf).

Write \(\mathbb A=\mathbb R\times\prod'_p\mathbb Q_p\), where almost every finite coordinate is integral. For \(G=GL_n\) take an irreducible constituent of the cuspidal part of functions on \(G(\mathbb Q)\backslash G(\mathbb A)\) with fixed unitary central character, square integrable modulo the center. Cusp means vanishing of the integrals over \(U(\mathbb Q)\backslash U(\mathbb A)\) for unipotent radicals of proper parabolics. Right translation gives the group action. At unramified places the spherical Hecke eigenvalues determine a semisimple conjugacy class \(A_p\) with eigenvalues \(\alpha_{pj}\). In unitary coordinates \(u\),
\[
 L(u,\pi)=\prod_p L_p(u,\pi),\quad L_p=\det(1-A_p p^{-u})^{-1}=\prod_{j=1}^n(1-\alpha_{pj}p^{-u})^{-1}
\]
at good places, with the actual local factors at the others. Put \(\Gamma_{\mathbb R}(z)=\pi^{-z/2}\Gamma(z/2)\), \(\Gamma_{\mathbb C}(z)=2(2\pi)^{-z}\Gamma(z)\). Absorb the conductor into
\[
 \Lambda(u,\pi)=Q_\pi^{u/2}\prod_{j=1}^n\Gamma_{\mathbb R}(u+\mu_j)L(u,\pi)
 =\epsilon_\pi\Lambda(1-u,\widetilde\pi),\qquad |\epsilon_\pi|=1.
\]
This is a **theorem** for standard cuspidal \(GL_n\) functions. Pairs of real gamma factors can be written as complex ones. Continuation is entire except for the degree-one norm twists of the trivial character, which shift the two poles of \(\Lambda_0\). Unitarity gives \(\Lambda(u,\widetilde\pi)=\overline{\Lambda(\bar u,\pi)}\). The zero multiset of one function is stable under \(u\mapsto1-\bar u\). The holomorphic map \(u\mapsto1-u\) preserves the line as a set and fixes only its midpoint.

### 2.3 The two quantifiers and their consequences

**R, conjectural.** For each irreducible motive with algebraic coefficients in \(H^k\) of a smooth projective \(X/\mathbb Q\), there exists a unitary cuspidal \(\pi\) of \(GL_n(\mathbb A)\), with \(n\) the rank, such that
\[
 L(M,s)=L(s-k/2,\pi),\qquad \Lambda(M,s)=\Lambda(s-k/2,\pi).
\]
Choose compatible completion constants. At good primes the expected match is \(A_p\sim p^{-k/2}F_p^{\rm ss}\). The statement in the post is in terms of L-functions. A full local correspondence contains additional information. Its direction is arithmetic to automorphic. A converse for arbitrary complex spectra would need severe restrictions such as algebraicity.

**G, conjectural.** For every \(n\ge1\) and every such unitary cuspidal \(\pi\), every zero of \(\Lambda(u,\pi)\) has \(\Re u=1/2\). Here “Grand” uses Baez’s convention. “Generalized” in his progress report concerns Dirichlet characters and “Extended” concerns Dedekind zetas.

| Conclusion | Required input and exact scope |
|---|---|
| Continuation and reflection | R plus standard automorphic theory. In weight \(k\) the reflected argument is \(k+1-s\) for the normalized dual partner. A product of factors may be meromorphic. |
| Location | R + G gives \(\Re s=(k+1)/2\) for completed zeros of each pure degree. The point has \(k=0\), a curve’s middle degree has \(k=1\). Existence of lines of allowed zeros is different from having a zero at every height. |
| Full zeta | With compatible pure decomposition and completions use \(\prod_{k=0}^{2d}\Lambda(H^k,s)^{(-1)^k}\) for dimension \(d\). Even-degree zeros give half-integer lines from \(1/2\) through \(d+1/2\). Odd-degree zeros give integer pole lines from 1 through \(d\). A Tate piece \(\mathbb Q(-j)\) in degree \(2j\) adds \(\Lambda_0(s-j)\), with poles at \(j,j+1\). In the usual pure rational setting the trivial normalized characters have even weight. Possible pole lines thus range from 0 to \(d+1\). Add signed orders before asserting any actual divisor. A cohomological shift changes the sign in the alternating product. A Tate twist translates the argument. |
| Integral models | At good primes the trace formula gives the alternating product. Bad fibers of a chosen model can differ from the prescribed local factors. Even deleting the fiber at 2 from the point introduces \(1-2^{-s}\) and new zeros. There is no automatic single functional equation of the advertised kind for every finite-type scheme. |
| Curves and abelian varieties | R on \(H^1\) gives automorphy of constituents, potentially an isobaric sum. Genus zero has no \(H^1\). General curves need not have a modular parametrization by a classical modular curve. Elliptic modularity over \(\mathbb Q\) is known. Semistable modularity together with Frey–Serre–Ribet gives Fermat’s Last Theorem. |
| Artin | Weight-zero R applied to summands of finite étale schemes gives strong Artin over \(\mathbb Q\), hence holomorphy for nontrivial irreducibles. Induction to \(\mathbb Q\) and Frobenius reciprocity exclude a trivial constituent for a nontrivial irreducible over another number field. G is unnecessary for holomorphy. |
| Functoriality | If a tensor operation on the parameter is realized motivically, decompose the result and apply R. This predicts the corresponding transfer, possibly a sum, with matching factors under the stated compatibilities. General transfers along arbitrary L-group maps, packet structure and automorphy of unrelated parameters require more. |

For a concrete parity check, \(\mathbb P^1\) gives \(\Lambda_0(s)\Lambda_0(s-1)\) with a double pole at 1. A smooth projective elliptic curve gives \(\Lambda_0(s)\Lambda_0(s-1)/\Lambda(E,s)\) up to harmless constants in the motivic convention. A central zero of order \(r\) adds \(r\) to the pole order 2. A location theorem alone leaves \(r\) undetermined.

## 3. Status of recent results on 25 December 2026

“Established” below refers to classical results with their stated hypotheses. “Formal” means a public formal statement and reported external kernel checks. “Manuscript” means a written claim at the specified scope. I inspected statements and reports. I did not rerun those Lean developments, referee the papers or infer prize recognition. Baez explicitly described the first two releases as unrefereed at posting. His preference for a human explanation is distinct from the kernel question.

| Family | Evidence and scope |
|---|---|
| Riemann zeta and Dirichlet L-functions | **Formal.** [Alpöge’s announcement](https://alpo.ge/remark.pdf), [Banks’s exposition, §§2–3, 10](https://arxiv.org/abs/2612.09198) and [Sutherland’s replay report](https://math.mit.edu/~drew/grh/) support the reported proof. For imprimitive characters keep the assertion in the open strip or use the primitive completion. Extra Euler polynomials can have boundary zeros. |
| All number fields | **Formal.** [OpenAI, Theorem 1.1 and Corollary 1.2](https://github.com/openai/math/blob/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf) and [Rubinstein’s independent checks](https://www.math.uwaterloo.ca/~mrubinst/openai_erh/) cover Dedekind ERH, the finite-order Hecke case and the location of Artin zeros **and possible poles** in the strip. This corollary leaves open their orders on the line. |
| Artin holomorphy | **Separate formal evidence beyond the post.** The [Alpöge–Anonymous–Claude statement](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/statements/ArtinHolomorphy.lean) asks for an entire extension of the inertia-corrected product for nontrivial irreducibles over number fields. [Sutherland’s verification, row 4 and project 14](https://math.mit.edu/~drew/alpoge-anon-claude/) reports success against that specification. [Liu’s manuscript](https://arxiv.org/abs/2612.28560) describes a separate sign test for orders. **Strong Artin**, realization by cusp forms in general, is a different, open assertion. |
| Elliptic curves over \(\mathbb Q\) | **Established automorphy. Formal RH evidence.** [Family 386 scope](https://github.com/openai/math/blob/main/lean/docs/386.md) and [Sutherland’s sixth extracted challenge](https://math.mit.edu/~drew/openai-bsd/) explicitly include all completed zeros on \(\Re s=1\). The rank statement in that project requires more than RH. |
| Higher symmetric powers | **Established automorphy in the relevant form. Manuscript RH claim.** [Newton–Thorne II](https://arxiv.org/abs/2009.07180) supplies symmetric power lifts for non-CM holomorphic newforms in scope. CM cases split by Hecke characters and induction. [OpenAI, 19 December, Definition 1.2 and Theorem 1.3](https://github.com/openai/math/blob/main/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf) asserts the line \((m+1)/2\) for all \(m\ge1\), allowing simple poles at \(m/2,m/2+1\) for CM and \(4\mid m\). The linked Lean scope explicitly excludes the higher powers. |
| Arbitrary motives and all unitary cuspidal spectra | **Open in general.** None of these reports supplies either universal quantifier in §2.3. |

One should separate three uses of the word multiplicity. Orders of vanishing imposed on auxiliary sections buy a local divisibility estimate. Signed orders of a meromorphic function distinguish a zero from a pole. Multiplicities of actual zeros determine a density statistic. The algebraic identity linking the last two is \(\operatorname{res}_{s=\rho}L'/L=\operatorname{ord}_\rho L\). No identity turns an auxiliary order into a zero multiplicity.

## 4. Strip the terminology and retain the operators

### 4.1 From determinants to traces to prime sums

**Stage A.** Specify a finite-dimensional space, an endomorphism \(A\), direct sums, tensor products and a dual. **Stage B.** The reusable equalities are
\[
 -\log\det(I-TA)=\sum_{r\ge1}\operatorname{tr}(A^r)T^r/r,\qquad
 -\partial_T\log\det(I-TA)=\operatorname{tr}\big(A(I-TA)^{-1}\big).
\]
Work in formal series over characteristic zero or in a convergence disk. Traces of powers add under direct sum and multiply under tensor product. At a good prime this gives
\[
 -L'/L(u,\pi)=\sum_{p,r\ge1}(\log p)b_\pi(p^r)p^{-ru},\qquad
 b_\pi(p^r)=\operatorname{tr}(A_p^r).
\]
The sum uses the appropriate bad factors too. Work first sufficiently far right. Newton identities recover a degree-\(n\) determinant from its first \(n\) power traces. One trace usually loses information. For \(E\), if \(\alpha+\beta=a_p,\ \alpha\beta=p\), the arithmetic symmetric power factor is
\[
 \prod_{j=0}^{m}(1-\alpha^{m-j}\beta^j p^{-s})^{-1}.
\]
This formula does not compute bad factors by itself. Taking inertia invariants before a tensor operation can lose invariant products of non-invariant vectors.

Over a finite field the trace formula gives
\[
 \#X(\mathbb F_{q^r})=\sum_i(-1)^i\operatorname{tr}(F^r\mid H_c^i),\qquad
 Z_X(T)=\prod_i\det(I-TF\mid H_c^i)^{(-1)^{i+1}}.
\]
For smooth proper \(X\), weight \(i\) means \(|\iota\alpha|=q^{i/2}\) for each complex realization of a Frobenius eigenvalue. See [Deligne I, §1](https://www.numdam.org/item/PMIHES_1974__43__273_0/) and [Deligne II, §3](https://www.numdam.org/item/PMIHES_1980__52__137_0/) for the weight machinery and extensions. General compactly supported cohomology can be mixed. The finite-field factor in \(T=q^{-s}\) has its zeros at \(\Re s=i/2\). The global weight-\(i\) L-function over \(\mathbb Q\) has predicted center \((i+1)/2\). **The extra half is the global problem.** The sign difference between the displayed determinant and §2.3 comes from defining each local L-factor as an inverse determinant.

### 4.2 Rankin–Selberg, functoriality and the limits of local bounds

For unitary cuspidal \(\pi,\sigma\) the unramified Rankin–Selberg factor is
\[
 \det(I-A_p\otimes B_p\,p^{-u})^{-1}.
\]
For \(\sigma=\widetilde\pi\), the log coefficients are \(|b_\pi(p^r)|^2/r\) in the variable \(p^{-u}\). The multiset of dual parameters equals the conjugate multiset even before proving each parameter has modulus one. The self-pair has a simple pole at 1. Nonvanishing on the 1-line away from poles and more quantitative near-1 regions are analytic results with family-dependent hypotheses. See [Humphries with Brumley’s appendix](https://link.springer.com/article/10.1007/s00209-018-2136-8). A typical positivity mechanism uses \(3+4\cos t+\cos 2t=2(1+\cos t)^2\) at \(t=r\tau\log p\) to compare three shifted logarithmic derivatives against the pole. This addresses zeros near 1. It leaves a gap down to \(1/2\). Constructing a Rankin–Selberg function does not automatically produce the automorphic tensor transfer to \(GL_{nm}\).

* **Generalized Ramanujan–Petersson** asks for local temperedness, at good places \(|\alpha_{pj}|=1\). Global unitarity alone permits local complementary series. Two parameters \(p^\theta,p^{-\theta}\) with \(0<\theta<1/2\) illustrate the distinction locally. For a pure motivic match, finite-field purity already gives the good-place bound.
* **Conditional amplification.** Suppose all symmetric powers lift with the predicted factors at a fixed \(p\) to isobaric sums of *unitary cuspidal* constituents, unramified there, for unbounded \(m\). Standard local bounds give \(|\alpha_{pj}|^m\le p^{1/2}\) because the pure power occurs among the eigenvalues. Let \(m\to\infty\) and use the unitary determinant to get equality of every modulus to 1. The fixed-place and unitary hypotheses matter. An exceptional set varying with \(m\) could always hide this prime. See [Cogdell on functoriality](https://people.math.osu.edu/cogdell.1/cimpa-www.pdf).
* **No automatic route to G.** Ramanujan bounds each summand by degree times \(\log p\) before damping. It leaves the phases between primes uncontrolled. For the trivial character all phases align and one must account for the pole. Neither known analytic continuation plus symmetry nor the argument above proves universal G. Conversely the zero-line assertion alone supplies neither a matching global representation nor a general proof of temperedness.

**Selberg class.** In a common convention its normalized Dirichlet series \(F=\sum a_n n^{-s}\), \(a_1=1\), converges absolutely for \(\Re s>1\). Some \((s-1)^m F\) is entire of finite order. A completion \(Q^s\prod_j\Gamma(\lambda_js+\mu_j)F(s)\) with \(Q,\lambda_j>0,\ \Re\mu_j\ge0\) satisfies reflection against the conjugate with a unit phase. Require \(a_n\ll_\varepsilon n^\varepsilon\) and \(\log F=\sum b_n n^{-s}\) supported on prime powers with \(b_n\ll n^\theta,\ \theta<1/2\). See the [Selberg class survey](https://www.math.ubc.ca/~gerg/teaching/613-Winter2011/SelbergClass.pdf). This is an axiomatic class. The coefficient bound is a genuine extra condition, and \(\zeta(s+it)\) for real \(t\ne0\) even has a pole at the wrong point for this convention. Identifying all primitive members with automorphic functions goes beyond the post.

### 4.3 The explicit formula and the actual positivity question

Choose \(g\in C_c^\infty(\mathbb R)\), \(H(s)=\int g(x)e^{(s-1/2)x}dx\), and \(D_\pi(s)=\partial_s\log[Q_\pi^{s/2}L_\infty(s,\pi)]\). A contour form avoids hidden Fourier constants. Integrate upward on \(\Re s=c\) sufficiently far right. For the standard completed functions,
\[
\begin{aligned}
 \sum_\rho H(\rho)-\sum_{\eta\ {\rm pole}}H(\eta)
 &=\frac{1}{2\pi i}\int_{(c)}[D_\pi(s)H(s)+D_{\widetilde\pi}(s)H(1-s)]\,ds\\
 &\quad-\sum_{p,r\ge1}\frac{\log p}{p^{r/2}}
 [b_\pi(p^r)g(r\log p)+b_{\widetilde\pi}(p^r)g(-r\log p)] .
\end{aligned}
\]
Count orders. Integrate \(\Lambda'/\Lambda\) on a rectangle, reflect the left side by the functional equation, then invert the transforms of the prime expansions. The conductor contributes \((\log Q_\pi)g(0)\). The gamma integral and poles cannot simply be deleted.

Take \(g=f*f^*\), \(f^*(x)=\overline{f(-x)}\), with \(F\) the same centered transform of \(f\). Add the poles back. The zero side is
\[
 W_\pi(f)=\sum_\rho F(\rho)\overline{F(1-\bar\rho)} .
\]
On the line it is \(\sum|F(\rho)|^2\). Conversely positivity for **all** such tests is the Weil criterion under the standard explicit-formula hypotheses. One way to see separation is to fix \(f\) and translate its autocorrelation by \(d\). Positivity on linear combinations of translates makes
\(K(d)=\sum_\rho |_{\vphantom{A}}\!c_\rho e^{(\rho-1/2)d}\), with \(c_\rho=F(\rho)\overline{F(1-\bar\rho)}\), positive definite and hence bounded by \(K(0)\) in modulus. Its one-sided Laplace transform is holomorphic for \(\Re z>0\). Initially far right it equals \(\sum_\rho c_\rho/(z-\rho+1/2)\), locally normally convergent away from the poles by rapid decay and zero counting. Choose \(f\) with both values nonzero at a proposed off-line pair, for instance a sufficiently narrow smooth approximate identity. A right-hand pole then contradicts holomorphy. Reflection handles the other side. This supplies the converse without pretending that finitely many spectral samples can isolate a zero.

Polarization and quotient by the nullspace give a Hilbert space after completion **if** positivity holds. Translation acts unitarily there. Assuming such a positive realization to prove positivity would be circular. See [Weil positivity and trace formula](https://arxiv.org/abs/2006.13771) and [Lagarias on automorphic Li coefficients](https://www.numdam.org/item/AIF_2007__57_5_1689_0/).

For \(\xi\) the [Li–Bombieri–Lagarias criterion](https://websites.umich.edu/lagarias/doc/bombieri.pdf) is
\[
 \lambda_n=\frac{1}{(n-1)!}\left.\frac{d^n}{ds^n}(s^{n-1}\log\xi(s))\right|_{s=1}
 =\lim_{T\to\infty}\sum_{|\Im\rho|\le T}[1-(1-1/\rho)^n]\ \ge0\quad(n\ge1).
\]
Taken together the inequalities are equivalent to RH. On the line \(|1-1/\rho|=1\), and conjugate terms pair to a nonnegative real number. For non-self-dual functions one must specify real parts, normalization and pole removal. A rational cutoff on primes does not turn these analytic coefficients into rational numbers.

### 4.4 A second reduction with a single translated window

The December elliptic [manuscript, §1.2, equations (1.2)–(1.3)](https://github.com/openai/math/blob/main/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf) suggests a useful precise target. For a fixed entire cuspidal completion put \(w_h(t)=(h-|t|)_+\), \(h>0\), and
\[
 S_h(d)=\sum_{p,r\ge1}(\log p)\,b_\pi(p^r)p^{-r/2} w_h(d-r\log p).
\]
For \(E\) at a good prime the damped coefficient is \((1+p^r-\#E(\mathbb F_{p^r}))/p^r\). The manuscript targets a uniform bound as \(d\) grows. For general \(\pi\) a bound \(S_h(d)=O_{\pi,h,\varepsilon}(e^{\varepsilon d})\) for every \(\varepsilon>0\) at even one fixed width suffices. Indeed the bilateral Laplace transform, initially far right, is
\[
 \int_{\mathbb R} S_h(d)e^{-zd}\,dd
 =\frac{2(\cosh(hz)-1)}{z^2}\left(-\frac{L'}{L}(1/2+z,\pi)\right).
\]
The left tail is eventually zero. The multiplier has no zero in \(\Re z>0\). The proposed bound makes the integral holomorphic there. It would exclude every zero of the finite L-function on that side, hence also every zero of its entire completion there, and reflection finishes. For polar functions remove the polar contributions first. This is a sufficiency proof. **The uniform cancellation estimate is missing for arbitrary \(\pi\).** Bounding only individual coefficients by Ramanujan costs roughly \(e^{d/2}\) in this window.

### 4.5 Trace formula and block elimination

For a compact quotient \(\Gamma\backslash G\) and smooth compactly supported \(f\), a model identity is
\[
 \sum_\pi m(\pi)\operatorname{tr}\pi(f)
 =\int_{\Gamma\backslash G}\sum_{\gamma\in\Gamma}f(x^{-1}\gamma x)\,dx
 =\sum_{[\gamma]}\operatorname{vol}(\Gamma_\gamma\backslash G_\gamma)O_\gamma(f).
\]
It comes from integrating the diagonal of a kernel and regrouping by conjugacy classes. On general adelic quotients [Arthur’s trace formula](https://www.claymath.org/library/cw/arthur/pdf/62.pdf) requires truncation, continuous spectrum, intertwining operators and weighted terms. Comparing suitably matched functions can detect transfers. This trace ranges over **representations**. The Weil sum ranges over **zeros of one function**. Even positive convolution on the first Hilbert space does not identify the second quadratic form.

For a compact hyperbolic surface the Selberg zeta product over primitive closed geodesics with lengths \(\ell\) has local factors \(\prod_{k\ge0}(1-e^{-(s+k)\ell})\). Spectral parameters obey \(\lambda=s(1-s)\). A nonnegative self-adjoint Laplacian permits \(0<\lambda<1/4\) and thus a real off-line pair. The shifted operator needs an additional lower bound. This is a direct check on the slogan “self-adjointness proves RH.”

For invertible \(B=I-TA\), \(C=I-TV B^{-1}U\) also invertible,
\[
 \det(B-TUV)=\det B\,\det C,\qquad
 (B-TUV)^{-1}=B^{-1}+TB^{-1}UC^{-1}VB^{-1}.
\]
These follow by eliminating either block of \(\left(\begin{smallmatrix}B&TU\\V&I\end{smallmatrix}\right)\). They transfer finite determinant and trace updates exactly. Example: changing the trace of the companion matrix \(\left(\begin{smallmatrix}0&-q\\1&a\end{smallmatrix}\right)\) by \(\delta\) gives determinant ratio \(1-\delta T/(1-aT+qT^2)\). The reciprocal symmetry survives every update, whereas purity requires \((a+\delta)^2\le4q\). There is no identified global finite-rank perturbation or trace-class determinant here. A Schur identity supplies neither the functional equation nor the required sign.

## 5. An exact finite version of the positivity question

### 5.1 A complete finite test when the degree is known

Let \(P(X)\in\mathbb R[X]\) be monic of degree \(D\), with nonzero roots \(\alpha\) counted with multiplicity and invariant as a multiset under \(\alpha\mapsto q/\alpha\), \(q>0\). Write \(S_r=\sum_\alpha\alpha^r,\ S_0=D\). Form
\[
 G_{ij}=q^{\min(i,j)}S_{|i-j|},\qquad 0\le i,j<D.
\]
**Claim.** \(G\succeq0\) exactly when all roots have modulus \(\sqrt q\). Its rank equals the number of distinct roots. Integral \(q,P\) give an integer test.

**Proof.** For \(f(X)=\sum_{j<D}v_jX^j\), use \(S_{-r}=q^{-r}S_r\) to obtain
\[
 v^*Gv=\sum_\alpha f(\alpha)\overline{f(q/\bar\alpha)} .
\]
The involution \(J\alpha=q/\bar\alpha\) preserves multiplicity by reality and reciprocity. Each fixed point contributes a squared modulus. Every nontrivial pair of multiplicity \(m\) has evaluation matrix \(\left(\begin{smallmatrix}0&m\\m&0\end{smallmatrix}\right)\), with one negative direction. Evaluation onto all distinct roots is surjective by interpolation in degree below their number. Prescribe \(1,-1\) on such a pair and zero elsewhere to obtain \(-2m\). The kernel consists of polynomials vanishing on the distinct support. This proves both assertions, including repeated roots. Equivalently the negative index counts off-circle pairs. For rational data a strictly negative real direction can be approximated by a rational one and cleared of denominators.

This is the exact finite counterpart of the involution in §4.3. For a curve the substitution \(\alpha=q^s\) takes \(s\mapsto1-\bar s\) to \(J\), and the finite test functions are polynomials in \(q^s\). Integer rescaling of the moments avoids adjoining square roots. It is the finite support size that makes interpolation complete. No analogous known bound on the size of the global zero set occurs in Baez’s target.

**Sharp limit on fixed cutoffs.** For any \(m\ge1\), compare
\[
 P_c(X)=X^{2m}-cX^m+q^m,\qquad c=0\quad\text{or}\quad c=2q^m+1,\qquad q\in\mathbb Z,\ q\ge2 .
\]
Both are real reciprocal of degree \(2m\) in the \(q\)-sense and \(S_1=\cdots=S_{m-1}=0\) by rotational symmetry. One is pure, the other impure by the quadratic in \(X^m\). Their leading \(m\)-blocks coincide and are positive definite. At index \(m\), \(S_m=mc\), and the minor on \(\{0,m\}\) is \(m^2(4q^m-c^2)\). This is an unconditional obstruction to classifying **arbitrary reciprocal polynomials of unbounded degree** by any fixed initial moment list. It is silent about which polynomials geometry realizes. With known degree \(2m\), the first \(m\) power sums plus reciprocity and a fixed positive constant term \(q^m\) recover the whole polynomial by Newton identities. A small block can thus contain sufficient data while its PSD test alone is too weak.

### 5.2 Exact experiment on genus two curves

I used smooth projective completions of \(y^2=f(x)\) for all monic squarefree quintics over \(\mathbb F_3\). These are **models**, with no claim of pairwise non-isomorphism. There is one point at infinity. A repeated irreducible factor has degree at most two, so trial division by the squares of all linears and irreducible quadratics is exhaustive. The count \(3^5-3^4=162\) is also the standard squarefree count.

* Observer A, `count_table`, builds the extensions using \(X,\ X^2+1,\ X^3+2X+1,\ X^4+X+2\). It tests inverses for every nonzero residue. For every \(x\) it looks up the number of square roots of \(f(x)\) in the field.
* Observer B, `count_closed`, works over the base polynomial ring. Enumerate the \(3,3,8,18\) monic irreducibles of degrees 1 through 4. For degree \(d\) place \(g\), the norm of \(f\bmod g\) is \(\operatorname{Res}(g,f)\bmod3\). Its quadratic character is the lift of the base character by norm. Compute that resultant by an integer Sylvester determinant with fraction-free elimination. Independently evaluate
\[
 N_n=3^n+1+\sum_{\deg g=d\mid n}d\,\chi_3(\operatorname{Res}(g,f))^{n/d}.
\]
Indeed \(f\) at a degree-\(d\) point is evaluated in an extension of relative degree \(n/d\). The character is raised to that power, including zero for branch points. This is also a quadratic Artin factor calculation for the double cover. The numerator is the ratio \(Z_C/Z_{\mathbb P^1}\). A split point contributes \((1-T^d)^{-1}\), an inert one \((1+T^d)^{-1}\), a ramified one 1. The ramified point at infinity contributes 1 to the ratio.
* Observer C uses the known curve rationality and functional equation, independently of the RH bound. With \(q=3\) and \(S_n=q^n+1-N_n\), put \(a=S_1,\ b=(a^2-S_2)/2\). Then
\[
 Z_C(T)=\frac{1-aT+bT^2-qaT^3+q^2T^4}{(1-T)(1-qT)},\quad
 P(X)=X^4-aX^3+bX^2-qaX+q^2.
\]
This implies \(Z_C(1/(qT))=q^{-1}T^{-2}Z_C(T)\). Predict the held-out \(N_3,N_4\) using \(S_3=aS_2-ba+3qa,\ S_4=aS_3-bS_2+qa^2-4q^2\). The word “held-out” means excluded from coefficient reconstruction. All four extension counts are available for comparison. See [notes on the Weil conjectures](https://people.math.harvard.edu/~mpopa/571/chapter2.pdf).
* Observer D in `check_form` checks all 15 nonempty principal minors, including singular cases, and compares with a different algebraic test. With \(Y=X+q/X\), \(P(X)/X^2=Y^2-aY+b-2q\). Both real \(Y\) roots must lie in \([-2\sqrt q,2\sqrt q]\). Write \(\Delta=a^2-4(b-2q)\), \(L=16q-a^2-\Delta\). The test is precisely \(\Delta\ge0,\ L\ge0,\ L^2\ge4a^2\Delta\), by squaring \(|a|+\sqrt\Delta\le4\sqrt q\) with the signs retained. A repeated \(Y\) or an endpoint reduces rank. This checks the singular cases without eigenvalue rounding.

**Results.** All 648 direct counts agreed with the norm calculation. All 324 held-out predictions agreed. Every curve passed both purity tests. Thus, using the established degree and functional equation, each entire finite-field numerator has its roots on \(|T|=3^{-1/2}\). This is a complete check per polynomial, not a search up to a height. It is not a verification of number-field RH or global Langlands reciprocity.

The first example \(f=X^5+X\) gives \((4,14,28,110)\), \(a=0,b=2\), \(P=X^4+2X^2+9\), \(\det G=147456\). All 162 have rank 4. **Unexpected result.** I initially required a singular curve case within the base sample and that extra coverage check failed. I also used a mistaken hand value 11664 for the distinct-root control \(X^4+9\). Its Gram matrix is diagonal with entries \(4,12,36,108\), so the corrected determinant is \(186624\). Neither issue changed an input or a purity threshold. The separate polynomial \((X^2+3)^2\) supplies a singular control.

**Follow-up after the first run.** Replace Frobenius by its square on the same curves. Multiplying \(P(X)P(-X)\) and using the variable \(X^2\) yields parameters \((q',a',b')=(9,a^2-2b,b^2+18-6a^2)\). Compare the resulting traces with \(S_2,S_4,S_6,S_8\) from the original recurrence. Only \(S_2,S_4\) here have direct counts. Ranks become 2 for 30 models, 3 for 12 and 4 for 120. For \(X^5+X\) the squared polynomial is \((X^2+2X+9)^2\). The map \(\alpha\mapsto\alpha^2\) merges opposite eigenvalues and preserves normalized modulus. This is a real geometric control separating purity from simplicity.

### 5.3 A negative vector and a Schur complement

On all \(17\cdot41=697\) integral pairs in the declared rectangle, the full test and quadratic test agree. Exactly 63 pass. The leading \(3\times3\) test admits 119, hence **56 false acceptances**. These are polynomial controls, not candidate counterexamples to Weil. For \((a,b)=(2,0)\),
\[
 G=\begin{pmatrix}
 4&2&4&26\\2&12&6&12\\4&6&36&18\\26&12&18&108
 \end{pmatrix},\qquad
 v=(-4,0,0,1)^t,\qquad v^tGv=-36 .
\]
The first three leading determinants are \(4,44,1344\). The fourth is \(-84672\). Eliminating the positive block gives last pivot \(-84672/1344=-63\). This is an actual Schur transfer of an obstruction. The missing cubic test is \(X^3-4\). In \(Y\) coordinates the larger root is \(1+\sqrt7>2\sqrt3\). Both signals diagnose the same defect.

## 6. Other proposed transfers, with matched controls

### 6.1 Positivity, LP and the simple-or-double challenge

For a finite family \(f_i\) the polarization of \(W\) gives a Hermitian matrix \(H\). Testing all linear combinations is \(H\succeq0\). The minimum of \(\operatorname{tr}(HX)\) over \(X\succeq0,\ \operatorname{tr}X=1\) is its smallest eigenvalue. This follows by diagonalizing \(H\) and putting all mass on a least eigenvector. Restricting to finitely many prescribed rank-one directions gives linear inequalities in the entries. It misses negative combinations in general. For example \(\left(\begin{smallmatrix}1&2\\2&1\end{smallmatrix}\right)\) passes the two coordinate tests and fails on \((1,-1)\). For rational matrices a rational congruence decomposition or a negative rational vector is independently checkable. Entries of the number-field explicit formula involve logarithms and archimedean integrals, so that last qualification is substantial.

The local `quotient-lp-bounds` README at revision `abceb7f1e16f` uses a directed incidence matrix \(B\) with \((Bh)_e=h_u-h_v\). After fixing goals, a representative primal is \(\max\mu^t h\) with \(Bh\le w,\ h\le h_0\), free non-goal potentials. The dual has \(B^ty+z=\mu,\ y,z\ge0\) and cost \(w^ty+h_0^tz\). The gap is \(y^t(w-Bh)+z^t(h_0-h)\). Nonnegative potentials, if separately imposed, give another slack. The transferable operation is a nonnegative combination of valid inequalities and an equality witness. There is no supplied graph projection of global zeros or incidence representation of the Weil cone.

A concrete transfer **does** exist to the [simple-or-double track](https://www.riemannzeta.fun/challenges/simple-or-double). Let \(n_m\) count distinct zero locations of multiplicity \(m\) in the interval. Write
\[
 N=\sum m n_m,\qquad L=n_1+2n_2,\qquad M_2=\sum m^2n_m .
\]
Compress the multiset to \(w_m=mn_m/N\) for \(N>0\). Then \(L/N=\mathbb E_w{\bf1}_{m\le2}\) and \(M_2/N=\mathbb E_w m\). The pointwise dual certificate is \({\bf1}_{m\le2}\ge(3-m)/2\), hence
\[
 2L-3N+M_2=2n_2+\sum_{m\ge4}m(m-3)n_m\ge0.
\]
Minimizing \(L/N\) subject to \(\mathbb E_w m\le c\) for \(1\le c\le3\) gives exactly \((3-c)/2\). A matching primal puts this mass at 1 and the remainder at 3. Thus the bound is optimal with only this moment input. Counting doubles once would instead give the distinct-location convention for doubles. A single double makes that substituted inequality tight, so it loses the exact positive slack.

At \(c=1651/1250=1.3208\) the certificate gives \(2099/2500=0.8396\). An integer equality witness has \(n_1=2099,\ n_3=401/3\) after normalization to \(N=2500\), so multiply that mass allocation by three to obtain **6297 singles and 401 triples** at \(N=7500\). The script checks all 914 integer partitions of totals 1 through 16 and finds 56 equalities. The formula proves it for arbitrary totals.

The December 25 board displays a much stronger lower bound \(5872578967643/6012138051253\) and describes a four-detector Gram certificate. See the [pinned verification record](https://github.com/josusanmartin/riemann/blob/2bb258b19a549e5a237283b739d907098e7c24b7/submissions/novarax-z4265-simple-or-double-v2/verification/attestation.json). This is a reported asymptotic bound with arbitrary small loss in both \((T,2T]\) and \((0,T]\) for sufficiently large \(T\). It does not assert all zeros have order at most two. I verified the elementary moment conversion only. The analytic input and the board’s stronger certificate are external. A triple root on the circle passes positivity. For example \((X^2+3)^3\) is pure and has \(L=0\) for its root multiset.

### 6.2 A local calculation shared with Foundation-0

[[REDACTED_SECRET:private_org_ref]](https://github.com/[REDACTED_SECRET:private_org_ref]) at `214f420999fe` isolates rank, Gaussian filtrations, local lattices and global height assumptions for an adelic model. See `DEFINITION.md` lines 114–141, 171–185, 227 and `lean/Definition/PlaceLattices.lean` lines 4–42. It is not a construction of an automorphic representation. A precise common local calculation can nevertheless be extracted from the projected evaluation maps in the December symmetric-power paper, pp. 3–4.

Evaluate \(u+vX\) at distinct integers \(x,y\) over \(\mathbb Z_p\). The matrix \(\left(\begin{smallmatrix}1&x\\1&y\end{smallmatrix}\right)\) reduces by integral row and column operations to \(\operatorname{diag}(1,y-x)\). Its image modulo \(p^n\) misses exactly \(p^{\min(n,v_p(y-x))}\) in index. The length is \(\min(n,v_p(y-x))\), precisely the scalar truncated loss of the lattice model in this specialization. For \(x=1,y=13\), the lengths at 2 are \(1,2,2,\ldots\) and at 3 they are \(1,1,\ldots\). With \(y=2\) both vanish. At saturation the weighted sum over primes is \(\log12\), from the ordinary product formula. Two equal rows give unbounded length \(n\). This explicitly distinguishes collision, finite congruence and separation.

Pairwise additivity already fails after truncation. For three evaluation points \(0,p,2p\) with odd \(p\) and columns \(1,X,X^2\), the Smith exponents are \(0,1,2\) by the minors and determinant. At depth one the true loss is 2 and the three pairwise truncated valuations total 3. At depth two both totals are 3. This is a testable reason to keep higher minors. Local integer indices alone provide neither a global height inequality with the required constant nor signed trace cancellation.

[Foundation-0/math0](https://github.com/Foundation-0/math0) at `bb2f250e2ebd` has finite-field work in `studies/stepanov` and examples of cross-multiplied rational certificates in `packages/series-parallel-resistance-lean`. The transferable interface here is lists of integers, bounded enumeration, recurrence equalities, positive denominators, congruences and sign witnesses. The proof that these lists model actual cohomology or a global analytic explicit formula lies outside that interface. No Lean files were built or added in this investigation.

One can see the lost constraint without computing a Smith form. In the monic basis \(1,X,X(X-p)\), take successive differences of the three evaluations, retaining the first value, the first difference and the second difference. The outputs on coefficients \((a,b,c)\) are \((a,pb,2p^2c)\). Both changes have determinant one. At depth one the third pairwise equality follows from the first two. At depth two the second difference carries the extra unit of loss. As a separate enumeration check, for \(p=3\) the image sizes modulo 3 and 9 are 3 and 27 out of 27 and 729, giving indices 9 and 27. This explains exactly which operation fails here. Truncating each factor of a Vandermonde determinant before summing its valuation need not compute the length of the truncated cokernel.

## 7. Four-Layer SOP-27 Recursive "Why?" Peel & Future-Back Inversion

At each layer T1 checks for a prototype or tooling artifact, T2 changes the basis or metric, T3 reverses the inference via a dual, quotient or inverse construction, and T4 records the strongest claim that survives. The next question removes an assumption retained by the preceding answer.

### Layer 1. Why did every genus-two example look simple?

**T1.** Both point counters agree, but the sample fixes the ground field and the equation shape. The independent square control has rank 2, so the checker can report a collision. **T2.** In the \(Y\) coordinate a repeated root or an endpoint explains rank loss independently of Gram minors. **T3.** Keep the curves and square Frobenius. The map identifies opposite roots. The 162 full ranks become 30, 12 and 120 models of ranks 2, 3 and 4 respectively. **T4.** Rank measures distinct support by interpolation. Purity survives squaring, simplicity can fail. The original full-rank observation ends at those 162 models over the original field. What if we discard the assumption of simple roots altogether?

### Layer 2. Why can positivity still decide purity, and how many tests does it need?

**T1.** The 56 leading-block errors survive exact integer arithmetic. **T2.** The independent quadratic inequalities agree with all principal minors across the 697 quartics. The Schur pivot \(-63\) minimizes the form with last coordinate fixed at 1. The easier witness \(X^3-4\) already gives \(-36\). **T3.** Work backwards from one off-circle pair. Prescribe opposite values there and zero on the rest of the distinct support. Interpolation realizes a negative direction regardless of multiplicity. **T4.** In §5.1 the negative index is exactly the number of nonfixed pairs under \(J\). The family \(P_c\) in that section certifies a second, sharp limitation. For any fixed cutoff choose \(m\) larger. Identical initial moments then permit opposite purity verdicts. This is a loss of information for unbounded degree. At known quartic degree two moments suffice for reconstruction even though the leading three-dimensional sign test fails. Which other compressions lose information?

### Layer 3. Why do one moment and pairwise congruences each have a ceiling?

**Multiplicity.** **T1.** The 914 histograms only check small totals. **T2.** Weight by occurrences, so each double contributes two units to \(L\). **T3.** Match the pointwise dual bound with support on 1 and 3. The integer witness has \((N,M_2,L)=(7500,9906,6297)\). **T4.** The nonnegative slack identity proves the bound for every histogram. The witness rules out any universal improvement over \(2099/2500\) from \(M_2/N\le1651/1250\) alone. An additional analytic constraint could exclude that witness.

**Local length.** **T1.** Direct image enumeration in §6.2 checks the first two depths. **T2.** Unimodular differences expose the diagonal independently of the polynomial basis. **T3.** Quotient by the image and compare with summing the three separate pair losses. **T4.** For every odd prime the true length is \(\min(n,1)+\min(n,2)\), whereas the pair sum is \(3\min(n,1)\). Agreement at saturation cannot justify pairwise addition at depth one. In each example a proposed stronger inference fails on a concrete input. Can retaining all the local data close the global argument?

### Layer 4. Why does the global question remain?

**T1.** Increasing the grid or the precision leaves the two quantifiers in §2.3 untouched. **T2.** Passing from Euler factors to signed prime powers and then to the translated window preserves the need for cancellation. An absolute-value estimate under local Ramanujan still allows exponential growth on the scale in §4.4. **T3.** Invert the proposed proof. A right-hand zero would produce a pole of the transformed window because its multiplier is nonzero there. In the positivity formulation a Hilbert space constructed by quotienting out null vectors already presupposes the sign in question. **T4.** The certified implication is the window bound under the stated analytic hypotheses implying zero exclusion. Failure to derive its premise is an open step. The polynomial controls supply no automorphic counterexample or impossibility theorem.

**Future-back inversion.** Start with a successful proof and ask what it would have to deliver before the last implication. For R it must supply a cuspidal partner for each prescribed irreducible piece and justify the completed match, including bad and infinite places. For G a sufficient deliverable is positivity for every test in §4.3 for every target family. Alternatively, along §4.4 one needs a fixed width for each entire target and a bound valid for all large translations for every positive exponent, with poles treated separately when present. On the finite side this reasoning suggests working backwards from a negative direction, an extremal histogram or a missing congruence, then checking which summary would hide it.

**MUST STOP** before inferring automorphy from local polynomials, uniform cancellation from finite positivity, or a global height inequality from local indices. No further iteration of these finite checks supplies any of those premises. The exact obstructions constrain specific summaries. They leave the Millennium problem and both of Baez’s general assertions open.

## 8. Ranked Concrete Exact-ℤ/ℚ & Pure-Init Lean 4 Next Strikes

These are proposed targets for `Foundation-0/math0`, ranked by how directly they test a failed inference. Use `import Init`, small explicit integer or natural-number data, and positive denominators cleared before comparison. Check the public theorems with `#print axioms`. Keep the analytic interpretation outside the checker.

1. **Certify the missing cubic direction.** Reconstruct the quartic Gram entries from \((q,a,b)\) by the trace recurrence. Prove the sign transfer for a supplied positive three-pivot elimination by clearing the pivots in a sum of squares. For \((3,2,0)\) require leading determinants \(4,44,1344,-84672\), the identity \(1344(-63)=-84672\), and direct evaluation \(-36\). Reject a checker that accepts the leading block alone, rejects the singular square \((3,0,6)\), or fails the diagonal control \((3,0,0)\). Replay all 697 rows against the separate quadratic predicate as a regression test.
2. **Prove the sharp single-moment bound on arbitrary lists.** Induct on a list of positive multiplicities, accumulating \(N,L,M_2\) and the explicit slack of §6.1 in `Nat`. Prove \(2L+M_2=3N+\mathrm{slack}\) and characterize zero slack. Check \(1250M_2\le1651N\Rightarrow2500L\ge2099N\) and the equality witness in compressed counts. Fail if a singleton list containing 2 has slack other than 2, if a 4 has slack other than 4, or if the proposed stronger bound excludes the equality witness.
3. **Certify the three-point evaluation quotient.** First verify the forward and inverse difference maps over `Int`. Enumerate their images modulo 3 and 9 for \((0,3,6)\) and compare with the diagonal map. Require indices 9 and 27. A pairwise implementation predicts 27 at both depths and must fail the first case. As a separated control, \((0,1,2)\) must have index 1 at both depths. Generalize using the explicit diagonal identity with the odd-prime hypothesis visible.

### Reproduction record

Python 3.14.8 ran `astra_pmp1_exact.py` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` in modes `-I -B`, `-I -O -B` and `-I -B -W error`. R4 passed 3/3 with exit status 0 and byte-identical stdout. Source SHA-256 `ec35cf4fee56c459cdc8d79a493f5048626c776e1c98082bdbc7d7ec1b0a5460`. Stdout SHA-256 `a2e2e23dd904c6014532a1a054d75774ac3f3db52c14c7a70f0cfb1e24da3009` includes the final LF. The row digest below covers the serialized model records.

```text
models=162/243 count_pairs=648 held_out=324 ranks= [(4, 162)]
rows_sha256=990cd08d2e5198ab71e1ad6aa87f609b2e765ce08fbe962f71dd41dc4317380d
squared_ranks= [(2, 30), (3, 12), (4, 120)]
rank 4 example ((0, 1, 0, 0, 0, 1), (4, 14, 28, 110), 0, 2, 147456)
grid=697 pure= 63 leading3_psd= 119 false_accepts= 56
defect=(2,0) det=-84672 v=(-4,0,0,1) value= -36
histograms= 914 tight= 56 sharp_fraction= 2099/2500
PASS
```

The Schur pivot was checked separately from the leading minors using the script’s `gram` and `minor` functions. The local image enumeration and integer equality witness were independent arithmetic checks. The unbounded-degree moment obstruction is a proof in §5.1. None of these additional conclusions is a printed R4 assertion.
