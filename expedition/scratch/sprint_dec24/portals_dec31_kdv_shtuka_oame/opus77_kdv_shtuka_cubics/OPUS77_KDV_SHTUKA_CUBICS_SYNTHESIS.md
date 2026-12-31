# LPI-449 + LPI-450 | Integral modifications, cubic descent and the 27 weights

**OPUS77 · 31 December 2026 · Technical synthesis and reproducible finite audit**

## Decisions

1. **Keep the integral comparison maps.** The useful common construction is a bundle or lattice, transport on a specified open, and a measured failure of integral transport. A divisible flow kills fixed integral determinant orders under a valuation hypothesis. It leaves room for determinant-zero modifications. The numerical Frobenius test, jet dilation and generic Galois lattice are three different specifications. No global realization or derivation of RH, abc or Langlands follows here.
2. **The Yoneda rank criterion is an equivalence.** Its unboundedness direction still needs an independent lower bound growing without limit. The receipts support substantial smaller claims with standard axioms.
3. **The cubic claim includes one affine equation, for arbitrary finite arity.** Its most demanding step is a pair of new covers with simultaneous control by one scalar. The descent proof is prose. General rational Diophantine undecidability would reach systems of quadratics and single quartics. The usual reduction stops there.
4. **The proposed exact Laver cutoff is unestablished.** There is a serious proof-theoretic route to an eventual estimate. The offset 5 needs quantitative information beyond computability. The inverse uses first rows, whose periods begin \(1,1,2,4\).
5. **The 27-line dictionary reaches the actual cubic tensor.** Direct expansion over split octonions gives exactly the 45 zero-weight triples. A 16-equation parity certificate detects the obstruction to lifting the simple reflections as a common signed action. This matters when using a surface's line group in an Albert model.

### Scope and evidence

**N0** denotes classical results or standard arguments, with no novelty claim. **Text** denotes a result asserted or proved in a named manuscript, subject to its actual hypotheses. **Reported Lean** means a source or receipt reports kernel checking. No Lean builds were replayed here. **Exact** denotes the specified finite computations or direct arguments below. **Bridge** denotes a comparison with explicit choices, without a priority claim. **Open** marks an unmet implication in this analysis. A finite check of a lemma does not certify the theorem that uses it.

Local sources are relative to [the harvest](../t0_raw/). **G** is [Goss, pp. 36–37](../t0_raw/ams_200301_what_is_shtuka.txt), **C** is [Chojecki, 32 pp.](../t0_raw/ulam_arithmetic_shtukas.txt), **U** is [Ulam.ai, 60 pp.](../t0_raw/ulam_shtukas_over_spec_z.txt), **A** is [Astra, 64 pp.](../t0_raw/elliotglazer_cubic_surfaces.txt) with [TeX](../t0_raw/elliotglazer_repos/astra_cubic_cubic-surfaces.tex). I searched the full texts and examined the cited sections. Mathematical decorations, especially overbars on finite fields, can disappear in text extraction. For the project comparisons I used the [earlier transcription of the GLn exposition](../../portals_dec29_gln_pnp/shtuka_legs_door/PI_UPLOADED_SHTUKA_EXPOSITION_TRANSCRIPT.md) and [LPI-448 manuscript, §§2 and 6](../../pure_math_physics/lpi448_langlands_shtuka_x_hg/MANUSCRIPT.md). The transcription is separate evidence.

## 1 · What actually travels from KdV to arithmetic

### 1.1 Why a curve appears in an operator algebra

**N0.** Work formally at an ordinary base point in \(x\), with \(D=\partial_x\), \(Da=aD+a'\). In a standard rank-one version take an integral projective curve \(X\), a smooth puncture \(P\), a parameter \(z=k^{-1}\), and a rank-one torsion-free spectral sheaf \(\mathcal L\) locally free and framed there. Use the convention \(H^0(\mathcal L(-P))=H^1(\mathcal L(-P))=0\). Equivalently one can start with the acyclic shifted sheaf. In the smooth nonspecial divisor presentation \(\mathcal L=\mathcal O(D_0)\) with \(\deg D_0=g\) and the normalized section nonzero at \(P\). The sheaf supplies the allowed poles. The Baker–Akhiezer function is a normalized eigenfunction, not itself the sheaf.

The formal expansion of sections away from \(P\) gives a Laurent subspace \(W\) with an action of \(B=\Gamma(X-P,\mathcal O_X)\). The vanishing condition permits the normalized wave function
\[
 \psi=e^{xk+\sum_{m\ge2}t_m k^m}(1+\xi_1 k^{-1}+\cdots).
\]
For \(f\in B\) of pole order \(r\), cancel successive nonnegative powers in \(f\psi\) using \(D^r\psi,\ldots,\psi\). The normalized remainder vanishes by the same uniqueness. Thus \(L_f\psi=f\psi\), \(\operatorname{ord}L_f=r\). Leading powers make the operator unique. Applying this twice gives \(L_fL_g=L_{fg}\). Conversely the affine spectrum of the commuting algebra, the order valuation at infinity and the common eigenmodule recover the spectral data in the normalized rank-one correspondence. Formal coordinates, trivializations, gauge and equivalence conventions matter. The rank is controlled by the gcd of positive orders in the regular elliptic setting. An arbitrary commutative subalgebra need not give a smooth curve or a line bundle. See G's Mumford reference and [Burban–Zheglov, §1](https://arxiv.org/abs/1602.08694) for the general spectral-sheaf framework.

**Why motion is a separate question.** The KP operators \(B_m=(L^m)_+\) for a monic order-one pseudodifferential \(L\) obey \(\partial_m L=[B_m,L]\) and \([\partial_m-B_m,\partial_n-B_n]=0\). The two-reduction makes \(L^2=D^2+u\) differential, with the third flow giving KdV up to conventions. In finite-gap solutions the curve and puncture can stay fixed while the line-bundle class translates on the Jacobian. A zero of the tau function can produce a moving pole of \(2\partial_x^2\log\tau\). KP has two spatial variables and a time in its usual PDE presentation, KdV one spatial variable and a time. Monodromy around deleted loci needs an analytic domain and connection. Formal flatness by itself specifies no nontrivial loop holonomy. G gives the historical analogy, not a singularity transport theorem.

### 1.2 Why Frobenius produces a modification

**N0, G pp. 36–37.** For \(A=\mathbb F_q[T]\), a field \(L\) containing \(\mathbb F_q\), use the Ore ring \(L\{\tau\}\), \(\tau c=c^q\tau\). Its elements act as additive polynomials under composition. The two Ore relations are respectively \((\sigma,\delta)=(1,\partial_x)\) and \((\mathrm{Frob}_q,0)\). A rank-\(d\) Drinfeld module has \(\psi_T=\iota(T)+a_1\tau+\cdots+a_d\tau^d\), \(a_d\ne0\). Put
\[
 M=L\{\tau\},\qquad (l\otimes a)m=l\,m\psi_a .
\]
This is **right composition**, not substitution into a commutative polynomial. Division by the leading term gives the \(L[T]\)-basis \(1,\tau,\ldots,\tau^{d-1}\), with independence by distinct degree residues modulo \(d\). Left \(\tau\) commutes with the right action, twists \(L\), and increases the order filtration by one. Homogenizing the filtration and its shift gives
\[
 \mathcal M\xrightarrow{\lambda}\widetilde{\mathcal M}
 \xleftarrow{\tau_{\rm lin}}(1_X\times \mathrm{Frob}_S)^*\mathcal M.
\]
The inclusion has defect at infinity. On the affine chart the second cokernel is the constant-term quotient where \(T\) acts by \(\iota(T)\). Inverting the first arrow away from the legs gives the rational modification. Replace the polynomial ring by functions regular away from a chosen point of a smooth curve over \(\mathbb F_q\) for the general setting. The Frobenius here acts on the parameter factor. This construction is not an equivalence of all KP solutions with all shtukas.

### 1.3 Why a fixed divisor fails, exactly

**Text + direct proof, C §§2–3.** Let the multiplicative monoid \(M\) admit every positive integral root, act dominantly on an integral \(X\), and preserve the **valuation** of a prime divisor \(D\) with DVR at its generic point. Use a local basis and let \(b_t=\det\Phi_t\) for rational transport \(\rho_t^*E\to E\). Then
\[
 b_{st}=b_s\rho_s^*b_t,\qquad n(st)=n(s)+n(t),\quad n(t)=\operatorname{ord}_D b_t .
\]
Basis changes contribute valuation zero. Since \(n(t)\in m\mathbb Z\) for every \(m\), it vanishes. This proves Prop. 2.7 at determinant level. A rank-one nonzero order requires changing some hypothesis. Setwise invariance with ramification is insufficient for this proof. A discrete cyclic flow and a real-valued valuation also evade the divisibility argument.

**Exact counterexample to the stronger slogan.** On \(\operatorname{Spec}\mathbb R[x]\) take the trivial action, \(D=(x)\), and \(\Phi_t=1+(\log t)x^{-1}E_{12}\). The square-zero term gives the cocycle. For \(t>1\) its smallest valuation of an entry is \(-1\) and its determinant is one, giving relative exponents \((-1,1)\). Thus higher-rank modifications can survive at a fixed leg. Even continuity in \(t\) does not remove this example.

For an effective Cartier divisor \(Z\) whose indicated pullbacks are Cartier, take nerve vertices \(v_j=\rho_{t_1\cdots t_j}\), \(v_0=1_X\). Put
\[
 \Delta_n=\sum_{j=0}^n v_j^*Z,\quad U_n=X_n\setminus|\Delta_n|,\quad
 \mathcal S_M(X,Z)=\operatorname{Perf}(X)
 \times_{\operatorname{Perf}(U_0)}\operatorname{Tot}\operatorname{Perf}(U_\bullet).
\]
Every vertex of a permitted simplex must avoid \(Z\), proving maximality of this simplicial open. Multiplicities belong to the divisor even when the open forgets them. For bundles the cocycle holds on the three-vertex open. A height bound is \(I_t^h E\subseteq\Phi_t(\rho_t^*E)\subseteq I_t^{-h}E\) where \(I_t=I_{Z+\rho_t^*Z}\). With collisions one must count multiplicity. For \(x\mapsto tx\), \(\Phi_t=(x-1)/(tx-1)\) telescopes exactly and has a pole at \(1/t\) for \(t>1\). The divisor is a coboundary. A filtered equivariant Rees lattice \(\sum F^aV\,I_Z^{-a}\) gives determinant divisor \((\sum a\,\mathrm{rk}\,\mathrm{gr}^a)(Z-\rho_t^*Z)\) by an adapted basis (C 2.9). Movement alone does not manufacture a Tate class.

The clock is \(X_k=\operatorname{Spec}k[\mathbb R_{\ge0}][Y]\) with formal monomials \(Q^\lambda\). The flow fixes \(Y\) and sends \(Q^\lambda\mapsto Q^{t\lambda}\). On \(Y=Q^a\) pullback sends \(a\mapsto ta\). Over \(\mathbb F_p\) time \(p\) is exactly \(\mathrm{id}_{\mathbb A^1}\times\mathrm{Frob}_S\), not absolute Frobenius on \(Y\). For phases \(a_i\) the monic product on a simplex uses roots \(Q^{a_it_1\cdots t_j}\). The discriminant is the product of squared pairwise differences. Inverting cross-resultants gives Chinese-remainder factorization. Collision retains jets, e.g. two coincident roots give the algebra of dual numbers after specializing to a field. The connection with KP is transport off varying supports plus a composition law. A semigroup action supplies neither a spectral curve nor differential zero curvature.

### 1.4 What is integral, and what is numerical

**C §§4–8, Text.** The coefficient ring \(A=\bigcup_{0<r<1}\{\sum_{x\in\mathbb R}a_x T^x:\ a_x\in\mathbb Z,\ \sum |a_x|r^x<\infty\}\) has lower-finite support. Its commuting \(\psi_t(T^x)=T^{tx}\) satisfy \(\psi_p f\equiv f^p\bmod p\). Cyclically rotate the \(p\) factors in each coefficient to prove this. C 4.3 identifies \(A/p\) with a perfect convergent series field \(k_p\) and \(\widehat A_p=W(k_p)\). A free \(A\)-module with isomorphisms \(F_p:\psi_p^*E[1/p]\to E[1/p]\) satisfies \(F_p\psi_p^*F_q=F_q\psi_q^*F_p\) after inverting \(pq\). The completed pair of lattices gives \(\mu_p\). In rank one the class is \((\epsilon_p p^{m_p})_p\), with signs and integral exponents (5.9). A Tate shift adds a constant exponent at every prime. A finite weighted degree cannot sum this diagonal without separating it first. In 5.12 a full compatible flow over one \(A[1/N]\) forces \(\mu_p=0\) off \(N\), determinant order zero on \(N\), and triviality in rank one. **Primewise lifts do not imply a global flow.**

A concrete loss in passing to completions is \(2+T\), a unit in every \(\widehat A_p\) but not in \(A\) or \(A\otimes\mathbb Q\). Its leading coefficient obstructs inversion in \(A\), and its formal inverse has unbounded powers of two in the denominators. This gives a failed unit test without an appeal to analogy.

**U §§2–5, 9–13, 15–18, Text.** U identifies `v746865` with an arithmetic object and adds `w347031` in Def. 5.3. This is U's inference about the anonymized source. The arithmetic object has mass-one real dimension on distinguished subspaces of powers of a rational space \(W\), with matrix operations and relative dimension. Weighted paths of partitions index filtrations. Intersection dimensions give bivariate Gaussian tails, with covariance specified by an entropy-quantile pairing for comparable chains. Disjoint supports encode independence and filtration addition. Density, replication, pure specializations, real-scaled prime lattices, an entropy/product inequality and reductions with controlled image defects are essential. They are more data than an ordinary filtered bundle. In the scalar specialization of (A5) the cost becomes \(\sum_\ell v_\ell(q)\log\ell=\log|q|\) for a nonzero integer \(q\).

Three operations must be distinguished.

* **Dilation** in (O4) takes \((tF)^\mu=F^{\mu/t}\), corresponding to \(d\mapsto d^t\) on ultrametrics. In U 17.1, Witt variables have weights \(\omega_l p^{m+1-n}\). Frobenius multiplies monomial weights by \(p\), with surjectivity at rescaled thresholds after perfection.
* **Frobenius invariance** is \(\dim B_*\mathrm{red}_p S=\dim (B^{(p)})_*\mathrm{red}_p S\) for all test matrices over \(\overline{\mathbb F}_p\). Testing just \(\mathbb F_p\) is vacuous. For honest spaces over a perfect field choose \(\ker B=S\) on the reduced side. Then \(\ker B^{(p)}=\varphi S\), forcing \(S=\varphi S\), and echelon uniqueness gives a basis over \(\mathbb F_p\). Conversely a fixed basis gives equality. The verifier detects exactly three of five lines over \(\mathbb F_4\). A real-rank object need not realize each distinguished subspace as such a kernel. U §17 explicitly lacks an axiom identifying the two operations.
* **Local scaling** \(\pi^s,\sigma_s\) rescales valuations at one prime. In U 12.3, assuming extension data, at an unramified prime \(\iota(\sigma a)=\iota(a)^p\) gives \(\dim B_*R_\iota(\sigma S)=\dim(B^{(1/p)})_*R_\iota(S)\). This exchange compares dimensions, not an isomorphism of transported lattices.

U 9.1 gives an instructive small model. In multidegree \(d_h>0\), weight \(\sum i_h/d_h\) in the translated monomial basis gives a sum of discrete uniforms under normalized dimension. For distinct centers in each coordinate the adapted products \(\prod(X_h-\alpha_h)^{i_h}(X_h-\beta_h)^{d_h-i_h}\) give opposite weights. Already on degree-one polynomials three distinct vanishing lines in a two-space cannot be simultaneously coordinate lines. Two-flag arguments cannot silently become multileg splittings.

**Where the large claims enter.** U 5.6 quotes existence and replacement of reductions. U 10.3–10.4 quote a Witt-digit length calculus and selection of a prime controlling the desired rules. U 11.4 uses additional lifts of rules and a specialization to triples for abc. U 12.7 requires exact specialization, extra degree properties, extensions to Galois fields and the quantitative assertion \(P(L,\delta)\) for \(0<\delta<1/2\) to reach the Dedekind zero-free half-plane. U 13.4 adds logarithmic data and correlation estimates for Artin holomorphy. These steps are attributed to the formal source, with explicit omissions by the expositors. They are neither consequences proved here of a rank identity nor a Langlands proof. U §10 mentions an ultrafilter construction `w157387` but does not locate its role. U §18 asks about uniqueness and indicates freedom in reductions.

### 1.5 The two GLn definitions and the uniqueness quantifiers

**Separate transcript, §§1–2.** For `ShtukaCondition`, \(D=(k^n)^\vee\) in characteristic zero and \(T(\mu)\) is a finite decreasing jet flag, left locally constant and trivial outside a compact interval. For nearby \(t>1\) in a fixed dense multiplicative subgroup, \(T(\mu/t)=T(\mu)\) off \(\bigcup(a_i,ta_i]\). On each strip the position is \(\lambda_i\), computed from the second differences of the intersection dimensions as in §3 below. For the flag with first step \(k\alpha\) on \((b,a]\) and zero elsewhere, the nonzero changes are \(+1,-1\) respectively. The strip endpoints follow from pullback. C's action nerve deletes endpoint **divisors**, while this condition measures crossings over **intervals**.

For `ShtukaOf`, fix \(\rho:G_K\to\mathrm{GL}_{\mathbb Q_\ell}(V)\), \(A=\mathbb Z_\ell[\rho(G_K)]\), the heighted system \(W\), parameter \(\theta\) and trace \(\tau\). The family \(Z\) gives flags on the \(A/\ell^n A\) levels. For each ultrafilter system with \(U_i\to\infty\) and scales \(s_i>0\), put \(Y_i=Z(s_i)\). The low-height clause allows representatives depending on the truncation and multiplier, with
\[
 \mathrm{ht}(Y_i)\le s_i\sqrt{U_i}/m_i,\qquad \log m_i=o_{\mathcal U}(U_i).
\]
Shortness bounds \(\rho(F)\) at exponent \(\theta a\) for primes of logarithmic size at most \(a\), outside negligible exceptional places. **Clause 6** requires that any competing family satisfying these two tests be generically equivalent to \(Y\). Given an object satisfying the whole definition this is a uniqueness principle in that quotient. Merely writing down the two inequalities proves neither existence nor uniqueness. The other requirements include scale invariance, local lattice status, bounded inverse conjugation transports by \(\rho(F_i^{j_i})\) comparing \(Z(p_i^{j_i}s_i)\) and \(Z(s_i)\) even for unrestricted \(j_i\), multiplication with additive exponents, a unit and trace duality. The transcript does not identify this definition with U 5.3 or construct a functor to C 2.3.

## 2 · A testable integral spectral proposal

[Scholze, *Gestalten*, Lecture IX pp. 85–86 and XIII](https://people.mpim-bonn.mpg.de/scholze/Gestalten.pdf) motivates a rescaling action and a universal cohomology landing in absolute shtukas. The normed-ring interpretation around Thm. 9.12 and the rescaling in Remark 9.13 are positive evidence. The desired global recipient remains a proposal. C §1.4 and §10 explicitly withhold the atlas, the full monoid conjecture and a comparison of the clock to a global space.

**Bridge.** Here is a precise candidate in stages. It states what would have to be constructed.

1. For a base \(S\), seek an integral ringed flow object \(X_S\) with a sheaf of stable symmetric monoidal categories of perfect objects and an incidence divisor \(Z\). Locally at \(p\) request compatibility with a mapping torus of the shape \((S\times\operatorname{Spa}\mathbb Z_p\times\mathbb R_{>0})/(\varphi_p,p^{-1})^\mathbb Z\) where Frobenius data exist, and an archimedean filtered or normed realization. This notation prescribes local models, not a construction for arbitrary \(S\).
2. Use the limit \(\mathcal S_M(X_S,Z)\) above wherever the action nerve and restrictions exist. Its universal property is exact. A functor from a test category to this limit is a functor to integral perfect objects and a coherent cone of functors on all the \(U_n\), with the two degree-zero restrictions identified. Morphisms respect these identifications and all coherences. In bundles \(f\Phi_t=\Phi'_t\rho_t^*f\). Tensor and duality are taken componentwise. Actual Čech descent follows when perfect objects descend on the ambient space and each open (C 2.6).
3. Choose compatible restriction functors to categories on the overlaps of the local models. Their homotopy limit parametrizes local objects **plus** comparison isomorphisms and higher compatibilities. Require the global-to-limit functor to be an equivalence for the chosen cover. A list of completions, or the base rings \(\mathbb Q\) and \(\mathbb F_p\) alone, supplies no such gluing.
4. Add an integral heart with torsion-free generator for the chosen subcategory, saturated subobjects of its powers, additive residual lengths and prime-independent rank, as suggested by U 16.4. Require a tensor-compatible assignment from ultrametric probability data to filtered objects, scaling by \(d\mapsto d^t\), and an archimedean degree giving (A5). Verify replacement of reductions and the numerical Frobenius test by actual comparison maps. An ordinary category of finite-dimensional spaces cannot supply all Gaussian tail dimensions.
5. To call this a universal arithmetic cohomology one would still need a source and a universal mapping property, e.g. a specified category of geometric generators with relations for descent, homotopy invariance, excision and a chosen invertible Tate object. A symmetric monoidal functor out of its stable localization must amount to compatible assignments on generators sending the specified covers, cofibres and Tate object to the required data. Such a formal localization alone cannot produce an assignment to the proposed target. The arithmetic inequalities, Galois comparisons and analytic estimates have to survive the realization.

**A real descent test.** For a dualizable commutative algebra \(B\) in the presentable \(D(\mathbb Z)\)-linear stable tensor setting of C §7 with colimit-compatible tensor and compact unit, put \(\alpha:\mathrm{fib}(1\to B)\to1\). Descendability means \(1\) lies in the thick tensor ideal of \(B\), equivalently \(\alpha^{\otimes m}=0\) for some \(m\) (Mathew, C 7.3). Rational vanishing at exponent \(m\) gives \(N\alpha^{\otimes m}=0\) by compactness. Residual vanishing at exponent \(n_\ell\) makes \(\alpha^{\otimes n_\ell}\) divisible by \(\ell\). Tensoring \(v_\ell(N)\) times removes this prime from the annihilator. At the common exponent
\[
 m+\max_{\ell\mid N}v_\ell(N)n_\ell
\]
the remaining annihilators have gcd one. This is C 7.9–10. Traces can give \(N\) already for \(m=1\). Under C 8.1 and the rational nonzero condition, Tate weights restrict exceptional primes to divisors of \(p^{|a-b|}-1\) for distinct weights. In C 8.7 take \(p=2,D=2\), \(\Gamma=\mathbb Z[1/2][x]/(3x)\). The derived quotient by \(x\) splits off the unit rationally, but modulo three inverting \(x\) kills the quotient and leaves the base nonzero. This obstructs descent. Separate local maps giving different algebras cannot be substituted into this proof.

**Sharp failures.** There is no unital \(\mathbb C\)-algebra structure on \(\mathbb Z\), and any derivation from \(\mathbb Z\) over its prime ring vanishes. The identity on \(\mathbb Z\) lifts each residue-field Frobenius but gives no differentiated variable. A fixed discrete order obstructs Tate twists. Ordinary archimedean absolute values raised to powers \(t>1\) even fail the usual triangle inequality at \(1+1\), so the analytic category matters. A generic class loses information on negligible sets. For example, two lattice sequences differing at one index agree along a nonprincipal ultrafilter but can differ by an arbitrary length there. This illustrates information loss, without purporting to satisfy all GLn axioms. Strict descent requires a specified object with transition maps on every overlap. The spectral analogy alone supplies none of the missing comparisons.

## 3 · What the local probes recover

### 3.1 The boundary measures the saturation defect

**N0 + Bridge.** Over a DVR \(R\) with parameter \(\pi\), write \(C_T=\mathrm{coker}(T)\) for a square injection and
\[
 I_T(r)=\ell(C_T/\pi^r C_T)=\sum_i\min(e_i,r).
\]
In U 15.4(b), take \(T:u\,\mathrm{sp}(S)\hookrightarrow\mathrm{sp}(uS)\) on the two full lattices of the image space. Its cokernel \(Q\) is precisely the saturation defect. The mod-\(\pi\) defect equals \(\dim Q/\pi Q=I_T(1)\le\ell Q\). Using reduction of these same lattices modulo \(\pi^r\) gives the full profile. For signed coweights in C first multiply the comparison by a known common power clearing negative exponents, then undo that shift after recovery.

For \(E=\left(\begin{smallmatrix}T&D\\0&V\end{smallmatrix}\right)\), projection gives \(0\to C_T\to C_E\to C_V\to0\). Reduction has boundary
\[
 C_V[\pi^r]\longrightarrow C_T/\pi^r C_T,\quad
 [q]\longmapsto[-Du],\quad Vu=\pi^r q.
\]
Lift \((0,q)\), multiply by \(\pi^r\), and subtract the column \((Du,Vu)\). Exactness gives image length \(I_T(r)+I_V(r)-I_E(r)\). With \(V=\pi^r1,D=t1\) and identified modules, the image is \(t(C_T/\pi^r C_T)\), so the length is
\[
 \boxed{I_T(r)-I_T(\min(r,v(t)))}
\]
with \(v(0)=\infty\). Here \(t\) is a closing scalar, unrelated to real time. First differences of unit losses count \(e_i\ge r\), with zero exponents recovered from rank. A nonunit conceals the lower layers. For \(T=V=\pi\), closing by zero versus one changes Smith type \((1,1)\to(0,2)\) with the same determinant. The verifier counts images and boundaries in 150 finite scalar cases. The closing class is extra structure.

### 3.2 Exact ambiguity of a pair of flags

On a split pair let \(d_{ij}=\dim(P^i\cap Q^j)\) and \(m_{ij}=d_{ij}-d_{i+1,j}-d_{i,j+1}+d_{i+1,j+1}\). Lifting bases of successive intersection quotients gives a simultaneous basis by descending induction. Explicitly, \(\operatorname{pos}(P,Q)=\biguplus_{i,j}\{j-i\}^{[m_{ij}]}\). Write \(f=\sum m_{ij}x^iy^j\). Margins, position, weight and slopes are substitutions at \((z,1),(1,z),(z^{-1},z),(z,z),(z^{-1},z^s)\). In width \(d\) a chosen integral diagonal comparison with exponents \(d+sj-i\), tensored with a fixed nonempty calibration of exponents \(a_k\), has type polynomial
\[
 z^d f(z^{-1},z^s)\sum_k z^{a_k}.
\]
All unit losses and rank recover this polynomial. Cancellation in the Laurent domain **exactly** recovers that projection. This is a model with a chosen basis and integral lift.

**N0** for the unrestricted grid kernel and its sharp support widths is [Hajdu–Tijdeman, 2001, Thm. 1 and Remark 1](https://doi.org/10.1515/crll.2001.037). **Project refinement, exact here.** For symmetric tables and finite \(S\subset\{2,3,\ldots\}\), define the ambiguity ideal in the symmetric polynomial ring
\[
 I_S=B_S\,\mathbb Z[x,y]^{\mathfrak S_2},\qquad
 B_S=(1-x)(1-y)(1-xy)(y-x)^2\prod_{s\in S}(1-x^sy)(1-xy^s).
\]
Each substitution forces its primitive binomial factor, by evaluation in a Laurent domain. Symmetry adds the transpose slopes. Dividing a symmetric polynomial vanishing on the diagonal by \(y-x\) gives an antisymmetric quotient, zero on the diagonal over \(\mathbb Z\), hence a second copy. Distinct prime factors multiply. Conversely all displayed multiples vanish in each reading. Degrees add separately. The first width is \(w=4+\sum(s+1)\), one larger than the unrestricted width with both slope orientations. In width \(d\ge w\) the multiplier has separate degrees \(\le d-w\). At threshold the positive and negative parts of \(B_S\) realize the smallest common rank \(\|B_S\|_1/2\). Direct rational elimination gives nullities \(0,1\) at \(w-1,w\) and ranks of the colliding tables \(8,12\) for \(S=\varnothing,\{2\}\), respectively.

This ambiguity concerns prescribed one-dimensional readings of arbitrary symmetric tables. Full joint intersections or a specified jointly Gaussian law are stronger. Indeed in the Gaussian case the two variances and the variance of the difference fix covariance. No contradiction with U (O2)–(O3) follows.

## 4 · YonedaAI audit

The [manifest](../t0_raw/yoneda_qgct_sub/papers.json) describes Matthew Long's 202-page *Quantum Geometric Complexity of Shared Circuits*, revision `3b15fac5`. [Results](../t0_raw/yoneda_qgct_sub/lean_Results.txt), [Table](../t0_raw/yoneda_qgct_sub/lean_Table.txt) and [Readout](../t0_raw/yoneda_qgct_sub/lean_Readout.txt) are rendered Lean excerpts. The verifier matches all four local receipt bytes to the manifest SHA-256 values and checks source identifiers, counts, status and axiom lists. Hash agreement is internal consistency only.

| Record | Reported coverage |
|---|---|
| [Library](../t0_raw/yoneda_qgct_sub/verification_receipt.json) | 5,295 modules excluding root, 5,296 with root. Source `55e9cdc4…` |
| [Transfer](../t0_raw/yoneda_qgct_sub/verification_transfer-receipt.json) | Same source, 24 named comparisons including SAT transfer, finite rank, circuit and Walsh results |
| [Volume](../t0_raw/yoneda_qgct_sub/verification_volume-receipt.json) | 5 comparisons, including `superlinear_sat` and unit error results, separate source `dbdcb712…` and OpenAI revision `3344da59…` |
| [Extension](../t0_raw/yoneda_qgct_sub/verification_extension-receipt.json) | 8 comparisons at `9f0ce613…`, corresponding to Results lines 19–119 |

**Reported Lean.** All say accepted, Lean 4.38.0-rc2, successful default/paranoid, con-leche and con-ron kernels, with `Classical.choice`, `Quot.sound`, `propext` as recorded or permitted axioms. The three challenge records also report comparator success. No custom separation axiom is indicated. A theorem with a premise and an equivalence are different from a declaration assuming the desired conclusion as an axiom. The harvest lacks the full imports, challenges and replay artifacts.

* **Table 26–101.** Column \(j\) is \(\mathbf1_{c_j\le i}\) for the smallest catalog size \(c_j\) fitting all strings of length at most \(j\). Factor through the distinct cutoffs seen within the rectangle for the rank upper bound. Taking one column per such cutoff and its threshold row gives a triangular minor with unit diagonal over any field. Thus rank is the number of distinct visible cutoffs. If cutoffs stay bounded, a finite pool contains a program correct on arbitrarily long prefixes and hence on every input. Conversely a correct program bounds the cutoffs. The imported uniform SAT reduction supplies the final equivalence. **Missing step** is to prove arbitrarily high rank for this SAT table independently.
* **Results 19–81.** For \(m=0,1\) the cutoff is \(6434027381\), for \(m=2,3\) it is \(2143535781198407307336898788443777419426918266741\). Programs with \(i+1<2^{397}\) fail by length 5, those with \(i+1<2^{493}\) by 118. For \(n\ge2^{493}\) the six columns through length five have rank four, and square rank is eventually at least five. The source-length bound \(\lfloor|\mathrm{word}(i)|/2\rfloor+50\) requires zero tapes or a missing work-tape feature. These are encoding-dependent and do not exhaust arbitrary machines.
* **Readout 37–342, 357–873 and Results 82–119.** Positive effects and trace-one states lead to second-moment bounds with an anchored constant row. For nonempty finite parity family \(F\) and \(0\le b<1\), the minimum total block dimension is attained and exceeds \(b^2|F|\). For four equiprobable two-bit inputs and parity queries, the optimal classical one-bit success is \(13/16\), the dimension-two quantum value \((5+\sqrt3)/8\). The latter uses a Bloch construction and a matching upper bound. The script independently maximizes the classical objective at extreme encoders and decoders, justified by separate affinity. No quantum simulation or general complexity separation is inferred.
* The [site text](../t0_raw/yoneda_qgct_index.txt) reports exponentially many unit-clause mistakes at size \(\le cL(\log_2 L)^a\) for some fixed \(a,c>0\) and large \(L\), fan-in at most two. This is an asymptotic lower bound. The volume receipt gives theorem names, not the entire statement in the harvested excerpts. Even the stated bound leaves polynomial sizes such as \(L^2\) untouched. Rank five can also plateau. Neither fact supplies the unbounded rank needed above.

## 5 · What Astra's cubic proof would establish

### 5.1 Provenance and dependency boundary

The [owner snapshot](../t0_raw/elliotglazer_author_graph.json) lists 17 public repositories under one account. It is a repository list, with no coauthorship or theorem dependency edges. The [Astra main index](../t0_raw/elliotglazer_repos/astra_main_README.md) reports 27 projects and 39 tags within one of those repositories. The [cubic release](../t0_raw/elliotglazer_repos/astra_cubic_README.md) is v1.0.0, December 2026, attributed to GPT-6.3 Astra. It reports Protocol A internal review by twenty AI readers over drafts and no human peer review or formalization of the new argument. [Prime gaps](../t0_raw/elliotglazer_repos/prime-gaps_README.md) labels the 158 proposal internally reviewed. [Ternary Goldbach](../t0_raw/elliotglazer_repos/ternary-goldbach_README.md) reports a Lean theorem on three primes using three standard axioms. Neither is an input to A.

The [22–26 December research snapshot](../t0_raw/elliotglazer_repos/cubic-rational-solubility_README.md) explicitly leaves cases open. It studies \(F(x)=tz^3\), the Fano surface of lines on a cubic threefold and an Albanese torsor of dimension five, aiming for a degree-20 cycle. Reciprocal twists that give small rank on at least one factor do not yield one twist for every factor. The later paper builds two curves instead. The older open ledger neither verifies nor refutes this new construction.

**A, Theorems I–III, pp. 1–3.** The paper claims, over \(\mathbb Q\), the existence part of Brauer–Manin sufficiency on every smooth projective cubic surface, an algorithm deciding this condition, the Hasse principle for smooth projective cubic hypersurfaces of dimension at least three, and decision plus witness production for a single rational polynomial of total degree at most three in any finite number of variables. It does not claim weak approximation on all surfaces or affine **integer** decidability.

**Two nonclassical cited inputs.** A presents the argument as unconditional. In this audit its conclusions depend on the validity and correct application of these inputs **and** the new prose deductions.

* [A reference 6, `rational_point_descent`](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/blob/5b26ae8ffab11d861201bf3a769a588c140436e5/AllCharacteristics/ComparatorChallenge/Solution.lean#L10-L18), revision `5b26ae8f`, used for descent from a finite extension of degree prime to three on a smooth cubic surface. See also [Alexeev–Schreieder](https://arxiv.org/abs/2609.15930v3). Do not replace it by the elementary degree-two residual-line argument.
* [A reference 17, `SAV.AbVar.finite_tateShafarevich`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Comparator.lean#L106-L117), revision `25d68c07`. [Sutherland's verification page](https://math.mit.edu/~drew/openai-bsd/) reports all eight checks passing for this target. A Appendix F compares localization of global cocycles with local triviality on the completed varieties. The needed input includes the 3-primary groups of higher-dimensional abelian varieties over number fields, beyond elliptic curves over \(\mathbb Q\). No uniform order estimate is needed.

### 5.2 Work backwards from the desired point

**Step 1 — a finite negative test.** Write \(H=-K_X\), \(\Lambda=\operatorname{Pic}\bar X\), \(\mathbb T=\operatorname{Hom}(\Lambda,\mathbb G_m)\). A §1 and Appendix A use a type-identity torsor \(\mathcal T\to X\), locally soluble everywhere, normalized by evaluation \(\mathcal T(H^2)=0\) in \(H^1(\mathbb Q,\mathbb T)\). Here \(H^2\) is a degree-three line section. Brauer–Manin necessity is reciprocity. Classical Colliot-Thélène–Sansuc descent relates Brauer–Manin compatibility to an everywhere locally soluble universal torsor in this setting. Normalization is additional work. The norm along the finite flat incidence gives a line-independent value \(\alpha\). A.1 argues \(2\alpha=0\) via a generic splitting and tangent evaluation. Twisting by \(-\alpha\) changes the value to \(\alpha-3\alpha=0\) and local tangent residual points lift. One cannot assume arbitrary 3-divisibility in a torus cohomology group.

For Prop. 1.3 compute the lines, their splitting field \(M\), action \(G\) and cocharacter lattice \(N\). Enlarge \(S\) until every intermediate field has trivial \(S\)-class group. The valuations away from \(S\) split equivariantly using generators in decomposition fields, yielding a unit summand \(N\otimes\mathcal O_{M,S}^\times\) and induced summands in (2). Compute the descent obstruction in degree two and candidate twists in degree one of finite-group cohomology. Good reduction, properness, finite-field points, Lang and lifting force zero components outside \(S\) for locally soluble twists. The finite remaining tests use real and local field decision methods and the line norm. Section 12 only does this and searches for primitive quadruples on positive instances. The remaining proof must justify why that search terminates.

**Step 2 — obtain labels without spending a factor of three.** Prop. 2.1 seeks an \(S_3\) cubic point of a line section lifting to \(\mathcal T\), with splitting field disjoint from \(M\), prescribed split local behavior and reductions avoiding a finite bad set. At prescribed places take two lifting points and their residual third. At new split primes prescribe transposition and three-cycle. The two-row graph-of-a-line approximation avoids the finite set outside \(S\). Local triviality and vanishing corestriction are promoted to a global lift via torus duality and equality of decomposition-subgroup tests on \(\Sha^2(\Lambda)\). For discriminant class \(\Delta\), \(K=\mathbb Q(\sqrt{-3\Delta})\), \(k=K(\mu_3)\) let the labels be cube roots of \(d_0\). The cubic point labels a degeneration. It is **not** a degree-prime-to-three base extension in the conclusion.

**Step 3 — preserve a pointed cover across two smoothings.** In §§3–7 three tangents followed by nine binary secant levels give homogeneous vector lifts. The pairing of the scaling cocharacter with \(D\) is \(114\cdot4^9(D\cdot H)\) in (6), from \(2(1+7+49)\) and doubling both inputs with hyperplane multiplier two. Dominance, generic fibre and simultaneous evaluation arguments allow matching the map and prescribed pullback-torsor identification on the nine-dimensional total space. This extra identification changes the cohomology of matching. A 4.3 proves \(H^1(J_{\rm split},M')=H^1(J_{\rm vec},M')=0\) for finite constant abelian 3-groups **before** deleting further base-point conditions. A §5 resolves boundary tests and argues unramifiedness to use this vanishing.

The first split equation is \(y^3=d_0g^3\). After smoothing, the second family adds tails of fixed attachment degree to handle unforeseen local failures. On the final compactified parameter space of maps take the maximal geometric abelian cover of exponent dividing \(3^b\), pointed by equal-sheet maps. The specialized class must descend along the tail projection to the old chart. The injection (17), pointed arithmetic and inertia-compatible comparison (18) and substitution \(u=z^M v\) in (19) are designed to use final properness twice. A ramified root change in this proof can have degree divisible by three. What must descend is an étale sheet **downstairs**. A 7.3 selects a high degree prime to three by Hilbert irreducibility with local conditions on every branch, full \(S_d\) over \(k\), the arithmetic lift and one prescribed branch collision. The input \(b\) is chosen before specialization via (22)–(23).

**Step 4 — make a second curve with independent arithmetic.** Sections 8–9 pass to a large symmetric sum of the map compactification, impose zero Albanese sum and remove residual 3-primary abelian monodromy by a finite cover. In (24) a comparison on the universal cover of the Albanese uses high codimension of singular loci, cutting to smooth surfaces and purity. Prop. 8.3 targets \(H^1_{\rm geom}(-,\mathbb F_3)=0\) on the specified lifted distinct-tuple locus and its smooth proper models. Choose \(N\equiv1\bmod3\), a rational free-orbit point and a fixed component controlling parity. Equivariant cuts, blowup and quotient produce a surface \(\Sigma\), exceptional curves \(E_i\), \(3L=\sum E_i\) and \(H^1(\bar\Sigma,\mathbb F_3)=0\). Cut a curve \(D\) through the marked \(p\) in \(|mH_0-L|\), with one intersection \(Q_i\) on each \(E_i\). The cubic cover \(Y\to D\) parametrizes tuples of maps out of \(C\).

With \(U=J(D)[3]\), Prop. 9.3 uses a Lefschetz pencil to get \(\operatorname{Sp}(U)\). Lemma 9.4 asserts the only ternary relation among the classes \([Q_i-p]\) modulo thirds is the constant one over the geometric **function field**. Its argument uses pencil restriction, symmetry and \((E_i-E_j)^2=-6\), incompatible with divisibility by nine. This would be false as a divisibility test over an algebraic closure of the function field. Kummer theory and a simultaneous Hilbert specialization are then meant to give (29), for \(3q_i=[Q_i-p]\) with fixed sum,
\[
 \mathcal G=\operatorname{Hom}(\mathbb F_3^s/\mathbb F_3\mathbf1,U)
 \rtimes(S_d\times S_s\times\operatorname{Sp}(U)),\qquad \dim U\ge4.
\]
Over \(K\) one also needs the multiplier-minus coset. Separate surjections onto the factors would not suffice.

**Step 5 — one twist, three Selmer groups.** Write \(\lambda=\rho-\rho^{-1}\) for the deck difference, \(\lambda^2=-3\) on moving parts and \(c\lambda c=-\lambda\) for \(c\) in \(\operatorname{Gal}(k/K)\). For \(\pi:Y\to D\) set \(B=\ker\pi_*\), \(A'=J(Y)/\pi^*J(D)=B^\vee\). The natural maps \(\psi:B\to A'\), \(\varphi:A'\to B\) compose to \(\lambda\). With \(M_j=\ker(\sum:\mathbb F_3^j\to\mathbb F_3)/\mathbb F_3\mathbf1\), \(3\mid j\), the kernels are
\[
 V=J(C)[\lambda]=M_d,\quad T=\ker\varphi=M_s,\quad\ker\psi=U.
\]
Branch differences mark \(\eta_C,\eta_Y\) of plus sign. On the second cover subtracting \(\pi^*q_1\) corrects the norm, giving the torsor of degree-one classes of norm \(p\).

In (33), \(0\to U\to B[\lambda]\to T\to0\) and its partner in the other order give Frobenius connecting maps \(T^F\to U_F,\ U^F\to T_F\) for upper Frobenius. The first contracts invariant differences against translations of thirds. **This is a second exact use of a boundary:** lifting an invariant and applying \(F-1\) measures failure to lift invariantly, now in coinvariants. It is analogous to §3, with a different functor and no automatic scalar \(t\).

For lower inert Frobenius use \(F^2\) upstairs. Lemma 10.2 and Prop. 10.3 compare old unramified and ramified local images. Inertia reverses signs. With signed connecting ranks \(e_\pm\), the transverse ranks for \(U\) are \(d_*-e_\pm\) and the changes of global plus-minus dimensions are
\[
 \Delta_C=v_--v_+,\qquad \Delta_T=t_--t_++e_+-e_- .
\]
The selected collision and a disjoint quadratic extension give odd initial difference for \(C\), with tail contribution \(-1\). Lemma 11.1 needs the first cohomologies in (38) to be exactly the marks or zero, independent localization of all remaining current classes and compatibility with ray conditions. A ray generator of \(\mathfrak q^m\), \(3\nmid m\), can change one prime and be a local cube at old primes. Chebotarev is used on the joint field each time.

Lemma 11.2 uses third-division translations to reduce \(S_U\) one sign at a time without disturbing \(S_C,S_T\). Then avoid local \(U\)-invariants. The inert choices allow changes \(+2,0,-2\) and \(+1,-1\) independently, targeting difference one on both. At split primes transverse changes remove a plus/minus pair on the selected module. The target (39) is
\[
 S_C=\langle\eta_C\rangle,\qquad S_T=\langle\eta_Y\rangle,\qquad S_U=0
\]
for the **same** product \(u\in K^\times\), with local points and local norm still available.

**Step 6 — what finiteness buys.** Lemma 11.4 has a short direct check. If a nonzero finite 3-group with perfect alternating pairing had kernel dimension \(\le1\) under skew-adjoint \(l\), \(l^2=-3\), it would be cyclic over \(\mathbb Z_3[\sqrt{-3}]\). Square order forces even length \(h\). Lift a generator of one involution sign by averaging. Then \(l^{h-1}x\ne0\) has opposite sign, pairs trivially with \(x\) by isometry and with \(lH\) by skew-adjointness, contradicting perfection. Without finiteness and nondegeneracy this inference fails.

Prop. 11.5 applies this to \(J(C)\) and, using \(S_U=0\) and duality, to the pairing \(\langle x,\psi y\rangle_{\rm CT}\) on \(\Sha(B)[3^\infty]\). The \(\psi\)-map is injective there and the two finite dual groups have equal order. The remaining kernel bounds force vanishing. The norm torsor is killed by three via \(\pi^*p\). Local points and reciprocity for the Brauer group turn rational Picard classes into actual degree-one divisors. These need not be effective.

**Step 7 — evaluation.** Rotation acts by inverse precomposition on the parameter, so the simultaneous twist descends a degree-\(N\) finite étale incidence over \(C^u\times(Y^u)^\circ\) with a map to \(X\) (9.6). Move the second divisor off finitely many bad points. Exterior product, pullback and pushforward yield a cycle of degree \(N\) over \(k\), hence \(N[k:\mathbb Q]\) after trace. A signed sum of multiples of three cannot have this degree. A point of support therefore has degree prime to three, and the cited descent gives a rational point. No individual curve was required to have a rational point globally.

### 5.3 How the projective result reaches an affine input

* **Appendices B–C.** For \(W(E_6)\) and its determinant-one half \(W^+\), B.1 proves \(H^1(G,\Lambda)=0\) and detection of \(H^2(G,\Lambda)\) on cyclic subgroups. Simple roots extend to a basis of the Picard lattice, so independent root pairings are integrally attainable. For \(g_i=s_1s_i\), a rational coboundary has coefficients \((v,\alpha_1),(v,\alpha_i)\) on \(\alpha_1,s_1\alpha_i\). For the cyclic test in \(\mathbb Q/\mathbb Z\) the products \(s_js_i\) force agreement of the first coefficients. Torus duality and Theorem I give the large-group Hasse principle. C.1 seeks one everywhere locally soluble smooth surface section of full line group via uniform large-residue-field estimates, approximation at the remaining places, Picard–Lefschetz monodromy and Hilbert irreducibility. A rational point in the ambient hypersurface follows.
* **D.1–D.3.** Factor, handle lower degree by linear algebra and quadratic forms, homogenize and mark the excluded linear form \(L\). For conjugate linear factors use their common kernel. Remove the radical of the cubic polarization only after testing \(L\) on it. In the geometrically integral nonconical case with at least four remaining variables D.2 uses unirationality and density to escape infinity. Plane cubics require a separate argument. For smooth ones compute \(I_r=\operatorname{im}(\mathrm{Sel}_{3^r}\to\mathrm{Sel}_3)\). Modulo the rational Kummer image the residual group is \(3^{r-1}\Sha(E)[3^r]\), eventually zero under finiteness. Dovetail point search with a certificate excluding the class from \(I_r\). With an origin at infinity test torsion and rank zero separately to avoid the excluded finite set. Singular plane cases use their rational singularity and parametrization.
* **D.4–D.9.** The singular classification isolates the nine-node threefold case after the three- and six-point cases. The transitive nine-node case uses a \(3\times3\) grid of planes. Match valuations by signed integral row/column matrices, reduce equivariant \(S\)-unit representatives modulo cubes, and obtain a finite list \(Z_s:\ell(s\,\pi(z))=0\) in \(\mathbb P^8\), where \(\pi\) lists three row and three column products. Transitivity forces full support for a rational point. The six permutation matrices give singular triples up to exchange. Over degree at most two use a rational singularity or the Colliot-Thélène–Salberger theorem, then quadratic descent. The test is \(\exists s\,\forall v\), not \(\forall v\,\exists s\). Higher-dimensional singular cases use controlled slicing and lifting the nine planes, including the exceptional six-variable form. Compactness gives finite prime-power obstructions in the Hasse cases. D.1's residual small-line-group surface reduction explicitly uses (E) and (W).

**N0 boundary.** Descent on rational varieties, torsor evaluations, local duality, Hilbert irreducibility, Chebotarev, Lang–Weil, the Cassels–Tate formalism, and [Colliot-Thélène–Salberger on singular cubics](https://doi.org/10.1112/plms/s3-58.3.519) are antecedents. Swinnerton-Dyer's common-parameter difficulty on diagonal surfaces is explicit in A's introduction. Colliot-Thélène–Sansuc–Swinnerton-Dyer on Châtelet surfaces is also invoked in the **separate** integer-definition project. Skorobogatov's descent methods and Harpaz–Wittenberg fibration work are useful context. A does not cite either as a theorem solving the simultaneous specialization. I found no new circle-method estimate or general simultaneous-prime-values theorem doing the main work. The claimed advance is the geometric construction, its arithmetic specialization, and signed descent together.

### 5.4 Adversarial checks in priority order

| Target | What would invalidate the use |
|---|---|
| **A 4.3–7.3, (14)–(20)** | An overlooked boundary divisor, a ramified sheet after descending the root change, or an unresolved constant twist invalidates the arithmetic lift. Check the codimension estimates before deleting base points, the extension of relative derivations in 6.2, inertia at both axes of \(u=z^Mv\), and the simultaneous arithmetic pointing. Keep the attachment degree and abelian level fixed while repairing local failures. |
| **A 8.2–9.5, (24)–(29)** | Verify purity at each singular cut and the passage to unordered tuples in characteristic-three cohomology. Averaging over \(S_N\) is unavailable when \(3\mid N!\). Recompute the pencil's vertical divisors, branch relations and linear disjointness, including the multiplier-minus coset. A missing translation can disable 11.2. |
| **A 10.2–11.3, (33)–(39)** | Verify local intersections as subspaces, not just dimensions. Check \(F\) versus \(F^2\), the anti-equivariant quotient, the collision tail and the absence of a common order-three ray quotient after adjoining current cocycles. Recheck the norm at every newly ramified prime. |
| **A 1.3, A.1, 11.5, F, D** | Match both external theorem statements and localization conventions. Check effectivity of the finite test, global normalization, the two polarizations, the plane-cubic exclusion certificate, and the quantifiers on the finite auxiliary list. A claim about smooth surfaces alone leaves these obligations. |

**Exact partial checks.** On \(M_j\), fix the last coordinate zero modulo constants and solve the augmentation equation for the penultimate one. Compute both nullities of \(F\mp1\) over \(\mathbb F_3\). For \(d=6,12,\ldots,30\) the types \((2,d-2),(1,d-1),(1,1,1,d-3)\) give \((0,2),(0,0),(2,0)\). For \(s=9,15,\ldots,33\) the types \((1,s-1),(1,1,s-2)\) give \((0,1),(1,0)\). This verifies the uncorrected table in 11.3 on samples. Type \((3,3)\) gives \((2,0)\), a warning against extending the fixed-label formula indiscriminately. In D.6 the matrix rule passes all 940 ordered margin pairs through common total six satisfying the two-zero condition, all row/column permutations and exchange. For one positive row put the column sums there, and dually for one positive column. Otherwise at positive total there is one zero row and one zero column. Put the other margins on that cross and minus the total at its center. This proves the rule for every total as well. No failure of these tested steps was found. The proof as a whole remains unaudited at the level of the obligations above.

## 6 · Rational solubility, degree and the Laver claim

### 6.1 What undecidability transfers to

The [Diophantine README, version 23](../t0_raw/elliotglazer_repos/diophantine-z-q_README.md) asserts a 138-variable quartic, one input and 137 witnesses, obtained by squaring and adding 116 quadratic residuals. It reports 2,252 nonzero monomials, maximum coefficient bit length 413, and \(C=193^{10}\). It names split-contact height, simultaneous-point arithmetic and Châtelet inputs. It separately reports a Lean existential polynomial theorem with at most 292,890,231,498 variables and vastly larger degree, relying in part on the OpenAI math library. The frozen stronger target is listed as unproved. The challenge placeholders and the claimed solution file play different roles. The README explicitly excludes the 138-variable quartic from the Lean certification. The actual polynomial, arithmetic proofs and build exports are absent here.

**Exact implication.** Assume a fixed existential polynomial definition \(x\in\mathbb Z\iff\exists w\in\mathbb Q^m\,P(x,w)=0\) for \(x\in\mathbb Q\). Given \(g\in\mathbb Z[X_1,\ldots,X_n]\), conjoin \(g(x)=0\) with \(P(x_i,w_i)=0\) for all \(i\). This is equivalent to integer solubility of \(g\). By the Davis–Putnam–Robinson–Matiyasevich theorem, a rational decision method for all such systems is impossible under that assumption.

Even without the assumption, any finite rational polynomial system can be computed by a straight-line circuit. Give each gate a variable and impose \(z-x-y=0,\ z-xy=0,\ z-c=0\) as appropriate, then zero the outputs. Induction shows a solution extends uniquely to the gate values for a fixed input. After clearing denominators all residuals \(R_i\) have degree at most two. For example \(x^5+y=0\) becomes \(u=x^2,v=u^2,w=vx,w+y=0\). Over \(\mathbb Q\), \(\sum R_i^2=0\) enforces every gate. This is one polynomial of degree at most **four**. Exact degree four can be forced by adding a fresh \(z^4\).

There is no analogous argument with \(\sum y_iR_i\). Free multipliers can all be zero. Even the inconsistent pair \(x=0,x^2-1=0\) gives a cubic \(ux+v(x^2-1)=0\) with \((x,u,v)=(0,1,0)\). This also defeats a nonzero-multiplier requirement. A nonzero odd homogeneous form changes sign, preventing the same positivity proof. That observation alone does not exclude every possible reduction over \(\mathbb Q\). Under both the general undecidability premise and A III there can be **no effective yes/no preserving reduction** to one affine cubic, by composition of algorithms. This explains the compatibility of the two announced results without presuming either manuscript correct.

### 6.2 Homogeneous versus affine and the height issue

For a homogeneous form ask for a **nonzero** vector, equivalently a projective point, equivalently a primitive integer vector after clearing denominators and dividing by the gcd. Run the affine procedure on the \(n\) charts \(x_i=1\) to reduce this question. In the other direction \(p(x)=0\) is \(F(a,b)=b^3p(a/b)=0\) with \(b\ne0\) for a cubic input. The extra condition is essential. The affine cubic \(x^3-2\), with any number of dummy variables, has no rational root by the rational root theorem, yet its homogenization has points with \(x=b=0\) in the dummy directions. Even a huge variable count does not fix this. In A Appendix E, \(8(x^3+y^3+z^3)=1\) has a rational solution \((1/2,0,0)\) and no integral one by parity.

**N0.** Davenport obtained 16 variables for arbitrary homogeneous cubic forms over \(\mathbb Q\). [Heath-Brown, Thm. 1](https://ora.ox.ac.uk/objects/uuid%3A3f95ec95-3e87-4a7e-8f61-1705d494199c/files/m456215f8a1725bd427d34b4556d28a9a#page=1) gives 14, with no nonsingularity hypothesis. Hooley's nonsingular results are a different regime. Fourteen is a sufficient classical threshold. It does not assert that every case below it is open or that every such form needs a Brauer–Manin computation. For \(n\le13\), the cited 14-variable theorem alone gives no blanket algorithm. The range includes plane cubics, smooth surfaces at \(n=4\), singular forms and higher-dimensional varieties. A I plus the large-variable theorem alone would leave cases. A II, D's additional reductions and the cited finiteness address these in the claimed procedure.

**Exact equivalence for the full affine class.** Normalize integer coefficients, combine terms and write \(S=\sum|c_i|\). There are at most \(S\) nonzero terms and at most \(3S\) active variables. Delete unused variables, renumber, and fill them back by zero. Treat the zero polynomial and constants directly. For every \(S\) the remaining normalized inputs of mass at most \(S\) form an effectively finite list. With a decider, retain just the positive instances, enumerate primitive \((a_1,\ldots,a_n,b)\), \(b>0\), by sup norm until each has a witness, and take the maximum including 1. This produces a total computable \(H(S)\). Separate reduced numerator and denominator heights are at most the common height. For strict inequalities use \(H(S)+1\). Conversely a total computable bound on separate coordinates gives a finite search with \(1\le b_i<f(S)\), \(|a_i|<f(S)\), tested exactly by clearing denominators. Therefore
\[
 \text{single affine cubic decidability}\ \Longleftrightarrow\
 \text{some total computable coefficient-mass witness bound}.
\]
Thus **if that single-cubic problem were undecidable**, no total computable bound, including a total Laver cutoff, could work. General rational undecidability by itself does not supply the premise. For homogeneous inputs keep a nonzero dummy coordinate if one is available, or use affine charts. For a restricted decidable class such as smooth surfaces, filter by the decidable smoothness test before maximizing. For arbitrary homogeneous forms in the classical guaranteed range, enumerate points on the finitely many relevant forms using the same unused-variable observation. A positive existence theorem can give termination without a useful rate.

### 6.3 Which period is inverted?

**N0.** The classical \(A_k\) has representatives \(1,\ldots,N\), \(N=2^k\), with \(N\) representing zero, \(x*1=x+1\bmod N\), and \(x*(y*z)=(x*y)*(x*z)\). Consequently \(x*(y+1)=(x*y)*(x*1)\) for consecutive columns. The last row is the identity by induction. Descending rows work because for \(x<N\) each value exceeds \(x\) as a representative. Use the least positive row period, equivalently the first column index returning \(N\). The projection to half size is a homomorphism and first-row periods stay equal or double. These finite facts do not require large cardinals. See [Dehornoy, Thm. 1.1](https://arxiv.org/abs/1401.3302) and [Dougherty–Jech](https://www.sciencedirect.com/science/article/pii/S0001870897916558).

**Exact.** Rows in order, with one digit per entry for these small sizes.

| Table | Rows | Periods of all rows |
|---|---|---|
| \(A_0\) | `1` | 1 |
| \(A_1\) | `22`, `12` | 1, 2 |
| \(A_2\) | `2424`, `3434`, `4444`, `1234` | 2, 2, 1, 4 |
| \(A_3\) | `24682468`, `34783478`, `48484848`, `56785678`, `68686868`, `78787878`, `88888888`, `12345678` | 4, 4, 2, 4, 2, 2, 1, 8 |

The sizes and **maximum** periods are \(1,2,4,8\). Put \(p_k=\mathrm{period}_{A_k}(1)\) and \(q(n)=\min\{k\ge0:p_k\ge2^n\}\), with \(q(0)=0\). Crossing is equality by the doubling property. The computed \(p_0,\ldots,p_9\) are \(1,1,2,4,4,8,8,8,8,16\). Thus \(q(0),\ldots,q(4)=0,2,3,5,9\). Inverting raw thresholds instead of powers of two would change the statement. The verifier checks all left-distributive triples through \(A_3\), the full tables' projections and row repetitions through \(A_9\).

**Domain and foundations.** Unbounded search on finite tables is partial recursive and halts exactly when the target occurs. The domain is an initial segment, and totality is equivalent to unbounded first-row periods. The classical [Laver argument, Adv. Math. 110 (1995)](https://arxiv.org/abs/math/9204204) under \(I_3\), a nontrivial elementary embedding \(V_\lambda\to V_\lambda\) for a limit \(\lambda\), uses the left-distributive application algebra of embeddings and finite quotients along the critical sequence. Freeness of the generated inverse-limit algebra precludes bounded periods. Indeed bounded periods dividing \(2^m\) would imply \(1*2^m=1*2^{m+1}\) throughout the system, contradicting left cancellation in the free algebra with distinct right operands. Construction of any one finite table is a much weaker statement.

**Important update to the premise.** “Only under \(I_3\), open in ZFC” needs qualification. The [December discussion and corrections](https://mathoverflow.net/questions/518290/does-any-classical-laver-table-have-first-row-period-32) and [Rogerhu12's reflection project](https://github.com/Rogerhu12/laver-reflection) report a Lean derivation over PA of
\[
 \mathrm{LT}\ \longleftrightarrow\ \mathrm{RFN}^{\rm arith}_{\Sigma^0_1}(T_H),
 \qquad T_H=\mathrm{ZFC}+\{\text{an }n\text{-huge exists}:n=1,2,\ldots\},
\]
using separate numeral instances. LT means unbounded periods. **Reported Lean, not replayed here.** If the reported formalization and arithmetization are correct, LT implies \(\mathrm{Con}(\mathrm{ZFC})\) by applying reflection to a contradiction. By Gödel II consistent ZFC then cannot prove uniform totality. This is a relative unprovability conclusion, not a proof that LT is false or a two-sided independence theorem from consistency alone. \(I_3\) remains a sufficient classical hypothesis. The fixed assertion that some table reaches 32 is existential with a finite witness, hence if true it has a proof by finite computation even in PA, however long. The [q5 project](https://github.com/apgoucher/q5_bounds) gives conditional witness estimates while explicitly leaving this existence question open in its argument.

### 6.4 Is \(q(5+S)\) justified?

The [public post reproduced on the account mirror](https://teapawt.net/ElliotGlazer) gives the proposed practical solver in a conversational exchange. A search of the harvested TeX, PDF text and both cubic READMEs finds **no Laver reference**. A III and the end of Appendix D (TeX lines 2279–2290) give a computable bound by a finite maximum over coefficient heights and arities. The older README states a target equivalence and leaves the problem open. Neither text supplies a nonelementary height estimate involving \(q\).

For clarity let \(h(S)\) be the maximum **least separate-coordinate** height over soluble inputs of mass at most \(S\), including 1 as a floor. With total \(q\) the claim is exactly \(h(S)<q(5+S)\) for all \(S\), by monotonicity. A found point always proves solubility. An empty box proves nothing until the inequality is proved. If a crossing is missing even generating the cutoff can fail. No appeal to “grows faster than every computable function” works. A total computable \(q\) is exceeded pointwise by the total computable \(S\mapsto q(5+S)+1\). This is a logical counterexample to the domination inference, not a counterexample polynomial.

**Strongest defensible conditional version.** Rogerhu12's reported `LTF.Transfer.totalProgram` gives eventual domination under LT for programs with totality proved in the specified theories, including \(T_H\). If the maximum-height algorithm is encoded there with such a proof, one obtains a \(k_0\) such that for \(k\ge k_0\) and input \(S\le k\) its output is below \(q(k)-1\). Take \(k=S+5\). This covers all sufficiently large masses, and even gives **some** uniform shift by taking \(k=S+\max(5,k_0)\). It does not identify \(k_0\le5\). A second route to handle a bounded initial segment would encode the run producing a maximum over that segment as one bounded-matrix existential arithmetic statement with a witness dominating its output. The q5 result would suffice if a proof within its stated symbol budget in its precise theory were supplied. Neither that proof, a bound on the exceptional segment, nor the required program formalization is in the cubic harvest. Thus the exact shift is a plausible proof-theoretic conjecture or humorous extrapolation, **neither certified nor refuted** by this analysis. No practical solver is delivered by that formula.

## 7 · From the 27 geometric lines to the Albert norm

### 7.1 Picard operators and the minuscule orbit

**N0 with exact reproduction.** Work over an algebraic closure in characteristic zero, mark a blowdown of six mutually skew lines, and write the intersection lattice as \(\mathbb Zh\oplus\bigoplus_{i=1}^6\mathbb Ze_i\) with diagonal form \((1,-1,\ldots,-1)\). The anticanonical class is \(H=3h-\sum e_i\). By the classical blowup description, the exceptional divisors, conics through five points and lines through pairs give the 27 classes. In verifier order they are
\[
 E_i=e_i,\qquad Q_i=2h-\sum_{j\ne i}e_j,\qquad
 L_{ij}=h-e_i-e_j\quad(i<j\text{ lexicographic}).
\]
All have square \(-1\) and degree one against \(H\). For distinct lines intersection one means meeting and zero means skew. For example \(E_i\) meets exactly the five \(Q_j\) with \(j\ne i\) and the five \(L_{ij}\) containing its index. Pairwise meeting triples sum to \(H\), giving tritangent sections, including possible concurrent triples at Eckardt points. These are 30 triples \(\{E_i,Q_j,L_{ij}\}\) and 15 partitions of the six indices into three pairs. A six is a skew clique. A double six is an unordered pair of disjoint sixes with each line meeting five of the opposite row.

| Independent enumeration | Result |
|---|---|
| Meeting graph | strongly regular \((27,10,1,5)\), 135 edges |
| Skew graph, usual Schläfli convention | strongly regular \((27,16,10,8)\), 216 edges |
| Meeting triples | 45, each meeting edge in one |
| Skew cliques of size 6 and 7 | 72 and 0 |
| Double sixes | 36, one partner per six |

On \(H^\perp\) use the positive form \(\langle x,y\rangle=-x\cdot y\). The roots \(\alpha_0,\ldots,\alpha_5\) are the five successive \(e_i-e_{i+1}\), then \(h-e_1-e_2-e_3\). The Gram matrix is Cartan \(E_6\). The operators \(s_i(x)=x+(x\cdot\alpha_i)\alpha_i\) generate 51,840 permutations of the lines, transitive on them, with even subgroup of order 25,920. The lattice action is faithful since the lines span it. The 72 distinct ordered skew differences are the roots. Put
\[
 w_L=L-H/3,\quad
 \langle w_L,w_M\rangle=\tfrac13-L\cdot M.
\]
The verifier stores \(3w_L\). Norm squared is \(4/3\). Off-diagonal products are \(1/3\) for skew and \(-2/3\) for meeting lines. Pairings with roots are in \(\{0,1,-1\}\). Hence this is a minuscule orbit, one of the dual 27s according to sign convention. The corresponding weight polytope is Gosset's \(2_{21}\). Distances squared are 2 and 4. For a skew pair \(w_i+w_j\) exposes precisely that pair by the inner products. A meeting pair has sum \(-w_k\) shared by five pairs, so its midpoint is not the interior of a polytope edge. This explains the graph convention intrinsically. The 45 meeting triples are precisely the distinct zero-sum triples. See [the cubic-line and minuscule weight treatment](https://arxiv.org/abs/2611.19606) and [the space of cubics with a line](https://arxiv.org/abs/1803.04146).

### 7.2 Calculating the cubic independently

**Exact.** Use the split rational Albert algebra with Zorn octonions in the order \((a,u_1,u_2,u_3,v_1,v_2,v_3,b)\). Its norm is \(ab-u\cdot v\), trace \(a+b\), and the product of \((a,u,v,b)\) and \((c,w,z,d)\) is
\[
 (ac+u\cdot z,\;aw+du-v\times z,\;cv+bz+u\times w,\;bd+v\cdot w).
\]
In cyclic off-diagonal coordinates the cubic is
\[
 N(A,B,C,X,Y,Z)=ABC-A n(X)-B n(Y)-C n(Z)+\operatorname{tr}((XY)Z).
\]
Slots 0–2 are \(A,B,C\), slots 3–10, 11–18, 19–26 are \(X,Y,Z\). Multiplying the 512 basis triples yields 32 nonzero trilinear terms. The other 13 are the diagonal product and three four-term norms. All 45 coefficients are signs. Join two slots when they appear in a common monomial. An incidence-preserving bijection found by constrained backtracking sends the **ordered classes above** to the following slot numbers.

```text
E     0 19 12 13 14 18
Q    26  1  4  5  6  3
L     2  7  8  9 10 15 16 17 11 22 21 23 20 24 25
```

The verifier then checks every triple against the actual polynomial. Each cocharacter obtained by pairing a root with \(w_L\) gives a diagonal action on these slots preserving \(N\), since each monomial has total weight zero. The triple-incidence matrix has rational rank 21, leaving exactly six independent diagonal infinitesimal symmetries. The weights span dimension six. This realizes the weight description on the norm itself. Using coordinate functions instead of vectors reverses all weights.

For an infinitesimal matrix \(A_0\) the equations are the coefficients of \(dN_x(A_0x)=0\) in the 729 matrix entries. Sparse rational elimination gives rank 651. Append \(A_0v=0\), or \(v^tA_0=0\) separately for diagonal covectors. In the order of the [earlier Albert calculations, §3.5 and repair note xi](../../pure_math_physics/_work_r3clean/source_copy/VECTOR2_ALBERT_CY3_CONES.md) the results are

| Fixed vector or corresponding coordinate covector | Lie dimension | Orbit dimension |
|---|---:|---:|
| Zero, entire norm group | 78 | 0 |
| Identity \(D_1+D_2+D_3\) | 52 | 26 |
| \(D_1\) | 61 | 17 |
| \(D_1+D_2\) | 52 | 26 |

Here \(D_i\) denotes a diagonal idempotent. These are vector stabilizers, not projective line stabilizers. The identity stabilizer has type \(F_4\) classically. Equality of the two 52s does not identify their groups. The rank-two Levi guess in the prior work remains withdrawn. This is an independent split computation. The real division-octonion Albert algebra and its \(E_{6(-26)}\) norm group share the complexification, not a real split weight basis. The rational 27-line permutation module itself is reducible, with constants, and is not the irreducible algebraic-group module. A marking over the algebraic closure is not a choice of 27 rational lines.

### 7.3 Exact obstruction to turning the permutations into operators

**N0 context.** [Adams–He, Thm. 4.16](https://arxiv.org/abs/1608.00510) excludes a splitting of the maximal torus normalizer in simple type \(E_6\) in characteristic different from two. The following is a small certificate in these coordinates, with a separate signed test for A's \(W^+\). No priority claim is made.

Let \(c_t\in\{\pm1\}\) be the Albert coefficient for triple \(t\) in line order. To lift a simple permutation \(s_i\) by \(e_u\mapsto(-1)^{b_{iu}}e_{s_i u}\), impose
\[
 P(i,t):\quad \sum_{u\in t} b_{iu}=[c_t\ne c_{s_i t}]\pmod 2.
\]
Each uncorrected permutation disagrees on 12 terms. Each individual lift can preserve the cubic and square to one. For \(R(i,j,u)\), start at slot **in line order** \(u\), apply the letters \(i,j\) successively \(m_{ij}=2+\alpha_i\cdot\alpha_j\) times as a pair for \(i\ne j\), and set the sum of traversed sign bits to zero. Use two copies of \(i\) for its square. These are the Coxeter equations on basis vectors.

**Exact certificate, zero-based indices throughout.** Full coefficient and augmented ranks over \(\mathbb F_2\) are 156 and 157 in 162 variables. Among subsets of at most four simple generators, precisely \(\{1,2,3,5\}\) fails, with ranks 102 and 103. This is a \(D_4\) subdiagram. Sum these 16 equations.

```text
P(1, 0 8 13)   P(1, 1 8 17)   P(2, 2 6 13)   P(2, 3 6 14)
P(5, 0 8 13)   P(5, 1 6 12)   P(5, 1 8 17)   P(5, 3 6 14)
R(2,1,1)       R(2,1,4)       R(3,1,3)       R(5,1,0)
R(5,1,1)       R(5,2,1)       R(5,2,4)       R(5,3,3)
```

Every variable occurs evenly and the right side is odd. The script derives and rechecks the dependency. Thus no **simultaneous** signed lift exists. For the even subgroup set \(g_0=1,\ g_i=s_0s_i\) for \(1\le i\le5\). Necessarily \((g_j^{-1}g_i)^{m_{ij}}=1\). The same preservation tests and just these necessary relations have ranks 129 and 130 in 135 sign variables. This last calculation excludes a signed permutation lift for \(W^+\) in these coordinates. It does not classify general scalar or semilinear descent data for \(W^+\).

There is also a direct reason the simple-generator test matters over \(\mathbb C\). The diagonal group preserving the cubic has scalars \(a_i,b_i,c_{ij}\) on \(E_i,Q_i,L_{ij}\). The 30 triples imply \(b_i=d a_i,\ c_{ij}=1/(d a_i a_j)\), and the 15 others give \(d^3\prod a_i=1\). This is a connected six-torus \(T\). Fix individual signed involutive lifts \(n_i\). Any monomial involutive lift differs by \(t_i\in T\) with \(s_i(t_i)=t_i^{-1}\). Then \(t_i^2\in(1-s_i)T\), where the latter means the image of \(t\mapsto t/s_i(t)\). Being a complex torus this image admits square roots internally, so \(t_i\) is a sign times an element of that image. The map \(T\to\prod_i(1-s_i)T\) is surjective for a subset of simple roots. On Lie algebras its components are the independent simple-root linear forms times their coroot directions, by the weight realization above. One diagonal conjugation can therefore remove those connected factors simultaneously. A common complex monomial lift of these simple generators would give a signed one, contradicting the certificate. This reasoning uses involutive reflection generators and does not extend automatically to the even-generator calculation.

**Why this matters for A.** A §§1, B and C need the genuine action on \(\Lambda\) and the configurations. They do not need a section of an Albert normalizer. Using bare line permutations to transport an invariant signed cubic would create a new obstruction extraneous to the paper. Conversely, losing signs by retaining only monomial support is an exact instance of the same mathematical issue as forgetting an extension class in §3.

## 8 · Reproduction and next work

Run in this directory with the adjacent harvest in place.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_kdv_shtuka_cubics.py
```

The [verifier](verify_kdv_shtuka_cubics.py) requires Python 3.10 or later and uses integers, exact fractions, and finite-field elimination, with explicit failing checks. Its only data dependency is the adjacent Yoneda manifest and four receipts. The graph, weights and determinant are generated independently of the papers' numerical tables. The run should end in `PASS`. It does not compute \(q(5)\), implement general cubic decision, construct absolute cohomology or replay any Lean kernel.

**Highest-value next investigation.** Audit A (17)–(19) and 7.3 on the actual two-parameter completed local rings. Record the inertia representations on the specialized coefficient group and on the pointed torsor separately. Test that the chosen lift descends to an étale sheet before any base extension divisible by three. A failure here would remove the input to the Albanese construction even if every later signed rank calculation were correct. For the Albert program, keep the diagonal kernel of the signed lifts and compute its extension class on the actual line-group image of a chosen surface before seeking any arithmetic realization. The \(D_4\) certificate provides a negative control.

