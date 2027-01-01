# Continuity Model — BSD recovery checkpoint
**Research owner:** Roy D. Herbert (ORCID 0009-0001-2132-2194)  
**Date:** 31 December 2026  
**Standing:** proved mathematical candidate results on explicitly stated parents; not a proof of strong BSD; not native Lean-certified; no canonical promotion.

## Authority and non-duplication
- Root: covariant current continuity ∇_μ J^μ=0, with ARP.
- Atlas chapter 3, 03-logarithmic-lattice.tex, Library libfile_d21bd46dc1e481919a03a7817f292060, version 24: 3.42, 3.86–3.87, 3.140, 3.171, 3.181, 3.190–3.193. In particular the prior integer support is independently declared.
- FORMAL_RESULTS_AND_PROOFS.tex, libfile_db4ef686b4748191ba01dc2e69d7d062, v106: records 1.52–1.58, 8.4, 14.10, and chapter 3 parents. The principal circle bundle is admitted locally, NOT independently selected by continuity and NOT assumed globally trivial.
- Model DGO OBJECT_MODEL.json, libfile_b9f65f117efc8191af078b752b553e5d, v164; Formalisation DGO CURRENT.json, libfile_39e8e86d4b2c81918ec91c2167d7895c, v139, generation 152. Targeted searches did not find the specific circle-character/associated-cover and Fredholm crossing constructions below.
- Existing author programme: chronoflux_millennium_projection_routes_v2.tex, libfile_c49496a1e15c8191bfdccdb15d849a89, section 7, lines 510–641 (16 July 2026): conditional Fredholm determinant and rational kernel identification. Reuse this route; do not duplicate its assumed multiplicity theorem.

## A. Circle-character arithmetic and globally compatible covering composition
Take the admitted principal U(1) bundle P→B, without assuming a global product. Let R=End_cont(U(1)), continuous group endomorphisms, with addition defined by pointwise multiplication and multiplication by composition.

For f in R, lift f(exp(i x)) to exp(i F(x)) on the real line, choosing F(0)=0. Existence is the usual path-lifting property of the circle. Since f is multiplicative, F(x+y)-F(x)-F(y) lies in 2πZ. This continuous function on connected R² vanishes at (0,0), so it vanishes everywhere. Hence continuous additive F(x)=c x, and periodicity imposes c∈Z. Conversely z↦z^n is a continuous group endomorphism for every integer n. Thus
    End_cont(U(1)) ≅ Z,
    χ_n(z)=z^n,
    χ_m·χ_n=χ_(m+n), χ_m∘χ_n=χ_(mn).
The positive-degree covering submonoid consists of n≥1, with χ_1 the identity, χ_n an n-sheeted covering. Primes are exactly irreducible nonunit positive degrees. The logarithm takes degree composition to addition. This recovers an arithmetic object inside the already admitted phase topology, rather than declaring an arbitrary integer mode indexing. It does not recover U(1) itself from continuity or remove the use of ordinary background mathematics in the proof.

For a principal circle bundle with transition functions g_ij, define P_n by transition functions g_ij^n; the cocycle law follows by exponentiation. In local fibre coordinates the map P→P_n is z↦z^n and is compatible on overlaps because (g_ij z)^n=g_ij^n z^n. A second cover of degree m sends P_n→P_(mn), and its composite is exactly the degree-mn cover. This is a global composition construction without requiring a global product or a global n-th root.
The usual first Chern class additivity gives c1(P_n)=n c1(P). The construction therefore also works for nontrivial parent bundles.

Finite kernel states μ_n={z∈U(1): z^n=1} yield
    1 → μ_m → μ_(mn) → μ_n → 1,
where the right map is z↦z^m; it is surjective, with kernel μ_m. For coprime m,n multiplication gives μ_m×μ_n≅μ_(mn); injectivity follows from trivial intersection, and cardinalities give surjectivity. Prime-power composition and coprime factorisation thus occur on finite recoverable cover states. The fraction field of the recovered character ring is an arithmetic copy of Q; its p-adic completions can be formed by the ordinary inverse-limit/localisation constructions. This is a conditional arithmetic construction from the admitted U(1) branch, not a proof that the temporal current uniquely selects that branch or its arithmetic use.

## B. Canonical lift and recovery maps for the phase-cover algebra
Let H=L²(U(1),dμ) with normalised Haar probability measure. For n≥1 define U_n f(z)=f(z^n). Pushing Haar measure through the surjective homomorphism χ_n preserves Haar probability, so U_n is an isometry. The adjoint is
    (U_n* h)(w)=(1/n) Σ_{z^n=w} h(z)
by a change of variables on the n angular sectors. In particular U_n*U_n=I; the adjoint preserves the constant mode. Without lifting or a sheet label, arbitrary fine states cannot be recovered from averaging, since U_n U_n* is only the projection onto im U_n.
Because the covers compose, U_m U_n=U_(mn), and U_n* U_m*=U_(mn)*. On the canonical Fourier basis e_k(z)=z^k,
    U_n e_k=e_(nk),
    U_n* e_j=e_(j/n) if n divides j, and zero otherwise.
No fitted prime response law is used in this construction. The degree composition is selected by the already admitted compact phase group and the normalized Haar metric. In the gauge-covariant global bundle case these constructions are fibrewise, and rotations intertwine the operators with the associated bundle transitions. They do not replace a physical same-parent coupling or prove that arithmetic elliptic curves descend from the current.

## C. Fredholm crossing theorem — replace an assumed multiplicity by a checkable derivative
Let T(t) be analytic in trace norm near t=0, T(0) self-adjoint, on a complex separable Hilbert space. Put A(t)=I−T(t). Let K=ker A(0), r=dim K; P be the orthogonal projection onto K and Q=I−P. Since T(0) is compact, eigenvalue 1 is isolated with finite multiplicity when present, and Q A(0) Q is invertible on QH. Write D(t)=QA(t)Q on QH, analytic and invertible for small |t|.

Schur elimination with determinant-one finite-rank triangular factors yields
    det_F A(t) = det_F D(t) det_K S(t),
    S(t)=P A(t)P−P A(t)Q D(t)^{-1} Q A(t)P.
Indeed the two off-diagonal block eliminators have identity diagonal and nilpotent finite-rank off-diagonal parts; their Fredholm determinants are 1, and multiplicativity gives the identity. The factors and blocks are identity plus trace class on their corresponding Hilbert spaces. At t=0 both off-diagonal terms vanish by self-adjointness and K being the kernel. Therefore
    S(t)=t B+O(t²),  B=P A'(0)P|_K.
Consequently
    det_F A(t)=t^r det_F D(0) det B+O(t^(r+1)).
For r=0 determinants on the zero-dimensional space are 1. For general r, analytic determinant order is exactly r if and only if det B≠0, since S(t)/t extends holomorphically and D(t) is invertible. This proves the missing transversality condition in the July paper as a test, not as an assumed identification. Semisimplicity of T(0) alone does not ensure transversality: T(t)=1−t² on C has simple unit eigenvalue at 0 but determinant of order 2.

## D. One-sided admissibility repairs the positivity problem
If A(t)=A(t)*≥0 for positive AND negative real t near zero, then for x∈K the function <x,A(t)x> has a local minimum at zero. Its derivative vanishes; polarization gives B=0. Hence S(t)=O(t²), and the Fredholm determinant vanishes to order at least 2r (or identically). A symmetric positive-contraction closure cannot yield a simple crossing for any nonzero r.

Use directed admissibility instead: A(t)≥0 for real t≥0 near zero, with analytic continuation to t<0 not required to be a positive transport. Then B≥0; if independently proved positive definite it is invertible. Explicit witness on an r-dimensional K: pick B>0 and T(t)|_K=I−t B, T(t)|_Q=T(0)|_Q. For small nonnegative t this is positive contractive if T(0)|_Q is positive contractive; determinant has exact order r. This is a valid local operator construction and rules out the unnecessary two-sided positivity restriction. It is not the required elliptic-curve-dependent T_E(t). In particular, neither setting B equal to an assumed target regulator nor defining T from the target L-value constitutes an independent BSD proof.

## E. Formalisation and integration route
Candidate A: character ring and associated-bundle covering composition; finite-kernel exact sequence.
Candidate B: Haar isometry, normalized finite averaging, Fourier divisibility, composition (finite-stage test plus Hilbert version).
Candidate C: finite-dimensional Schur factorisation and crossing, then trace-class analytic Fredholm extension.
Candidate D: two-sided positive-semidefinite crossing obstruction and a one-sided admissible witness.
No canonical IDs assigned. No native Lean result claimed. The prior paper's Fredholm conditional reduction remains valid; C gives a precise sufficient/necessary crossing test in the declared self-adjoint setup, while D specifies the lawful oriented-scale alternative.

## F. Global task still to be solved
The phase-cover composition is a new route through an already admitted parent, not the missing primitive-to-U(1) selection. The decisive arithmetic-to-analytic bridge remains: derive a canonical elliptic-dependent state space/operator from the same parent with (i) a Mordell–Weil/free arithmetic kernel and actual height pairing, (ii) finite global Selmer/Sha obstruction and all local factors, (iii) a Fredholm determinant proved equal to the elliptic L-function up to a specified unit, and (iv) a proved nondegenerate central crossing with its normalized determinant equal to the full arithmetic leading term. Classical Kummer, modularity and isogeny results can check candidates but cannot substitute for independent recovery. Strong BSD and all-prime arithmetic normalisation remain open. No claim of completion or publication.

## G. Investigations 62–64 — curve-dependent arithmetic compatibility operator and exact rank-one benchmark
**Extension:** 31 December 2026. Atlas formal corpus v106, Model DGO v164, F DGO CURRENT v139 rechecked for Kummer/Selmer/squareclass/2-descent: no targeted matching entries. This batch explicitly admits classical elliptic-curve and isogeny descent machinery on the arithmetic field constructed in A; it is not an independent derivation of that machinery from temporal continuity.

### G1. Finite arithmetic operator for a rational two-isogeny
For a nonsingular E:y²=x³+a x²+b x over Q, with integers a,b, b(a²−4b)≠0, write E':Y²=X³−2a X²+(a²−4b)X. The isogeny φ:E→E' with kernel {O,(0,0)} has affine formula
    X=x+a+b/x=y²/x², Y=y(1−b/x²).
The dual ψ is obtained by the same formula on E' followed by x/4,y/8, so ψφ=[2], φψ=[2].
Define α_E(O)=1, α_E((0,0))=b, and α_E(P)=x(P) in Q*/Q*² otherwise. Define α_E' analogously. The chord relation establishes multiplicativity: for a nonvertical line y=m x+c the product of the three intersection x-coordinates is c² when c≠0; when c=0 the two remaining roots have product b and the exceptional point contributes b. Vertical lines, O and tangencies give the same rule. Thus α is a group homomorphism. Its kernel is ψE'(Q) on E, and φE(Q) on E'. For example, if x=s²≠0, solve the dual inverse through X=a+2s²±2y/s, Y=2sX; neither root X is zero since their product is a²−4b. The dual formula gives x=s² and the desired sign of y. The nonzero rational two-torsion point at x=0 has a dual preimage precisely when b is square, as follows from the nonzero roots of X²−2aX+a²−4b. Conversely the dual's x-coordinate away from exceptional points is (Y/2X)². The same reasoning applies over each completion and to E' after square coordinate scaling.

At every prime not dividing b, the valuation of a nonzero x-coordinate on E(Q_p) is even: for positive valuation, x²+a x+b is a unit, and for negative valuation the x³ term strictly dominates; the zero valuation case is automatic. The exceptional class b also has even valuation there. Consequently a global squareclass admissible at every completion lies in V_b=span_F2{-1, p:p|b}. For each place v let ε_v:V_b→(Q_v*/Q_v*²)/α_E(E(Q_v)) be the localization/quotient map. The combined compatibility operator D_E=(ε_v)_v has kernel the descent Selmer group for ψ; likewise D_E' for φ. Since the domain is finite-dimensional, the joint kernel is defined by finitely many place constraints (not a uniform fixed prime window across unbounded curves). Local constraints alone give Selmer, not rational points. The classical isogeny exact sequences identify the quotient of Selmer by the rational image with the corresponding isogeny-killed Sha subgroup.

### G2. Exact family bound and instance E_5
For an odd prime p≡3 or 5 mod 8, take E_p:y²=x³−p²x and E'_p:Y²=X³+4p²X. The global admissible classes for E_p lie in {1,−1,p,−p}, and all four are witnessed by O and the rational 2-torsion. Those for E'_p lie in {±1,±2,±p,±2p}, with negative classes ruled out over R. A representative d=2 (respectively 2p) requires a local primitive pair U,V in Z_p satisfying
    N²=2U⁴+2p²V⁴ (respectively N²=2p(U⁴+V⁴)).
For d=2, reduction mod p excludes p∤U, since (2/p)=−1. If p|U, then p|N, and division by p² followed by reduction excludes p∤V. For d=2p, −1 is not a fourth power mod p (p≡3 mod4 or p≡5 mod8); hence U⁴+V⁴ is a unit for a primitive pair, making the RHS valuation 1. Both are impossible. Thus the dual permitted classes are contained in {1,p}; this proves rank ≤1 via the index calculation below. The class p need not be assumed globally recoverable.

For p=5, the point (X,Y)=(5,25) on E'_5 witnesses p=5. Both descent Selmer groups are exactly their rational images:
    α_E(E(Q)) = {1,−1,5,−5},
    α_E'(E'(Q)) = {1,5}.
Represent the candidates by bits (sign_E, v5_E, sign_E', v2_E', v5_E'). The exact combined finite compatibility operator is (sign_E',v2_E'), i.e. the 2×5 F2 matrix with rows (0,0,1,0,0) and (0,0,0,1,0). Kernel dimension = 3. The two rows correspond to the real sign obstruction and the 5-adic squareclass obstruction. Every member of that kernel comes from a rational point; closure is independently demonstrated, not inferred merely from local solvability.

Let A=E(Q), B=E'(Q). Then [A:ψB]=4, [B:φA]=2, and kerψ⊂φA because φ sends (5,0) to (0,0). Thus
    [A:2A]=[A:ψB][B:φA+kerψ]=8.
By Mordell–Weil and the four rational 2-torsion points, [A:2A]=2^(r+2); r=1. More generally the same argument gives r≤1 in the prime family above.

The exact classical isogeny Selmer sequences imply Sha(E)[φ]=0 and Sha(E')[ψ]=0 (the appropriate Selmer quotient is zero for each). If ξ∈Sha(E)[2], then φ_*(ξ) belongs to Sha(E')[ψ]=0, whence ξ∈Sha(E)[φ]=0. Thus Sha(E)[2]=0, and every nonzero 2-power-order class would produce a nonzero 2-torsion class by multiplication. Therefore Sha(E)[2^∞]=0. The same conclusion holds on E' by reversing roles. This is an exact finite 2-primary obstruction result for this curve, not all-prime Sha finiteness and not an identification with the good-prime Frobenius first spectral mode.

Exact ISO C++20 audit BSD_TWO_ISOGENY_DESCENT_AUDIT.cpp / .txt: each excluded d=2,10 has 15,000 primitive residue pairs (U,V mod125, at least one not divisible by 5), with zero square RHS residues. Witness equations and the 8-element kernel verified. The general proof is the valuation argument, not the finite audit alone.

### G3. Independently certify the central analytic rank on E_5
Admit classical modularity, conductor N=800 and functional equation sign −1, independently known for E_5. From the split Mellin transform in Investigation 38 let k=2π/√800, with .22<k<.23, and E1(x)=∫_x^∞ e^(−u)/u du. Sign −1 gives L(E,1)=0 and integration by parts yields
    L'(E,1)=2 Σ_(n≥1) (a_n/n) E1(k n).
Here a1=1 and a2,...,a8=0: reduction at 2 and 5 is additive (the integral model has discriminant valuations 6<12 and cuspidal reduction at both); the good-prime traces at 3 and 7 vanish because x↦−x pairs Legendre symbols with opposite signs; remaining coefficients in this range follow from the Euler factors. Classical Hasse and multiplicativity give |a_n|≤d(n)√n≤2n. The absolute tail from n≥9 is bounded by
    4 Σ_(n≥9) E1(k n) ≤ 4e^(−9k)/(9k(1−e^(−k))).
Since k>.22, exp(1.98)>50/7 from its first seven Taylor terms, and 1−exp(−.22)>.19 from exp(.22)>1+.22+.22²/2, the tail is strictly less than 2800/1881<3/2.
Meanwhile, for 0≤u≤1, e^(−u)≥1−u+u²/2−u³/6. Thus
    E1(k) > ∫_(.23)^1 (1−u+u²/2−u³/6)/u du
          = log(100/23)−.77+(1−.23²)/4−(1−.23³)/18
          > .85.
The last bound uses log(100/23)>29/20 via the first three positive terms of 2 atanh(77/123), (1−.23²)/4>.23 and 1/18<.056. Hence
    L'(E,1)> 2(.85)−1.5=1/5.
This establishes analytic rank EXACTLY 1 by an explicit positive lower bound, without invoking BSD or a numerical rank table. The rational inequalities and good-prime 3,7 point counts are independently checked by BSD_RANK_ONE_ANALYTIC_BOUND_AUDIT.cpp/.txt. This is conditional on classical modularity/conductor/functional equation, not their independent descent from the current.

Combined result: this benchmark has r_alg=r_an=1, and Sha(E)[2^∞]=0. The arithmetic compatibility operator G2 is not yet the complex analytic Fredholm operator of C. Its finite binary kernel is not itself a complex Mordell–Weil kernel; do not identify these by dimension alone. Global arithmetic geometry selection, full Sha finiteness, exact strong leading coefficient and the common elliptic-dependent transport identity for every E remain open.

### Classical mathematical references (not parent-proof substitutes)
- J.H. Silverman, The Arithmetic of Elliptic Curves, chapter X §4, descent via two-isogeny: https://www.pdmi.ras.ru/~lowdimma/BSD/Silverman-Arithmetic_of_EC.pdf
- M. Stoll, Isogeny descent (exact sequences): https://mathe2.uni-bayreuth.de/stoll/papers/isogeny-descent.pdf
- Chao Li, Arithmetic of L-functions, Example 4.6, conductor of E_5: https://www.math.columbia.edu/~chaoli/AOL.pdf
- Root numbers and parity phenomena, congruent-number family including E_5 root number: https://agupubs.onlinelibrary.wiley.com/doi/full/10.1112/blms.12931

## G4. Integration
Add candidates BSD-ISOGENY-COMPAT-E and BSD-E5-RANK-BENCH-F to the existing candidate intake without a canonical ID or native PASS. Conditional mathematical certificates only. Preserve the earlier A–D evidence, update the checksum manifest and route to Formalisation. No strong BSD promotion.

## H. Investigation 65 — primitive rank-one generator and complete explicit arithmetic normalisation for E_5
**Extension:** 31 December 2026. Rechecked Atlas logarithmic-lattice v24, formal corpus v106, Model DGO v164 and F DGO CURRENT v139 for canonical height, Néron–Tate, duplication and height pairing: no targeted matching entries. The following is a new benchmark recovery under admitted ordinary elliptic-curve geometry, not primitive-to-geometry selection. No BSD formula is assumed.

### H1. Logarithmic transport, exact cancellation and regulator
Let E:y²=x³−25x, and write x(Q)=u/v with u,v coprime, v>0. For Q of infinite order, the duplication formula gives x(2Q)=F/G, where
    F=(u²+25v²)², G=4uv(u²−25v²).
Write M=max(|u|,v) and d=gcd(F,G). Then gcd(F,G) divides 2500=2²·5⁴. Indeed, for any prime l≠2,5 dividing F, neither u nor v vanishes modulo l, and simultaneous vanishing of u²−25v² would force l|50. At 2, if u,v have opposite parity F is odd; otherwise u²+25v²≡2 mod8, giving v₂(F)=2. At 5, if 5∤u then F is a unit. If 5|u put u=5w and note v is a unit. If w²+v² is a unit then v₅(F)=4. Otherwise w is a unit and w²−v² is a unit, so v₅(G)=3. This proves the bound, including all possible cancellations.
The homogeneous bounds are M⁴≤F≤676M⁴ and |G|≤104M⁴. For h(x)=log max(|u|,v), it follows EXACTLY that
    −log2500 ≤ h(x(2Q))−4h(x(Q)) ≤ log676.
Define H(Q)=lim_(n→∞) 4^(−n) h(x(2^n Q)). This converges by the geometric telescoping defect, and with M_n=max(|numerator x(2^nQ)|,denominator x(2^nQ)) its rigorous error interval is
    (log M_n−log2500/3)/4^n ≤ H(Q) ≤ (log M_n+log676/3)/4^n.
This is the log-scale recovery limit on the admitted elliptic curve, with the degree-four homogeneity forced by the duplication map, not by an assumption about L. Use classical canonical-height quadraticity and torsion invariance: H(mQ)=m²H(Q), H(Q+T)=H(Q) for torsion T. H is the BSD convention using the full x-coordinate Weil height (twice the convention in Silverman). See the reviewed LMFDB definitions https://www.lmfdb.org/knowledge/show/ec.canonical_height and https://www.lmfdb.org/knowledge/show/ec.q.regulator, and Sage's explicit convention note https://doc.sagemath.org/html/en/reference/arithmetic_curves/sage/schemes/elliptic_curves/ell_point.html .

### H2. Prove primitivity, not merely rank
The exact good-prime counts #E(F₃)=4 and #E(F₇)=8 bound the rational torsion order by 4 using prime-to-residue-characteristic injectivity. The four rational 2-torsion points exhaust it. Thus P=(−4,6) is not torsion; by G2, E(Q)/torsion≅Z. Write P=mQ+T for a generator Q and torsion T. If |m|≥2 then H(Q)≤H(P)/4, so the n=0 height bound gives
    12 h(x(Q)) ≤ 3 log4 + log676 + 4 log2500.
Exponentiating, M_Q¹²≤4³·676·2500⁴<40¹². Therefore any proper generator must have |u|,v≤39. The exact rational-point test in this finite region requires gcd(u,v)=1, v a square and u³−25uv² a positive square. The reduction to separate squares follows from coprimality of numerator and v, and non-torsion excludes numerator zero. Precisely three non-torsion x-coordinates pass: −4,25/4,−5/9. Each yields the same third-duplication height numerator maximum
    M_3=62425319345774489875576913540908007654663493663770881.
For each candidate the lower H(Q) bound exceeds the upper H(P) bound divided by four. This is certified by the exact integer comparison
    M_3(Q)^12 > 2500^4·676·M_3(P)^3.
Contradiction. Hence |m|=1: P is a primitive generator of the full free group, not just its 2-saturation. The exact finite check and both reduction counts are reproduced in BSD_E5_HEIGHT_SATURATION_AUDIT.cpp/.txt using entirely integer arithmetic and only standard C++20 headers. The gcd bound and global height comparison prove why the finite window suffices, so compilation is an independent audit rather than an unbounded search or substitute for proof. Consequently
    E(Q) ≅ Z·P ⊕ (Z/2Z)^2, R_E=H(P).
The exact regulator is specified by its convergent duplication limit, with arbitrarily tight certified intervals. No unknown index correction remains.

### H3. All explicitly computable strong-BSD arithmetic factors
The integral model has Δ=10^6, giving v₂(Δ)=v₅(Δ)=6<12, so it is minimal everywhere. At good places c_l=1. Admit classical Tate's algorithm: at 2 translate x by 1 to obtain y²=x³+3x²−22x−24; the singular point is now (0,0), v₂(a₆)=3, b₈=4a₂a₆−a₄²=−772 has v₂=2, so type III, c₂=2, conductor exponent 5. At 5 the split cubic in the I0* test is T³−T, with distinct roots 0,±1; c₅=4, conductor exponent 2. Thus N=800 and ∏c_l=8, obtained from explicit local input, not an imported BSD table. Classical local algorithm reference: https://en.wikipedia.org/wiki/Tate%27s_algorithm ; see also https://mathworld.wolfram.com/TatesAlgorithm.html .
The real curve has two connected components. For the minimal invariant differential dx/(2y), integrate the absolute measure over both components. The identity component contributes ∫_5^∞ dx/√(x³−25x); the two components have equal invariant measure by translation. The substitution x=5/t² gives the total real period
    Ω_E=(4/√5)∫₀¹ (1−t⁴)^(−1/2)dt.
Accordingly the entire coefficient multiplying the as-yet unknown Sha order is explicit:
    C_arith = Ω_E·R_E·(∏c_l)/|E(Q)_tors|² = Ω_E H(P)/2.
No fit to L' is made. On the analytic side the separately obtained split Mellin series in G3 defines L'(E,1) with controlled remainder. Strong BSD for this benchmark would therefore assert exactly L'(E,1)=C_arith·|Sha(E)|, including finiteness of Sha.

### H4. An exact restriction on any proposed normalisation; not equality
From H2, M_3>10^52. Using log10>9/4 and log2500<8, H(P)>(52·9/4−8/3)/64>7/4. For the elementary logarithm inequalities use log10=3log2+log(5/4), log2>2(1/3+1/81), log(5/4)>2/9, and exp(2)>36/5 by the degree-five Taylor partial sum, hence exp(8)>2500. Also Ω_E>4/√5>16/9, so C_arith>14/9. G3 gives 0<L' and its tail <3/2. Since E1(.22)≤log(50/11)+exp(−1)<8/5+3/8 (using the elementary exponential partial sums), we obtain L'<109/20. It follows that
    0 < L'(E,1)/C_arith < (109/20)/(14/9)=981/280<4.
If the finite-Sha strong coefficient equality is proved, Cassels' square-order theorem for a finite elliptic Sha forces that quotient to be exactly 1. The certified interval does NOT establish integrality or equality, nor does it prove Sha finiteness. No external BSD theorem was substituted. The single-curve exact comparison would require deriving the equality/quantisation of this ratio rather than assuming it from the desired formula; the general common-parent Fredholm and arithmetic comparison remains outstanding.

### H5. Integration
New candidate BSD-E5-HEIGHT-SAT-G, with three components: logarithmic duplication/cancellation, all-prime Mordell–Weil generator saturation, explicit local-period-regulator-torsion normalisation and quotient bound. Preserve previous evidence. Classical quadratic height, torsion injection, Tate algorithm and real invariant differential are admitted inputs; Cassels is used ONLY for the conditional restriction on a putative equality. No native Lean receipt, canonical promotion, strong BSD or all-prime Sha conclusion. Route through the existing Model DGO intake and Formalisation page; do not modify controller-owned CURRENT or sector certificates.

## I. Investigations 66–67 — Fredholm admissibility threshold and exact first-prime spectral reduction
**Extension:** 31 December 2026. Atlas formal corpus v106, logarithmic-lattice v24, Model DGO v164, F DGO CURRENT v139 and the latest checkpoint v2 searched for Schatten, regularised determinant and Frobenius determinant; no matching specific results in these targeted searches. The classical analytic prime-mode identity is related to the second-moment result in Keith Conrad, *Partial Euler Products on the Critical Line*, Example 4.7 (https://www.cambridge.org/core/services/aop-cambridge-core/content/view/061A145952B0C1145EE31E0EAD47ED93/S0008414X0001871Xa.pdf/partial-euler-products-on-the-critical-line.pdf). It is not claimed as a novel number-theoretic theorem or independent consequence of temporal continuity. The distinct contribution here is the exact operator admissibility test and the explicit reduction of the existing rank and height benchmark to a first-prime comparison target. The arithmetic input is classical elliptic curves over Q and Hasse's Frobenius roots. No BSD theorem or GRH is used.

### I1. Direct local Frobenius blocks cannot be the central Fredholm operator
For good primes p of E, let a_p=p+1-#E(F_p), and let alpha_p,beta_p be the two roots of X²−a_p X+p. Hasse gives |alpha_p|=|beta_p|=sqrt(p). On H=direct sum over good p of C², take the normal diagonal blocks
    T_E(s)|_p = p^(−s) diag(alpha_p,beta_p).
This is the explicit scale-weighted transport at log p; the two eigenvalues are built from the admitted finite-field arithmetic, rather than fitted to a central L-value. For m≥1 and sigma=Re(s), its Schatten m-norm to the m-th power is exactly
    ||T_E(s)||_m^m = 2 sum_good p^(−m(sigma−1/2)).
Removing finitely many primes does not change convergence. The prime reciprocal sum diverges, and the sum at any exponent >1 converges. Consequently T_E(s) belongs to S_m iff sigma>1/2+1/m. It is holomorphic as an S_m-valued family in this open half-plane, by uniform compact-subset convergence of finite sums and their derivatives (logarithmic p factors are controlled by a positive margin in sigma). In particular ordinary Fredholm trace class requires sigma>3/2, and even Hilbert–Schmidt requires sigma>1. A nonnormal block realization of the same eigenvalues cannot evade the trace-norm obstruction: in dimension two the nuclear norm is at least the sum of absolute eigenvalues by unitary triangularisation and duality against a diagonal unitary.

For sigma>3/2, det_F(I−T_E(s))=prod_good (1−a_p p^(−s)+p^(1−2s)) = B_E(s)/L(E,s), where B_E(s)=prod_bad (1−a_p p^(−s))^(-1). Thus this is the RECIPROCAL good-prime Euler product, not the L-function. At the actual central point s=1, the operator norm is no greater than 1/sqrt(2)<1; indeed it stays strictly below 1 for all sigma>1/2. Inverse (I−T_E)^(-1) exists there by the Neumann series. The corresponding third regularised determinant in the half-plane sigma>5/6 is
    det_3(I−T_E) = exp(−R_3(s)),
    R_3(s)=sum_good sum_(k≥3) (alpha_p^k+beta_p^k)p^(−ks)/k.
Absolute local uniform convergence follows from the geometric bound on the prime-power tail, starting with p^(−3(sigma−1/2)). It is therefore holomorphic and nowhere zero around s=1. Neither the local kernel nor the regularised determinant can supply a Mordell–Weil rank crossing. This is a scoped obstruction for the direct block construction, not an impossibility claim for global mixing, quotient, or arithmetic operator constructions.

### I2. Exact odd-mode projection and the second-moment correction
Write A_1=sum_good a_p p^(−s) initially on sigma>3/2. Define
    M_2(s)=prod_good [(1−alpha_p² p^(−2s))(1−beta_p² p^(−2s))]^(-1)
          = S_good(2s)/zeta_good(2s−1),
where S_good(w) is the good-prime symmetric-square L-function with eigenvalues alpha_p²,p,beta_p², and zeta_good(z)=zeta(z) prod_bad(1−p^(−z)). The equality is an exact Euler-factor identity in the common initial region, not an assumption about ranks. For all sigma>5/6 define
    D_E(s)=sum_good sum_(k≥3, k odd) (alpha_p^k+beta_p^k)p^(−ks)/k.
The same local uniform bound as above applies. At s=1, for an integer cutoff P≥2, the absolute tail from p>P is bounded by
    2/[3(1−1/P)] sum_(n>P) n^(−3/2) ≤ 4/[3(1−1/P)sqrt(P)].
Hence the odd higher-mode finite part is a genuine absolutely convergent normalisation, with a certified vanishing cutoff bound.

On sigma>3/2 expand the Euler logarithms around zero. With B_E as in I1, the exact identity is
    log L(E,s) = log B_E(s) + A_1(s) + (1/2)log M_2(s) + D_E(s).
The second moment includes every even prime-power mode: (1/2)log M_2 accounts for k=2,4,6,...; D includes all odd k≥3. Equivalently the local polynomial factorisation
    (1−a z+p z²)(1+a z+p z²)=1−(a²−2p)z²+p²z⁴
gives the even factor exactly and (1/2)log[(1+a z+p z²)/(1−a z+p z²)] selects only odd modes. The trace recursion t_0=2, t_1=a, t_k=a t_(k−1)−p t_(k−2) proves the formal coefficients. Its logarithmic derivative (multiplied by z) is 2az(1−pz²)/(1+(2p−a²)z²+p²z⁴). This identity is audited in BSD_ODD_PRIME_PROJECTION_AUDIT.cpp/.txt for all 601 Hasse-admissible prime/trace pairs through p=97 and 23 independent E5 good-prime point counts through degree 12. The algebraic proof itself is uniform in p,a and all degrees.

### I3. Central meromorphic first-mode factor, exact quantised order and finite part
Use classical modularity (entire L(E,s)) and symmetric-square holomorphy/nonvanishing at w=2 (Shimura, as stated in Conrad Example 4.7). The omitted finite bad-prime factors of the symmetric square are nonzero at w=2, so S_good(2)>0: positivity follows from the positive real Euler product at real w>2 and continuity with nonvanishing at 2. Let b_E=prod_bad(1−1/p). For t=s−1,
    M_2(1+t) = [2 S_good(2)/b_E] t (1+O(t)).
Indeed zeta_good(1+2t)=b_E/(2t)+O(1). B_E(1)>0 (bad a_p in {−1,0,1}). To avoid logarithm branch ambiguity define
    Q_1(s)=exp(2 A_1(s))                     (sigma>3/2)
          = L(E,s)^2 / [ B_E(s)^2 M_2(s) exp(2 D_E(s)) ].
The right side gives meromorphic continuation to a neighbourhood of s=1. It does NOT assert convergence of the unregularised prime sum near 1 nor claim analytic continuation of a chosen log across intervening zeros. Squaring and exponentiating provides a single-valued local meromorphic factor. It is real positive for real sufficiently small positive t because the continued L² is positive there and M_2>0.

If C_E=L^(r)(E,1)/r! and r=ord_(s=1) L, exact Laurent expansion gives
    Q_1(1+t) = kappa_E t^(2r−1)(1+O(t)),
    kappa_E = C_E² b_E / [2 B_E(1)^2 S_good(2) exp(2 D_E(1))].
In particular ord Q_1=2r−1, an odd integer (a simple pole in rank zero). The analytic continuation of (1/2)Q_1'/Q_1 has central residue r−1/2; it equals A_1' on the absolutely convergent starting domain. This proves the central half-shift comes from the second moment, not an arbitrary fit, and isolates precisely the first-prime order and finite part. The rank formula cannot be used as an algebraic-rank proof by plugging in the analytic L-function: deriving Q_1 directly from global recoverability independent of L remains mandatory. Connection to literature: central prime-product asymptotics with literal finite prime cutoffs require stronger hypotheses; our proof concerns only the analytically continued exponentiated factor, not a Deep RH claim. See Conrad Example 4.7 and *Euler Products at the Centre and Applications to Chebyshev’s Bias*, https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/euler-products-at-the-centre-and-applications-to-chebyshevs-bias/1DA1AFD9BE7EBCF9D5B49FE792E55E81 .

### I4. Exact benchmark target: matching the finite part, not merely matching ranks
For E5, G3 proves analytic rank 1 without invoking BSD. I3 therefore proves Q_1 has a simple zero at s=1. Since bad primes are 2,5, both additive, B_E(1)=1 and b_E=(1−1/2)(1−1/5)=2/5. Thus
    kappa_5 = L'(E5,1)^2 / [5 S_good(2) exp(2D_E5(1))] > 0.
H3 proved the independent classical arithmetic factor C_arith=Omega_E H(P)/2 using the actual primitive generator. Define an explicit arithmetic candidate normalization (without imposing BSD)
    kappa_arith,5 = Omega_E² H(P)² / [20 S_good(2) exp(2D_E5(1))].
Their ratio is precisely [L'(E5,1)/C_arith]^2. H4 bounds it strictly between 0 and 16. Therefore strong BSD for E5, including finite Sha, would require kappa_5/kappa_arith,5=|Sha(E5)|². A finite elliptic Sha has square order, so the ratio would be a fourth power of a positive integer, and the bound would force it to equal 1. None of this proves the required quantisation or finiteness; it states the exact standalone comparison that must now follow from a global arithmetic model. More generally, with independently finite Sha and r_alg=r, the necessary coefficient for the first-mode factor is [Omega R prod(c_p) |Sha| / |tors|²]^2 times b_E/[2 B_E(1)^2 S_good(2) exp(2D_E(1))]. A squared coefficient identity would also require control of the sign of C_E before inferring the unsquared identity. In the E5 benchmark positivity was established in G3.

### I5. Integration and standing
Record two candidates BSD-PRIME-BLOCK-SCHATTEN-H and BSD-ODD-FIRST-PRIME-I. No repeat of previous rank/height evidence, no externally supplied BSD theorem, no assertion that current continuity derives classical Frobenius or Shimura's symmetric-square result, no claim of Sha finiteness or exact first-mode arithmetic comparison. The central recoverability task is to construct global arithmetic constraints that yield the order 2r_alg−1 and independently force the specific finite part (and finite Sha). Retain previous local Fredholm crossing result C as a criterion, but do not replace its unknown arithmetic operator with the invertible direct blocks I1. Formalisation: finite polynomial odd projection and exact spectral class threshold first; classical analytic inputs declared as hypotheses; only governed candidate intake, no native PASS or mutation of controller-owned CURRENT.

## J. Mathematical and journal-editorial audit — 31 December 2026, resumed from sequence 254

**Disposition:** revised research manuscript, not a certified general BSD proof. Preserve candidate intake v3, all prior audit source/output files and controlled DGO status. This audit changes the manuscript and evidence packaging, not any native proof receipt.

**Mathematical review.** The circle-cover algebra and recovery map, trace-class crossing criterion, explicit two-isogeny descent, E5 positivity bound, exact logarithmic duplication/saturation, period and local factors, direct-block obstruction and first-prime reduction were checked against the manuscript and checkpoint. Added the quartic squareclass derivation and explicit completion Λ(E,s)=k^(−s)Γ(s)L(E,s) in the split Mellin argument, disambiguated the complementary positive-contraction hypothesis, the Selmer operator notation and the bad Euler factors, and made the sign/branch conditions explicit. No numerical rank or coefficient assertion replaced a proof.

**Necessary correction to prior standing.** For E5 the classical Gross–Zagier–Kolyvagin theorem, combined with the established analytic rank-one result, implies finite Sha. The two-isogeny computation proves that its 2-primary subgroup vanishes; Cassels–Tate square order then makes the finite order an odd square. This is a classical consequence, not a recovery from the primitive conserved current, and does not supply the exact coefficient identity within this work. The paper now expressly distinguishes classical finiteness of this benchmark from independent continuity-first Sha recovery and the general strong BSD conjecture. The E5 generator and normalisation benchmark are previously established (Chao Li, Arithmetic of L-functions, section 4 and Example 4.6); the present route supplies explicit checks, not priority for these facts. Conrad's second-moment analysis is likewise acknowledged. References checked: https://www.math.uci.edu/~krubin/lectures/msri2.pdf ; https://www.math.columbia.edu/~chaoli/AOL.pdf ; https://doi.org/10.1112/blms.12931 ; https://doi.org/10.4153/CJM-2005-012-6 ; https://doi.org/10.1017/S0305004125000234 .

**Reproduction.** All twelve incoming manifest entries matched. All five ISO C++20 programs were rebuilt using g++ with -std=c++20 -O2 -Wall -Wextra -Wpedantic plus conversion warnings; each output matched its recorded TXT byte-for-byte. Conversion diagnostics under additional strict flags were not represented as a clean static-analysis certificate. No audit C++ source or candidate intake was changed. Native Lean review remains pending; no PASS is asserted.

**Editorial revision.** Standard neutral 11-point mathematical article with linked equation/figure/table references, compact abstract, keywords, MSC classifications, formal proposition/corollary and proof environments, numbered bibliography and six original vector figures. The former separate page-by-page social layout is replaced by a continuous 12-page manuscript; refreshed social page PNGs exactly match the revised PDF. Three numbered tables and all 17 numbered equations retained. PDF compiled to a stable result with no LaTeX box, citation or reference warnings; all pages inspected. Earlier manuscript versions remain in the original Library identities. No target journal was specified; this is a neutral research/preprint format, not a claim of compliance with a named journal.

**Unresolved next obligation.** Recover global arithmetic geometry and global compatibility from the single primitive current; construct the independently defined global crossing with order 2r_alg−1; derive the coefficient (including Sha and sign) rather than by substitution of L; obtain governed formal certification. The present work establishes exact comparison targets and scoped obstructions, not that full closure or general strong BSD. No changes to controller-owned CURRENT or existing certificates.
