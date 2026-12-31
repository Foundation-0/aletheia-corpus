# ASTRA-94 · Second look at the 13 discovery runs

## Decision and scope

I would send the multipartite rigidity classification and the coefficient positivity theorem to independent review first. The former reaches dimension 16. The latter settles the entire real parameter axis for the specified sequence. Neither priority in the literature nor acceptance by a journal is implied.

**Five ERROR_FOUND, four MISSED_LEAP, four SHARPENABLE, zero SOLID_NO_UPGRADE.** One primary label per original directory. A false mathematical assertion in a proof takes precedence over an upgrade, even when a later release fixed it. A test that measures less than its motivating goal is reported separately from false mathematics. The error count is **not** a count of defective shipped PRs.

I used the archived reports, release receipts and patched comparisons on disk. PR numbers here identify those snapshots. I did not check current remote heads, modify a target or post externally. The receipts identify fixes or independent replacements for #511, #514, #515 and #516. I found no evidence requiring an emergency withdrawal of a shipped result. Do not promote the original V22 summary or its F2 proposal unchanged. For #509 clarify the scope of the qutrit symmetry warning before extending the SDP.

The companion program reads local data relative to its own path. It imports no target implementation, invokes no solver and does not treat previous PASS strings as mathematical evidence. It verifies finite witnesses, full coefficient identities where indicated, exact enumerations and matrix inequalities. **The infinite arguments are proofs below.** Python does not formalize analysis, genericity, induction over arbitrary ranks or Lean kernel correctness. This is a second look at the key claims, not a fresh build of every Lean project or a rerun of every original mutation battery. No external facts about present records or publication priority are needed. Supplied paper results used as inputs are identified where relevant.

## 1 · V22 — ERROR_FOUND

Read both scripts, the extractor and the sibling unification manuscript, especially §§2.1, 2.4 and F2. The extractor copies from a temporary tree and truncates tool text. It is an evidence index. The persisted cofactor script correctly uses **negative** shifts and checks each cycle against the original rows. Its rank printout alone does not check the dimension claim. The auxiliary script has optimization-sensitive assertions and display conversions. I checked both 3-by-8 inputs directly, including full layouts, orthogonality, binary ranks, all 70 four-column choices in each direction and reduction modulo the opposite row span. The minima are 24/24 for both lengths 800 and 952. This proves upper bounds only.

**Singular Smith case.** The statement that the determinant vanishes only for even n at m=0 is false. At m=0 the matrix swaps coordinates. For odd n the difference from identity has Smith form (1,0), for even n it is zero with form (0,0). The cokernels are respectively the integers and their square. The fixed sets are the diagonal circle and the whole two-torus. Each has nonzero elements of order two, impossible in the respective free cokernel. For nonzero m the real roots of the characteristic quadratic have product −1 and neither has modulus one. No power has eigenvalue one. The existing finite-cokernel argument applies exactly there. In general a Smith entry zero produces a circle in the torus kernel and a free summand in the cokernel. The original four gcd branches survive the 24,300-case check including zero.

**F2 is false as posed**, independently of the singular torus issue. It was marked open. Over the group of order two take identical X and Z checks with exponent rows
`00000000`, `00001111`, `00110011`. Every column occurs twice, giving CSS orthogonality. The lifted row rank on each side is 4 = 3·2−2, so k=8=2p+4. Subtract the first row from each other row over the group algebra. Both new rows are divisible by 1+t, whose square is zero. Every maximal minor vanishes. The verifier also checks every cofactor bit by bit.

**Repair for nontrivial odd cyclic lifts.** For odd p>1, binary rank 3p−2 forces full rank three on every nontrivial field factor of the square-free polynomial t^p−1. Indeed the trivial factor has rank one and the other factors together can contribute at most 3(p−1). On any such factor fix three pivot columns. The five cofactors extending them by one column have a common nonzero diagonal pivot minor on their five free coordinates, hence span the kernel. The opposite stabilizer projects to dimension at most three, even with the involution pairing reciprocal factors. Some cofactor therefore escapes, in each sector. The resulting bound is **≤** 144+288/p, with no strictness supplied by d≤24. This is a field argument, not a claim about all 2-groups. The direct checks above include the nonsemisimple length-800 example.

## 2 · Aletheia I1/I2 — SHARPENABLE

Read `OPUS_I1_I2_RECEIPT.md`, the 13-test script, the Lean probe, claim lock and fault JSON. The two statement hashes match the actual theorem lines. The hypothesis m=2 has an inhabitant, the conclusion evaluates to 4, and substituting m=3 makes the claimed equality 6=4 false. This is a meaningful export mutation. The six distinct recorded outcomes have exactly their expected reason lists and no skips. The native-decision axiom name is version-specific. The saved fault ledger is not a new secondary-kernel execution.

**I1 live gate.** The actual live predicate searches the final output for `LPI-` anywhere. A Slot 4 line containing LPI-123 and a Slot 5 heading pass the three presence tests and the byte cap with no ledger block at all. This is a counterexample to inferring ledger recovery from those fields, not evidence that the reported 2,877-byte run lost its ledger. The dedicated tail unit test does check the label and deduplication. Measure every replay, isolate the labelled tail, compare its ordered IDs against the expected newest distinct rows, and enforce the byte cap on every sample. Use index `(95*n+99)//100-1` on the sorted times. At n=20 the recorded rank 19 is fine. At n=30 nearest-even rounding selects rank 28 instead of 29.

## 3 · Portal SOP-27 — MISSED_LEAP

The SOP-27 note and probe define a claw as an independent flat and b_k as the number of columns minus the dimension of the span of dependencies on at most k+1 columns. I compared the circuit and subset-kernel implementations, Paper XXV's counterexample, the hypotheses of `GnzGeneralMaster.lean` and the four-kernel driver. The Lean master inequality takes natural-number parameters. It does not produce a claw dictionary. The two-column-rank uniform example is valid since the six columns (1,i), 0≤i<6 over F₇, have all pair determinants nonzero, s=1 and Φ=0. This refutes the unshifted balanced dictionary. The orchestration observations about local edit success and real versus toy export faults should remain separate. The shipment receipt for ProjectDXAI/math#1 covers wiring and paths.

**Binary proof of proposed (C), without a size restriction in the generation step.** Let S be simple binary of rank r, s its maximum independent flat size. Then **b_k=r for every k≥s+1**. A circuit C of size l≥s+3 has an independent (l−2)-subset I which cannot be closed. Some external column x lies in its span. Neither omitted circuit point can lie there by minimal dependence. Write x as the sum of a subset J of I. Simplicity gives 2≤|J|≤l−2. Both J∪{x} and (C∖J)∪{x} are shorter dependencies and their binary sum is C. Every dependency splits into circuits by removing a minimal dependent support. Induction now proves generation. The all-one circuit coefficients over F₂ are essential.

Thus for 3r points the terms k=s+1 through r−1 of Φ at 2r each contribute r, proving Φ≥r(r−1−s). A negative right side is automatic. The verifier also computes spans, claw numbers and all filtration levels independently on every 12-subset of the 15 nonzero binary four-vectors. This settles the binary portion of the note's proposed inequality. It supplies neither an arbitrary-field statement nor all of the missing branch hypotheses.

## 4 · LPI432 / OPUS59 GR-QC — SHARPENABLE

I checked the Lean axiom collector's module and declaration filters, the build receipt and all 892 exported footprints against the three allowed axioms. Footprints measure dependencies, not substantive strength. In particular the gradient theorem's hypotheses cannot be counted again as conclusions. The Glennie verifier's seven circle evaluations are enough for its stated mixing law by trigonometric degree three. The float search in §3.4 supplies no global upper bound. A separate, later study in `opus63_glennie_g8_j3o_global` reports a global theorem shipped as math0#519. I do not count that theorem as a discovery here.

**Full mixing slot.** Write Fij(x) for the Hermitian off-diagonal entry x and its conjugate. In the paper's Fano convention set
$$
 A=F_{12}(ae_1)+F_{23}(b),\quad B=F_{12}(ce_2)+F_{31}(d),\quad
 C=F_{23}(H)+F_{31}(ee_2)+F_{12}(f).
$$
For arbitrary octonion H with coordinates h₀,…,h₇, the operational invariant is
$$
 Q=2a^2bcd(de+cf)(h_4^2+h_5^2+h_6^2+h_7^2).
$$
**Proof by coefficient extraction.** Multiply basis entries with oriented triples 123,145,246,347,176,257,365 and reversed signs in reverse order. For each ordered matrix entry pair add its two composable products with weight 1/2. This computes J(X,Y). Form U_XY=2J(X,J(X,Y))−J(J(X,X),Y), W=U_C J(A,B), then the trace of J(C,U_B U_A W−U_A U_B W). The sparse polynomial calculation in `glennie()` compares this entire expression in fourteen independent variables to the displayed polynomial with zero residual. This proves the identity off the sphere too. Only the squared norm outside the quaternion subalgebra survives.

Under a²+b²=c²+d²=‖H‖²+e²+f²=1, use 2|cd|≤1, (de+cf)²≤e²+f² and 4/27−t(1−t)²=(t−1/3)²(4/3−t) twice, at b² and e²+f². This gives |Q|≤4/27. Take a²=2/3, b²=1/3, c=d=1/√2, (e,f)=(d,c)/√3, H=√(2/3)e₄ with positive a,b for equality. Arbitrary H need not preserve the spin spectrum, so the extension is an algebraic identity.

## 5 · OPUS43 higher-distance QEC — MISSED_LEAP

The corrected #509 receipt supersedes two original novelty tags. Treat all 23 as N0. A feasible LP vector gives no SDP feasibility result. The K=1 purity convention does not descend from a general higher-rank code. I checked the stored data with independent polynomial expansions for MacWilliams and shadow, all 20 Farkas combinations, all three LP controls, all 81 PSD blocks by rational Schur elimination and all three full negative dual identities. The following proof eliminates the need to trust a block-diagonalization formula for those G1-only certificates.

**Moment and symmetry.** Put D=qⁿ, ρ=P/K, and use an orthogonal Weyl basis W_a with W₀=I and W_{−a}=W_a†, Hermitian Paulis in the binary case. Write f(a)=Tr(ρW_a). Take the real Gram matrix of f(−a)W_a in the form Tr(ρX†Y). Its diagonal and column zero equal |f(a)|². Summing the vectors gives Dρ by orthogonal expansion. Hence row sums are (D/K)|f(a)|² using ρ²=ρ/K. Weight sums on the diagonal are A_i.

Average this matrix by simultaneous permutations of sites and, independently, all nonzero letters at each site. PSD, diagonal, zero column and row sums survive. Orbits record weights i,j, common occupied sites t, and equal occupied sites p. The third weight is k=i+j−t−p. Swapping rows and columns preserves real entries. For qubits, odd t−p gives an imaginary Pauli product and zero real entry. On the remaining entries the three Paulis commute and the cyclic relabelling (a,b)↦(−b,a−b) preserves their triple trace sign. For qutrits choose the phase convention W_a W_b=ω^{[a,b]/2}W_{a+b} with the alternating form over F₃. The real entry is
$$
 \Re\{f(a)f(-b)f(b-a)\,\omega^{-[a,b]/2}\}.
$$
The same relabelling cycles the three factors and preserves the alternating form. It bijects the respective orbit sets, preserving the count of sites with three distinct letters among 0,a,b. That count is t−p. Thus the averaged entries use the sorted triple of weights and t−p in both settings. The code verifies the qutrit local transformation on all 81 pairs. **Do not zero odd t−p for qutrits.** This justifies a qutrit G1 relaxation despite the smaller Clifford group. The permutation average need not be physically realized. Extra constraints sensitive to the group law require separate justification.

**Tensor compression.** Let l=q²−1. Track (i,j,t,p) by (x,y,z,e). On a single site use the zero letter as a unit vector and the average of nonzero letters as u. Contraction of two u's against the entry markers gives H=z(e+l−1)/l after removing xy. For block (a,k) take a contrast sites with vector (e₁−e₂)/√(2l), k−a pairs with (e₀⊗u−u⊗e₀)/√2, and n+a−2k free sites with vector e₀+xu on the left, e₀+yu on the right. Count the fixed weights of contrast sites and pairs as well. Multiplication of the single-site sums gives
$$
 [xyz(e-1)/l]^a [xy(H-1)]^{k-a} [1+x+y+xyH]^{n+a-2k}.
$$
Substitute each marker monomial's orbit entry, collecting by the x,y powers starting at k. This is a compression to the coefficient vectors of the tensor product, hence PSD. For orbit multiplicities use [1+l(x+y+xyz(e+l−1))]ⁿ. These are exactly the two polynomial loops in `qec()`. The binary dual checks annihilate every variable except the normalized constant, with strictly negative coefficient. No completeness of the family of compressions is needed. This proves a necessary condition only and gives no new qutrit exclusion.

## 6 · OPUS46 flag algebras — SHARPENABLE

The flag denominators count injections followed by two ordered disjoint unlabelled sets. In the maximization case the averaged quadratic term is asymptotically nonnegative and must be subtracted from B minus the objective. The source uses the right sign. I checked the model, product, PSD and blow-up logic, and focused on H04 and H06. The #510 receipt records separate statement-binding fixes. No claim here supersedes the stronger literature bounds already listed in the target.

**H04.** In a three-graph avoiding three edges on four vertices, let d_xy count edges at a pair. For an edge abc the sum d_ab+d_bc+d_ca is at most n. Each outside vertex supplies at most one further edge, since two would make the forbidden configuration. The four-vertex check enumerates all local patterns. Summing yields
$$
 9M^2/\binom n2 \le \sum d_{xy}^2\le nM
$$
for M edges. Hence M≤⌊n²(n−1)/18⌋ and the limiting upper bound is 1/3, strictly below 1666666677/5000000000. This is the elementary level of H04 and does not improve H05.

**H06.** In the AAB pattern let y be the mass of recursive part B. A tight 5-cycle meeting both parts would require each cyclic triple to have one or three B vertices. Subtraction modulo two forces the bit pattern to have period three, hence to be constant around five positions. This is also checked on all 30 mixed assignments. Finite truncations with empty bottom are free. Their limiting edge density for 0≤y<1 is
$$
 L(y)=3(1-y)^2y/(1-y^3)=3y(1-y)/(1+y+y^2).
$$
With r=√3, the gap (2r−3−L)(1+y+y²) equals 2r(y−(r−1)/2)². Thus the unique optimum in this pattern is 2√3−3. Approximate weights by integer part sizes at each fixed depth and then increase depth. The stored rational value is strictly smaller since (L+3)²<12 there. This upgrades the construction certificate only.

## 7 · OPUS50 Bell / NPA — SHARPENABLE

I checked the normal-form and Gram logic, the Hardy restriction and the DI objective in the problem builder. An expectation-zero projector C annihilates the state vector since ‖Cψ‖²=⟨C⟩. This explains the allowed Hardy terms and would fail for an arbitrary Hermitian zero-mean constraint. Use the erratum's N0 tags for B04–B07, consistent with physics0#45. The printed decimal slacks are not used in the proof below.

**One operator certificate for the entire known guessing curve.** Let a,b and c,d be the two parties' involutions, g=2E−I Eve's commuting involution. Set S=a(c+d)+b(c−d), X=(ab+ba)/2, Y=(cd+dc)/2, T=S+t·a·g for real scalar t. For u=t²/4 and R=(T²−4−t²)/4, the exact noncommutative reduction gives
$$
 (1+u)^2-R^2=X^2(1-u)^2+(1-X^2)(Y-u)^2.
$$
The verifier collects words by party while retaining order within a party, cancelling only adjacent equal involutions. X and Y commute and 1−X²=−(ab−ba)²/4 is PSD. Therefore T²≤8+2t². At s=⟨S⟩ in [2,2√2] put h=s/2 and x=√(2−h²). Choosing t=2x/h gives s+tx=√(8+2t²). For x>0 it follows that ⟨ag⟩≤x. At x=0 take the right derivative at t=0. The success probability is at most (1+x)/2.

For equality use cos θ|00⟩+sin θ|11⟩, cos 2θ=x, z=sin 2θ≥0, a=Z, b=X Pauli, c,d=(Z±zX)/h and g=I. The operators square to I since 1+z²=h². The ZZ and XX correlations are 1 and z, giving s=2h and ⟨ag⟩=x. Thus the curve is sharp even for a CHSH lower bound by monotonicity. The three stored sharp rational values are checked by squaring. This is a full-parameter operator certificate, with no claim that its polynomial degree fits the three original truncated moment matrices.

## 8 · OPUS51 / #3904 — ERROR_FOUND with a stronger theorem

I checked the coefficient conversion, the Lagrange and Pringsheim argument and the Laurent derivative in Theorem C. In the latter the proposed derivative has zero residue even when a leading recurrence coefficient vanishes. Two ancillary claims in the archive need restriction. The #511 receipt explicitly records both fixes.

* L5 may exclude zero only for the Taylor germ. At t=−1/2 and v=1/w, z=v²/D with D=v³+2v²+v/2−1/2 and F=D/(v³−v/2+1). Thus z has order two while the linear coefficient of F is 1/4. This gives a ramified branch at zero. It is accessible by continuing the rational parametrization along a path avoiding the finitely many exceptional fibers until the endpoint.
* The discriminant alone does not imply modulus dominance. In fact there is **exactly one crossover** for t<α. Write s=−t, B=s²+22s+1, C=22s²+22s+4, d³=s(4s+1)/4. By Vieta the positive real root times the squared nonreal modulus is d³. Evaluating the source cubic at d gives d(Bd−C). The leading coefficient is negative, so the real root dominates precisely when
$$
 B^3s(4s+1)-4C^3 =
 4s^8+265s^7-36706s^6-83201s^5-134408s^4-87337s^3-27386s^2-4223s-256>0.
$$
  Divide by s⁶ to obtain a strictly increasing function on s>0. The sign switches between 1 and 1000. At equality the moduli tie. The positive reciprocal can be a regular point of the principal branch even inside its convergence circle.

### Exact positivity set

For all real t,
$$
 f_n(t)=\sum_{k=0}^{\lfloor n/2\rfloor}t^k\binom{2n-k}{n+k}\binom nk>0
 \ \text{for every }n\ge0\quad\Longleftrightarrow\quad t\ge\alpha,
$$
where α is the negative root of p=(1+t)³−27t². **For α≤t<0 these numbers are moments of a positive measure supported on a compact positive interval.**

Write λ(w)=1/w+2+(1+t)w+tw². Binomial expansion gives f_n=CT λⁿ. For α<t<0 put c=cos θ and choose the first positive root r of
$$
 (1+t)r^2+2tcr^3=1.
$$
For c=1 the maximum of the left side occurs at r*=−(1+t)/(3t), and equals 1+p/(27t²)>1. For c≤1 the left side only increases at that same radius. On the first branch B₀=1+t+3tcr>0. Thus r(c) is smooth, positive and single valued. Along w=r(c)exp(iθ) the imaginary part of λ vanishes and its real value is L(c)=2+2c/r−tr². Implicit differentiation gives
$$
 r'=-tr^2/B_0,\qquad
 L'=\frac{2[(1+tcr^3)^2+t^2r^6(1-c^2)]}{r^3 B_0}>0
 \quad(-1<c<1).
$$
The numerator is a sum of squares, checked symbolically after using the radial equation. At c=−1, r is the unique maximizer of λ(−r) on r>0 because the sign of the derivative is the sign of 1−(1+t)r²+2tr³. Its maximum exceeds λ(−1)=0 since the derivative there is t<0. Hence every L is positive.

The contour winds once around zero. In the constant-term integral, the contribution from d log r cancels between the two halves, leaving
$$
 f_n=(2\pi)^{-1}\int_0^{2\pi} L(\cos\theta)^n\,d\theta.
$$
As t decreases to α, r stays bounded by r* and bounded away from zero uniformly near α by the radial equation. For each c the first root converges to the first root at α, double at c=1. Dominated convergence gives the same formula. The lower endpoint remains strictly positive by the same maximization. Nonnegative t is immediate from the binomial sum.

For completeness, below α put φ=wλ, g=wφ′−φ. The identity p−27t²g=(1+t+3tw)²(1+t−6tw) gives g<0 on w≥0 for −1<t<α, and direct coefficients do so for t≤−1. Hence w/φ maps the interval from zero to the first positive zero of φ increasingly onto the nonnegative ray, with nonvanishing derivative. Its inverse w(z) gives F=zw′/w by Lagrange inversion, regular along that ray. If F were entire then w=z exp∫₀ᶻ(F−1)/s ds would be entire and bounded by the cubic root bound outside the unit disc, contradicting w′(0)=1. The finite radius and regular positive ray contradict Pringsheim after removal of any finite prefix for either eventual sign. Both strict signs recur. This completes necessity without any dominance assertion.

## 9 · OPUS52 Wave 2 — MISSED_LEAP

The use of B(n−1) in the telescoping functional is essential. The proof of the negative-V exclusion and the nonnegative tail identity is sound under Theorem 1's hypotheses. As in the #512 receipt, restrict algorithmic halting claims to effectively comparable data such as real algebraic inputs, and begin the renewal prefix at the actual tail cutoff. These are separate from the analytic theorem.

**Sharp logarithmic rate.** In the original theorem’s q₀=1/27 regime let a(n)∼κ/nʲ. Here κ>0 and j=1 or 2 by rationality and the n⁻² lower bound. Every ultimately positive solution satisfies
$$
 \log(3^nf(n))\sim-\frac{\kappa^{1/3}}{1-j/3}\,n^{1-j/3}.
$$
There exists such a solution whenever Q is eventually positive under the theorem's assumptions.

Indeed put x=g=3ⁿf, y=−Δg, z=V, b=B(n−1), a=1−27Q−b. Then (X,Y,Z) at the next step equals (x−y,y−z−bx,z−ax). On a positive tail z decreases. If z ever became negative, double summation would give a quadratic with negative leading coefficient plus the kernel (n−1−k)[b(k)−(n−2−k)a(k)/2] times x(k). Only a bounded number of final terms can be positive since b/a is bounded. Their total is at most o(1) times the previous running maximum since b→0. This first bounds that maximum and then contradicts positivity. Thus z>0. Convexity and ∑ax<∞ force y≥0, since a≥K/n² excludes linear growth. Consequently 0≤y≤x and 0≤z≤y.

Conversely the inverse step has x=(X+Y+Z)/(27Q), y=Y+Z+(a+b)x and z=Z+ax. It preserves the closed positive octant on a sufficiently late tail when Q>0. Pull back any nonnegative nonzero terminal state and normalize at a fixed tail start. Compactness gives a limit nonzero orbit nonnegative at every time. Invertibility and the formula for x imply x>0. Extend back by Q≠0.

Set h=a^{1/3} and L=x+y/h+z/h². At unchanged h the next value is exactly (1−h)L−bx/h. Since b=O(a), the last term is O(h²)L. Replacing h by its next value costs relative O(1/n)=o(h) by the rational expansion and nonnegativity. Therefore Δ log L=−h+o(h). Sum and use x≤L≤(1+1/h+1/h²)x, whose logarithmic cost is O(log n). This proves the claimed constant, improving the original faster-than-any-power upper estimate. The verifier checks the forward and inverse identities, power exponents and an everywhere-positive Q example.

## 10 · OPUS54 Conjecture 3.3 — ERROR_FOUND with a stronger theorem

**The main necessity result survives.** The statement and witnesses are in §§1–9 and the order comparison in the original verifier around line 1251. I distinguish the original defects from the patched #515 release.

1. For the indicial cubic τ³−sτ−C with s=3t², three real roots with multiplicity require **both** −2t³≤C≤2t³, by evaluation at the extrema ±t. At s=2,C=4 the discriminant is −400 even though the lower condition holds. At t=C=0 the root is triple. For a concrete boundary take y=n+1, P=−1/3−1/(9y²), Q=(1+y⁻²+y⁻³)/27. Then p₂=−1/9, p₃=2/9, q₃=−1/27, giving s=C=0. This repairs the description, leaving strict failure unchanged.
2. The universal coupling-product orders in §8.2 do not follow. In W8, k=3/2, β₁=9/4, α₁=−9/8. In the square-root scaling the leading coefficients of N₀₂ and N₂₁ in 1/n are −μ₁=8/9 and β₁−2α₁/k=15/4. The latter entry is multiplied by h of order n⁻¹ᐟ². Thus the refined block-norm product has order n⁻⁵ᐟ², not O(n⁻³). The later individual bounds suffice.
3. Python false compares equal to integer zero. W6 has order zero and the original failure branch compares by equality alone. Require exact integer type before comparison. The #515 receipt documents rejection of all three affected substitutions, and the patched audit tree corrects the prose.

### Exact positive-ray dichotomy on the failure side

Retain the original hypotheses on P,Q, including Q(n)≠0, and suppose (II) fails. **An ultimately positive solution exists if and only if Q is eventually positive. In that event the set of such initial data is precisely one open ray on a line.** For eventually negative Q no nonzero solution is eventually of either weak sign. This uses the strict failure side only. It does not decide positivity at every early index.

Here are details of the reduction and the extra argument. For Q→−∞ use the source's comparison with P≤1, Q≤−L for L>3. Starting with three nonnegative entries, three substitutions bound the sixth by −(L−3)f₂−(L−2)f₁−2Lf₀, strictly negative for a nonzero state. Otherwise use the real coordinate r and a conjugate pair represented by w in the source's dominant-pair lemma. Write L=|λ|, δ=L−|ρ|. The update has diagonal ρ,λ with coordinate errors at most ε(|r|+|w|). We need ε=o(δ), ∑δ/L divergent, and positive angles ψ=arg λ with limsup ψ<π/2, with ∑ψ divergent and ε=o(Lψ).

**Regime check.** Write e for the first exponent of Q−R_P and use the original §1 definitions of the threshold. The following reductions account for every bounded failure.

* For e=0 the limiting cubic has one simple real z left of its smaller critical point and a conjugate pair u±iv. With s=√(1+3p₀), a=(1+s)/3, r₀=a³−a²−p₀a, the identity 27(r₀+p₀³)=(1+s)²s³(s−2) implies χ(−p₀)>0. Hence z<−p₀, u=(1−z)/2>0 and |u+iv|²−z²=−p₀−z>0. Constant eigenvectors (1,λ,λ²) give an o(1) perturbation. The argument includes z=0.
* In the triple-root cases use g=3ⁿf, Δ³g=A g+BΔg with A=9P+27Q+2 and B=9P+3. For e=−1 or −2, A∼−κnᵉ, κ>0. Put h=κ^{1/3}n^{e/3}. In (g,Δg/h,Δ²g/h²) the matrix is I+hM+o(h), where M has superdiagonal ones and bottom row (−1,0,0). Indeed B/h²→0 (e=−2 requires B=O(n⁻²)) and 1/n=o(h). The roots of λ³=−1 give gap ∼3h/2 and angle ∼√3 h/2.
* For triple-root e=−3 use (g,nΔg,n²Δ²g). The coefficient of 1/n has rows (0,1,0),(0,1,1),(9p₃+27q₃,9p₂,2). On shifting γ=1+τ the cubic above has s=1+9p₂ and C=9p₂+9p₃+27q₃. Strict failure gives C<−2t³. The real root is below −2t and the pair has positive real part in τ. Both gap and angle have positive leading constants over n, with error O(n⁻²). In these first three regimes the observable after positive rescaling is r+2 Re w.
* In the double-root case k=3−1/a>0 and g=f/aⁿ. Write β=(P−p₀)/a² and α=((P−p₀)a+Q−r₀)/a³. Then Δ³g=−kΔ²g+βΔg+αg. In u=g+Δg/k, v=Δg+Δ²g/k, φ=Δ²g the next state is (u+v,v+J/k,(1−k)φ+J) with J=β(v−φ/k)+α(u−v/k+φ/k²). Substitute u=Y₀, v=Y₁−μY₂, φ=Y₂+νY₀ where μ=−β/k³+α/k⁴ and ν=α/k. These formulas give the §8 estimates by multiplication, using β'=β+O(n⁻²) and α'=α+O(n^{e−1}), primes denoting next index.

For clarity, with x=1/n the refined first row is (1,1,−μ). The last row is obtained from φ′ by subtracting ν′ times the first row. Its entries are
$$
 ((1-k+B_p)\nu+\alpha-\nu',\quad B_v-\nu',\quad 1-k+B_p-(B_v-\nu')\mu),
\quad B_p=-\beta/k+\alpha/k^2,\quad B_v=\beta-\alpha/k.
$$
The middle row is the row of v′ plus μ′ times this last row. Thus N₁₂=O(x²), N₂₀=O(x^{1-e}), N₂₁=O(x). In the following two scalings put r=n^m Y₂.

* For e=−2, m=1/2, slow variables (Y₀,nY₁) give the matrix \(I+x\left(\begin{smallmatrix}0&1\\\alpha_2/k&1+\beta_1/k\end{smallmatrix}\right)+O(x^2)\). Its correction discriminant is 4s(q₂+b)/(a⁴k²)<0 with b as in §1 of the source. Cross terms are O(n⁻³ᐟ²).
* For e=−1, m=1/4, η²=−α₁/k, use (Y₀,Y₁/(η√x)). The block is I plus a rotation generator of upper entry η√x and diagonal corrections (0,cx) with c=1/2+β₁/k+η²/k, up to O(x^{3/2}). Conjugating by I−c√x times the exchange matrix divided by 4η equalizes those corrections at cx/2. The next-index change costs O(x^{3/2}). Cross terms are O(n⁻⁵ᐟ⁴).

In both double-root cases the angle is of order x or √x respectively. The gap tends to 1−|1−k|>0 for a<1. At a=1 the respective gap coefficients of x are −p₁/4 and −p₁/4−α₁/8, both positive. These follow by multiplying N₂₂ by (1+x)^m and taking moduli. Thus the actual error bounds suffice. The observable is
$$
 g=(1+\nu/k^2)Y_0-Y_1/k+(\mu/k+1/k^2)n^{-m}r.
$$
Its leading slow contribution is 2 Re w with an o(|w|) correction.

**Existence of the exceptional line.** For ε≤δ/8 the cone |w|≥|r| maps strictly inside itself away from zero. Inside, |w| grows by at least L−δ/4 and |r|/|w| tends to zero by the affine contraction with factor 1−δ/(2L) and additive o(δ/L). The argument increments are ψ+o(ψ), so eventually positive and less than 2π/3. The lifted angle crosses each successive positive and negative cosine arc of width 2π/3. Thus both strict signs recur. Two independent trajectories staying outside would have a nonzero linear combination with r=0 at the start. It would be inside forever, whereas each outside trajectory grows at most by L−3δ/4 in |r|. The product of the growth ratios tends to zero, a contradiction.

Conversely pull the terminal vector (1,0) back through the invertible system to a fixed late start, normalize there and take a convergent subsequence as the terminal time grows. Each fixed iterate of its limit satisfies |w|≤|r|. Equality would force strict entry next step. This gives exactly one avoiding line. On it |w|/|r|→0. Indeed for any fixed threshold u>0, while the ratio is at least u it grows by a factor at least
$$
 \frac{L-2\varepsilon/u}{L-\delta+2\varepsilon}\ge1+\delta/(2L)
$$
eventually, impossible on this line. Thresholds above one need no test.

**Orientation and observability.** Use a real basis whose first vector is (1,w/r) on that line and whose remaining two vectors are the coordinate plane. The matrix is block upper triangular between consecutive such bases. Its plane block differs from multiplication by λ by O(ε), so has positive determinant. The basis changes in the original reductions have eventually constant orientation (fixed invertible factors, positive scales and invertible near-identity factors). Thus the scalar multiplier on the line has sign det(companion)=sign Q, even for a zero limiting real eigenvalue. The verifier checks the cleared two-dimensional determinant identity.

In the double-root cases one needs **o(n^{-m})** for the ratio. In the slow two-vector equation let b_n be the column from r, of order O(n^{-1-m}). Its entries are convergent series in fractional powers of 1/n, so b_{n+1}−b_n=O(n^{-2-m}). Replace the slow vector by itself plus b_n r/k. The leading forcing cancels because \(b_n+(1-k)b_n/k-b_n/k=0\). The remaining column is o(n^{-1-m}) since the slow block tends to I and the fast entry tends to 1−k. The plane error is still o(δ). The previous ratio argument now works with threshold u n^{-m} for any u>0. Above it the forcing divided by the ratio is o(δ), and the threshold decreases. The new ratio must therefore be o(n^{-m}), as must the old one. Consequently g/r∼n^{-m}/k²>0. In the other regimes g/r→1. The exceptional solution has eventual successive sign ratio sign Q. This proves the dichotomy including the negative and zero-limit boundaries.

## 11 · OPUS55 Huang–Rao — ERROR_FOUND

The directory contains a draft and exploratory code. The two final verifier filenames cited by the draft are absent. The log tail records an interrupted search. I read the two-cover loop and outside-shift branch search. The following repair is self-contained. The separate ASTRA57 study behind #514 already flags the tetrahedron and proves a broader result. The error is in the earlier draft.

**False inference.** All four triples on four points have empty intersection while every three have one common point. To repair Lemma 1 take a minimal empty-intersection subfamily. Each member misses a witness contained in every other member. The witnesses are distinct, so at most four members occur. Four force the tetrahedron with six pair covers. Three pairwise-intersecting triples with empty core use at most six vertices. Every two-cover lies in their union. Fixing the first triple as 012, the verifier exhausts the remaining two on eight vertices and counts all covers. The sharp maximum is seven. In every equality case **exactly the original three triples** meet all seven pairs. Testing eight vertices also handles any outside labels since only the membership inside the union matters and at least two spare labels are available. Explicitly the seven-pair graph is K₂,₃ plus one edge in its three-side. Its three-element vertex covers are the full three-side or the two-side with either end of that edge.

**Threshold proof without saturation.** A common point gives the star bound. If the covering number is three, the triples avoiding y have empty intersection. The link at y consists of their pair covers. This gives degree at most seven. For n=8 a high y needs equality, so exactly three triples avoid it, and there are ten triples total. Five high degrees would require 35 incidences, exceeding 30. For n≥9 seven cannot be high.

If xy is a two-cover with neither point common, the residual pair families A,B from triples containing just x or just y are nonempty and cross-intersecting. Outside xy, a high z requires deg_A(z)+deg_B(z)≥n−2≥6, since at most one triple xyz contributes. One of those degrees is at least three. Then every opposite edge must contain z. If three outside vertices were high, two would have high link degree on the same side. The opposite family would consist only of their pair. At the third vertex the other degree is at most n−3, a contradiction. Thus at most four points are high. At n=7 all triples on five points have degree six there, proving sharpness. The independent unshifted search on 56 triples includes or excludes a still-available triple incident to a deficient point and prunes only by impossible remaining degrees. At rank two, two intersecting edges force either a common center or the triangle, giving the draft's claim.

## 12 · OPUS58 Kneser–Poulsen — ERROR_FOUND

**C1 converse.** In dimension three take p_i=i e₁ for 0≤i≤4. The final points in order are 0,4e₁,4e₂,4e₃,4(1,1,1). Every distance strictly increases. The initial, final and joint affine ranks are 1,3,4. For any affine map A the residuals p′−Ap require dimension at least three. In general the minimum residual dimension equals **joint rank minus initial rank**. Translate one pair to zero, project the joint span onto the initial span and choose a linear section. The vertical kernel contains all residuals for the resulting map, extended arbitrarily off the initial span. Conversely a graph plus h vertical dimensions has dimension at most initial rank plus h. The claimed two-plane equivalence with joint rank≤d+2 therefore needs full initial rank or a changed bound.

**Lemma 3.4 boundary.** The radial pushforward need not have a density. With centers ±e₁ and squared radii 2 in the d=3, D=7 lift, the wall has six free dimensions, projected dimension zero and normalized volume (1+u)³ near zero. The radial measure is δ₀. In general use the pushforward measure, zero for the empty polyhedron, δ₀ for the nonempty zero-dimensional factor, and the stated polar density otherwise. This also handles negative disk parameter by using the positive-part kernel on the entire measure. A zero projected normal imposes either no constraint or an empty wall and should be removed before dividing by its norm.

I checked the ownership polynomial cyclic sum by coefficient extraction. The barycentric interpretation requires a nondegenerate triangle. The wall argument uses common squared-radius shifts, propagation of **triple intersections**, and positivity after distributional differentiation. The disk influence alone does not propagate. With b free dimensions the kth derivative of the kernel is positive for b≥2k−1 and a positive atom at b=2k−2. In the radial alternative nondecreasing radial density supplies one derivative and the same argument needs b≥2k−4. At the next lower free dimension only the ordinary derivative **away from zero** is given by the negative power expression. Its singular extension is not an integrable density. For a polytope strictly inside the disk there is no endpoint singularity, so the source's local negative example works. None of this proves unrestricted KP. The patched #516 tree at §3 and §6 has the measure and residual fixes, and supplies the missing wall flux justification. Do not reuse the original draft's open-status sentence about strictness.

## 13 · OPUS60 Jung–Lew — MISSED_LEAP

The archived Gale and primal scripts use different rank witnesses. The #518 receipt and PR text extend the original dimension-eight result to a reduced dimension-nine list and give the dimension-13 split obstruction. I independently obtain the following rule. It uses no stored classification table.

### Classification through dimension 16

Apply the usual small-graph and singleton reductions first. For N≤d+1 require completeness, for d=1 require connectivity, and otherwise delete singleton parts while lowering d by one. In the remaining graph let a₁≥⋯≥a_k≥2, N=Σa_i, m=N−d−1, T(x)=x(x+1)/2, c=Σ T(a_i−1). Write
$$
 z_{ij}=(a_i+a_j-m)_+,\qquad t_{ijk}=(a_i+a_j+a_k-2m)_+.
$$
For every reduced dimension 2≤d≤16 and N≥d+2, **generic d-rigidity is equivalent to all four tests**.

1. Maxwell gives c≤T(m).
2. Every pair satisfies T(z_ij)≤a_i+a_j.
3. On every triple, the sum of the three T(z_ij) minus T(t_ijk) is at most the sum of the three part sizes.
4. The largest part passes the star inequality
$$
 \sum_{j>1}\max(0,T(z_{1j})-a_j)\le a_1.
$$

All tests are necessary in every dimension. The pair test is redundant given the star test and ordering, but useful computationally. Sufficiency in arbitrary dimension for arbitrary numbers of parts is not asserted.

### Proof of the rank reduction and the exact triple rule

For an affinely spanning framework let X be an N-by-m basis of the kernel of the transpose of the augmented point matrix. Equilibrium stresses are symmetric matrices with zero row sums, annihilating the point columns and supported off-diagonally on edges. They are uniquely XSXᵀ with S symmetric and equations \(x_u^TSx_v=0\) on same-part pairs. Conversely every such S gives a stress, the diagonal being forced by row sums. Thus the shortfall of rigidity rank from dN−d(d+1)/2 is c minus the dimension of the span of the same-part symmetric products. This follows by subtracting the stress dimension T(m) minus that span dimension from the edge count.

One can take the rows x_u completely generic and uncentered. Generically deleting any one row leaves rank m. The nullspace of Xᵀ then contains a vector with every entry nonzero, since no coordinate vanishes identically and finitely many proper subspaces cannot cover it. Rescale rows by that vector. The orthogonal complement now contains the ones column and yields an augmented point matrix. Row scaling preserves all row dependencies up to invertible rescaling of each equation. Nonzero minors are open polynomial conditions. This proves the equality of maximal ranks and justifies the modular witnesses. It also proves the singleton rule here, because singleton rows supply no equations and removing one with d lowered leaves m unchanged. With no singletons Maxwell forces a_i≤m, since a part of size m+1 uses the whole budget and a solitary part violates Maxwell.

**General dimension formula.** Take generic subspaces L_i of dimensions a_i in m-space. For a subset I define
$$
 W_I=\ker\left(\bigoplus_{i\in I}\operatorname{Sym}^2 L_i
 \ \xrightarrow{\ \mathrm{sum}\ }\ \operatorname{Sym}^2\mathbb R^m\right).
$$
Then the exact generic rigidity rank shortfall is
$$
 \boxed{\max_{I}\left(\dim W_I-\sum_{i\in I}a_i\right)}.
$$
Include the empty subset. To prove it, choose a basis of each L_i as the rows in that part. Its off-diagonal products span exactly the tensors with vanishing diagonal in this basis. This imposes a_i equations on component i, each evaluating the tensor on a square of a dual basis vector. For a current space of relations supported in I, denote its dimension by w(I). One more generic square on component i changes this to
$$
 \max\{w(I)-1,w(I\setminus\{i\})\}.
$$
Indeed the component either vanishes identically, or some tensor has a nonzero quadratic evaluation by polarization. Avoid its proper zero set. There are only finitely many subsets, and the new covector can simultaneously remain independent of the previous ones. A full dual basis corresponds to a primal basis. Iterating the update from all parts amounts either to paying one dimension per equation of a retained part or dropping the part at its first equation. Dropping later can never help. This yields exactly the displayed maximum. It also explains why replacing off-diagonal products by the entire symmetric squares without charging the diagonal equations could give an incorrect converse.

For two spaces A,B, the intersection of their symmetric squares is the symmetric square of their intersection, by using an adapted basis. Thus w=T(z). The pair test follows. For three spaces A,B,C put D=C∩(A+B), with dimension l, x=dim(C∩A), y=dim(C∩B), t=dim(A∩B∩C). The overlap of Sym²C with Sym²A+Sym²B is the kernel on Sym²D of the mixed projection to
$$
 ((A+B)/B)\otimes((A+B)/A).
$$
This follows by splitting A+B into the common space and two complements. Only products between the two complements are omitted. On D the two projection dual images have dimensions l−y and l−x, and intersect in dimension h=l−x−y+t, since the common kernel of the two projections has dimension t. Their products have dimension
$$
 (l-y)(l-x)-\binom h2.
$$
In a basis adapted to their intersection the only repetitions are interchanged pairs from the common h-space. Subtracting from T(l) gives T(x)+T(y)−T(t)+ht. Generically t>0 forces h=0 by the dimension formulas, since then l=dim C and both pair overlaps are positive. Hence the total three-space relation dimension is the sum of the pair T(z) minus T(t). This proves the triple test and sufficiency of the subset tests for at most three parts, in every dimension.

For the star, take relations supported on {1,j} separately. They are independent across leaves because of their distinct leaf components. Keep only leaves for which T(z₁ⱼ)>a_j, and apply the dimension formula to this subset plus its center. This proves necessity.

**An infinite family beyond the older tests.** For integer j≥3 take one part of size 9j−1 and j parts of size 6, in dimension 6j−2. Then m=9j, surplus T(m)−c=3j−1. Each large-small intersection has dimension five and small-small intersections vanish. All pair and triple tests pass, but the star exceeds its budget by one. In fact the exact deficiency is one. The large space is a hyperplane H and the smaller spaces form a direct sum generically since 6j≤m. Contract by a normal covector to H. Its kernel on symmetric tensors is Sym²H and its restriction to a small space's symmetric square surjects onto that space, by choosing a basis with one vector outside H. Hence in any relation the small terms must individually lie in the kernel. For a subset containing the center and r leaves w=15r, otherwise w=0. The maximum formula gives one. The verifier checks the symbolic counts and a rank witness at j=3.

**New boundary example.** At d=16 take (17,8,6,5), m=19. The three center overlaps have dimensions 6,4,3 and T-values 21,10,6. Their sum 37 exceeds N=36. Every triple passes. Maxwell surplus is one, and a bipartition with both sides larger than d+1 can only have sizes 18 and 18, for at most one split stress. The Gale rank witness is 188 of 189, making the generic deficiency exactly one. The same star argument recovers the shipped (17,7,4,4) in d=13 with a matching lower rank witness.

### Why the finite computation proves the classification

For N≥max(7,binom(d+2,2)), the source's merging argument suffices. A part of size at least d+1 leaves at least d+1 others by Maxwell. Otherwise collect parts until reaching d+1, using at most 2d vertices. At least d+1 remain. For the resulting bipartition both sizes are ≤m, and its sole pair test is binom(d+2,2)≤N. The two-space proof above gives rigidity. Splitting parts adds edges. This avoids any reliance on an unpublished rigidity characterization.

For smaller N, the verifier proceeds by increasing d, N and then number of parts. Its only positive shortcuts are adding a vertex of degree at least d to a rigid deletion, splitting a rigid merged part, and the proved two- or three-space rule. For vertex addition, subtract a trivial infinitesimal motion on the old graph. The new velocity is orthogonal to d generically independent neighbor directions, hence vanishes. The degree is N−a_i≥d+1. All other positive answers use explicit Gale witnesses. Negative answers require a failed necessary test.

For reproducibility, the algorithm in function windows groups nonincreasing partitions by the first two sizes a,b. The memoized count ways(L,b,B) chooses the next part s from 2 through min(b,L), recursing with L−s, cap s and budget B−binom(s,2). A negative budget contributes zero before the empty-tail base case. Capping the budget by binom(L,2) is exact. The lower cost bound floor(L/2) follows termwise. The pair deficit is increasing with the pair sum once it can be positive, so a+b tests all pairs. For a≥3 the largest-part deletion costs at most
$$
 \binom a2+\binom b2-a+1+\lfloor L(b-1)/2\rfloor.
$$
If this fits the new budget, even the old pair sum passes at m−1, and neither a nor a−1 can head a previous exception at N−1, the entire group extends rigid deletions. Otherwise the program expands all feasible tails. Thus the large counts are **partition counts proved by recursion**, not claims to have separately row-reduced billions of matrices. The exception sets are filled only by failed triple or star inequalities. The known-status lookup for a merge has fewer parts, and its skipped groups were already established by deletions. There is no use of an unproved entry to certify itself.

An independent generating-function check counts the window again for each (N,d). In the product
$$
 \prod_{s=2}^{152}(1-X^s Y^{\binom s2})^{-1}
$$
take the coefficient of Xᴺ and sum the coefficients through degree T(m) in Y. The verifier uses increasing-degree unbounded-part updates at Y=2¹⁵⁴. No digit carries occur since all partitions of N≤152 together are bounded by the number of compositions, at most 2¹⁵¹ for positive N. Masking and reduction modulo Y−1 recover the partial sum exactly. The product allows all part sizes because Maxwell already excludes parts larger than m. This checks every grouped window total without using the deletion shortcut or the partition recursion.

For each residual witness the largest part is a coordinate frame. Its equations pivot on the corresponding off-diagonal columns, which are deleted. Remaining integer coordinates come from the first two bytes of SHA-256 of the decimal row and column indices separated by a comma. A full row rank modulo 65521, prime by trial division, implies a nonzero integer minor. A deficient sample would stop verification. It is never used to infer generic deficiency. The verifier compares totals only after the mathematical decisions, and outputs digests of the sorted additional exceptions.

| d | Maxwell window | pair failures | further flexible | residual modular witnesses |
|---:|---:|---:|---:|---:|
|2|2|0|0|0|
|3|9|0|0|0|
|4|78|3|0|0|
|5|503|12|0|1|
|6|2,744|36|0|4|
|7|14,386|87|0|8|
|8|74,255|190|1|16|
|9|384,575|379|4|26|
|10|2,009,875|704|11|45|
|11|10,615,530|1,246|22|72|
|12|56,627,218|2,138|45|109|
|13|304,790,690|3,541|87|157|
|14|1,653,652,276|5,678|157|223|
|15|9,035,811,640|8,914|256|321|
|16|49,686,252,284|13,734|432|438|

## PR order and verification record

1. **math0 #518 follow-up.** Publish the subset-dimension formula, exact all-dimension triple theorem, star inequality and classification through 16 together. Require a separate reader for the diagonal-restriction proof and the grouped enumeration before treating the extension as reviewed.
2. **math0 #511 follow-up.** Add the contour proof for the full real positivity range and the unique dominance crossover. Keep the corrected finite-nonzero sheet qualification.
3. **math0 #515 and #512.** Add the positive-ray dichotomy and sharp tail rate after a separate analytic review of the fast-coordinate shear. Preserve the release's effective-input restriction.
4. **math0 #509.** Add the direct G1 compression proof and narrowly scoped qutrit extension. Keep the published numerical bounds and N0 labels unchanged.
5. **Local corrections and smaller supplements.** Correct V22 before reuse. Harden the I1 gate. Give the binary portal theorem its own statement. Treat the Glennie, flag and Bell identities as compact certificate upgrades. Retain the repaired #514 and #516 bundles instead of reissuing the older drafts.

Release comparisons used the sibling ship receipts for QEC higher distance, hypergraph flags, NC SOS Bell, Hagihara #3904 and both Conjecture 3.3 stages, HR3519 and KP599, the in-directory JL and portal receipts, and the local comparison trees for #511, #514, #515 and #516. The original run manifests and R4 receipts describe their own checks. The following values apply only to this second look.

Run in place with PYTHONDONTWRITEBYTECODE=1. The script uses the two V22 code JSONs, I1/I2 fixture and test source, GR-QC theorem ledger, QEC certificates, H04/H06, C01–C03, the #3904 alpha bracket and the OPUS54 W6 source and data. Preserve the sibling layout.

| Python flags | Exit | stderr bytes | stdout |
|---|---:|---:|---|
| -I -B | 0 | 0 | baseline |
| -I -O -B | 0 | 0 | byte-identical |
| -I -B -W error | 0 | 0 | byte-identical |

PYCACHE=0 in the output tree. SHA-256 values follow.

- verify_batch4_secondlook.py — 5d840b5e37ba572526d152f2cdbc3a3d72cd26552b1fd5d9f68d8d128f36796f
- stdout — 05842dfa8dc2f00009f1f911689c9e3f3bdb7f6cdc73e1dd4693eb6a9254924f
