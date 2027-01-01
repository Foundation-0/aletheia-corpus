# Exact limits of cancellation, projection and attention folding

Astra-theory · Phase 1. The models here are finite matrices, a scalar observation, and a specified shell balance. All norms on operators are spectral unless marked. The replay uses the G2 and G3 maps and their adjacent Python sources in `../grok47_blitz_lpi482/`. Verification commands are at the end.

## 1. Retracing and transient growth are different experiments

### Finite retracing

Take any invertible real U, diagonal D with entries in (0,1], R = U⁻¹DU and M = RD. Congruence of I−TTᵀ by U proves the following exact tests in every dimension, including repeated rates.

* ‖R‖ ≤ 1 iff UUᵀ − DUUᵀD is positive semidefinite.
* ‖M‖ ≤ 1 iff UUᵀ − DUD²UᵀD is positive semidefinite.

Thus R contracts in the weak sense whenever the first test passes, and then M passes too. R = D iff [D,U] = 0. At zero viscosity both are I. With D = exp(−νA), small positive ν produces strict R expansion iff AUUᵀ + UUᵀA has a negative direction. Indeed the first defect is the integral from 0 to ν of the congruences of this last matrix by exp(−tA). A negative direction persists initially, and a semidefinite matrix gives contraction for all ν. The first derivative of M at zero is −(U⁻¹AU + A), so a negative direction of its negated symmetric derivative likewise suffices for initial gain.

For any 2×2 U with rows u,v and D = diag(x,y), the first test becomes
`(1−x²)(1−y²)‖u‖²‖v‖² ≥ (1−xy)²(u·v)²`
by the determinant test. For M replace each entry (1−dᵢdⱼ)⟨uᵢ,uⱼ⟩ by ⟨uᵢ,(I−dᵢdⱼ D²)uⱼ⟩ and take the same determinant. Both diagonals are nonnegative.

For U = I+sE₁₂ the off-diagonal entries of R and M are s(x−y) and sy(x−y). The determinant of I−TᵀT for triangular T with diagonal p,q and upper entry h is (1−p²)(1−q²)−h². Thus for x ≠ y the exact expansion condition is s² > Q, where

    Q_R = (1−x²)(1−y²)/(x−y)²
    Q_M = Q_R (1+x²)(1+y²)/y².

With x=1/2,y=1/4 this gives 45/4 and 3825/16. At s=3 both contract strictly. At s=15 only R expands. With x=exp(−νa),y=exp(−νb) for distinct positive a,b, the limits are 4ab/(a−b)² and four times that. Equality at the limiting R threshold yields contraction by the integral argument. Equal rates erase the shear term.

For a whole block of shears U = [[I,sB],[0,I]], D = diag(X,Y) with rates strictly below one, put C = XB−BY. For triangular blocks T = [[P,sH],[0,Q]], diagonal P,Q, the Schur complement in I−TᵀT gives

    ‖T‖ ≤ 1   iff   |s| ‖(I−P²)^(-1/2) H (I−Q²)^(-1/2)‖ ≤ 1.

Use (X,C,Y) for R and (X²,CY,Y²) for M. This is a singular-value threshold, so multiple subcritical entries can cooperate. Two equal normalized entries 4/5 in one row give norm 4√2/5 > 1. The original congruence tests cover neutral rates.

### Generator, including the full continuous Kreiss constant

Let L = S−νA, A positive diagonal, ν≥0. The energy derivative at a unit v is 2v* (sym S−νA)v. Hence ω>0 iff ν < λmax(A^(-1/2) sym(S) A^(-1/2)). If this fails the whole semigroup contracts by the same inequality along every orbit. For a real off-diagonal pair S₁₂=c,S₂₁=e the threshold is |c+e|/(2√(ab)). Strict spectral stability for ν>0 additionally requires ν²ab>ce by trace and determinant. Pure skew has no gain. Strict triangular shear with positive damping always has stable spectrum.

Take e=0, p=νa,q=νb, c now the absolute upper entry, ν>0. The maximum transferred amplitude Γ is the maximum of c|exp(−pt)−exp(−qt)|/|q−p|, at t=log(q/p)/(q−p), by differentiation. At p=q use ct exp(−pt) at t=1/p. Thus νΓ is constant. The Kreiss entry maximum is

    K₁₂ = sup_{Re z>0} Re(z) |[(zI−L)⁻¹]₁₂| = c/(√p+√q)².

The denominator |z+p||z+q| is smallest at zero imaginary part for fixed real part x. Differentiating x/((x+p)(x+q)) gives x=√(pq). For (a,b,c)=(1,4,3) this gives νK₁₂=1/3, νΓ=4^(−1/3)−4^(−4/3) and ω>0 exactly for ν<3/4.

**Full norm correction.** Let m=p+q, δ=√((p−q)²+c²), F=m²+c². Then

    K = sup Re(z) ‖(zI−L)⁻¹‖
      = 1                                      if c² ≤ 4pq,
        F / (2c√(pq) + mδ)                     otherwise.

Indeed entrywise modulus domination by the nonnegative real-axis resolvent (after a sign change) bounds the complex norm by the real one, by applying it to |v|. Set h=1/x. The reciprocal of K is the infimum over h≥0 of the smallest singular value of I−hL. Trace and determinant of its Gram matrix give
`(√((2+mh)²+c²h²)−δh)/2`.
This is convex with initial derivative (m−δ)/2. When negative its derivative vanishes at h=2(cδ/(2√(pq))−m)/F. Substitution proves the formula. In particular νK approaches 1/3 as ν decreases to zero in G2, but at ν=1 it equals 1.

For **any** strictly stable L, including both off-diagonal entries, an exact dimension-independent variational formula is

    K⁻² = 1 − sup_{‖v‖=1} (Re w)_+² / (‖Lv‖² − (Im w)²),    w=v*Lv.

Minimize ‖v−hLv+iηv‖² over η real and h≥0. First η=h Im w, then minimize the scalar quadratic in h. Its quadratic coefficient is positive since a zero would give an imaginary eigenvalue. This proves the identity with complex unit vectors. It reduces to K=1 for dissipative generators. For triangular S every resolvent entry is a sum over increasing paths, each term the product of edge weights divided by ∏(z+νaᵢ) along its vertices, by finite geometric expansion. At z=νζ a length-j path contributes ν^(−j) to the weighted resolvent. For S=E₁₂+E₂₃ and A=I the (1,3) maximum is 4/(27ν²) at x=ν/2. There is no universal νK scaling in dimension three.

## 2. When projection creates uncertainty

For deterministic evolution F and observation P, condition on an initial observed cell C. The exact possible observations are P(F(C)). There is no ambiguity iff F(C) lies in one output cell. For a probability law replace containment by almost-sure containment. With finitely many outputs, conditional Shannon entropy at C is bounded by log₂ of this support size, with equality iff the outputs are equiprobable. Under an invariant full-state law the time marginal is stationary, which says nothing about this conditional entropy. For an invertible deterministic map on a finite set the complete trajectory has at most the initial state's entropy, so the asymptotic entropy rate is zero. This is the scoped resolution of the equilibrium question raised around continuum #101/#102/#104. No field equation or microscopic prior follows from a partition.

**Finite group.** For a linear map followed by a quotient observation, the uncertainty coset x+H maps to a coset of the observed homomorphic image of H. The count is [H:H∩ker(PF)], by equal fibers, so a uniform prior realizes the log count. In Z/M let hidden y vary by multiples of h dividing M, observe x exactly, and evolve x←x+sy with y fixed. At step n the count is M/gcd(M,nhs). For M=b^m,h=b^r it is ∏ over primes ℓ dividing b of ℓ^max(0,(m−r)vℓ(b)−vℓ(ns)). At n=1 in base two the bit count is (m−r−v₂(s))₊ with v₂(0)=∞. The first step is ambiguous unless r≥m−v₂(s), in which case all steps are safe. Later single observations can refocus, first at n=M/gcd(M,hs). The history including step one cannot refocus because step one already determines sy. Thus the binary horizon concerns first loss, not monotonicity.

**Damped twin.** Division by 2 is undefined modulo 2^m. Instead choose x=2/3,y=1/3, both defined modulo 2^m. Then Q_R=40/9 and the upper entry s/3 has valuation v₂(s). For s=1 and 3 the one-step image bits coincide although the real norm crosses unity. For s=3 and 4 both expand while the bits differ for m−r≥2. This separates the readouts on the very same rational family.

**Instrument.** For a closed input ball of radius 2^(−B−1), scalar linear readout with dual norm Γ, finite dimension and center z, the output interval is [z−w,z+w], w=Γ2^(−B−1), by norm attainment and convexity. Unit half-open bins give exactly ⌊z+w⌋−⌊z−w⌋+1 possible labels. At z=1/2, escape occurs iff Γ2^(−B)≥1. At equality [0,1] hits two labels, with only one having positive probability under an absolutely continuous input. For positive probability escape under a full-support density the test is strict. At arbitrary z use w≤{z} and w<1−{z} for containment. A uniform scalar interval gives probabilities equal to overlap lengths divided by 2w when w>0. The dependence of width on gain is continuous, the label count is a staircase. For hidden second coordinate only take Γ from §1, giving 9.449407874 at ν=.05 and transition B=3 to 4. A full Euclidean input ball instead uses the norm of the entire observed row. Neither valuation nor gain alone characterizes arbitrary cells.

## 3. Shell current

Assume unforced energy per unit k is E and flux Π obeys ∂ₜE+∂ₖΠ=−2νk^(2α)E. With σ=log k, ρ=kE and flux evaluated at exp σ, multiplication by k gives

    ∂ₜρ + ∂σΠ = −λρ,     λ=2ν exp(2ασ).
    d/dt ∫_a^b ρ dσ = Π(a)−Π(b)−∫_a^b λρ dσ.

Identifying (ρ,Π) with the components of a densitized J^μ=ρ_t u^μ therefore obstructs source-free conservation of this particular shell energy for ν>0 and nonzero nonnegative mass. The defect cannot be the spatial divergence of a correction vanishing at both endpoints, by integration. It can be absorbed into Π+∫_a^σ λρ dξ with changed outgoing boundary flux, or into an augmented density ρ+H with ∂ₜH=λρ. A universal nonzero scalar multiplier f of both components requires fₜ=λf and fσ=0 by the product rule for unrestricted density and flux. This works for constant λ, and fails for ν>0, α≠0. No inference about an independently defined temporal density follows without this identification.

## 4. Exact attention gauge group and optimal conditioning

Use row features and require **all** inputs and all observed relative positions, including 0 and 1. Write Rᵢ for the orthogonal position map, a direct sum of identity and planar rotations. The logit before scaling is qRᵢRⱼᵀkᵀ. Replacing q,k by qG,kH preserves all such logits iff GHᵀ=I (zero lag) and G commutes with every relative rotation (substitute H=G⁻ᵀ). For standard integer positions Rᵢ=R₁ⁱ, one lag suffices. Restricted input spans or positions can admit more equivalences.

On complexification each rotary pair has eigenvalues exp(±iθₘ). If none is ±1 and all are distinct across pairs up to sign modulo 2π, a commuting operator preserves each eigenline. Reality pairs the two eigenvalues of the operator by conjugation. Thus the invertible real centralizer on each plane is multiplication by a nonzero complex number, equivalently rO with r>0, O∈SO(2). Conversely every such block commutes. The full hybrid group is GL(d₀,ℝ) × ∏ₘ(ℝ₊ × SO(2)). An aliased frequency of multiplicity h admits GL(h,ℂ) after orienting planes consistently. On each of the +1 and −1 eigenspaces one has a separate real GL group. Sampling only even lags, for instance, can change this decomposition.

**Sharp bound.** Write S for the chosen nonzero unscaled score matrix, either static QKᵀ or the actual rotated scores. Let aₘ=‖Qₘ‖F and bₘ=‖Kₘ‖F for each rotary pair. Every allowed rotary block leaves within-plane singular-value ratios unchanged. For the ratio κF=‖QG‖F ‖KG⁻ᵀ‖F/‖S‖F, the exact infimum over the hybrid group is

    ( ‖Q₀K₀ᵀ‖_* + Σₘ aₘ bₘ ) / ‖S‖F.

Indeed Cauchy–Schwarz across blocks bounds the numerator below by the sum of block norm products. A plane contributes aₘbₘ independently of orientation and scale. Balance both norms by rₘ²=bₘ/aₘ. One-sided zero blocks can be approached by limits. For the NoPE block the nuclear norm lower bound follows from the dual spectral norm and Cauchy–Schwarz, since ABᵀ is fixed for A=Q₀G₀, B=K₀G₀⁻ᵀ. For full column ranks write Q₀=U R and R K₀ᵀ=WΣVᵀ using thin QR and SVD. Taking G₀=R⁻¹W√Σ yields factors UW√Σ and V√Σ, both squared norms tr Σ. For rank deficiency append εI rows to both factors. The augmented full-rank optimum bounds the original infimum above by deleting the new rows. Continuity as ε→0 gives the claim. This bound ignores normalization constraints, which can only increase the infimum.

Example Q=diag(a,1/a), K=Q⁻ᵀ, a≥1. Every legal one-plane gauge leaves cond₂(QG)=cond₂(KG⁻ᵀ)=a². Static κF=(a²+a⁻²)/√2 versus √2 under unrestricted GL. The gap is strict for a>1. Actual RoPE changes the denominator, so this example gives no uniform divergent lower bound for rotated κF over all position patterns. With two rows and relative angle θ the denominator becomes √(2+(a⁴+a⁻⁴)sin²θ). For θ=π/2 the ratio tends to 1. For any data the fractional improvement from a legal scale is independent of which of the two denominators is used.

**G3 replay correction.** In the original `grok_gld_attention_bench.py`, `nuclear_of_product` and the GL2 loop in `kappa_chain` use QᵀK. Taking Q=e₁,K=e₂ as two-by-one matrices gives nuclear norms 0 for QᵀK and 1 for QKᵀ. Thin QR gives the correct smaller calculation ‖R_Q R_Kᵀ‖_* by orthogonal invariance. The separate SVD-based `nuclear_gauge` uses the right product core. The error affects reported Γ, GL, GL2 and derived fractions. The gate does not use Γ for acceptance.

Seed 482, 256 rows, d=64. The first four columns after ensemble use static scores. The last three use positions 0 through 255, base 10000. Post-GL is an unrestricted optimum after rotation.

| Ensemble | Raw | Similitude | GL2 | GL | Rotated raw | Rotated similitude | Post-GL |
|---|---:|---:|---:|---:|---:|---:|---:|
| Uniform | 8.02458 | 8.01808 | 8.00425 | 7.50699 | 8.02685 | 8.02034 | 7.51517 |
| Interplane | 479610.473 | 7.96377 | 7.95124 | 7.49138 | 481403.067 | 7.99354 | 7.50682 |
| Intraplane | 3970.54998 | 3963.65846 | 7.96561 | 7.48788 | 10.43709 | 10.41898 | 6.45806 |
| Aligned | 62.04637 | 7.96083 | 7.94491 | 7.49172 | 62.44169 | 8.01155 | 7.49064 |
| Mixed | 61.95420 | 60.19095 | 56.22802 | 7.50203 | 9.10592 | 8.84677 | 5.81690 |

### Which real-valued gauges cost zero extra inference arithmetic?

Assume freely editable dense projections, transformed biases, and independent Q,K parameters unless tied. With no intervening norm, multiply query weights by G and key weights by G⁻ᵀ in the group above. In a factorized MLA projection one may change the final feature factors. A shared key requires the same effective gauge on every paired query head for full-rank inputs. If a latent change touches values or other branches, compensate every consumer by the inverse change of basis or leave that latent unchanged. When a final unrestricted dense map already follows normalization, that map can absorb the allowed gauge. A fixed post-rotation pair H,H⁻ᵀ preserves logits for arbitrary invertible H, but folding H through Rᵢ requires Rᵢ H Rᵢᵀ independent of i. A diagonal post-rotation scale costs O(Nd) elementary operations unless an existing parameter can absorb it. A dense map generally costs O(Nd²).

For RMS followed immediately by diagonal gain D then RoPE, define n(x)=x/√(‖x‖²/d+ε). Take a target G in the commutant. Let Dq,Dk be the trained diagonal gains. Allow arbitrary independent new diagonal gains and changes to projections before RMS. The exact test is

    Gᵀ Dq² G diagonal,      G⁻¹ Dk² G⁻ᵀ diagonal.

For the query, equality n(xA)D'q=n(x)DqG for every x forces A to be a scalar orthogonal map with scalar one if ε>0, assuming invertible gains. Indeed xAD'q must be collinear with xDqG in every direction, so the two linear maps are proportional (test basis vectors and sums). Squaring the ratio of denominators forces AAᵀ scalar and fixes the scalar at ε>0. With ε=0 positive scale cancels. A floor such as max(RMS,10⁻³⁰) also fixes it when equality is required for every input. Thus DqG must factor as OqD'q, equivalently its columns are orthogonal. Normalize the columns to construct Oq and absorb it before RMS. The key proof uses G⁻ᵀ. For zero gain columns complete the orthogonal frame arbitrarily. For necessity in the singular case, any nonzero column gives two proportional linear forms by equality of their kernels, so the denominator ratio is constant by continuity. An all-zero target needs no change.

* Frozen gains require the two displayed matrices to equal Dq²,Dk² respectively. With unit gains the group reduces to orthogonal elements of the commutant. Arbitrary Hadamard mixing can violate RoPE, and unequal gains can preclude rotations.
* Editing gains alone with invertible gains allows reciprocal channel scales on NoPE and equal scales across each rotary pair. With joint edits, unit initial gains permit G=O diag(r) on NoPE by orthogonal columns, and rotary similitudes. With anisotropic gains on either side a rotary angle must be a multiple of π/2, since the off-diagonal is proportional to the gain-square difference times sin θ cos θ.
* Apply the test per normalized group when projections respect separate RMS groups. A common RMS over the whole hybrid vector constrains the NoPE block too. Additional tying requires the constructed edits to agree on each shared parameter. These are real identities, with no promise of bitwise invariance after casting.

### Folding versus numerical repair

There is no theorem forcing a particular repair from κ alone. For example a large power-of-two axis skew and its reciprocal can both be exactly representable. The algebraic trigger is representability by the preceding tests. For the unconstrained hybrid group the sharp infimum rules out any strict twofold cut if it is ≥κraw/2. G3's empirical acceptance additionally requires a strict twofold cut, score relative residual below 10⁻⁶ and a reported bound ≤(1+10⁻⁹) times its previous value. This is a calibration policy. The static score test alone cannot certify commutation.

For a **top-1 guarantee**, center final keys by one common vector c when useful. This costs O(Nd) and subtracts qᵢ·c/√d uniformly over each allowed row, preserving softmax and argmax with the same mask. A fixed center before RoPE usually rotates differently per key. Estimate each centered, scaled score with a rigorous interval [Lᵢⱼ,Uᵢⱼ]. A nominated winner t is the unique winner for every score vector in the interval box iff Lᵢₜ > max_{j≠t} Uᵢⱼ. Endpoint choices prove necessity for the box. Correlated errors may make this conservative for true scores. Ties require an explicit rule.

For rounded inputs with norm errors ≤e_q,e_k and original norms Q,K, an absolute radius before scaling is e_q K + Q e_k + e_q e_k plus a dot-accumulation bound. For relative input errors u this gives (2u+u²)QK. With standard sequential rounding, no underflow or overflow, and du_acc<1, add [du_acc/(1−du_acc)](Q+e_q)(K+e_k) by bounding each product's chain of at most d rounding factors. Include projection, centering, clipping, scaling and bound-evaluation errors as applicable. A bare 2u term needs further justification. For INT8 use actual quantization residuals including saturation. Compute outward enclosures.

On unresolved rows a two-limb split q≈q₀+q₁, k≈k₀+k₁ permits three products 00,01,10. Enclose the omitted 11 term by ‖q₁‖‖k₁‖ and add residual and arithmetic bounds, or compute all four. Recheck intervals and escalate unresolved rows to higher or exact precision. Centering alone is linear work. Repairing pN full rows against N keys costs O(pN²d). Neither a small p nor exact softmax values follow from a certified winner.

## Reproduction

Run from the shared work directory with NumPy installed, or use the following commands.

```sh
OPENBLAS_NUM_THREADS=1 uv run --no-project --with numpy python astra_replay.py
OPENBLAS_NUM_THREADS=1 uv run --no-project --with numpy python astra_verify.py
```

The replay reconstructs the random draws and checks the QR calculation against direct SVD. The verification mixes rational witnesses, exact counts, and numerical regression tests. The arguments above supply the proofs.

## 5. Reverse coupling, longer paths and the sharp RMS optimum

### Every real stable two-by-two matrix

Write L=[−p,c | e,−q] by rows. Stability means m=p+q>0 and D=pq−ce>0. Set b=|c−e| and δ=hypot(p−q,c+e), so 4D=m²+b²−δ². Then

    K₁₂ = |c|/(m+2√D)
    K = 1 for δ≤m, otherwise (m²+b²)/(2b√D+mδ).

**Why the real axis suffices.** Put z=x+iy, x>0, t=x+m/2, u=y². For the entry, the squared determinant modulus is (t²+D−m²/4−u)²+4t²u. Its minimum occurs at u=max(0,D−m²/4−t²). On the positive branch the modulus is 2t√(D−m²/4). Thus the weighted entry is proportional to x/t and cannot improve on the junction with u=0. On the real axis maximize |c|x/(x²+mx+D) at x=√D.

For the full norm, the trace and determinant of (zI−L)*(zI−L) give its smaller eigenvalue

    t² + (δ²+b²)/4 + u − √(δ²(t²+b²/4) + b²u).

For b=0 this increases in u. Otherwise differentiation gives the minimum at u=max(0,b²/4−δ²(t²/b²+1/4)). On the positive branch the eigenvalue is t²(1−δ²/b²). Again the weighted norm increases with x/t up to the junction. If δ=0 the branch extends to infinity with supremum 1, also the real-axis limit. Thus in every case minimize the real-axis reciprocal

    (√((2+mh)²+b²h²)−δh)/2,    h=1/x ≥ 0.

Its derivative is nonnegative at zero iff δ≤m. Otherwise its unique minimum is at h=2(bδ/(2√D)−m)/(m²+b²), yielding the claim. The reverse coupling enters D, so a viscosity-independent νK₁₂ generally fails even in two dimensions.

### How to find the true power of viscosity in a flag

For strictly upper S and positive diagonal A write B=(ζI+A)⁻¹, Re ζ>0. Define Cⱼ(ζ)=Re(ζ) B(SB)ʲ. The full weighted resolvent at z=νζ is exactly Σ from j=0 to n−1 of ν^(−j) Cⱼ. Let h be the largest j with Cⱼ not identically zero, after adding all signed paths. Then

    |νʰ K − sup_ζ ‖Cₕ(ζ)‖| ≤ Σ_{j<h} ν^(h−j) ‖S‖ʲ / min(aᵢ)ʲ.

Indeed Re(ζ)‖B‖≤1 and ‖B‖≤1/min(aᵢ). Apply the reverse triangle inequality uniformly before taking suprema. The leading constant is strictly positive. For A=aI and h≥1 this constant is ‖Sʰ‖ hʰ / (aʰ(h+1)^(h+1)), by scalar maximization at ζ=a/h. For h=0 it is 1.

A signed diamond S₁₂=S₁₃=S₂₄=1, S₃₄=−1 has S²=0. The two-step coefficient is proportional to (ζ+a₂)⁻¹−(ζ+a₃)⁻¹. Equal middle rates give h=1. Splitting those rates gives h=2 with exactly the same shear. Graph depth alone can overestimate the exponent.

For a single weighted chain with all adjacent weights nonzero one can also compute **finite-ν** K algebraically. Flip coordinate signs to make all edges positive. Entrywise resolvent domination reduces to the real axis. Set P(r,λ)=det((I−rL)ᵀ(I−rL)−λI). Take K⁻² as the least of 1 and the λ values from P=∂ᵣP=0 with r>0 real. The symmetric tridiagonal Gram has nonzero subdiagonal at r>0, so each eigenvalue is simple by the first-component recurrence. Hence each interior extremum satisfies the two equations. All eigenvalues diverge as r→∞ since L is invertible, and all start at 1. Extra stationary values from larger branches cannot lower the answer. For diagonal dᵢ=1+rνaᵢ and upper entries fᵢ=−rSᵢ,ᵢ₊₁ in I−rL, the leading determinants obey P₀=1, P₁=d₁²−λ and Pᵢ=(dᵢ²+fᵢ₋₁²−λ)Pᵢ₋₁−(dᵢ₋₁fᵢ₋₁)²Pᵢ₋₂.

### Sharp hybrid minimum under editable RMS gains

Assume nonzero original gains, independent editable projections and gains, and one RMS group per side covering the NoPE channels. Q,K here include their original gains. Partition the NoPE coordinates into sets g with equal |γqᵢγkᵢ|. The exact infimum from §4 becomes

    (Σ_g ‖Q_g K_gᵀ‖_* + Σₘ ‖Qₘ‖F ‖Kₘ‖F) / ‖S‖F.

To prove this, set A=|Dq| on NoPE. The query Gram condition is equivalent to G=A⁻¹OT with O orthogonal and T positive diagonal. Substitution into the key condition requires Oᵀ(DqDk)²O diagonal. Thus up to a common output permutation O mixes only within the stated groups. This proves the lower bound by §4. Conversely take any unrestricted invertible optimizer or approximant X within one group. Write AX=OTVᵀ by SVD. Dropping Vᵀ gives an admissible G=XV. Both transformed factors receive the same right orthogonal V, preserving both Frobenius norms. Plane balancing always uses allowed scalar scales. This proves sharpness.

Unit gains retain the unrestricted NoPE optimum. Distinct absolute products permit only scaled permutations. For a strict gap take post-gain Q=[[1,1],[0,1]], K=Q⁻ᵀ and products 1,2. The unrestricted nuclear numerator is 2 and the constrained column sum is 2√2. A shared or frozen gain is outside these assumptions. Class membership requires exact equality.

Run `OPENBLAS_NUM_THREADS=1 .venv/bin/python astra_extensions.py` for the additional CPU tests.
