# Vector 4 · Why the cliff moved, why a shift cannot repair it, and where the lattice ends

16 December 2026 · SOP-27 · LPI-95 · LPI-103 · H4 (classical numerical linear algebra only)

The inputs are the [report](REPORT_VECTOR4_WILKINSON_CLIFFS.md), [FINDINGS.md](FINDINGS.md) and the recorded `RESULTS.json`. The input certificate is `VECTOR4_WILKINSON_CERT.json`, SHA-256 `f5708c93ce3cd9970830388ab39355e710828b2f7aec96869ea83e0f5b414ec9`. The new standalone [verifier](verify_vector4_peel.py) uses only the standard library. It imports no study module and reads only the numerical payload of the recorded results, SHA-256 `6b94f32d…` over the canonical JSON of `exp1`–`exp3`. It writes [SOP27_VECTOR4_CERT.json](SOP27_VECTOR4_CERT.json), SHA-256 `5e4153245a0d9f2b7757d616775a58183e626d4e9e17953d0207d9e63da5482e`, after 6,271 exact checks. Three isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`) rebuild the certificate byte for byte.

Tags: **N0** means a classical fact or an elementary consequence. **N1** means a local extension that was new relative to the inputs. Neither tag asserts priority.

## Peel 1 · Why did the same $u\kappa$ intuition give 0/22, 160/456 and 5/240?

**L0.** IEEE 14 and 30 kept the critical sign on 0/22 requested states per system. Swing Hessians gave 160/159/211 false PD verdicts on 456 indefinite matrices. Rotated conjunction covariances lost PD on storage 5/240 times.

**L1.** The hypothesis measured distance to singularity in each family's own physical coordinate: load gap, coupling offset $\delta$, axis ratio. Rounding perturbs the operator rather than that coordinate.

**L2.** For a symmetric operator, Weyl gives $|\lambda_i(S+\Delta S)-\lambda_i(S)|\le\|\Delta S\|_2$. For a simple nonsymmetric mode the first-order analogue carries the factor $K_\mu=\|w\|\|v\|/|w^*v|$. A sign error therefore **requires** $|\mu|\le K_\mu\|\Delta S\|$. In the recorded AC data the condition already holds with $K_\mu=1$ and the Frobenius drift. All 11 erring probes (5 + 6) have $|\mu_{\rm oracle}|<\|\Delta S\|_F$. The 24 correct probes below that line show the condition is necessary, not sufficient.

**L3.** The cliff in a path coordinate $p$ is the **preimage** of that drift ball, $\mu^{-1}([-K_\mu\eta,K_\mu\eta])$:

$$
\text{transversal crossing } \mu\approx\mu'p:\quad |p|\lesssim K_\mu\eta/|\mu'|,\qquad
\text{fold } \mu\approx b\sqrt g:\quad g\lesssim (K_\mu\eta/b)^2 .
$$

The AC families sit on a fold. With recorded $\min|\mu|/\sqrt g = 7.2532$ and $0.69163$ and largest drifts $4.69\cdot10^{-14}$ and $7.14\cdot10^{-14}$, the upper cliff gaps are $4.18\cdot10^{-29}$ (IEEE 14) and $1.07\cdot10^{-26}$ (IEEE 30). The requested range stopped at $10^{-16}$. Its smallest mode-to-drift ratio was $2.98\cdot10^{6}$ and $1.92\cdot10^{5}$ respectively. Erring sampled gaps were $\le10^{-31}$, below both bounds. The swing paths enter the margin linearly. Of 19 distinct nonzero offset magnitudes on that grid, 16 lie at or below $2^{-44}$. The largest erring offset is $2^{-46}$. **The contrast is grid placement relative to one and the same drift ball, pulled back through a square root in one case and a line in the other.** The universal law fails only in physical coordinates. In mode coordinates it is the classical perturbation bound.

**L4.** Storage of a matrix is not a continuous perturbation. It is a projection onto the binary64 lattice. Where the decision boundary is a **cancellation between stored coordinates**, e.g. $\det\begin{psmallmatrix}1+\delta&1-\delta\\1-\delta&1+\delta\end{psmallmatrix}=4\delta$, the sign vanishes exactly when both entries round to the same lattice point. Where it is a **stored coordinate itself** (a factor entry, a pivot kept as data), monotone rounding preserves its sign down to underflow. The combined conjunction covariance $C_1+C_2$ is a sum of positive matrices. The sum adds storage errors but does not square the condition number. Squaring occurs when the Gram matrix $FF^\top$ is formed from a factor $F$, since $\kappa(FF^\top)=\kappa(F)^2$. Peel 3 settles both exact boundaries.

**L5 · Bedrock.** IEEE-754 binary64 round-to-nearest-even is monotone and sign-preserving on a binade lattice whose spacing halves just below each power of two. Weyl and Bauer–Fike bound the spectral drift, and a simple fold is locally quadratic. Nothing below these three facts depends on these families. **Verdict N0.**

## Peel 2 · Why can a diagonal shift never recover the original sign, while an abstaining certificate can?

**L0.** A sufficient shift still left one binary64 Cholesky rejection, and the shift answered a different question anyway. The abstaining certificate gave 0 incorrect decisive verdicts among 903 decisive ones out of 1,248 probes. The retained-factor repair kept the relative probability error below $6.854\cdot10^{-16}$.

**L1.** A shift bounds $\|(H+aI)^{-1}\|_2\le 1/(\lambda_{\min}(H)+a)$. That is a statement about the conditioning of a **different** operator.

**L2.** The question asked is about inertia. Inertia is an invariant of the **congruence class**.

**Theorem A (congruence versus shift).** (i) Sylvester: $\operatorname{In}(P^\top HP)=\operatorname{In}(H)$ for every nonsingular $P$. Permutations, bus reorderings and orthogonal changes of frame are all congruences. (ii) $\operatorname{In}(H+aI)=(\#\{\lambda<-a\},\#\{\lambda=-a\},\#\{\lambda>-a\})$. For every $a>0$ the map $H\mapsto\operatorname{In}(H+aI)$ is constant on $\{\lambda_{\min}(H)>-a\}$. That set contains PD matrices and matrices with $\lambda_{\min}\in(-a,0]$, so **no function of the shifted inertia recovers $\operatorname{sgn}\lambda_{\min}(H)$**. (iii) A shift changes the PD verdict exactly when $a>-\lambda_{\min}(H)\ge0$. Any shift that changes the verdict is therefore at least as large as the quantity whose sign was asked. *Proof.* (i) Sylvester's law of inertia. (ii, iii) The spectrum of $H+aI$ is the spectrum of $H$ translated by $a$. ∎

**L3.** The certificate tests the **unshifted** question against an uncertainty set, using two exact congruence-invariant inertia computations.

**Theorem B (minimal abstention band).** Let $B$ be the stored symmetric matrix and $\mathcal U_\rho(B)=\{H=H^\top:\|H-B\|_2\le\rho\}$. A rule is *sound* if every decisive verdict holds for every $H\in\mathcal U_\rho(B)$. Define

$$
R^*:\quad \text{PD} \iff B-\rho I\succ0,\qquad \text{non-PD}\iff B+\rho I\not\succ0,\qquad\text{abstain otherwise.}
$$

(a) $R^*$ is sound. (b) Every sound rule abstains whenever $\lambda_{\min}(B)\in(-\rho,\rho]$. (c) $R^*$ abstains **exactly** on that half-open interval. It therefore has maximal decisive coverage, and its abstention band in $\lambda_{\min}$ has width $2\rho$. Along a path with $|d\lambda_{\min}/dp|=s$, the band in $p$ has width $2\rho/s$. *Proof.* (a) Weyl. (b) $B+\rho I$ and $B-\rho I$ both lie in $\mathcal U_\rho(B)$. The first is PD iff $\lambda_{\min}(B)>-\rho$, and the second is non-PD iff $\lambda_{\min}(B)\le\rho$. (c) The spectrum of $B\mp\rho I$ is the spectrum of $B$ translated by $\mp\rho$. ∎

The decision is **rational**. It needs two exact symmetric eliminations of dyadic matrices and no eigenvalue.

**Frobenius refinement (N0).** The study's radius bounds $\|E\|_F$, a smaller set. For $\mathcal U^F_\rho$ the sharp rule is PD iff $\lambda_{\min}(B)>\rho$, non-PD iff $\|B_-\|_F\ge\rho$, abstain otherwise, where $B_-$ is the negative part. The Frobenius distance to the positive semidefinite cone is $\|B_-\|_F$, and the nearest point is singular whenever $B_-\neq0$. The two rules coincide when $B$ has at most one negative eigenvalue, as in the swing models. Witness: spectrum $(-\tfrac34\rho,-\tfrac34\rho,1)$ has $\|B_-\|_F^2=\tfrac98\rho^2$. The Frobenius rule decides non-PD where $R^*$ must abstain.

**Solver term (N1 local).** $\rho$ bounds storage, not a binary64 solve on $B$. Recorded: 25 of 1,418 erring solver calls occurred where the exact certificate was decisive (cast `dsyevd` 23, cast `dpotrf` 1, trig `dsyevd` 1). None contradicted a certificate. For a **floating-point** verdict the sharp band is $\rho+\beta$, where $\beta$ bounds the solver's backward error. Theorem B applies verbatim with $\rho\mapsto\rho+\beta$.

**L4.** The retained-factor repair works for the reason in L4 of Peel 1. A factor $F$ keeps the singular direction as a stored coordinate. The Gram matrix makes it a cancellation.

**L5 · Bedrock.** Sylvester's law of inertia, Weyl's inequality and the nearest positive-semidefinite matrix in Frobenius norm. **Verdict N0**, with the solver-term count as an N1 local measurement.

## Peel 3 · Five-lens neighbor excavation

**U-1 · lattice lens: exact storage boundary (N0, N1 local formula check).** Let $a>0$ be binary64 with $e=\lfloor\log_2a\rfloor$. Consider the block $\begin{psmallmatrix}a+\delta&a-\delta\\a-\delta&a+\delta\end{psmallmatrix}$ with eigenvalues $2a$ and $2\delta$, so $\kappa=a/\delta$. Monotone rounding gives $\mathrm{fl}(a+\delta)\ge\mathrm{fl}(a-\delta)$, so PD is lost iff both entries round to $a$:

$$
\delta^*(a)=\begin{cases}2^{e-54}&a=2^e\ \text{(inclusive)}\\ 2^{e-53}&\text{otherwise (inclusive iff the significand of $a$ is even)}\end{cases},\qquad
\kappa^*(a)=\frac a{\delta^*}=\begin{cases}2^{54}\\ (a/2^e)\,2^{53}\end{cases}\in(2^{53},2^{54}].
$$

The spacing below a power of two is half the spacing above. Hence $\kappa^*=2^{54}$ exactly at powers of two, the study's $a=1$, and $\kappa^*<2^{54}$ everywhere else. Checked exactly at $\delta^*(1\pm2^{-70})$ and at the tie on 73 values, including 60 random 53-bit significands. Exact inertia confirms the study block with third variance $1/100$ at $2^{-54}$, $2^{-54}\pm2^{-120}$ and $2^{-53}$. The integer rounding routine agrees with CPython's correctly rounded integer division on 4,000 random rationals and 234 exact ties, including subnormals.

**U-2 · geometry lens: exact collapse angle (N0, N1 local formula check).** Rotate $v$ by $\phi=2\arctan t$ toward $n\perp v$, $|n|=|v|$. Component $i$ is $c_i(t)=((1-t^2)v_i+2tn_i)/(1+t^2)$. It reaches its rounding midpoint at the smallest positive root of

$$
(2s_iv_i+g_i/2)\,t^2-2|n_i|\,t+g_i/2=0,\qquad s_i=\operatorname{sgn}n_i,
$$

where $g_i$ is the float gap from $v_i$ in direction $s_i$, i.e. the gap below when moving down from a power of two. The stored direction is lost iff $t\le\min_it_i$, with tie parity at equality. To relative order $\phi^*$,

$$
\phi^*=\min_i\frac{g_i}{2|n_i|}.
$$

For the study, $v=(4500,6000,0)$, $n=(-6000,4500,0)$, $g_x=g_y=2^{-40}$, the binding component is $x$, and $(9000-h)t^2+12000t-h=0$ with $h=2^{-41}$. Then

$$
\phi^*\approx\frac{2^{-41}}{6000}=u\cdot\frac{4096}{6000}=2^{-53-\log_2(6000/4096)}=2^{-53.5507},
$$

and the exact root, bracketed within $2^{-380}$, rounds to $7.5791225147744018\cdot10^{-17}$. It agrees with the recorded 86-digit value to 85 decimals. At the root $x=4500-h$ is a tie. The significand of 4500 is even, so the boundary is inclusive. The $y$ threshold is strictly later. A sweep of ten vectors confirms the min-formula and shows both gap directions binding. Example: $(4096,3072)$ binds on 3072 moving **up**, $\phi^*=2^{-41}/(2\cdot4096)=2^{-54}$. For $(1,1)$ the binding component is the 1 moving **down** through the half-size gap $2^{-53}$, again $\phi^*=2^{-54}$, while the other component would need $2^{-53}$.

**U-3 · symmetry lens: congruence versus shift, and $\kappa\to\kappa^2$ (N0).** Exact $\mathbb Q$ covariance ellipsoids are built as $QDQ^\top$, with $Q$ a product of Pythagorean Givens rotations, $\cos=(1-t^2)/(1+t^2)$. Then $Q^\top Q=I$ holds **exactly** for $d=3,4,5$. There are 21 planted spectra, including $\pm2^{-70}$, $0$ and two-negative cases. Two independent exact inertia methods agree on every matrix. The first is symmetric congruence elimination with a 2×2 rescue for zero pivots. The second is Descartes' rule on the real-rooted characteristic polynomial, from Faddeev–LeVerrier. Results:

- 63 random rational congruences (row-permuted lower-triangular $P$ with nonzero diagonal) preserved inertia every time.
- $H+aI$ was PD iff $a>-\lambda_{\min}$ for all 105 shift tests, with 48 verdict flips.
- 15 shifted inertias were shared by a PD and a non-PD original.

Swing Hessians $H=A+wbb^\top$ on rings of 4–10 buses and 3×3 and 4×4 meshes satisfied $\operatorname{sgn}\lambda_{\min}=\operatorname{sgn}(G+w)$ exactly on 42 cases. Here $G=1/(b^\top A^{-1}b)$ takes the values $1/3,1/5,1/7,1/9,5/7,51/61$. Random bus reorderings preserved inertia. The shift $2^{-40}$ turned exactly the offsets $0,-2^{-50},-2^{-100}$ into PD on every graph, and never $-2^{-10}$.

Factor versus Gram: $F=\begin{psmallmatrix}1&s\\1&-s\end{psmallmatrix}$ gives $FF^\top=\begin{psmallmatrix}1+s^2&1-s^2\\1-s^2&1+s^2\end{psmallmatrix}$. For dyadic $s=2^{-k}$ the factor is stored exactly. The stored Gram matrix is singular iff $k\ge27$, i.e. $\kappa(FF^\top)=2^{2k}\ge2^{54}$, matching U-1. For non-dyadic $s=2^{-k}/3$ the rounded factor keeps $\operatorname{sgn}\det$ through $k\le1072$. Sign is lost only by underflow below $2^{-1075}$. The binary64 quadratic form through the factor had worst relative error $0.889u$ up to $\kappa\approx9\cdot2^{120}$. The exactly evaluated form through the stored Gram matrix was off by $1.7\cdot10^{-4}$ at $k=20$ and $11\%$ at $k=24$, before it went singular.

**U-4 · decision lens: sharp band (N0).** Theorem B was tested on 13 planted spectra at $\rho=2^{-40}$, including $\pm\rho\pm2^{-90}$, with 260 perturbations inside the ball: rank-one $\pm\rho vv^\top$, $\pm\rho I$, and random symmetric matrices scaled to $\|E\|_F\le\rho$ with an integer-square-root bound. The results were 0 false decisive verdicts, 5 decisive and 8 abstentions. Every abstention was forced by the witnesses $B\pm\rho I$. Abstention occurred exactly on $\lambda_{\min}(B)\in(-\rho,\rho]$. The Frobenius rule decided the $\tfrac98$ case and stayed undecided at $\tfrac12$. There the PD witness $B+Q\,\mathrm{diag}(\tfrac58\rho,\tfrac58\rho,0)Q^\top$ has $\|E\|_F^2=\tfrac{50}{64}\rho^2$.

**U-5 · data lens: recorded separators (N1 local).** These replay Peel 1 L2–L3 and the solver term in Peel 2 on the recorded payload: the 11/11 AC errors below drift, fold cliff bounds $4.18\cdot10^{-29}$ and $1.07\cdot10^{-26}$, 16/19 swing offsets inside $2^{-44}$, the largest erring offset $2^{-46}$, 903 decisive certificates with 0 wrong, and 25 solver errors outside the storage-only band.

## Verdicts

| Item | Verdict | Bedrock |
|---|---|---|
| Peel 1 separator (preimage of the drift ball; fold square root vs linear crossing) | **N0** | Weyl / Bauer–Fike, fold normal form |
| Exact storage boundary $\kappa^*\in(2^{53},2^{54}]$, $=2^{54}$ iff power of two | **N0** (N1 local check) | binade spacing, round-to-nearest-even |
| Collapse angle $\phi^*=\min_i g_i/(2\lvert n_i\rvert)$; study value $2^{-41}/6000$ | **N0** (N1 local check) | same |
| Theorem A congruence vs shift | **N0** | Sylvester's law of inertia |
| Theorem B minimal abstention band $(-\rho,\rho]$; Frobenius refinement | **N0** | Weyl; nearest PSD matrix |
| Solver term: 25/1,418 erring solver calls outside the storage-only band | **N1** local measurement | backward error of the solver |
| Factor vs Gram $\kappa\to\kappa^2$; sign preserved by stored coordinates | **N0** | relative-accuracy / subtraction-free evaluation |

No new unpeeled N1 theorem emerged. Every mechanism terminates in the binary64 lattice, Sylvester congruence or Weyl. The single N1 item is a measurement whose explanation, the solver backward error, is classical.

## Work backwards from the next result

| Desired result | Work backwards from it | Decisive test |
|---|---|---|
| A binary64 sign verdict that is never wrong when decisive | Add a rigorous backward-error radius $\beta$ for the actual factorization to the storage radius, then apply Theorem B with $\rho+\beta$ | All 25 recorded solver errors with a decisive storage certificate must fall inside the enlarged band, and coverage loss must be counted |
| Predict where an AC sign is lost before computing it | Estimate $b=\lvert\mu\rvert/\sqrt g$ and $K_\mu$ from the bordered tangent at the nose | The predicted $(K_\mu\eta/b)^2$ must bound every erring gap and stay within a few decades of the first one |
| Predict PD loss for every rotated covariance | Map each stored entry to its binade and evaluate the U-1 collapse condition on the cancellation that defines the critical minor | Predicted and observed loss must match on all 240 rotations, including the 29 solver disagreements |
| Decide multi-negative stability Hessians with less abstention | Use $\lVert B_-\rVert_F\ge\rho$ instead of $B+\rho I\not\succ0$ when the radius is a Frobenius bound | Coverage gain without a false verdict on matrices with two or more negative directions |
| Keep relative direction at any angle | Store relative state natively, or carry the rotation parameter $t$ instead of two rounded velocities | No collapse above the U-2 angle of the representation actually stored |

<!-- SOP27-BEDROCK: STOP -->
