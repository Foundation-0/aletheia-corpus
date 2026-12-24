# LPI-162 · SOP-27 recursive Why? Peel

**2026-12-19 · W2-D · Verdict:** `FALSE_BEDROCK_PEELED` for the blanket Li–Zhang `NO_TRANSFER`; exact local Selberg–DAZE identity and a structural rigidity mirror to the converse theorem. `TRUE_BEDROCK` for the tested Creutz–Wilkinson transfer. Law-4 keeps the ABC-based effective estimates tied to their upstream proof.

Evidence comes from the two portal papers, the local Lean sources, `portals/SUMMARY_PORTALS_ARXIV_LPI162.md`, `hunt/SUMMARY_HEADLINE_HUNT.md`, `PRIOR_ART_CHECK_BEAL_FC.md` and the strike receipts. Bibliographic correction: [arXiv:2612.03876v1](https://arxiv.org/abs/2612.03876v1) belongs to Tian–Xu's integral Tate paper. Henriksson's *Zeros off the critical line in the Selberg class* is identified by [Zenodo 25378276](https://doi.org/10.5281/zenodo.25378276); the local `SelbergZerosFull.lean` MD5 `b6bee4dd3daf28aa48114a159372a80b` matches its cached deposit metadata.

## 1. Recursive Why? peel · L0 → L5

**L0 — Why was the converse theorem dismissed?** The scout tested for identical operators in the seven existing pillars and found none. It extrapolated an operator-level result to a verdict on the mathematical question. A converse theorem is relevant precisely when studying which extra constraints force a global object to belong to an arithmetic class.

**L1 — Why can a single functional equation leave freedom?** A reflection equation constrains a function and its reflected partner. Henriksson's construction couples real prime parameters to radial Fourier invariance while maintaining the Selberg axioms. In the deposited Lean source, `alternative` (7683ff.) either supplies a zeta zero or constructs the degree-25 family using the short-interval prime input derived from zeta zero-freeness. `Paper.degree25_counterexample` (7734ff.) uses the 25th power of zeta in the first branch. The constructed branch uses local unit-circle roots throughout. Global zeros in the right half-strip can arise despite this local constraint. The full companion's analytic argument is distinct from the arithmetic lemmas verified here.

**L2 — Why do all the local roots stay on the circle while coefficients vary?** Put
$$P_t(X)=1-tX+tX^{24}-X^{25},\qquad X^{25}P_t(1/X)=-P_t(X).$$
For real $t$ with $|t|\le1$ the difference-of-squared-moduli identity gives
$$|1-tX|^2-|X-t|^2=(1-t^2)(1-|X|^2).$$
At an inner root, $1-tX=X^{24}(X-t)$ contradicts that nonnegative difference (the degenerate zero denominator case is excluded). Reciprocity excludes outer roots. Thus the whole interval $[-1,1]$ survives the local unit-circle constraint, including continuously varying noninteger parameters. This local mechanism supplies no global zero-location implication.

**L3 — Why does integer arithmetic eliminate the deformation?** The first coefficient is $-t$, so membership in $\mathbb Z[X]$ is equivalent to $t\in\mathbb Z$. Divide by $1-X$:
$$Q_t(X)=1+(1-t)\sum_{k=1}^{23}X^k+X^{24},\quad Q_t(0)=1,\quad Q_t(-1)=1+t,\quad Q_t(1)=25-23t.$$
When $t<-1$ or $t>25/23$, the intermediate value theorem yields a nonzero real root with $|X|<1$, and reciprocity yields a real root with $|X|>1$. Consequently the all-unit-circle locus lies in $[-1,25/23]\subset[-1,12/11]$. The three integer values $-1,0,1$ give $(1+X)(1-X^{24})$, $1-X^{25}$, $(1-X)(1+X^{24})$ respectively. Every root has order dividing 24, 25 or 48 respectively. The exact integer equivalence and root-of-unity conclusion are Lean theorems. The upper endpoint is a proved necessary bound; the independent Sturm checks certify the tested rational points $13/12,25/23$ and reject $12/11$. In particular every $1<t\le12/11$ is nonintegral.

**L4 — Why does this matter for the global construction?** The actual data in `SelbergZerosFull.lean` are $Y(N)=N^{25}$ (1918), $t_p=-1$ on the finite block $S$, $t_p=0$ off $S$ for $p\le Y(N)$, and $t_p=A.coord\ p\ u$ otherwise (1950–1965, with `Correction.atom_bound` at 507 giving $|t_p|<1$ on the strict tail under the fixed-point hypotheses). `Recipe.at_prime` (1990ff.) identifies $a_p=t_p$. The positive test window $(1,12/11]$ is an independent polynomial boundary experiment. On the tail, eventual integrality forces eventual vanishing. Apply `tail_eventually_zero` to the parameters with the finite exceptional block masked to zero, so its strict bound at every prime is satisfied. The contrapositive gives infinitely many nonintegral tail coefficients whenever nonzero coefficients are unbounded in prime index. Analytically, finite support would reduce the Euler product to $\zeta(25s)\prod_{p\in T}(1-p^{-25s})/P_{t_p}(p^{-s})$. At $s=1/25$ the numerators are positive, their finite product is positive by `prod_one_sub_inv_prime_pos`, and the denominators are nonzero by the local circle condition. The pole at $1/25$ would violate Selberg continuation. This last inference uses analytic continuation and the pole of zeta; the standalone Lean strike verifies the local and finite-product arithmetic core. It does not export a global realization nonintegrality theorem.

**L5 — Why ask for an additional constraint?** Each successful rigidity proof has an explicit additional hypothesis from which the residual defect can be eliminated. Li–Zhang use a family of twists plus arithmetic group generation; integer coefficients eliminate the real parameter lattice defect; DAZE uses norm conservation and a nonzero closed state. Stop the peel at these exact hypotheses and their proven outputs. Automorphy alone does not establish GRH. An analogous restriction to algebraic integers would need control of all conjugates or a different argument.

## 2. T1–T4 false-bedrock sieve · Li–Zhang and Selberg

| Test | Result |
| --- | --- |
| T1 — isolate the claimed limitation | The 0/7 pillar score describes the scout's operator matching. It cannot decide the relevance of a converse theorem to the missing hypotheses in Selberg rigidity. |
| T2 — change representation and strip labels | Write the question as determining the fiber of an analytic constraint map after enriching its tests. Li–Zhang replace one scalar FE test by all unramified-character tests, recovering a Whittaker symmetry. Selberg adds the discrete coefficient condition to the circle constraint. Catch the conflation of operator identity and implication-level relevance. |
| T3 — invert the failure | In Li–Zhang, compare two Whittaker sums $U_\xi(g),V_\xi(g)=U_\xi(\alpha g)$ with $\alpha$ the coordinate-swap matrix. The twisted integral equalities identify the sums. Group invariance and Hecke eigenvalues reconstruct the automorphic object. In Henriksson, the admissible local perturbations survive the single FE framework; imposing integer coefficients makes the strict-tail deformation vanish. Inversion identifies additional arithmetic compatibility as the missing test, with different actual domains. |
| T4 — demand an obstruction on the stated class | The polynomial classification proves an exact obstruction to continuous integral deformations in this family. Li–Zhang's field restriction enters at Prop. 2.6 (finite-index elementary subgroup), with Fourier-coefficient vanishing in Lemma 4.7. The proof requires all unramified twists and its representation hypotheses. No theorem here transfers that converse result to degree 25 over $\mathbb Q$ or proves the necessity of every twist. |

Li–Zhang's Thm. 1.1 assumes an irreducible admissible $GL_2(\mathbb A_F)$ representation with automorphic central character and, for all finite-place-unramified Hecke characters, absolute convergence, entire finite-order continuation and the proper FE. When the unit rank of $F$ is positive, it recovers a unique isobaric automorphic representation matching the unramified finite components. This is the precise rigidity mirror at the level of enriched constraints and recovered arithmetic structure. The degree, field, local data, and conclusion differ. [Li–Zhang, Thm. 1.1, Prop. 2.6, Thm. 3.3, Lemma 4.7](https://arxiv.org/html/2612.25674v1).

**Verdict:** reverse the blanket `NO_TRANSFER` to structural transfer. The original claim of zero direct operator transfer to ABC remains supported. Establishing a converse theorem on the Henriksson domain is a separate mathematical obligation.

## 3. Three-way arithmetic rigidity triangle

| Vertex | Enriched constraint | Exact output |
| --- | --- | --- |
| SelbergNonIntegrality | $P_t\in\mathbb Z[X]$ and all local roots on the unit circle | $t\in\{-1,0,1\}$, cyclotomic factors; strict integral tail collapses to $P_0$. |
| Li–Zhang | Entire finite-order twisted L-functions with the FEs for the full unramified-character family, representation and positive-unit-rank inputs | Unique isobaric automorphic representation at the unramified places. |
| HasFullNorm / DAZE | Exact digit-profile norm saturation, or norm-preserving prime propagation and a nonzero closed state | `HasFullNorm.norm_sq_eq` recovers the profile squared norm; `conserved_current_confinement` confines a closed state to $\Re s=1/2$. |

The triangle has a literal algebraic edge. For $r\in(-1,1)$ and $1-rz\ne0$, DAZE's `julia_cell_mobius_defect` is the Selberg `modulus_identity` divided by $|1-rz|^2$:
$$1-\left|\frac{z-r}{1-rz}\right|^2=\frac{(1-r^2)(1-|z|^2)}{|1-rz|^2}.$$
The exchange $t=r$, $X=z$ is exact. For $r=p^{-1/2}$ and $z=p^{1/2-s}$ it gives a defect with numerator $(1-p^{-1})(1-p^{1-2\sigma})$, $\sigma=\Re s$. On a finite index set, let $Z_s\eta=(p_i^{1/2-s}\eta_i)_i$, with every $p_i>1$. From $W Z_s\eta=\eta$, norm preservation by $W$, and $\eta\ne0$, derive
$$\sum_i(1-p_i^{1-2\sigma})|\eta_i|^2=0.$$
For $\sigma\ne1/2$ all coefficients have the same strict sign, and a nonzero component makes the sum strictly signed. The summable infinite version is also formalized. Thus current balance forces $\sigma=1/2$. Exact `HasFullNorm` supplies norm saturation for a compactly supported profile and a finitely dependent digit vector (up to $\epsilon^2$ loss in its approximate version). A map from those digit objects to DAZE states and the conservation law would be needed for a combined theorem.

**T1** isolates the actual conservation deficit. **T2** identifies the same Möbius identity in both local operators and the separate norm-saturation mechanism. **T3** runs current confinement backward: to prove a zero is on-line by this method, produce a nonzero closed state at that zero with a valid summable balance. **T4** certifies the Schur-inlet obstruction: if $(B-Q)x=(E_0 b_*)e_0$ with $b_*=0$ and a finite multiplier, then $(B-Q)x=0$; a nonzero state needs a nontrivial kernel. Injectivity forces $x=0$. This is exactly the remaining global state-production wall. An omitted constraint alone does not prove that every analytic framework has off-line deformations.

Sources: `strikes/selberg_unconditional/SelbergNonIntegrality.lean`; `../lpi163_daze_full_paper/DazeConservedCurrent.lean` (nine theorems, including the finite/summable current and two Schur-inlet lemmas); abc-lean `src/New/Lift/DigitPoint/DigitFiltration.lean:328`, `src/New/Lift/FullNorm/Rules.lean:76`. The DAZE worker's successful Lean source check reports the standard three axioms for all nine theorems; its 90s fresh replay timed out.

## 4. Law-4 audit · height estimates and analytic rigidity

The common ABC operator at pinned upstream commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` is $c\le e^{D_n}\operatorname{rad}(abc)^{r_n}$ for primitive positive $a+b=c$, with $D_n=2^{2^{12n+89}}$, $r_n=1+1/(n+1)$. Why does it imply finiteness? After extracting radicals of the perfect powers, the height appears on both sides with a strictly positive exponent gap. Why is effectiveness an upgrade? Keeping that gap and the upstream constant explicit bounds the height before taking finite sets.

| Prior art | Local quantitative upgrade and dependency |
| --- | --- |
| abc-lean `PrimeFactors.infinite_non_wieferich` already proves infinitude | `WieferichCount.silverman_non_wieferich_lower_bound` counts distinct primes $W_a(X)\ge\log X/(12\log a)$ for $X\ge\exp(12(2\log a+4D_1/3))$, $a\ge2$. The order-fiber bound controls repeat counting. |
| abc-lean `PerfectPowers.hall`, `pillai`, `pillai_perfect_powers` already give weak Hall and finiteness | `HallPillai.hall_explicit_x` gives $|x^3-y^2|\ge e^{-D_n/r_n}x^{1/2-3/(n+2)}$ for positive natural bases with nonzero gap. Weighted Pillai gives $M\le e^{36D_5}(AB|c|)^{42}$ outside $(2,2)$, $M=\max(Aa^x,Bb^y)$, $A,B>0$, bases/exponents $\ge2$, nonzero signed gap $c$. |
| abc-lean `PrimeFactors.brocard_finite` already proves finiteness | `BrocardBound.brocard_explicit_bound` gives $n\le D_1=2^{2^{101}}$ from $n!+1=m^2$. This supplies a finite effective bound, without an exhaustive classification. |
| abc-lean `Fermat.generalized_fermat`; math0 PR #190 already has ABC-hypothesis Fermat–Catalan/Beal finiteness and an upstream ABC bridge | `FermatCatalanBeal` adds explicit bounds $z^r\le\lfloor\exp(1764D_{41})\rfloor$ and $\lfloor\exp(144D_{11})\rfloor$ respectively, using uniform margins $1/1764$, $1/144$. Local Beal finiteness is weaker than the unconditional claim below. |

These are effective upgrades relative to the audited qualitative Lean statements, with no world-priority claim for the classical estimates. All four local height modules are `VIA_ABC_LEAN`; standard-axiom printouts and module replay certify use of the imported declarations. The upstream ABC validity is inherited. [abc-lean source](https://github.com/lsernau/abc-lean), [Foundation-0/math0 PR #190](https://github.com/Foundation-0/math0/pull/190).

The public `openai/math` family 385 already presents the unconditional Lean theorem `OAI.NumberTheory.Beal.conjecture` for positive natural bases, exponents at least three, and a common prime divisor of every solution. The declaration and its proof body were checked in the public source for this audit, with no independent full replay of its dependency tree. Thus Beal itself cannot be claimed as a new local resolution. [Beal/Main.lean](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Beal/Main.lean).

**T1** compares conclusions and upstream hypotheses, rather than names. **T2** rewrites the qualitative bounds as height-gap inequalities. **T3** solves those inequalities for the explicit height and count thresholds. **T4** stops at the radical operator's domain: primitive integer sums and their radical/height relations supply no Mellin-state balance, twist compatibility, or spectral location. SelbergNonIntegrality and DazeConservedCurrent use Mathlib alone and prove their stated local rigidity implications without ABC. The distinction is new formalized quantitative consequences versus independent unconditional arithmetic/norm rigidity.

## 5. T1–T4 negative control · Creutz–Wilkinson

**T1.** Theorem 1/8 gives a nonempty Brauer set with at least two rational singular members (smooth base locus, global field, characteristic different from two). Theorem 9 is sharp for zero/one rational singular members. The input is a pencil of quadrics and its local Brauer evaluations.

**T2.** Strip the geometric labels. Proposition 3 gives the involution law
$$\gamma_T(\iota(t))-\gamma_T(t)=\operatorname{Cor}_{k(U)/k}\gamma_T(U)$$
in the Brauer group on its stated domain. The obstruction is a sum in $\mathbb Q/\mathbb Z$ of local invariants of quaternion classes.

**T3.** Try inverting the obstruction via the involution or a defect map. Applying the involution twice makes the translation term 2-torsion. A real additive conserved-current functional on this torsion subgroup must send it to zero: $2h(1/2)=h(0)=0$. Thus a defect-preserving additive transfer into a real signed-norm or ABC height gap cannot retain its essential nonzero value.

**T4.** Section 6 explicitly computes the evaluations on the one-rational-singular-member example, with $f_T(z)=z^2+z/2-1/4$, $f_U(z)=z^2+2z+5$. The local constants are $1/2$ at $\infty,3,41$ and zero elsewhere, including at 5 (Lemma 10 and proof of Thm. 9). Summing gives $3/2=1/2\pmod{\mathbb Z}\ne0$ on every adelic tuple. This certifies the paper's obstruction, with the exact final sum checked directly. No additive real-valued defect bridge preserves it, and the audited ABC/Selberg/DAZE operators furnish no other applicable bridge. **TRUE_BEDROCK / NO_TRANSFER** for this tested transfer; there is no claim about every conceivable future arithmetic-geometric correspondence. [Creutz–Wilkinson, Prop. 3 and §6](https://arxiv.org/html/2612.25651v1).

## 6. Future-back inversion and final boundary

If a future global arithmetic L-function rigidity theorem is obtained along these lines, its decisive step will have to identify the extra constraints and prove that every target zero satisfies them. The current receipts fix three actual implications and their interfaces. The Selberg arithmetic wall excludes the continuous integral degree-25 deformation; the converse theorem recovers automorphy in its restricted domain; DAZE confines nonzero states that satisfy current closure. The missing inter-domain maps, globalization of the zero-to-state construction, and arbitrary automorphic zero-location theorem remain open in this audit. This is the limit of the transfer established by W2-D.

W2-D receipt: 42/42 axioms checked, source elaboration 0, existing module replay 0, fresh replay timed out (60s, exit 124), three independent exact Python execution modes 0/0/0. See `strikes/selberg_unconditional/SUMMARY_SELBERG_UNCONDITIONAL.md`.
