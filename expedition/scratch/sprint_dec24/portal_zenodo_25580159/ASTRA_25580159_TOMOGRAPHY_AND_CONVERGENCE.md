# ONE ~ Millennium · What the six arguments establish

**Stephanie L. Onweller · [Zenodo 25580159](https://zenodo.org/records/25580159) · LPI-349 · Portal 808**

## The short version for Raz

**The paper gives us several reliable ways to check a calculation. It leaves all six Millennium problems open.** The easiest way to see the difference is to ask what happens after the last case we checked.

* **Sometimes we can account for everything left over.** Imagine a chain whose links are numbered by consecutive primes. How little energy could it take to move the chain by a fixed amount? The first 7,980 links can be checked exactly. A separate inequality covers every link beyond them, however long the chain gets. Together they pin down the lowest possible energy to within two ten-billionths.
* **Sometimes the next case is still unknown.** A second test passes at every one of the 5,761,455 primes up to 100 million. Extending it forever would settle the Riemann hypothesis. The argument for that extension already assumes the hypothesis.
* **Sometimes the instrument measures something else.** One proposed test signals a zero where the function of interest stays away from zero. In the fluid model, two spheres of different sizes expose a similar mistake. Counting equal angles gives the larger sphere too little weight. With actual surface area, the quantity predicted to fall starts by rising.

The practical payoff is a set of small tests with known answers. We can use them to catch a missing boundary term, a wrong sign or a change of units before trusting a larger calculation. The proof files also show exactly which hard assumptions a reader would still have to supply.

[Results and counterexamples](#results) · [Law 4 and the audit](#law4) · [Law 5 and Stage 1](#law5) · [Full chapters](#chapters) · [Disk certificate](#disk) · [Saved output](#transcript) · [Six source comparisons](#annex) · [Receipt](PORTAL_25580159_RECEIPT.md)

<a id="results"></a>

## What the evidence supports

The saved [CPU verifier](verify_zenodo_25580159_astra.py) checks exact identities, rational inequalities and numerical parts of proofs. The chapters supply the analytic arguments. A successful check can mean that a printed assertion failed exactly as predicted. The assembly compared the three saved transcripts byte for byte and checked the files against local manifests. It did not rerun the verifier, the large sieve or Lean.

| Result | Decisive evidence | Scope |
|---|---|---|
| Prime Gram bottom | $6.7923378519\le\inf_{N\ge1}\lambda_{\min}(G_N)<6.7923378521$. The corrected head at $67923378519/10^{10}$ and the tail prove the lower bound. The ordinary $G_{4059}$ at $67923378521/10^{10}$ gives the upper bound. | The infinite operator defined by form closure has the same bottom. The stronger bracket goes beyond the supplied Lean floor $6792337/10^6$. |
| One-face Jacobi gap | $6.0511253608471<\Delta_1<6.0511253608473$ at $s=1$. Four rational tests count $0,1,1,2$ negative pivots with the remaining tail enclosed. | Fixed spacing. The 1,024-step Matthews and harmonic estimates have separate tail arguments. |
| Two-terminal response | Two networks at each of 12 steps give 24 exact graph checks. Starting at $R=r=1$, each response is $\frac1w\left(\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}\right)$ with $w=(2+R)/(3+R)$ or $1+r/(1+r)$. | Contraction selects $R_\infty=\sqrt3-1$ and $r_\infty=\varphi=(1+\sqrt5)/2$. Neither resistance is a quantum energy. |
| Three-axis $SU(2)$ | The squared row norms have limiting covariance $1/20-1/36=+1/45$. The error bound certifies positive sign already for $\chi\ge10^{16}$. | Gaussian radial weight as specified in E.4. The four-axis proof establishes eventual sign separately. |
| Counting | All 2,198 multilinear Boolean polynomials of degree at most two in dimensions 0–4 agree with direct sums and polar ranks. A rank-20 case also passes. For $J_4-I_4$ there are 32 parity solutions, 24 anchored, 9 covers. | Enumeration, the permanent and $256^{-1}\sum_\alpha G_\alpha=9$ agree. Cubic work applies to one assembled phase. The number of phases still matters. |
| Prime ray | All 10 bins through $p\le10^8$ pass. The lower margins are $50850816057/10^{12}$ below 5 and $85761848265/10^{12}$ from 5 onward. | Finite. The separate 12,252-center check through 131101 covers the compact interval in the conditional reverse implication. |

### Where a proposed inference breaks

| Location | Witness and consequence |
|---|---|
| E.1(ii), TeX 401–405 and 3624 | The disk of radius $10^{-8}$ about $0.97387531176197+37.15635476605551i$ contains exactly one zero of $\eta-s\eta'$ and none of $\eta$ or $\zeta$. The printed detector has $L_N=0$ there for every $N$. This refutes condition (ii) and leaves RH undecided. |
| TeX 797, 1280, 1767 | Respectively $\det\mathcal Z_{8,2}>1/10$ excludes the reported log determinant $-12.6048$, $\det\mathcal R_{E,2}>31000$ excludes $35.3267$, and the Hodge minimum $>112/113$ excludes $0.9834$. |
| E.2–E.3 | $10^{-36}z^2+690z^4$ has four zeros in the small disk and central order two. A zero cycle map misses the identity. For $(1,-1,0)$ the weighted pairing with the constant vector is $3/4$ up to common scale. The raw Vandermonde condition number exceeds 55. |
| E.4 | At $u=0$ the Jacobi gap equals $3\kappa$ and strictness fails. A probe seeing only level 1 can miss level $1/2$. The positive $SU(2)$ covariance disproves universal negativity. |
| E.5 | Equal-angle pullback with $x=(5,1)$ and $D=\operatorname{diag}(1,26)$ gives $\Omega=51$, $x^TDGx=-141$, $\Omega'=178>0$. Area-normalized coupling restores the estimate for the corrected scalar model. |
| E.6 | The original six-label NO example has no anchored states. The repaired example attains 126. The sharp weighted bound is $4660/[37(L_0^2+a^2)]$. The minima at 3530–3544 fail, and a single shell can hide a grid with arbitrarily large internal width. |

A small warning about matrix comparisons also matters in several chapters. The [saved control](verify_zenodo_25580159_astra.py#L746) uses $G_2=\left(\begin{smallmatrix}13&-10\\-10&34\end{smallmatrix}\right)$. Scaling the first coordinate of $(1,3)$ by two lowers its energy from 259 to 238. A bound on the smallest eigenvalue after diagonal rescaling does not order the energies of all fixed vectors.

These are quick reference points. The complete chapters below retain the additional counterexamples, normalization choices, proof details and table checks.

<a id="law4"></a>

## Law 4 · What the formal statements assume

An axiom list records global dependencies. A local premise can contain the entire conclusion and leave the list empty. Compare the actual binders in the [source annex](#annex) with the paper's intended mathematical objects.

| Bridge | What still has to be supplied |
|---|---|
| [E.1](#source1) | `hRayPos` and `hLandauBridge` for an abstract function and proposition. For the actual prime ray the chapter proves an equivalence with RH. |
| [E.2](#source2) | `hModularityContinuation`, `hShaFinite`, `hGlobalEllipticRayPos` and `hRankBridge`. The last provides the rank implication. The TeX assumes the refined formula as well. |
| [E.3](#source3) | `hTargetAlgebraicCorrespondence`. With the splitting, compatibility and construction premises this is equivalent to surjectivity on the target. |
| [E.4](#source4) | `hContinuumScalingLimit` bounds a number. `hOSReconstruction` grants the predicate for every positive threshold. Constructing a nontrivial continuum theory with a physical gap remains open. |
| [E.5](#source5) | `hGlobalLargeData3DRegularity` supplies the smoothness conjunct directly. The uniform large-data estimate needed by the periodic argument is missing. |
| [E.6](#source6) | `hUniformLowerBoundTransfer : PNeqNP` supplies separation directly. The TeX implications point toward equality given efficient counting or a suitable encoding and separator. |

**Verdict.** No open Millennium problem is proved. The saved audit is the author's dependency report. The table below groups its rows by source namespace, attributing private generated entries to their owning module. “Source” counts lines beginning with `theorem`. “Empty” and “Private” are subsets of “Rows” and can overlap. The author's named chapter counts in order are 20, 36, 37, 14, 47, 43. The literal source count uses a different rule.


| Module | Source | Rows | Empty | Private |
|---|---:|---:|---:|---:|
| [TriuneCodon](derived/lean/TriuneCodon.lean) | 20 | 31 | 0 | 0 |
| [Coupling](derived/lean/Coupling.lean) | 15 | 18 | 0 | 0 |
| [Catenoid](derived/lean/Catenoid.lean) | 5 | 7 | 0 | 0 |
| [U16Walsh](derived/lean/U16Walsh.lean) | 19 | 29 | 9 | 0 |
| [Mellin](derived/lean/Mellin.lean) | 5 | 7 | 0 | 0 |
| [PrimeSpine](derived/lean/PrimeSpine.lean) | 3 | 13 | 0 | 0 |
| [MinimalThroat](derived/lean/MinimalThroat.lean) | 18 | 30 | 0 | 0 |
| [GramFloor](derived/lean/GramFloor.lean) | 13 | 49 | 0 | 0 |
| [GramFloorCert](derived/lean/GramFloorCert.lean) | 11 | 79 | 18 | 4 |
| [GramFloorVerified](derived/lean/GramFloorVerified.lean) | 10 | 10 | 2 | 0 |
| [RiemannHypothesis](derived/lean/RiemannHypothesis.lean) | 22 | 51 | 0 | 0 |
| [BSD](derived/lean/BSD.lean) | 36 | 97 | 22 | 20 |
| [Hodge](derived/lean/Hodge.lean) | 37 | 75 | 0 | 0 |
| [YangMills](derived/lean/YangMills.lean) | 15 | 33 | 0 | 0 |
| [NavierStokes](derived/lean/NavierStokes.lean) | 47 | 90 | 0 | 0 |
| [PvsNP](derived/lean/PvsNP.lean) | 34 | 137 | 0 | 0 |
| **Total** | **310** | **756** | **51** | **24** |

Ignoring list order, the [756 supplied entries](raw/github_companion/millennium__lean__axiom_audit.txt) divide into 51 empty, 151 with `propext` alone, 1 with `Quot.sound` alone, 144 with those two and 409 with both plus `Classical.choice`. All six bridge entries belong to the last group. The 20 private BSD entries and 4 private GramFloorCert entries are included in the 51 empty rows.

<a id="law5"></a>

## Law 5 · Seven pillars and the next Stage-1 tests

The [interposition index](INTERPOSE_HITS.json) lists candidates. The test here is whether the inputs, operation and observable agree, or whether an explicit obstruction prevents transfer. These are **proposed CPU tests**. The saved transcript certifies the source examples only. The links identify the receiving code or study.

### 1. Pure mathematics and formal proofs · prime Gram and Sturm inertia

For [`quotient-lp-bounds`](../../../repos/quotient-lp-bounds/README.md) the reusable object is an independently checkable rational certificate. In the [prime checker](verify_zenodo_25580159_astra.py#L123) the signed consecutive minor ratios are scaled $LDL^T$ pivots. With nonzero minors the sign changes starting from $P_0=1$ count negative eigenvalues of the shifted tridiagonal matrix. That is exactly the inertia computed by [C1](../../../studies/unified-schur-certifier-v1/schur_cayley_certifier.py#L499). A positive semidefinite constraint can use this witness. A quotient graph's edge inequalities and Farkas flows require separate data.

**Stage 1.** Give a second checker the prime list, threshold numerator and denominator, size and boundary convention. Compare its dense rational inertia to the [Sturm pairs](verify_zenodo_25580159_astra.py#L721) on $G_8,G_{10}$. Require $(0,1)$ for the first levels and $(1,2)$ for level two at $N=10$. For the all-size lower certificate require the corrected terminal diagonal and the tail argument. Reject a corrected head passed as the upper witness, an omitted endpoint square, or an unhandled zero pivot. A spectral floor supplies no zeta-zero operator.

### 2. Architecture and silicon · CrystalSpinor and three-input gates

With the $-i\sigma_j/2$ convention the $SU(2)$ Lie bracket is the cross product. [CrystalSpinor's rotation and mirror tests](../crystalspinor_v0/verify_crystalspinor_invariants.py#L518) share that operation. Under a proper rotation $Q$, $(Qx)\times(Qy)=Q(x\times y)$. Under reflection a determinant factor appears. The E.4 penalty $\sum_{i<j}\|X_i\times X_j\|^2$ is invariant in either case. Squaring loses the sign that precession keeps.

**Stage 1.** Use a proper signed permutation and a mirror on the same three vectors. Require the bracket's orientation sign and invariant penalty. Keep the unnormalized three-axis measure as a separate covariance control using $\mathbb E F_i=1/6$ and $\mathbb E F_1F_2=1/20$ in the strong-coupling limit. After projection to unit rows, $F_i=1$ identically and the covariance must be zero. Transferring $+1/45$ to normalized activations would fail this control. For the [LOP3 truth-table convention](../../overnight_wave_dec24/strike2b_lop3_architecture/verify_wht3_and_drought_router.py#L51), keep bit address $4a+2b+c$ fixed in the next test.

### 3. Optimization and quantization · SiliQuant, Weft and LOP3

The [SiliQuant eight-point butterfly](../../../portals/siliquant-pr85/studies/audit115r-e8had-simd-ballpack/e8had_isometry_oracle.py#L128) and [normalized FWHT](../../../repos/sili-vertical/src/sili_vertical/codecs_ref.py#L327) use the Sylvester recursion $W_{2n}=\left(\begin{smallmatrix}W_n&W_n\\W_n&-W_n\end{smallmatrix}\right)$. For `W8` and `W16`, $W_n^TW_n=nI$. For Boolean phase $q$, the Walsh coefficient at $k$ of $(-1)^q$ is exactly the [Gauss sum](verify_zenodo_25580159_astra.py#L762) of $q(x)+k\cdot x$. This gives [Weft](../../../repos/siliconcordat-weft/README.md) a candidate check for a Boolean gate representation at its compilation boundary. It does not certify the floating-point adapter or any speed or accuracy gain.

**Stage 1.** Compare every integer basis column with the raw fast transform, then test the scale separately. Require $W_n^2x=nx$ and normalized squared norm preservation. Flip a bit index to catch permutations that preserve norms. For each of the 256 LOP3 tables compute the Boolean polynomial by Möbius inversion. For the 128 with zero cubic coefficient, compare all eight signed Walsh coefficients to pair elimination. Route the remaining 128 to direct enumeration. Keep $uv$, $uv+u+v$ and $x$ as sign and cancellation tests. Use `J4-I4` as an end-to-end count of 9. The complex characters of $U(16)$ do not obey the bit group's convolution law, and quadratic elimination does not cover arbitrary compositions of gates.

### 4. Physical and manufacturing systems · C2, P538 and OptiFab

The [24 network responses](verify_zenodo_25580159_astra.py#L501), [C2 boundary map](../../../studies/unified-schur-certifier-v1/schur_cayley_certifier.py#L561) and [OptiFab block elimination](../../../track-s51-optifab-schur-metrology-closure/optifab_schur_metrology_oracle.py#L331) share $A-BD^{-1}B^T$ with invertible interior block $D$. Feed the reduced admittance $Y$ into [P538](../../../studies/unified-schur-certifier-v1/schur_cayley_certifier.py#L744) with unit reference impedance. Its Cayley map then gives
$$
S=(I-Y)(I+Y)^{-1},\qquad I-S^*S=2(I+Y^*)^{-1}(Y+Y^*)(I+Y)^{-1}.
$$

**Stage 1.** Compare the two elimination orders and the closed response for every graph. For $Y=w^{-1}\left(\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}\right)$ require scattering eigenvalues $1,(w-2)/(w+2)$ on the common and difference modes. Test passivity and reciprocity. A positive finite resistor dissipates energy in the difference mode, so a blanket unitarity assertion must fail. Reject a floating disconnected interior. Keep shifted Jacobi pivots in the inertia test, where negative pivots are meaningful. Neither optical yield nor a continuum mass gap follows.

### 5. Historical and foundational corpora · Bayt al-Hikma

The heritage [S89 graph checker](../../../track-s89-islamic-heritage-corpus-atlas/s89_heritage_atlas_oracle.py#L671) counts signed rational pivots. Its Laplacian calculation supplies a precise comparison with the two-terminal networks. Shared words such as “golden”, “triad” or “harmonic” do not establish a mathematical dependency or historical lineage.

**Stage 1.** First replace the S89 edge weights by ones for a synthetic control. Reduce this unit-weight $K_{10}$ fixture to two vertices by eliminating the eight interior coordinates with both terminals fixed. The interior block is $10I_8-J_8$. Require boundary conductance 5, effective resistance $1/5$ and response inertia $(1,0,1)$ in positive, negative, zero order. Restore the S89 weights and compare all 45 effective resistances with the grounded inverse. Require the weighted Foster sum to equal 9. Record this as a modern check on a graph, with any historical attribution requiring independent textual evidence.

### 6. Biological and connectome systems · S102

The initial search found no biological match. [S102's rational pivot code](../../../track-s102-drosophila-malecns-connectome/s102_malecns_connectome_oracle.py#L388) does provide a matrix control. The exact shared operation is symmetric $LDL^T$ with nonzero pivots. A directed connectivity matrix has no automatic identification with this symmetric prime stencil. The words “DNA” and “codon” define no biological mapping.

**Stage 1.** Pass the two synthetic shifts $G_2-6I$ and $G_2-10I$ to the pivot counter. Their determinants are $96$ and $-28$, respectively. Require $(2,0,0)$ and $(1,1,0)$ in S102 order. Reject a nonsymmetric input before factorization and require a zero-pivot guard at shift 13. No inference about a measured network follows.

### 7. Verification, governance and swarm efficiency · Aletheia

The initial search also returned no matches for this pillar. A concrete check is to join each theorem name in the [supplied log](raw/github_companion/millennium__lean__axiom_audit.txt) to its declaration and compare the premises with its target. This is a provenance check. A dependency count alone cannot measure the strength of a theorem.

**Stage 1.** Pair the six declarations below with one altered claim each. Require rejection of a missing hypothesis, a changed sign in the P versus NP conclusion, or promotion of an author-reported build to a local replay. Bind the prime threshold, matrix boundary, metric, cutoff and normalization to the corresponding evidence. A second reviewer should be able to recover the same distinction between a finite test, an analytic argument and a conditional theorem using only those records.

**First priority.** Start with the two-terminal response and the signed Walsh coefficients. Both have small exhaustive checks and predictable failure cases. Follow with the Gram certificate reader, where confusing the two boundary conditions would reverse the meaning of the evidence.

<a id="chapters"></a>

---

The five supplied files follow verbatim in the order [front](derived/front.md), [arithmetic](derived/arithmetic.md), [throat](derived/throat.md), [counting](derived/counting.md) and [disk](derived/disk.md). The last is a supplement to E.1. First-person accounts of fetching or checking material belong to the original analysis.


# ONE ~ Millennium · A mathematical referee report and exact operator audit

**LPI-349 · 25 December 2026 · [Zenodo 25580159](https://zenodo.org/records/25580159)**  
Stephanie L. Onweller · [ORCID 0009-0008-8469-7728](https://orcid.org/0009-0008-8469-7728) · 23 December 2026  
Exact record title **ONE ~ Millenium ~ Riemann, BSD, Hodge, Yang Mills, Navier Stokes, P vs NP**. The monograph spells *Millennium* with two n's.

## Referee decision

**None of the six classical conclusions is established by this package.** Several independent results deserve to be retained. In particular the stronger prime Gram floor survives a full integer replay, the tent test gives a real RH equivalence, and the one-face and weighted ladder estimates can be certified with infinite tails. I would require corrections to the disk criterion, the shell norm, the covariance sign and the counting claims before relying on the advertised chain of implications.

| Bridge | Unconditional content retained | Classical step and Lean scope | Decisive check |
|---|---|---|---|
| E.1 RH | Mellin nonvanishing, simplicity test, finite tent inequalities, weighted spectral bounds given margins | Actual ray positivity is equivalent to RH by the argument below. Lean applies an assumed implication to arbitrary `D` and `RH`. | **FALSIFIED** disk condition (ii) for the printed centers. The enclosed function has a zero near $0.974+37.156i$ where zeta is nonzero. |
| E.2 BSD | Exact height comparison under stated normalization, finite reductions, analytic packet implication | **CONDITIONALLY_TAUTOLOGICAL** in TeX. The rank and refined formula are inputs. Lean asks only for a propositional rank conclusion via `hRankBridge`. | Four zeros in a disk permit order two. The displayed regulator determinant table fails. |
| E.3 Hodge | Product cycles, finite moment recovery, rational linear equivalences | **CONJECTURE-EQUIVALENT** lift given the split surjection. Lean assumes an abstract correspondence realizing it. | A zero cycle map on a nonzero one-dimensional target admits no such lift. Weighted primitivity also fails. |
| E.4 Yang–Mills | Fixed-spacing ladders, positive-radius mode integrability, cylinder-form gap | **CONDITIONAL** continuum reconstruction needs an actual nontrivial limit with physical gap. Lean grants a predicate at every positive threshold. | The strict one-face endpoint and the universal negative covariance are **FALSIFIED**. |
| E.5 Navier–Stokes | Torus energy, 2.5D and small perturbations, scalar shell decay with compatible normalization | **CONDITIONAL** periodic continuation criterion. Lean directly assumes full smoothness. | **FALSIFIED** physical-area decay for pointwise angular coupling. Two shells give $\Omega'(0)=178$. |
| E.6 counting and P vs NP | Parsimony, cubic assembled-character sum, width-dependent counting, carry lower bound | **CONDITIONAL** routes to equality. Lean assumes `PNeqNP` itself, the opposite intended direction. | **FALSIFIED** numerical minima and seam-only complexity argument. The sharp anchored unweighted minimum is 126. |

“Unconditional” here allows ordinary explicit domain restrictions, e.g. positive weights, finite support or a specified representation. “Falsified” always refers to an identified formula, test or inference. No finding here refutes a [Clay problem](https://www.claymath.org/millennium-problems/). The strongest conclusions below use short independent arguments together with [integer and rational checks](verify_zenodo_25580159_astra.py). The [transcript](verify_zenodo_25580159_astra.out) reports checks, including successful detection of counterexamples.

## Sources and scope

* **Primary evidence.** TeX line references use the one-based [361,106-byte source](raw/ONE_Millennium.tex-9) in the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) deposit. Compare the [summary](raw/ONE_Millennium_Summary_PDF_layout.txt), [description](raw/ZENODO_DESCRIPTION.txt), [record](raw/zenodo_api_25580159.json) and [version response](raw/zenodo_api_25580159_versions.json). The supplied response has one hit under concept 25580158. The paper's sibling is [10.5281/zenodo.23575568](https://doi.org/10.5281/zenodo.23575568), *ONE: The Cartographer's Lantern ~ Prime Numbers, DNA and Space-Time*. The local [link graph](LINK_DAG.json) records the same ORCID, concept 22908833 and a separate later [25585834](https://zenodo.org/records/25585834) version named in the GitHub README. A cross-reference to the larger work is not evidence that an omitted step was checked here.
* **Provenance.** [T⁰ extraction](T0_EXTRACTION.md) and [claims ledger](T0_CLAIMS_LEDGER.jsonl) index 419 equation, 324 table-row, 74 theorem and 8 claim records. These are extraction categories. The first “equation” row, for instance, includes title-page markup. The [98-node, 137-edge graph](LINK_DAG.json), [operator list](STAGE_B_OPERATORS.txt) and [interposition hits](INTERPOSE_HITS.json) serve as indexes only. The list's “self-adjoint divisor/zero functional” and “pole locus sigma = 21/2” have no such theorem in the TeX. The waist uses $\sigma=1/2$ by definition. The genuine self-adjoint operators in Chapter 4 act on different spaces. No spectral realization of zeta zeros is supplied.
* **Formal evidence.** The local [nine-file manifest](raw/github_companion/GITHUB_COMPANION_MANIFEST.json) contains the aggregate importer and audit driver. I fetched the 16 imports as text from [commit 0862f360](https://github.com/stephanieonweller-stack/ONE/tree/0862f3606e2997e25e9c9dc4e7d19fc7342f0490/millennium/lean/OneMillennium) into [derived/lean](derived/lean/manifest.json). The manifest binds paths, Git blob IDs and SHA-256 digests. The oracle checks all blobs, all nine local companion files and the TeX digest. The [starter dependency note](raw/github_companion/millennium__lean__existing_starter__DEPENDENCIES.md) describes a separate pending handoff. Its targets and imported numerical inputs do not extend the proved statements of the 16 modules.
* **Evidence limits.** The [author report](raw/github_companion/millennium__lean__REPORT.md) lines 3–5, 78–79 claims a successful Lean 4.26.0/Mathlib build. The [audit driver](raw/github_companion/millennium__lean__AxiomAudit.lean) collects theorem entries including generated auxiliaries. The [text log](raw/github_companion/millennium__lean__axiom_audit.txt) has 756 distinct rows including all six bridges, 51 with empty dependency lists, all within the three reported axioms. A source scan finds 310 lines beginning with `theorem`, with chapter counts 22, 36, 37, 15, 47, 34. These differ from some of the report's “named” counts. Definitions such as the permanent equivalence and generated lemmas complicate such counts. I found no active `sorry`, `admit`, `native_decide` or custom `axiom` declarations in those sources. No Lean compilation or kernel replay was run. A theorem parameter is local to the statement, so even an empty axiom list could accompany a proof of $P\to P$.
* **Verbatim annex.** The final six sections quote each TeX theorem environment, the corresponding exact report line, and the full Lean declaration including its proof and all binders. The report gives prose summaries only. The distinction between those three sources matters wherever a conclusion is an arbitrary `Prop`. All commentary and additional proofs in this audit are separate from the quotations.

## Shared operators · from the author's construction to exact checks

### The prime matrix and its infinite limit

Use one-based primes $p_1=2,p_2=3,\ldots$ here. TeX 1848–1887 and [GramFloorCert.lean 319–340](derived/lean/GramFloorCert.lean#L319) specify an $N\times(N+1)$ stencil with row $-p_{j+1}e_j^T+p_je_{j+1}^T$. Thus
$$
G_N=M_NM_N^T,\quad (G_N)_{jj}=p_j^2+p_{j+1}^2,\quad
(G_N)_{j,j+1}=-p_jp_{j+2}.
$$
All other entries beyond the first off-diagonal vanish. For a zero-extended contact vector its form is $\sum_{k=1}^{N+1}|b_k|^2$, $b_k=p_{k+1}u_k-p_{k-1}u_{k-1}$ with the missing product at 1 set to zero. The last square $p_N^2|u_N|^2$ is necessary. Dropping it makes a square triangular problem. Swapping to $M_N^TM_N$ creates the null vector $(p_j)_{1\le j\le N+1}$. Already at $N=1$ the contact matrix is $[13]$ while the two-site matrix is singular. Cauchy–Binet gives $\det G_N=(\prod_{i=2}^{N}p_i)^2\sum_{i=1}^{N+1}p_i^2$ since the deleted-column minors have magnitudes $p_i\prod_{j=2}^{N}p_j$. This also gives $(G_N^{-1})_{11}=(1-4/\sum p_i^2)/9$ by cofactors.

**Why a finite certificate proves every size.** For $k>J\ge3$, expand $|b_k-3u_k|^2\ge0$ and bound the adjacent product by the sum of squares. On summing, the interior coefficient is
$$6p_{k+1}-9-3p_{k-1}-3p_k
=3[(p_{k+1}-p_k)+(p_{k+1}-p_{k-1})]-9\ge9.$$
The boundary cost is $-3p_J|u_J|^2$. Thus the form minus $cI$ dominates the first $J$ squares with terminal correction $-3p_J|u_J|^2$, minus $c$ times the head norm squared, plus $(9-c)$ times the tail norm squared. This works also for $N<J$ by zero extension. The corrected last diagonal is $p_{J+1}^2-3p_J$. For $c=A/D$ the scaled leading minors start with $P_{-1}=0,P_0=1$ and satisfy
$$P_j=(D a_j-A)P_{j-1}-D^2(p_{j-1}p_{j+1})^2P_{j-2}$$
with the second term zero at $j=1$. Positive minors give positive pivots by Sylvester. See [GramFloor.lean 81–145,192–300](derived/lean/GramFloor.lean#L81), [checkers 136–222](derived/lean/GramFloorCert.lean#L136) and [verified certificates 24–154](derived/lean/GramFloorVerified.lean#L24).

| Tested threshold | Corrected head $J$ | Last prime used | Evidence |
|---|---:|---:|---|
| $33/5$ | 6 | 17 | All six printed minors agree exactly |
| $27/4$ | 9 | 29 | 71-bit terminal minor and 9 Lean rational lower pivots |
| $6792337/10^6$ | 200 | 1229 | 7,386-bit terminal minor and 200 Lean lower pivots. Even $J=174$ through 1039 works |
| $67923378519/10^{10}$ | 7,980 | 81611 | All 7,980 positive, last has 499,606 bits. Independent integer replay of TeX, beyond the Lean threshold |

In particular “200 primes through 1229” counts 200 **rows**. There are 201 primes. Neither 200 nor 7,980 bounds the dimension $N$. The upper test is deliberately different. At $6.7923378521$, the **uncorrected** $G_{4059}$ has positive preceding minors and a negative last minor after shifting. Therefore
$$6.7923378519\le\inf_N\lambda_{\min}(G_N)<6.7923378521.$$
The uncorrected Jacobi matrices interlace strictly because their off-diagonals are nonzero. The oracle also brackets the first eigenvalue of $G_8$ and the first two of $G_{10},G_{5000}$ within half the final displayed decimal unit by Sturm sign counts. These confirm selected finite rows at 2446–2455 and 3021. The finite excited gap does not give the printed infinite gap to the same digits. A fitted rate for the residual to a rational lower bound cannot establish a limit equal to that lower bound.

**Infinite inverse and the missing domain step.** [PrimeSpine.lean 17–38,99–125](derived/lean/PrimeSpine.lean#L99) supplies the finite-support form and pointwise cancellation. On sequences let $T$ be the closure of the initial finite-support map $u\mapsto b$. It is closable by coordinatewise testing. The proposed
$$(By)_k=\frac{\sum_{i\le k}p_i y_i}{p_kp_{k+1}}$$
is Hilbert–Schmidt since its squared row norms are $\le k/p_{k+1}^2$ and $p_k\gg k\log k$ by classical prime growth. For finitely supported $y$, truncate $By$ at $m$ beyond the support. The only remaining error in the image has magnitude $|\sum p_i y_i|/p_{m+1}\to0$. Closedness and density extend $TB=I$ to all $\ell^2$. The floor gives injectivity. Thus $G=T^*T$ has inverse $BB^*$ of trace class, the finite-support vectors are a form core, and the above bracket holds for the infinite spectral bottom. This does **not** identify $BB^*$ truncated to $N$ with $G_N^{-1}$, e.g. $1/9$ versus $1/13$ at the first entry for $N=1$. The five partial trace decimals at TeX 2463 pass by summing downward-rounded terms with total error below $50001\cdot10^{-20}$. The remaining integral there is an asymptotic estimate.

**Green pairing under extension.** In TeX 718 write $J=[I,0]^T$ and $L=G_{n+1}JG_n^{-1}$. Then $L^TG_{n+1}^{-1}L=G_n^{-1}$, the top block is identity, and $w_{n+1}^TL=w_n^T$ for $w_n=G_n^{-1}e_1$. Old adjacent differences are preserved for real, unwrapped records. This is an exact isometry in the indicated inverse metrics. Entrywise positivity is a different property. The first extension sends $1$ to $(1,-10/13)$, refuting the order-preserving gloss in Stage B if order is coordinatewise. More generally the appended row uniquely minimizes the enlarged inverse-metric energy for a fixed prefix by the block inverse formula.

### The common finite geometry

* **Triad** (TeX 296–317, [TriuneCodon](derived/lean/TriuneCodon.lean), [Coupling](derived/lean/Coupling.lean)). The Gram is $r_0^2(3I-\mathbf1\mathbf1^T)/2$. At positive radius this gives the equilateral angles and one zero-sum relation. Subtract two circle equations to put their common points on the axis of the third vector. The two solutions are $Y_0$ and $Y_0-v_k$. Only the first lies on the third circle. The oracle uses integer coordinates $(2x,2y/\sqrt3)$ at unit radius. The identity $\varphi^2=\varphi+1$ reduces $3\varphi/(3+\varphi)$ to $(3+9\sqrt5)/22$. Squaring positive endpoints after rearrangement proves $1.051118718068<\gamma_*<1.051118718069$. The phases give $2\phi_3-3\phi_2=2\pi$, so the phasor returns to 1. The next $-20\pi/13$ value requires $\phi_5=0$ in the real lift. The first capacities are 13 and 38. These identities impose no selection rule for an arbitrary flow or for the passage threshold in TeX 315.
* **Two transforms** (TeX 515–537, [U16Walsh 13–179,247–261](derived/lean/U16Walsh.lean#L13)). Write $r=3^i(-1)^j\bmod16$. The eight rows $i_{\mathbb C}^{ai}(-1)^{bj}$ have complex Gram $8I$ by character orthogonality. All values have modulus one. The four real rows have **common kernel** $\{1,9\}$ and full support. The raw Sylvester matrix $W_8(x,y)=(-1)^{x\cdot y}$ has $W_8^TW_8=8I$ by summing a nontrivial parity over all bit triples. Divide either transform by $\sqrt8$ for a unitary operator with counting measure. The real quotient has four elements. The full groups $C_4\times C_2$ and $C_2^3$ have different exponents, so no group isomorphism or identical convolution law follows. The oracle checks all inner products by Gaussian integer phases and a separate bit-parity matrix.


## E.1 · Riemann hypothesis

**Three distinct tests.** In TeX 329–344 a centered *simple* zero is input. At such a zero the completed curvature quotient is exactly $|\eta'|^2$ by the product rule. The meridian speed is chosen to match it. The phase factors telescope (349–359), and two solutions with the same affine increments have isometric differences (426–443). These are useful enclosures and bookkeeping identities.

* TeX 400–419 bounds the change in disk center by $B_N-B_{N+1}$ via a triangular primitive of height $1/2$. With $B_N\downarrow0$ the lower distances telescope, giving a finite test of **simplicity at an already known zero**. The same estimate holds for $\sigma\ge1/2$ since $t^{-\sigma-2}\le t^{-5/2}$ for $t\ge1$. But summing the centers at general $s$ gives $\eta(s)/s-\eta'(s)$. Equivalently, the disks enclose $-s(\eta/s)'$. The separate disk certificate gives an off-line zero of this function with $\eta\ne0$. Thus E.1(ii) fails for the stated disks, and the identification at 3624 fails. Replacing the target by $\eta$ and enclosing its own tail would give a valid compact zero-free test by continuity and uniform convergence. The resulting global test would still require every compact rectangle.
* The symbol $M$ has yet another meaning at 594–606. The normalized cancellation equations $1+c_2+c_3=1+c_2/2+c_3/3=0$ uniquely give $(1,-4,3)$. Its multiplier is $M(s)=1-2\cdot 2^{1-s}+3^{1-s}$. Strict midpoint concavity of $x^u$ for $0<u<1$ and the triangle inequality prove both this multiplier and the tent transform $H(s)$ nonzero in the strip, using $u=1-\sigma$ and $u=\sigma$. The claimed change of sign of $f''$ at line 606 is false. Multiplying by $3^\sigma$ gives at most $6\log^2 2-3\log^2 3<0$ since $2^3<3^2$. The nonvanishing conclusion survives. The removable values of $H$ at 0 and 1 are positive. In particular the pole at 1 in the ray transform cancels **between** terms since $H(1)=C$.
* The ray at 611–621 and 699–722 supports a genuine reduction. For fixed prime $r$, the slopes of $-(\log r)f(r/X)$ progress through $0,-3\log(r)/r,+\log(r)/r,0$. All upward jumps are at half-primes. The locally finite sum is concave **between** consecutive centers, and $2D(p/2)=Cp-U_p$. Thus checking every center suffices. The vanishing tail beyond $3X$ allows finite sums on each fixed compact interval.

### Independent completion of the ray argument

Here $D$ means the paper's actual prime sum and $C=\log(27/16)$. The following supplies the reverse implication that the short proof at TeX 722 leaves to companion material. It also explains the roles of the constants at 634–640. The two-way result is an equivalence. It supplies no unconditional proof of either side.

**Lower bound implies RH.** On $\Re s>1$ the Mellin transform from 1 to infinity is
$$
\frac{C}{s-1}+H(s)\left(\frac{\zeta'}{\zeta}(s)+
\sum_{p,k\ge2}^{\!*}\log(p)\,p^{-ks}\right)+E_2(s),
$$
where the star ranges over all primes and all integers $k\ge2$. Only $p=2$ needs the compact correction at 717. The prime-power series is locally absolutely convergent for $\Re s>1/2$. There is no real singularity there, since $\zeta$ has no real zero on $(0,1)$ by the alternating series. Any nonreal zero in the right half of the strip would give a nonremovable pole. If $D(X)\ge-B\sqrt X$ eventually, add $B\sqrt X$ and remove a compact initial interval. The resulting nonnegative Laplace integrand under $X=e^t$ has a transform converging for $\Re s>1$. A finite abscissa of convergence is a real singularity by Landau's argument. Indeed, Taylor expansion leftward about a real point just to its right gives nonnegative terms under the integral and would force convergence past a regular abscissa. Thus the abscissa is at most $1/2$, excluding the proposed poles. Functional symmetry gives RH.

**RH implies strict positivity.** Put $A(x)=\sum_\rho x^\rho/[\rho(1-\rho)]$ over nontrivial zeros with multiplicity. Ordinary Mellin inversion of $-\zeta'/\zeta(s)\,x^s/[s(s-1)]$ yields, for $x\ge1$,
$$
A(x)=\sum_{n\le x}\Lambda(n)(x/n-1)+x(1+\gamma-\log x)-\log(2\pi)
+1+\log x-\tfrac{x+1}{2}\log(x+1)+\tfrac{x-1}{2}\log(x-1).
$$
The pole at 1 contributes $x(\log x-1-\gamma)$ to the integral and the pole at 0 contributes $\log(2\pi)$. The final three log terms with 1 sum the moved trivial-zero terms $\sum_{m\ge1}x^{-2m}/[2m(2m+1)]$. Take the continuous limit at 1. For this and the next two inversions the kernels decay quadratically on fixed vertical strips. Shift over heights avoiding zeros with logarithmic derivative $O(\log^2 T)$, then take left edges $\Re s=-(2m+1)$ to $-\infty$ using the functional equation. All zero sums here are absolutely convergent. See [Tao's explicit formula and contour estimates](https://terrytao.wordpress.com/2014/12/15/254a-supplement-3-the-gamma-function-and-the-functional-equation-optional/).

Under RH the weights $w_\rho=1/[\rho(1-\rho)]$ are positive. Conjugation and $\bar\rho=1-\rho$ give
$$
\begin{aligned}
K&=A(1)=2+\gamma-\log(4\pi)<0.047,\\
V&=\sum_\rho w_\rho|1-2\cdot2^\rho+3^\rho|^2
=12K-4A(2)+2A(3)-8A(3/2)\\
&=-2\gamma-2\log(2\pi)-25\log2+6\log3+10\log5<0.54.
\end{aligned}
$$
Consequently $\sum_\rho|H(\rho)|\le\sqrt{KV}<0.16$ by Cauchy–Schwarz. For $X>1$, the explicit formula for the tent gives
$$
\sum_n\Lambda(n) f(n/X)=CX-\sum_\rho H(\rho)X^\rho-\sum_{m\ge1} H(-2m)X^{-2m}.
$$
The trivial-zero sum is subtracted and its summands are positive by the integral definition. Removing higher prime powers to recover the prime sum adds at least the entire **even-power** contribution to $D$. With $Y=\sqrt X$ that contribution is $\sum_n\Lambda(n) f((n/Y)^2)$, with transform $J(s)=H(s/2)/2$. Here one must account for the **opposite** sign of the second trivial-zero sum. In detail,
$$
D(X)\ge (J(1)-0.16)\sqrt X-\sum_\rho |J(\rho)| X^{1/4}
+\sum_{m\ge1}\left[H(-2m)X^{-2m}-J(-2m)X^{-m}\right].
$$
We have $J(1)=2(2\sqrt2-1-\sqrt3)>0.19$ and
$\sum_\rho |J(\rho)|\le2(1+2\sqrt[4]2+\sqrt[4]3)K<0.47$
since $|\rho-2|\ge|\rho-1|$. Also $0<J(-2m)=\tfrac12\int_1^3 f(u)u^{-m-1}du\le1/2$. Thus
$$
D(X)>0.03\sqrt X-0.47X^{1/4}-1/[2(X-1)]>0\quad(X\ge16^4).
$$
The last margin at the cutoff exceeds $0.15$ and increases thereafter. For the compact part, the oracle uses directed integer bounds for $\log r$ via binary reduction and $2\operatorname{atanh}z$, $0\le z\le1/3$, then bounds $U_p$ above using prefix sums. All 12,252 centers through $131101$, the first prime past $2\cdot16^4$, pass. This closes the final interval as well. The constants use the elementary harmonic-sum enclosure $H_n-\log n-1/n<\gamma<H_n-\log n$ and alternating series in Machin's formula. The paper's stronger finite benchmark (659–681) is logically separate. Classical antecedents for a one-sided integrated prime bias include [Johnston's work on the average prime-counting error](https://arxiv.org/abs/2201.06184). This is a comparison of methods, with no priority claim for this particular tent.

**Lean boundary.** In `RiemannHypothesis.lean` 85–177 the telescope uses abstract step or membership and convergence assumptions. Lines 184–382 handle finite sums with the no-interior-half-center hypothesis. Lines 393–407 accept arbitrary `D` and `RH : Prop`, with no equation relating `D` to `centeredRay`. For $D\equiv1$ the positivity input is free and, given the proved kernel fact, the transfer premise is equivalent to the target. For the intended $D$, the argument above shows that `hRayPos` is itself RH-equivalent. The positive Gram floor enters another conjunct, with even $\mu_*=0$ allowed. The numerical observations about crossings, locked cells, fourth powers and $\xi$ currents (584–588, 645–655, 687–693) are separate claims. In particular the precise $Q$ and $\Delta_n$ calculations are not specified there for independent replay.

**Two quantitative checks.** At 755 the stated lower bound $0.0508508161$ is rounded **up**. In fact
$\mu(3)=(3C-\tfrac12\log2-\log3)/\sqrt6\in(0.050850816057,0.050850816058)$.
Use a downward bound for any certified finite prefix. At 797 even the conservative $\mu_j\ge1/20$ gives
$\det\mathcal Z_{8,2}\ge(\sum_{p\le23}p^2)(3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19)^2(\tfrac{1}{20}\cdot\tfrac{16}{113})^8>1/10$
by the stencil minors and $L_0=7/4$. This excludes the tabulated log determinant $-12.6048$ for the specified matrix. Algebraic stiffening at fixed positive input weights cannot supply those weights or identify any zero.

## E.2 · Birch and Swinnerton-Dyer

**Bridge.** TeX 3629–3636 assumes the rank equality for *every* curve, finiteness of Sha and the exact leading coefficient identity. The premise contains the [Clay rank assertion and the refined formula](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf). Finiteness of Sha in isolation is only one ingredient. Analytic continuation for elliptic curves over $\mathbb Q$ already follows from modularity. The absolute Hasse comparison at 1129–1144 gives $D_E^{\rm env}\ge2D$ term by term. The stronger chain $D_E^{\rm env}\ge2D>0$ at 1257 imports the ray problem. Its absolute values discard the signs entering the central order.

`BSD.lean` 1102–1125 is a theorem about matrices of dimension $r>0$ and four unconstrained propositions. The spectral bound is genuinely proved given a factorization, an inverse, symmetry, an upper quadratic bound and shell bounds. Given that bound and the three propositional inputs, `hRankBridge` is logically equivalent to `BSD_RankEq`. Neither an elliptic curve nor a leading coefficient occurs in the conclusion. The positive-dimensional bound does not cover rank zero.

**Central packet.** At 841–864 the parity and norm envelope yield the indicated geometric tail. The oracle's rational comparison is
$976/10^{17}+26050\rho^4/(1-\rho^2)<689\rho^2$ at $\rho=4\cdot10^{-9}$. This suffices for Rouché **given** the coefficient estimates and $c_0=0$. The finite inequalities in `BSD.lean` 101–160 do not derive those Mellin data. Four zeros in the disk allow central order two. Indeed $10^{-36}z^2+690z^4$ obeys the displayed derivative bounds and has two more zeros at $\pm i\sqrt{10^{-36}/690}$ inside the disk. This polynomial tests exactly what can be inferred from the bounds alone. The chapter correctly leaves $M_2=0$ open (860, 1189). Rounded leading-term agreement at 1207–1225 cannot certify a global identity.

**Finite arithmetic.** The title line 815 says rank 2, while 828–835 and the [LMFDB entry for 234446.a1](https://www.lmfdb.org/EllipticCurve/Q/234446/a/1) give rank 4 with the four displayed generators and trivial torsion. The Lean names `conductor_234446a1` and `generators_on_234446a1` (52–65) cover the integer factorization and point substitutions. Likewise 165 and 236–241 add the five counts and check specified masks and integers. The oracle goes further by counting points modulo odd primes, enumerating doubles and reducing all sixteen point sums, then intersecting the kernels for every $1\le n\le493$. This recovers $K_{17}=\{0,1,14,15\}$, $K_{29}=\{0,6,10,12\}$, first detections $(1,5,17,85,493)$, $a_{493}=36$, $a_{493^2}=133$ and $9012.572081\le P_E(3500)<9012.572082$ under the point-count convention at 1146. The mod-2 tests alone do not establish saturation at odd primes.

For 871–889, $D_mD_n=D_{mn}$ and $\|D_n\|\le e^{-\gamma(n-1)}/n$ justify norm convergence with $|a_n|\le2n$. The local inverse follows from the Euler recurrence. The sector updates use commuting idempotent intersection maps. Counting bases gives the Gaussian binomials $1,15,35,15,1$ and Möbius weights $(-1)^j2^{\binom j2}$. The stated image distribution at 875 explicitly requires Galois-image assumptions.

**Actual height enclosure.** There are two logically different checks at 927–945. Completing squares for $(10/9)I-(501/500)G_0$ concerns a fixed rational table (`BSD.lean` 246–341). To relate it to points, the oracle also checks the degree-seven Bézout identities for both $468892 a^7$ and $468892 b^7$ in the ideal generated by the displayed homogeneous duplication polynomials $F,G$. For coprime inputs their common output divisor divides $468892$. With $H=\max(|a|,|b|)$ the coefficient sums give reduced output height between $H^4/12364186100$ and $9579H^4$, hence logarithmic duplication defect less than 24. The convention that fits $G_0$ is
$$
\hat h(P)=\tfrac12\lim_{k\to\infty}4^{-k}h_x(2^kP).
$$
Eight exact duplications have truncation error at most $24/(6\cdot4^8)$ by a geometric tail. Bit lengths bound the remaining logarithms. Polarize via $[\hat h(P+Q)-\hat h(P-Q)]/4$. Errors against $G_0$ are less than $70\cdot10^{-6}$ on the diagonal and $40\cdot10^{-6}$ elsewhere. Thus $\|G-G_0\|_2<190\cdot10^{-6}$ by the row sum and $G_0\succ I/10$ by exact elimination. This proves **both** relative bounds for these points under this convention. Inversion then gives the stated dual bound.

The [LMFDB height convention](https://www.lmfdb.org/knowledge/show/ec.canonical_height) omits the half, which doubles the pairing and multiplies the rank-four regulator by 16. Its first displayed point $(4,3)$ in the paper's order already has height exceeding $10/9$ in that convention. The value for [37.a1](https://www.lmfdb.org/EllipticCurve/Q/37/a/1) at 1220 uses the full convention. In fact $\lfloor10^{10}\det G_0\rfloor=940228173$ matches the decimal at 1270, whereas the [database regulator](https://www.lmfdb.org/EllipticCurve/Q/234446/a/1) divided by 16 is approximately $0.09402156$. The table decimal fits a proxy, with fewer justified digits for the true regulator. An explicit normalization conversion is indispensable for a leading-term comparison.

**Regulator and contrasts.** At 1236–1265 the congruence and determinant follow from SPD and the shell bounds, with constants depending on the chosen generator basis and $L_0$. The determinant stays bounded as $a\downarrow0$ only if all offsets are nonzero. At 1270–1280, even accepting the paper's own regulator near $0.094023$, $\det G_4=2293200$ and $\prod_j R_j^2=47720465/65536$ force $\det\mathcal R_{E,2}>31000$, contradicting $35.3267$.

At 994–1009, $\Delta_i\chi_w=-2w_i\chi_w$ forces the four-way contrast $16c_{15}$. If $-c_w\ge\delta\ge0$ then $B=\sum_{w\ne0}(-c_w)ww^T\succeq\delta I$ using just the coordinate masks. Strict negativity gives a strict minimum at zero. The numerical signs and class counts require estimates beyond the abstract inequality (`BSD.lean` 490–493, 564 ff.). The finite transform at 1033–1040 inverts exactly on its eight channels. The claimed global zero-mode sum omits the origin and both bad-prime channels as partitioned. In particular $n=1$ contributes $I_2(1)>0$. Even the sum of omitted terms cannot vanish here. The origin and powers of 2 give an alternating sum at least $I_2(1)-I_2(2)>0$, and all terms from the other omitted channel have $n\ge117223$. For $\beta=2\pi/\sqrt{234446}>1/100$, $I_2(n)\le 2e^{-\beta n}/(\beta n)^3$ by $\log t\le t-1$ in the defining integral. Thus the entire absolute tail from $117223$ is less than $10^{-100}$ using $|a_n|\le2n$. Meanwhile integrating $\log^2(t)e^{-\beta t}(1-e^{-\beta t})$ over $2\le t\le3$ alone gives more than $10^{-4}$. Reinsert the omitted modes before claiming the global readback.

## E.3 · Hodge

**Bridge.** The equivalence at 3641–3649 is correct for a surjective rational linear $R$ and an invertible receipt on its image. With $RE=I$ and $\mathrm{cl}_X\mathscr T=R\mathrm{Rec}^{-1}$, the map $\mathscr T\mathrm{Rec}E$ is a right inverse to the cycle-class map. Conversely, surjectivity supplies a section by choosing preimages of a rational basis. If $R$ were already induced by an algebraic correspondence, pushing forward the coordinate cycles would have provided these preimages immediately. TeX 1573–1627 starts with a *linear* retraction and constructs the cohomology class $\Theta_R$. Algebraicity of that class is exactly the missing condition. Products $D_S\times Z_S$ prove sufficiency of basis cycles and intersecting then projecting proves necessity. Assuming a cycle section at 1702 already settles the target.

In `Hodge.lean` 971 ff., `Rec` and `clA` are supplied linear equivalences and `hRE` supplies a splitting. `hcompat` lets a witness of `hTargetAlgebraicCorrespondence` deliver a right inverse $\mathrm{push}(\Gamma)\,\mathrm{clA}^{-1} E$. Conversely surjectivity gives the basis preimages needed by `hbuild` to deliver that very witness. Hence the open input is **equivalent** to the conclusion under the other assumptions. The type `Corr` and its action are abstract, and equality of actions by itself need not mean equality of cycle classes. No geometry of arbitrary $X$ is constructed.

**Independent content.** Fiber preservation (1324–1329) is the definition of a map over the index set. The log addresses telescope. The consecutive-integer capacities $2n^2+2n+1$ start at 13 and step by $4(n+1)$, and the scalar gradient law gives $\dot V=-\dot\Delta^2$ with positive second derivative on the principal stable branch. At 1389–1399 the prime version uses Bertrand's bound and $2-\pi u\le\mathfrak B(u)\le2$ on $[0,1]$ from $\mathfrak B'(u)=-2\arccos u$. Thus the barrier increment exceeds $42-\pi\log 2$ and $\operatorname{artanh}\nu_n=O(p_n^{-2})$ is summable. The weight-zero sector of $e^{i(a-b)\theta}$ forces $a=b$ (1440–1450). None of these scalar identities realizes a class on the target.

* **Moment recovery** (1453–1468, 1533–1542, 1696–1703). For $K$ distinct nodes and nonzero weights, $H=V\operatorname{diag}(c)V^T$ has determinant $\prod c_j\prod_{i<j}(b_j-b_i)^2$. The first $2K$ moments solve the monic recurrence, whose roots give the nodes, then $K$ moments recover the weights. This is [classical Prony reconstruction](https://link.springer.com/article/10.1007/s00365-020-09501-6). With known nodes only the last solve is needed, as in `receipt_moments_injective` at 370. Repeated nodes merge and zero-weight nodes disappear. The unitriangular Pascal shift is the binomial expansion of translation, hence determinant 1 and $P(a)P(b)=P(a+b)$. For the rational nodes $x_S=\sum_{j\in S}1/p_j$, clearing denominators and reducing modulo a prime in the symmetric difference proves injectivity. The logarithmic nodes at 1670 are real. A decimal replay of these nodes differs from an exact rational inverse.
* **Conditioning** (1717–1719). For the stated unscaled nodes $(1/2,1/3,1/5)$, the rows $1,x,x^2$ give $V(4,-9,5)^T=(0,0,1/5)^T$, so $\kappa_2(V)\ge5\sqrt{122}>55$ since $\|V\|_2\ge1$. The reported $3.287$ cannot refer to this raw Euclidean matrix. A different scaling would need specification.
* **Product cycles** (1474–1506, 1553–1568). In $\mathbb Q[h_1,\ldots,h_M]/(h_i^2)$ only complementary squarefree monomials of the required degrees pair to 1. This proves $Y_S\cdot D_T=\delta_{ST}$ and represents every rational class on the product by coordinate cycles. The corresponding matrix units compose faithfully on the selected grade, with identity the grade projector. An inverse on this block need not invert the correspondence on total cohomology. In Lean 457–478, `nativeAlg` is the identity on coefficient functions and `nativeCl` pairs them against this Kronecker matrix. The extension preserves the existing pairings. At 1703 and 1740, conservation of a Green pairing does not alone furnish a commuting diagram on cycle coordinates. For instance $M=4,p=2$ requires $6\to10$ entries while $L_M$ has size $5\times4$ and $L_d$ size $7\times6$.
* **Metric qualification** (1739–1753). The coefficient-space projector $\mathbf1\mathbf1^T/d$ is Euclidean orthogonal. The positive weighted norm and the lower bound $c/(L_0^2+a^2)^p$ follow directly by diagonal rescaling. But a zero coordinate sum need not be [Lefschetz primitive](https://seminariomatematico.polito.it/rendiconti/69-2/0.pdf#page=11) or orthogonal for the displayed Hodge metric. Take $M=3,p=1,a=1$, $\ell=(0,1,0)$, $\alpha=(1,-1,0)$. The inner product with the all-ones vector up to a positive common factor is $1-1/4$, and the primitive condition would require $1-1/2=0$. Even with equal radii at $M=4,p=2$, multiplying $h_1h_2-h_1h_3$ by $\sum h_i$ gives $h_1h_2h_4-h_1h_3h_4\ne0$. The Lean projector theorem (748) only concerns coordinates. Also the $G_4-7I$ leading minors are $6,62,1508,58254$. Thus at $p=1,a=2,L_0=7/4$ the minimum eigenvalue exceeds $112/113$, contradicting the value $0.9834$ at 1767.



## E.4 · Gauge ladders, throat action and the continuum

**Bridge verdict.** TeX 2340–2349 and 3652–3664 assume a continuum scaling limit preserving a strictly positive threshold in **physical units**. The useful implication is spectral. Given a reconstructed positive Hamiltonian, if for a dense set of vectors orthogonal to the vacuum $\langle v,e^{-tH}v\rangle\le C_v e^{-\Delta t}$ for all $t>0$, the positive spectral measure of each such vector vanishes on $[0,b]$ for every $b<\Delta$. Indeed that portion contributes at least $e^{-bt}\mu_v([0,b])$. Density then gives the gap. A uniform estimate for one glueball observable cannot imply density. For example $H=\operatorname{diag}(0,1/2,1)$ and a probe coupling the vacuum only to the last state give decay rate 1 while the gap is $1/2$.

One needs convergence on appropriate smeared tests, all reconstruction hypotheses including growth and symmetry, and identification of a nontrivial local Yang–Mills theory. Distributional convergence alone does not give pointwise convergence. Even a true $\liminf m_{\rm lat}/a\ge\Delta$ does not guarantee a uniform bound at the endpoint exponent $\Delta$ as claimed at 2346. The functions $e^{-(1-1/k)t}$, $k\ge2$, have limiting rate 1 and fail every time-uniform bound $Ce^{-t}$. Conversely, zero connected correlations satisfy every upper bound and could reconstruct only a vacuum. See [Osterwalder–Schrader II](https://doi.org/10.1007/BF01608978) and the [Jaffe–Witten problem, p. 6](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6).

**Formal scope.** `YangMills.lean` 200–206 is continuity of absolute value for scalar sequences. At 216–225 the first supposed physical hypothesis is only $c/B\le\Delta_{\rm phys}$. The second grants an arbitrary predicate `WightmanQFTWithMassGap` **at every positive real**. It already gives the target predicate at 1. If the parameter denotes a lower bound for one fixed theory with any finite excitation, the universal hypothesis is too strong. Taking the predicate to be a constant proposition reduces that hypothesis to the proposition itself. The proof uses neither the clustering lemma nor a field construction.

### A real fixed-spacing result, with a repaired endpoint

* For the electric Hamiltonian (TeX 1935–1948), the Haar spin decomposition gives edge cost $\kappa j(j+1)$. A singlet cannot have just one nontrivial incident representation. Thus nonempty support contains a cycle, and a shortest fundamental loop attains $3\kappa g/4$. This gives $3\kappa$ on the square ladder. The representation basis is standard, e.g. [SU(2) electric basis and Gauss constraint](https://doi.org/10.1103/PhysRevD.109.074501). `square_ladder_electric_gap` at Lean 33–34 proves the scalar substitution $3\kappa=24\pi/13$.
* On one square subtract $2uI$, which leaves gaps unchanged. The class character chain has diagonal $\kappa n(n+2)$ and links $-u$. At trial energy $3\kappa$, eliminate $n=0$ and $n\ge2$ onto $n=1$. The first pivot is $-3\kappa$ and the tail is bounded below by $5\kappa-2u$. The remaining scalar is at least
  $$\frac{u^2}{3\kappa}-\frac{u^2}{5\kappa-2u}
  =\frac{2u^2(\kappa-u)}{3\kappa(5\kappa-2u)}>0\qquad(0<u<\kappa).$$
  Hence precisely one level lies below the trial energy and none at it. Compressing onto $0,1$ gives $E_0\le-g(u)$ with $g(u)=(\sqrt{9\kappa^2+4u^2}-3\kappa)/2$. Thus $\Delta_1>3\kappa+g(u)$. **FALSIFIED at $s=0$** if the strict bound at 1942–1944 includes this allowed endpoint. There $\Delta_1=3\kappa$ exactly. Lean 38–55 correctly excludes zero in its two scalar inequalities.
* **Independent enclosure.** At $s=1$, `verify_ladders` encloses $\pi$ by Machin's identity with alternating remainders. For each energy $E$ it bounds the eliminated $n\ge8$ contribution to pivot 7 by $[0,t^2/(80\kappa-2t-E)]$. It then propagates $d_n=\kappa n(n+2)-E-t^2/d_{n+1}$ downward by rational interval arithmetic. At numerators $-1810127050945,-1810127050944,58701126557527,58701126557528$ over $10^{13}$ the negative pivot counts are $0,1,1,2$. Thus $60511253608471<10^{13}\Delta_1<60511253608473$. This certifies the printed bracket **with an infinite tail**. No claim is made here for the homogeneous multi-face numerics at 1978–1984.

### Why the terminal-face recursion works

TeX 1951 states a gluing estimate without derivation. Here is an independent argument for the open square ladder as defined. Add a three-edge path sharing its endpoints with the old terminal rung. Subtract the old ground energy and the new constant $2v$. The old Hamiltonian on unrestricted old links still has its minimum at the physical ground energy. On a finite product of connected compact groups the elliptic ground state is positive and simple, hence invariant under gauge transformations.

At the two new bivalent vertices, gauge invariance reduces the path to its product $h\in SU(2)$, with electric cost $3\kappa j(j+1)$ in spin $j$. Split into $j=0$, $j=1/2$ and $j\ge1$. In the first block, orthogonality to the old ground state times the new constant costs at least $L$ if the old gap is at least $L$. The other two blocks cost at least $9\kappa/4$ and $6\kappa-2v$ respectively, since $|W|\le2$ and $W$ changes spin by $1/2$. For fixed old links the plaquette trace is $2x_0$ in rotated uniform quaternion coordinates on $S^3$. Its coupling norm from constants to linear functions is 1. From linear functions to the higher block it is also 1. The orthonormal inputs $2x_i$ have mutually orthogonal outputs after removing constants, of squared norms $1,2/3,2/3,2/3$ by $\mathbb E x_0^4=1/8$, $\mathbb E x_0^2 x_i^2=1/24$ for $i\ne0$. Cauchy–Schwarz on the block norms now gives a lower bound for the first excited energy by successive two-state minima
$$\lambda_-(a,b,v)=(a+b-\sqrt{(a-b)^2+4v^2})/2,\quad
d(v)=\lambda_-(9\kappa/4,6\kappa-2v,v),\qquad
E_1\ge\lambda_-(L,d(v),v).$$

For the ground upper bound use the old ground state multiplied by $1,W$. These two trial states are orthonormal because conditional Haar averages of $W,W^2$ are $0,1$ independently of old links. Integrating the old kinetic cross terms differentiates those constants and gives zero. The four edges of $W$ together add $3\kappa$ on the second state, and $\mathbb E W^3=0$. This yields $E_0\le-g(v)$, proving the stated recurrence by min–max.

**Exact replay.** Use $v_j=13st/(p_j^2+p_{j+1}^2)$ or $st/j$. For all $s$ start at $3\kappa$, set $v$ to its maximum in the adverse terms and discard $g$. For $s=1$ start at the one-face lower enclosure and retain $g$. Round lower bounds down after each step. For $N=1024$ and $D=d(v_N)-L_N>0$ use a lower enclosure of $d(v_N)$ in $D$. Since $d$ only improves, $\lambda_-(L,d,v)\ge L-v^2/D$ along the decreasing continuation. Charge at most $(13t/2)^2/(6p_N^3)$ or $t^2/N$ in squared tail before dividing by $D$. The former uses the integral comparison for odd prime gaps, also supported by Lean 90–119. The exact lower thresholds passed are

| Profile | Full strength | Uniform in $s\in[0,1]$ |
|---|---:|---:|
| Matthews | 4.08680968255 | 4.05825 |
| Harmonic | 3.52294 | 3.45054 |

**Infinite length.** For Matthews, $\sum v_j<\infty$ controls the magnetic tail in operator norm. For the harmonic variant the same justification would fail. Remove $2\sum v_j$ at each finite stage. If $Q_j$ projects off constants in one exclusive rail, then the constant-to-constant block of $W_j$ vanishes. Thus
$$\left|\sum_{j\in J}v_j\langle f,W_j f\rangle\right|
 \le 4\|v_J\|_2\|f\|\left(\sum_{j\in J}\|Q_j f\|^2\right)^{1/2}.$$
The sum of squared projection norms is at most $4/(3\kappa)$ times the electric form by the rail Casimir gap. Square summability gives infinitesimal form boundedness and convergence in form norm. On the product-Haar gauge-invariant space the finite spin cylinders are an electric form core by the diagonal spin expansion, hence also a core for the perturbed form. The compression to each finite ladder is exact because later traces average to zero on new rails. The first two variational levels therefore converge by nested approximation, and their strict separation implies a simple isolated ground state. **For the harmonic case this argument concerns the scalar-subtracted operator.** The unsubtracted positive potential has divergent constant part. These are genuine ladder estimates at fixed spacing. They make no statement about taking a four-dimensional continuum limit.

### Electrical maps and Law 5

TeX 1965 gives two independent resistance updates. Eliminating one interior vertex between resistors $x,y>0$ gives boundary conductance $1/(x+y)$ by
$\Lambda_2=L_{BB}-L_{BI}L_{II}^{-1}L_{IB}$. Parallel conductances add. Thus $1\parallel(2+R)=(2+R)/(3+R)$ and $1+(1\parallel r)=1+r/(1+r)$. Their fixed equations are $R^2+2R-2=0$ and $r^2-r-1=0$. On nonnegative inputs the first map contracts by at most $1/9$. The second maps into $[1,2)$ and then contracts by at most $1/4$. This supplies convergence to $\sqrt3-1,\varphi$ beyond Lean 60–85's fixed-point identities. These maps do not themselves compute the quantum gap.

The **same block elimination** occurs in [C1/C2 and P538](../../../studies/unified-schur-certifier-v1/schur_cayley_certifier.py) (lines 2–22, 499, 561) and [Schur-EIG](../braid_schur_eig/SUMMARY_SCHUR_EIG_BRAID.md) (SEIG-1). On the Jacobi chain the eliminated matrix is shifted by a spectral parameter and may be indefinite. Preserve inertia and interval pivot signs. Positive conductance or covariance interpretations need their own positivity hypotheses. This is an exact N0 operator match. The finite tail certificate is reusable as a regression case.
### Mode actions and the scale of the surviving gap

* **Throat mode** (TeX 2153–2185). The three forms $dn^a$ are redundant since $\sum n^a dn^a=0$. Their rotational averages still give $8\pi/3$ and $4\pi/3$ by integrating $\delta_{ab}-n_an_b$ and the products of the area-form coefficients of $dn^a\wedge dn^b$. The radial and purely angular curvature pieces are orthogonal. For fixed $a>0$, $H^1(\mathbb R)\subset L^\infty\cap L^2$ gives $0<\int\psi^4/(\ell^2+a^2)\le a^{-2}\|\psi\|_\infty^2\|\psi\|_2^2$ for a nonzero profile. Substituting $\ell=ay$ and using dominated convergence yields
  $$a\chi_{\rm th}(a)\ \longrightarrow\ \frac{2\pi^2|\psi(0)|^4}{3g_{\rm YM}^2}.$$
  This regularizes one integral **at positive radius**. Throat-crossing profiles develop a $1/a$ divergence on removal. A product measure of independent copies is an extra model choice. Overlapping radial profiles in one connection generally generate cross terms.
* **Commutator and gap** (2075–2110, 2120–2127, 2172–2182). If $\|[X,Y]\|^2\le C\|X\|^2\|Y\|^2$, summing and applying Cauchy–Schwarz gives $Q_m\le C(m-1)\|X\|^4/(2m)$ in $m$ axes. Three orthogonal, equal-length generators with the cross-product bracket attain $1/3$ for $C=1$. Distinguish an optimal bracket bound from the summed adjoint Casimir. For this basis the latter is 2. For $m=4$ the scalar factor $3/8$ need not be sharp for a particular Lie algebra.
* With $S=\alpha |z|^2+\chi Q_m$, $\alpha>0$, $\chi\ge0$, the reversible generator $\mathcal L=\Delta-\nabla S\cdot\nabla$ satisfies $-\mathcal LW/W=\alpha^2|z|^2+4\alpha\chi Q_m-\alpha n$ for $W=e^{\alpha|z|^2/2}$. Completing a square under $e^{-S}$ bounds the integral of this expression against $|u|^2$ by $\int|\nabla u|^2$. This controls tails, and local compactness gives compact resolvent at one site. At $R^2=2n/\alpha$ the exterior coefficient is at least $\alpha n$. Subtract the interior mean and use the ball Poincaré comparison to obtain the paper's $B$, replacing $1/4$ in its exponential by $(m-1)/(2m)$. The ball estimate follows by writing variance as half the double integral of squared differences, integrating the segment gradient and changing variables in the endpoint with interpolation weight at least $1/2$.
* Conditional variance plus Jensen tensorizes $B$ over independent sites. Apply the prime Gram inequality to the gradients coordinate by coordinate and integrate. Each finite row of the weighted gradient is closable by testing against smooth compactly supported cylinder functions and integrating by parts. Coordinatewise testing then gives closability into the row direct sum. The chain rule gives the Markov property. On the closure of this cylinder form the gap is at least $c/B$ and constants exhaust the kernel. Nested form approximation gives the projected resolvent convergence by energy-norm best approximation. Restriction to a simultaneous symmetry-invariant subspace preserves the lower bound. Lean 124–139 proves positivity of a scalar $B$, 156–161 proves the vector floor, 167–179 **takes** `hPoincare`, and 185–193 takes the bracket majorization `hQ`. None of those declarations constructs the measure. The Green inverse in 1871–1887 belongs to $T^*T$. The Markov Hamiltonian itself has a vacuum kernel.
* As $a$ narrows, $\chi_{\rm th}$ increases and the certified lower bound $c/B_3$ **decreases**. Actual spectral monotonicity does not follow either way. On a restricted trial span, exact Rayleigh–Ritz minimization bounds an infimum from above. Sampling adds statistical error. The HMC values at 2130–2151 and 2185–2202 cannot replace $1/B$ by a certified larger lower bound. E.4(ii)'s $c_0/C_2(\mathrm{adj})$ at 3657 also does not follow from 2120.

### FALSIFIED · Negative covariance for every coupling

Here is an independent analytic counterexample to TeX 2174 with the source's own Gaussian profile, plus a limit test for 2127 and 2151. It leaves the Poincaré proof intact. Take $\mathfrak{su}(2)$ with orthonormal generators $-i\sigma_j/2$, so the bracket is the vector cross product. Write $m=3$ or $4$ for the number of axes, $F_i=|X_i|^2$ and take the density proportional to
$$\exp\left(-\sum_i F_i-\chi\sum_{i<j}|X_i\times X_j|^2\right).$$

Split into sectors according to which row has maximum norm $r$, disregarding null ties. In each sector write the largest row as $rn$, and the others as $r x_i n+z_i/(r\sqrt\chi)$ with $z_i\in n^\perp\simeq\mathbb R^2$. Let $A=1+\sum x_i^2$, $T=\sum |z_i|^2$. The domain satisfies $x_i^2+|z_i|^2/(\chi r^4)\le1$. After removing common angular and $\chi^{-(m-1)}$ factors and averaging over choices of largest row, the unnormalized density in $dr\,dx\,dz$ is
$$r^{3-m}e^{-Ar^2-K}e^{-B},\qquad
K=T+\sum_{i<j}|x_i z_j-x_j z_i|^2,\quad
B=\frac{T}{\chi r^2}+\frac{\sum_{i<j}|z_i\times z_j|^2}{\chi r^4},$$
where the sums in $K,B$ use only the other rows. The power of $r$ follows from $r^2dr$ and a factor $1/(\chi r)$ per remaining row. The two parts of each cross product are orthogonal.

**Three axes.** For $q=0,1,2$ a product of $q$ row squares is bounded by $r^{2q}$. Dominated convergence applies with majorant $r^{2q}e^{-r^2-T}$ on $|x_i|\le1$. In the limit the Gaussian $z$ integral is $\pi^2/A$, since $K$ has matrix $AI-xx^T$ of determinant $A$ on each of two transverse components. Put $s=r\sqrt A$. Then $dx/A^{3/2}$ is the area element of $w=(1,x)/\sqrt A$ on the largest-coordinate patch of $S^2$. Including the choices of largest coordinate gives the uniform sphere law for the squares $w_i^2$, independent of $s$ with density proportional to $e^{-s^2}$ on $s>0$. The limiting $F_i$ are $s^2w_i^2$. By spherical symmetry and integration by parts the moments are $\mathbb E w_i^2=1/3$, $\mathbb E w_1^2w_2^2=1/15$, $\mathbb E s^2=1/2$, $\mathbb E s^4=3/4$. Consequently
$$\lim_{\chi\to\infty}\operatorname{Cov}(F_1,F_2)=1/20-1/36=1/45>0.$$

**Finite witness.** The limiting unnormalized mass in the conventions above is $D_\infty=\pi^2(\sqrt\pi/2)(4\pi/6)=\pi^{7/2}/3>9$. For $\delta=10^{-3}$ the error in each of the unnormalized integrals for $1,F_i,F_1F_2$ is at most
$$4\pi^2\delta+\frac{48\pi^2}{\chi\delta^4}.$$
Indeed on $r<\delta$ both integrands lie between zero and $e^{-T}$ on a square of area 4. For $r\ge\delta$ the excluded $x$ area is at most $4T/(\chi\delta^4)$ by the union bound. On the included region $1-e^{-B}\le(T+T^2)/(\chi\delta^4)$ and the product of normalized row squares $F_i/r^2$ changes from its limit by at most $T/(\chi\delta^4)$ for the distinct rows used. Integrating gives the stated constant because $\int_0^\infty r^{2q}e^{-r^2}dr<1$ and $\int_{\mathbb R^4}(3T+T^2)e^{-T}dz=12\pi^2$.

At $\chi\ge10^{16}$ this error is $<9/100<D_\infty/100$. Hence with $e=1/100$ the covariance exceeds
$$(1/20-e)/(1+e)-\big((1/6+e)/(1-e)\big)^2>0.$$
Take $a=10^{-17}$ in TeX 2185. Its $\alpha_{\rm th}=1$ and integrating over $|\ell|\le a$ gives $\chi_{\rm th}\ge(1-2a^2)/(\sqrt\pi a)>10^{16}$. The oracle checks the rational thresholds. The integral estimates are mathematical arguments, independent of simulation.

**Four axes.** Now $r^{3-m}=1/r$. After the same removal of factors the mass diverges by monotone convergence as $\chi\to\infty$. The first and mixed second moment numerators converge to strictly positive finite limits by domination with $r^{2q-1}e^{-r^2-T}$ for $q=1,2$. With mass $D$, the mixed moment is of order $D^{-1}$ and the product of means of order $D^{-2}$. The sign is again eventually positive. This also explains why conditioning on just two axes, as in the scalar argument at 2079, cannot establish the multi-axis sign.

### Additional Chapter 4 boundaries

* The even two-rail Haar cost $3/2$ (1998–2006) follows by spin parity. The transformed triangle bound also needs the claimed uniform conditional ground-state log-gradient estimate. Exclusivity of the two rails alone gives no derivation of that quantitative input here. Likewise the separated derivative hierarchy for 2010–2021 is imported. Given the moment hypotheses, splitting into residue classes and Hölder gives the stated concentration, with $(1+3\cdot0.382)/4^{3/4}<19/25$. The parity projector $(I+\sigma)/2$ at 2471–2477 shares the $\mathbb Z_2$ fixed-space calculation. It supplies no derivative estimate.
* TeX 2204–2219 has a site model with global adjoint symmetry and a separate Wilson model with local gauge symmetry. The scalar-component reflection argument uses a reflection of the sites. If a vector reflection also negates the normal field component, the free cross-plane normal correlation changes sign and this argument fails. The scalar free dispersion $\cosh m=1+\alpha/(2\kappa)$ follows by setting spatial momentum to zero. On a periodic lattice one cannot globally impose $U_0=I$ for all configurations. One temporal loop with product $-I$ in $SU(2)$ is a counterexample, since periodic gauge transformations only conjugate the loop. The Wilson trace is invariant by precisely this cancellation. Reflection positivity concerns lattice-preserving planes, and slice-local gauge-covariant smearing stays in the positive-time observable algebra. See [Osterwalder–Seiler on lattice positivity and strong coupling](https://doi.org/10.1016/0003-4916(78)90039-8).
* Compactness at 2327–2337 gives subsequential limits for each fixed $\beta$. Strong-coupling convergence is a separate regime. The displayed minimal tube is an explanation of the leading term, without bounds on all corrections or all sectors in this text. Neither that argument nor the finite $\Lambda_6$ Wilson measurements establishes the required continuum threshold. The semigroup in 2119–2127 gives a reflection-positive time process for suitable observables. Rotating internal components does not mix that time with three spatial translations.
* The band calculation (2355–2389) does give a telescoping Cauchy–Schwarz trace inequality when $z_{m_N}=0$, $z_N=u_N$, and seam monotonicity with the stated zero extension and decreasing weights. The clock estimate cannot follow from the displayed flux law alone. For example $u=h=b=0$ permits arbitrary $g_j$ there. Further clock and locking hypotheses from the cited Master are needed to assess the long-time and mixed-sign conclusions.

## E.5 · Fluid dynamics and the missing change of norm

**Bridge verdict.** TeX 3667–3677 is a genuine periodic continuation criterion. Its missing estimate is as hard in substance as regularity. It asks for $L_t^\infty H^1_x$ bounds uniform over all Galerkin cutoffs on each finite interval, for arbitrary smooth data. With those bounds, the ordinary 3D cubic estimate and Young give $\partial_t\|\nabla u_M\|_2^2+\nu\|\Delta u_M\|_2^2\le C_\nu\|\nabla u_M\|_2^6$. This yields $L_t^2H_x^2$ bounds as well. Compactness and strong-solution uniqueness then give the limit, with higher regularity by parabolic estimates for smooth data. Higher norms at $t=0$ depend on the corresponding higher data norms. Neither the lattice cutoff nor the conclusion of E.5 treats $\mathbb R^3$ despite the opening parenthesis.

Conversely, given periodic global smoothness, for each fixed smooth datum and finite $T$ the spectral approximations converge by ordinary stability. For norm-uniformity on an $H^s$ ball, $s>5/2$, use precompactness in $H^1$. Every limit datum generates a local $H^1$ solution which instantly smooths and then extends under the assumed global result. Iterate local $H^1$ stability over its finite trajectory. The local estimates also hold for projected solutions since the truncations commute with derivatives and are contractions in the Sobolev norms. The projection errors on the fixed reference trajectory tend to zero, giving the same bounds on a neighborhood for all sufficiently large cutoffs. Take a finite subcover and bound the remaining finitely many cutoffs by energy. Compare the related quantitative equivalence for actual periodic solutions in [Tao, Theorem 1.4](https://arxiv.org/abs/0710.1604). `NavierStokes.lean` 703–715 simply appends `hGlobalLargeData3DRegularity` to two finite inequalities. The last conjunct is precisely the input proposition, with no Galerkin estimate attached.

### What survives on the torus

1. **Reindexing and decay** (TeX 2537–2576). The integer matrix $B_f$ with leading block $\left(\begin{smallmatrix}2&3\\3&5\end{smallmatrix}\right)$ and last axis fixed has determinant 1 and inverse block $\left(\begin{smallmatrix}5&-3\\-3&2\end{smallmatrix}\right)$. Thus $G_f=B_f^TB_f$ has block $\left(\begin{smallmatrix}13&21\\21&34\end{smallmatrix}\right)$ and minimum 1 on nonzero integer vectors, with exactly six minimizers $B_f^{-1}(\pm e_i)$ including $(5,-3,0)$. For $y=B_f^Tx$, $w=B_f^Tu$, one has $\nabla_x=B_f\nabla_y$, $u\cdot\nabla_x=w\cdot\nabla_y$. For $n\ne0$, $P=I-G_fn n^T/(n^TG_fn)$ gives $n^TP=0$, $P^2=P$, $G_f^{-1}P=P^TG_f^{-1}$. In that metric pressure and transport drop out of the kinetic energy identity. Each retained nonzero wave dissipates at least $4\pi^2\nu$ in amplitude, giving the sharp mean-subtracted **energy** exponent $8\pi^2\nu$ while smooth. A unit-frequency shear attains it. The cutoff $n^TG_fn\le M^2$ is exactly the ordinary Fourier ball in relabeled coordinates.
2. **Helical flow** (2631–2678). With $z=\tan(\Delta/2)$ the phase equation has $z'=(\delta/2)(z-z_-)(z-z_+)$. Its cross-ratio obeys $a'=-\lambda a$ in the stated basin. With both polarizations perpendicular to $k$, the wave advects itself by zero, has curl $-|k|U$ and solves heat flow after the prescribed time change. Two such waves need not close. The cross dots divided by $2\pi$ are $1/\sqrt{13},-1/\sqrt{34}$. Their positive sum produces vertical velocity at $(5,8,0)$ and $(1,2,0)$ up to signs, unaffected by horizontal pressure.
3. **Stretching** (2680–2698). In the displayed witness write $a=\sin 2Y,b=\cos X,s=\sin(X+2Y)$. The curl in units $2\pi A$ is $(-2a,-b,-5s)$. The squared curl and gradient means in their corresponding units are $2+1/2+25/2=15$ and $8+1/2+125/2=71$. The mean of $s(8a^2+6ab-2b^2)$ is $6/4=3/2$. Thus $\frac12(\|\omega\|_2^2)'=(3/2)(2\pi)^3 A^3-71\nu(2\pi)^4 A^2$ initially. It becomes positive at $A>284\pi\nu/3$, even in the $x_3$-independent class. This rules out a universal linear enstrophy barrier and says nothing about finite-time blowup. Lean 402–475 treats algebraic and trigonometric identities, including the exact constant Fourier term.
4. **Axial and small-data estimates** (2748–2790). For $v=u-\bar u$ the vertical Reynolds stress survives in the mean equation. Orthogonality and incompressibility leave $E_\perp'+\nu\|\nabla v\|_2^2=-\int v^T S_{\rm av}v$. Since $v$ has nonzero vertical frequencies, $E_\perp'\le(-2a+2\sigma_{\rm av}) E_\perp$, here $a=4\pi^2\nu$. The improved bounds $e^2 e^{-2at}$ and $e^{-at}$ for the energy ratio follow under $X_0\le a/(2M_s\max(C_s,1))$ by integrating $\sigma_{\rm av}\le M_s X_0 e^{-at/2}$. They require control of the strain. Lean 482–589 verifies the Gronwall and exponential steps under those scalar inputs.
5. **Which cutoffs are uniform** (2886–2911, 2942–2975). For all mean-zero data energy yields $\int_0^\infty\|\omega_M\|_2^2\le E(0)/\nu$. This is only a time integral. In 2.5D the vertical curl is a transported diffusing scalar and $u_3$ is passive. For $g=\|\nabla_h u_3\|_2$ the estimate $C_L\|\omega_3\|_2 g\|\Delta_hu_3\|_2$ and Young give $(g^2)'\le(C_L^2/\nu)\|\omega_3\|_2^2g^2$, hence the printed exponent $C_L^2 E_h(0)/\nu^2$. In 3D, writing $Y=\|\nabla v\|_2^2,Z=\|\Delta v\|_2^2$, the self-interaction satisfies $C_3Y^{3/4}Z^{3/4}\le C_3\sqrt{Y/(2\pi)}Z$. Thus direct absorption with the $C_3$ of 2910 gives $\|\omega(0)\|_2<\nu\sqrt{2\pi}/C_3$. The alternative $2\pi\nu/C_3^2$ in 2900 needs a convention or further estimate, e.g. it suffices if $C_3\ge\sqrt{2\pi}$. Around a large 2.5D base, the two linear terms cost at most $\nu Z/3+\Gamma_UY/2$ with $\Gamma_U$ as in 2970. The stated **small perturbation** condition $\|\nabla v_0\|_2e^{I_U/2}<\nu\sqrt{2\pi}/(2C_3)$ closes by continuity, with the integrated base costs finite by the 2D estimates. Lean 594–627 proves scalar Young and positivity given `hbarrier` and `hYbound`. The method has [periodic stability precedents](https://arxiv.org/abs/1406.0693). No global large-perturbation estimate follows from the finite RK4 tables.

### The common diagonal operator and the radial cutoff

In `MinimalThroat.lean` 21–55, 79–165, 263–305, $A(a)=\operatorname{diag}(\sqrt{\mu_j}/\sqrt{\ell_j^2+a^2})$, $Z(a)=A(a)GA(a)$. Consequently $x^TZx=(Ax)^TG(Ax)$ and $\det Z=\det G\prod_j\mu_j/(\ell_j^2+a^2)$. For $G\succeq cI$, $\mu_j\ge\mu_*\ge0$, $c\ge0$ and $|\ell_j|\le L_0$ the floor is $c\mu_* /(L_0^2+a^2)$. With $n>0$, $c,\mu_j>0$, $0<a'<a$, the diagonal ratios in $D=A(a')A(a)^{-1}$ all exceed 1. Since $Z(a')=D Z(a)D$, the least Rayleigh value increases strictly by the bound $\lambda_{\min}(Z(a'))\ge\min_j D_{jj}^2\,\lambda_{\min}(Z(a))$. Log determinant increases by the product formula. This argument does not require a claim of Loewner ordering between the two congruences.

The metric $d\ell^2+R^2d\Omega^2$ has $R'=\ell/R$, $R''=a^2/R^3$. Thus tangential Ricci vanishes and radial Ricci is $-2a^2/R^4$. The **intrinsic sphere** curvature excess $a^{-2}-R^{-2}=\ell^2/(a^2R^2)$ is positive only away from $\ell=0$. Its strict version in Lean has exactly that hypothesis. This scalar excess gives no uniform Sobolev control of three-dimensional stretching. On a sphere the mean-zero Poincaré floor is $2/R^2$, attained at degree one. Taking $L_0\to\infty$ removes the stated uniform angular floor. In fact for $f=\eta(\ell/L)Y_1$ with a nonzero bump $\eta$ supported in $(1,2)$ and a unit-sphere degree-one harmonic, the scalar Rayleigh quotient on the complete throat is
$$\frac{\int(R^2|\eta'(\ell/L)|^2/L^2+2|\eta(\ell/L)|^2)\,d\ell}{\int R^2|\eta(\ell/L)|^2\,d\ell}=O(L^{-2}).$$
This test already has zero angular mean. Adding an independent radial mass term $\nu_sG$ changes the equation.

### A two-shell sign test for the claimed unconditional enstrophy bound

TeX 2999–3018 specifies **two-dimensional scalar vorticity on each sphere**, with velocity obtained from a scalar streamfunction and discrete damping $-\nu_sG\omega$. There is neither radial velocity nor the three-dimensional vortex-stretching term. Tangential transport truly cancels by integration by parts. No amplitude smallness is needed for that step. The paper must also specify how $G$ combines functions living on different spheres.

**Literal angular pullback gives a counterexample.** Identify points at the same $n\in S^2$ and apply the displayed scalar matrix to the values. Write $D=\operatorname{diag}(R_j^2)$, so $dA_j=R_j^2\,d\Omega$. For data $\omega_j=x_jY_1$ with $\|Y_1\|_{L^2(d\Omega)}=1$, $\psi_j=R_j^2\omega_j/2$ and each transport term is identically zero. The exact balance at that instant is
$$\Omega=x^TDx,\qquad -\tfrac12\Omega'=2\nu x^Tx+\nu_s x^TDGx.$$
The Gram floor controls $x^TGx$. The symmetric part of $DG$ can be indefinite. Use $a=\nu=\nu_s=1$, $L_0=5$, $\ell_1=0,\ell_2=5$, $x=(5,1)$ and zero on all later shells. Then
$$D=\operatorname{diag}(1,26),\quad G_2=\begin{pmatrix}13&-10\\-10&34\end{pmatrix},\quad
G_2x=(55,-16)^T,\quad\Omega=51,\quad x^TDG_2x=-141.$$
Hence $\Omega'=-2(52-141)=178>0$, contradicting the proposed decay even infinitesimally. This is minimal in shell count for this mechanism. The zero extension is in the operator domain and the common degree-one subspace evolves by a linear semigroup, so no nonlinear existence conjecture enters the test. Rescaling $x$ gives the failure at arbitrary nonzero amplitudes.

**Strongest valid reading.** If the intended $G$ acts on area-orthonormal harmonic coefficients, physical values see $D^{-1/2}G D^{1/2}$. Then the radial form is $(D^{1/2}x)^TG(D^{1/2}x)\ge c\Omega$ and the stated decay follows for smooth solutions with finite total enstrophy. Equal radii, $\nu_s=0$, or using a common angular norm also remove the mismatch. In the common angular norm the original pointwise equation gives the physical estimate with prefactor at most $(L_0^2+a^2)/a^2$ by norm comparison. Lean 637–667 proves the finite **unweighted** sum-of-squares inequality. Lean 686–693 **assumes** `hderiv` and `hineq` at all $t\ge0$. It cannot settle the measure convention or prove existence.

For finite shells the corrected model has the ordinary 2D continuation mechanism. In common unit-sphere variables $w_j=R_j\omega_j$ with the corrected coupling, angular diffusion is at least $\nu/(L_0^2+a^2)$ and transport is multiplied by $1/R_j\le1/a$. Testing by $-\Delta w_j$ controls angular $H^1$. The differentiated transport costs at most $C a^{-1}\|w_j\|_2\|\nabla w_j\|_2\|\Delta w_j\|_2$ by the streamfunction elliptic estimate and 2D interpolation. The radial Gram term commutes with angular derivatives. Young and summation bound the growth coefficient by $C(L_0^2+a^2)\Omega/(\nu a^2)$, integrable by the corrected decay. This estimate survives angular Galerkin approximation. A countably infinite theorem still needs a summability class, a domain for the unbounded shell generator, a limit argument and a definition of smoothness. Smoothness on each separate sphere alone even allows $\omega_j=Y_1$ for every $j$, giving $\Omega(0)=\infty$. The eight-shell, 24-harmonic-per-shell calculation at 3021–3040 cannot supply those steps. With $j$ starting at 1, the quoted $\ell_j=j/4$ would also give $\ell_8=2>1.75$, so the stated grid requires zero-based indexing.


## E.6 · Exact counting, decision and the sign of the Lean conclusion

Here the paper and its formal bridge pursue **opposite conclusions**. Read TeX 3680–3690 separately from `PvsNP.lean` 967–990.

* **E.6(ii) is a genuine parsimonious map followed by a conditional collapse.** Replace a 1-entry of $M$ by $\{R_i,C_j,R'_i\}$. One selection per row forces the duplicate row and one per column makes the choice a permutation. The inverse simply selects that graph. Thus $C=\operatorname{perm}(M)$ with $O(r^2\log r)$ bits (3180–3189). The Lean equivalence at 252–257 and 306–307 uses row and column uniqueness directly. By [Valiant's permanent theorem](https://doi.org/10.1016/0304-3975(79)90044-6), a uniform polynomial-bit-time **unrestricted** evaluator implies $\#P\subseteq FP$, hence $P=NP$ by positivity. Conversely the count is in $\#P$ by guessing the indexed subset, so the premise is collapse-equivalent under the nonnegative-function convention. Parsimony here describes permanent to ledger. No parsimonious reduction from arbitrary witness counts to 0–1 permanent is needed. The word “strictly” in 3185 lacks a proved strictness result. Decision on the row-copy family alone is bipartite matching.
* **E.6(iii) is a sufficient structural condition.** It requires a uniform polynomial-size, polynomial-time, satisfiability-preserving encoding into the degree-at-most-three family and a polynomial-time constructible hitting set of size $O(\log L)$ for **those** outputs. TeX 3682 does not specify the formula map or identify a SAT variable separator with a hitting set of reduced rows. Under that interpretation $3^{|S|}\operatorname{poly}(L)$ suffices. On arbitrary degrees the stated $m^{|S|}$ bound would only give a quasipolynomial guarantee. Neither four small benchmark pairs (3481–3486) nor a gap in an unavailable statistic supplies the construction. For a fixed encoding this condition can be stronger than deciding SAT. If the encoding itself is unconstrained, a hypothetical SAT decider could encode its answer by either of two fixed ledgers.
* **Lean is CONDITIONALLY_TAUTOLOGICAL on the target.** `{PNeqNP : Prop}` is arbitrary. `(hUniformLowerBoundTransfer : PNeqNP)` is copied directly into the final conjunct at line 990. Instantiating it as separation assumes separation. The simultaneous zero-sum, nine-label obstruction and finite energy estimate are real theorems. Even the symplectic bound mentioned in the comment is absent from this proof term. There is no formal machine model or formal proof of the two collapse implications here.

### The finite operations that survive

**Reduction to degree three and isolation (3092–3139).** On odd occupancies $o_i=1+2c_i$, summing gives $\sum c_i=3D$ since $n=3q$ and $|y|\equiv q\pmod 2$. Here is a construction for the split asserted at 3098. Replace a row of degree $k\ge4$ by two rows $A,B$ dividing its old incidences into groups of size at least two. Add fresh rows $x,y$ and triples $(A,x,y),(B,x,y)$ with bits $u,v$. The old odd sum uniquely forces $u,v$ from parity on $A,B$ and gives $u+v=1$ in integers. Conversely the fresh rows force this same relation. Every column still has size three. There are three more rows and one more selected column, so $D$ and the entire distribution of $D$ are preserved, including $C$. The sum of excess degrees above three drops by one. Repetition is polynomial. Assign prime weights **after** the split. The original weighted receipt need not be preserved.

The product identity $V=Q R_c^2$ is exponent bookkeeping. Boolean incomplete carries force three distinct primes, $R_c\ge30$, $B_c\ge38$. Anchoring $c_0=0$ sharpens these to $105,83$. Thus $0\le H_k-C\le2^m30^{-k}$, and each increment of $k$ divides the residual by at least 30. With $k=\lceil(m+\lceil\log_2P\rceil)/4\rceil+j$ the residual is at most $2^{-4j}/P$ and $\lfloor H_k\rfloor=C$. Since $B_c\le P$, $M_k\le 2^{-4j}$ on YES and $M_k\ge38$ on nonempty NO. In Lean 53–99 and 158–168 one can see the separation and cardinality premises. Lines 240–244 only invert the **defined** scalar $\Delta\varepsilon=2\tau M_k/(3P)$. An exact finite response requires the linear critical-cell law at 3139 throughout the specified interval. A derivative at zero alone would not prove it. Spectator invariance is immediate for unchanged states with a zero carry. Adding one row alone leaves the $3\mid n$ ledger class.

**Two benchmark corrections.** The full parity population is affine. Anchoring at degree three generally produces a union of at most three disjoint affine slices (3116). The single $d=\dim\ker A$ parameterization in 3496 therefore adds a restriction. With three indexed copies of the same triple on three labels the parity states are $100,010,001,111$ and anchoring leaves three points. Sum over slices using their actual dimensions, or use all parity states to recover the unweighted count. For the six-label NO example printed at 3407, rows 3, 4, 5 force the last three bits and parity forces the first. All four are selected, so the excess labels are $0,1,2$. The anchored set is **empty**, making $J_k$ undefined. Exchanging labels 0 and 3 repairs the example and gives $1/105$ and $83$. For the 4-by-4 simple 3-regular row-copy example, the matrix is $J_4-I_4$ up to permutations. The 32 full parity solutions project evenly onto the four odd patterns at any vertex. Indeed the bipartite graph with that vertex deleted stays connected, so the residual incidence equations of even total parity are soluble with equal fiber size. Only 24 survive anchoring.

**Quadratic characters (3237–3249, 3504, 3513).** On the four odd patterns $100,010,001,111$, the integer carry equals any pair product. Substitute affine parity forms over $\mathbb F_2$ and reduce $x_i^2=x_i$. For one resulting Boolean quadratic phase, eliminate an interacting pair using

$$
\sum_{u,v}(-1)^{uv+uA+vB+R}=2(-1)^{R+AB}.
$$

The $u$-sum enforces $v=A$. Each step removes a polar plane, updates at most $O(d^2)$ coefficients and preserves degree at most two. After $r$ steps the polar rank was $2r$. The residual affine sum vanishes for a nonzero linear part and otherwise has the sign of its constant. Hence $G\in\{0,\pm2^{d-r}\}$ in $O(d^3)$ bit operations for an **assembled** phase and $O(d^2)$ space. Keeping the affine terms matters. The phases $uv$ and $uv+u+v$ have identical polar matrices but sums $2,-2$, and $x$ has zero polar rank but sum zero. Lean 393–413 gives the local identity and character projector, 457 the two-value expansion and 514–519 a dimension bound on a symplectic space. These are ingredients, with no implementation or runtime proof of the full algorithm.

Dense direct assembly from $n$ affine products costs $O(n(d+1)^2)$ in addition to solving parity. Even after preprocessing the ledger, there is no general $O(d^3)$ end-to-end bit bound for a raw character index. For $k$ a positive multiple of three, take $4k$ candidate bits on a cycle, with a row for each consecutive pair enforcing alternation. In each block of four put the two even positions in a new row together with a fresh forced bit, and do likewise for the two odd positions. Give each forced bit two private degree-one rows and anchor at one of them. Every bit now occurs three times, $n=10k$ and $d=1$. The $k$ even-pair carries all equal the same free bit $t$. Indices supported on those rows give sum $2$ or $0$ according to the parity of $k$ arbitrary input bits. Every one of those bits can matter.

Most importantly, character projection for independent constraints still costs $(1+\sum_j2^{r_j})\operatorname{poly}(L)$ over disjoint components, with $r_j$ the number of independent residual quadratic equations, distinct from the half-rank of a single phase. Affine inconsistencies return zero immediately. Free coordinates supply $2^{h_0}$. A single equation $uv=0$ gives $(4+2)/2=3$, hence $3^B$ for $B$ disjoint copies in $2B$ character sums. This is a useful N0 primitive for Boolean quadratic biases, stabilizer-style checks and small-component exact inference. It gives no general fast permanent evaluation.

**Other contractions and the limits of their lower bounds.**

* At 3194–3206 each nontrivial bipartite component on $v$ vertices has incidence rank $v-1$ and at most $v^2/4$ edges. Combining components gives $4|E|\le(\operatorname{rank}E+1)^2$. Subtracting the full rank $2r-1$ from the sum for two equal halves gives $\lambda\ge2(\sqrt2-1)r-1$. Consistency makes the extendible syndrome set an affine coset of the intersection of the two column spaces. Lean 374–377 takes the two rank inequalities as inputs. This lower bound concerns explicit syndrome storage. On $J_r$ the twin recurrence uses $r+1$ states for $r!$.
* The twin recurrence (3211–3232) chooses a distinguished uncovered vertex, then counts choices from the other classes by binomials. Its state bound is $\prod_i(n_i+1)$. Signed defects expand over disjoint exceptional edges against the **base** counts and cost exponentially in maximum defect-component size. For the supplied fixed-rank cubic representation, square-free extraction from $f(\ell)^q$ counts each cover $q!$ times and each linear-form multidegree has factor $\beta!$. This accounts for the formula and the dependence on rank and input coefficient length.
* In 3251–3263, dual numbers multiply mass and propagate its first moment by the product rule. A slice map of rank $r_s$ from $h_s$ bits to $d_s$ bits has $2^{h_s-r_s}$ preimages per image point. Expanding each factor in two Walsh characters instead leaves the kernel of the transpose with multiplier $2^{h_s-d_s}$. Use $2^{\min(r_s,d_s-r_s)}$ terms **per slice** and include all $2^b$ slices. At 3291–3300 normalize by a first nonzero weight only when it is a unit. Positive-mass primal residuals have this property. An arbitrary dual number $(0,w)$ does not. Proportional residuals share future sums, and the diagonal equality example has $3b$ versus $3(2^b-1)$ nodes under interleaved versus grouped order when both diagonal weights survive. The cost still depends on calls and nodes.
* The ring mechanism in 3267–3275 can be realized explicitly. In block $j$ modulo $B\ge2$ use five candidate bits $A_j,B_j,C_j,x_j,z_j$. Use six rows, two copies of $(A_j,x_j,z_j)$, one $(B_j,x_j,z_j)$ and the pairs $(C_j,A_j),(C_j,B_j),(C_j,B_{j+1})$. Every column has size three. Odd parity forces $A_j=B_j=t$, $C_j=1+t$, $z_j=1+t+x_j$ over $\mathbb F_2$, giving three copies of $tx_j$ per block. Anchor at a degree-two row. Thus $2^B+1$ covers survive. Forced-off bridges through spare incidence slots preserve independence across $M$ rings. A simultaneous affine restriction annihilates the polar form of $\sum_j t_j x_{j0}$, forcing codimension at least $M$ after quotient by its radical. Splitting one $t$ locally per ring avoids simultaneous branching. Separately, the cyclic count in 3280 and 3596 is realized by the row-copy matrix with allowed offsets $0,\pm1$ modulo $B\ge3$. The permutations are matchings of a cycle with fixed points plus the two orientations of the full cycle. Row-major admission keeps at most five column labels and the current row with its duplicate open. These are reconstructions of the stated mechanisms.
* TeX 3307–3324 and 3360–3364 give correct **oracle reductions**. With $k=\lceil(m+2)/4\rceil$ the error is at most $1/4$, so $J_k\ge4/5$ or $J_k\le1/30$. Two factor-two estimates change the ratio by at most a factor four, leaving threshold $1/6$. For $K=m+1$, choosing a branch of estimated probability at least $1/2$ with error $1/6$ gives joint mass at least $3^{-m}$, above the total defective mass on YES. Lean 582–617 proves numerical implications. Neither efficient estimates nor a sampler follow.
* At 3371–3399 weighted matching counts covered residual vertices after hitting all three-class supports. Failure to saturate certifies NO. A saturated lift must pass the original equations. Otherwise branching on a hitting-set class is exhaustive with at most $1+3+\dots+3^{|S|}$ nodes at degree three. The nine-label obstruction has exactly the parity masks $31,242$ of weight five instead of three despite perfect matchings on every pair projection. Cyclic triples need exactly $n/3$ hits by the disjoint triples and every-third-row construction. This refutes a universal small hitting set on ledgers, leaving the particular SAT image open. Compare Lean 637, 695–733 and 743–771.

### Shell width and a sharper, independently checkable obstruction

**E.6(i) overstates the time bound.** With a supplied column order, one occupancy bit per live row suffices for exact covering, rejecting double occupancy and requiring a one at closure. A bound $s$ at **every** cut yields $2^s\operatorname{poly}(L)$ work and is polynomial for $s=O(\log L)$. Inter-shell seams alone (3505–3513) omit intra-shell contractions. Put the port grid from 3282–3286 in one shell with a disjoint forced anchor. Each cell has an internal perfect matching, so parity is consistent. There is no inter-shell seam. Yet the candidate interaction graph contains the grid minor and has treewidth at least $b-1$ by the intersecting row-column crosses. If every cut had at most $a$ live rows, bags containing the current column and earlier columns still incident to a live row just before it would give a path decomposition of width at most $2a$ by the degree bound. Thus $a\ge(b-1)/2$ for **every** ordering. The claimed frontier control fails. This is a counterexample to the width argument, with no unrestricted complexity separation. The $s_{\max}=2$ table at 3526–3535 is a restricted benchmark.

**Energy separation survives, but the reported minima are impossible.** For Boolean carries $u$, $\|u\|^2=3D$. The Gram floor gives $E\ge3c$ off zero, and diagonal weighting gives $E_a\ge3c/(L_0^2+a^2)$. The latter improves as $a$ decreases at fixed cutoff. For at most $2^d$ states and $\beta>d\log 2/\Delta$, the excess mass is at most $2^d e^{-\beta\Delta}<1$. This proves floor recovery given the exact partition function. Lean 815–826, 856–861, 912–916 and 945–949 use $c=6792337/10^6$, a gap disjunction for general $E$, and $d>0$ for strict threshold shrinkage. Evaluating the positive partition sum is a separate task.

In fact, for the integer matrix at 1848–1850 the sharp **anchored Boolean** lower bound off zero is **126**. Index the primes from $p_1=2$ here. The first and last nonzero carry positions satisfy $i\ge2$, $j\ge4$. The two endpoint squares alone give $p_{i+1}^2+p_j^2$. If $j\ge5$ this is at least $25+121=146$. Otherwise the support is exactly $\{2,3,4\}$ and the sum of squares is $25+16+36+49=126$. The repaired six-label NO instance above attains it. Even with shell weights the endpoint squares alone give $74/(L_0^2+a^2)$. Thus the unweighted minima near $20.7$ in 3530–3534 violate integrality and the endpoint bound. The “actual” weighted minima in 3541–3544 also fail, for example $2.9314<74/(49/16+4)$ at $a=2$. At $d=4$ there the stated threshold $4\log 2/\Delta$ is below one, whereas the printed value is $1.3075$. A larger sufficient parameter is allowed, but it is not the defined threshold. These discrepancies concern the reported replay, independently of the valid lower-bound theorem.

**Further exact repair for the weighted problem.** Write $R_*^2=L_0^2+a^2$ and $v_i=R_*u_i/R_i$. Every positive entry of $v$ is at least one. The endpoint argument for $j\ge5$ still gives $R_*^2 E_a\ge146$. On support $\{2,3,4\}$ the block $H$ of $G$ has diagonal $(34,74,170)$ and off-diagonals $(-21,-55)$. At $v_*=(1,38/37,1)^T$ one has $Hv_*=(460/37,0,4200/37)^T$. Both $2(v-v_*)^THv_*$ and $(v-v_*)^TH(v-v_*)$ are nonnegative on the feasible region. Therefore

$$
E_a\ \ge\ \frac{4660}{37(L_0^2+a^2)}.
$$

This universal coefficient is sharp under the stated coordinate bounds. In the repaired six-label example set $a=L_0=1$, $\ell_2=-1$, $\ell_4=1$, $\ell_3^2=647/722$. These radii realize $v_*$. This refinement follows from the integer support constraint and a three-variable convex quadratic minimization.


<a id="disk"></a>

## E.1 supplement · Disk and finite ray certificates

### Independent counterexample to the disk test

The off-line extension implicit in E.1 uses exactly TeX 401–405, with $s$ now in the right half-strip. Write $F(s)=\eta(s)-s\eta'(s)$. This section uses $F$ only for that function. The limiting disk center is $F(s)/s$. The oracle certifies the following facts at

$$
s_0=0.97387531176197+37.15635476605551\,i,\qquad r=10^{-8}.
$$

There is exactly one zero of $F$ in $|s-s_0|<r$ and no zero of $\eta$ there. This gives a compact counterexample by taking the closed square of half-side $r$ about $s_0$. At the enclosed zero $L_N=0$ **for every $N$**. No assumption about zeta zeros enters this argument.

**Analytic truncation.** Use the [eta integral](https://dlmf.nist.gov/25.5) with integrand $t^{s-1}e^{-t}/(1+e^{-t})$ divided by $\Gamma(s)$. Expand the denominator as half the geometric series of ratio $(1-e^{-t})/2$. Summing the first $K=300$ terms gives
$$
E_K(s)=\sum_{i=0}^{K-1}(-1)^i\left(1-2^{-K}\sum_{j=0}^i\binom Kj\right)(i+1)^{-s}.
$$
The coefficient follows from the binomial expansion or counting trials until the $(i+1)$st success in $K$ fair flips. The omitted part is bounded by $2^{-K}\Gamma(\sigma)/|\Gamma(s)|$. On $|s-s_0|\le1/10$, $\sigma>1/2$, $|\Im s|<38$. The [gamma product](https://dlmf.nist.gov/5.8) gives the ratio as $\prod_{j\ge0}(1+t^2/(\sigma+j)^2)^{1/2}$ for $t=\Im s$. Bound the first factor by 100 and the remaining log by $\tfrac12\int_0^\infty\log(1+t^2/x^2)\,dx=\pi|t|/2<60$. Thus the error is below $100\cdot3^{60}/2^{300}<10^{-55}$. Cauchy on radius $1/20$ gives the derivative errors through order three below $10^{-49}$ on our small disk.

**Integer evaluation.** In `disk_certificate` one unit denotes $1/U$, $U=2^{100}$. Componentwise flooring complex multiplication costs less than two units in modulus. Each reduced log uses 40 downward-rounded terms of $2\operatorname{atanh}z$ for $0\le z\le1/3$. The omitted tail is below one unit, giving less than $9\cdot41$ units after binary reduction. Both components of the center are rounded down. Thus the argument of the exponential after dividing by $2^{14}$ has error below five units and modulus below $1/64$ ($|s_0|<38$, $\log 300<6$). Degree-15 Horner evaluation has tail below $2/(64^{16}16!)<1/U$. The partial Horner values have modulus below 2 by induction. Each step costs at most $2\cdot5+4$ units plus $1/64$ of the incoming error, hence fewer than 100 units including truncation. The true exponentials during the 14 squarings have modulus at most one. If the current absolute error is $e<1$, the next is at most $3e+2/U$. An upper budget of $100\cdot4^{14}<10^{11}$ units suffices. Multiplying by the rounded coefficient and up to two log factors of size below six costs less than $100\cdot10^{11}$ units in total per summand. For the three sums and the combinations $F=\eta-s\eta'$ and $F'=-s\eta''$, the error is below $300\cdot40\cdot100\cdot10^{11}/U<10^{-12}$, with room for the final rounding and analytic tail. The integer comparisons therefore certify
$$
\Re\eta(s_0)>0.39,\qquad |F(s_0)|<10^{-10},\qquad |F'(s_0)|>24 .
$$
On the small disk each coefficient of $E_K$ has modulus at most one, so $|\eta'|<1801$ and $|F''|\le |\eta''|+|s\eta'''|<3\cdot10^6$. On its circle $10^{-10}+3\cdot10^6r^2/2<24r$. Rouché against $F'(s_0)(s-s_0)$ gives the zero count. The variation in $\eta$ is below $1801r$, ensuring nonvanishing, hence also nonvanishing of $\zeta$ by the eta identity. The counterexample concerns the detector and the universal condition (ii). Declaring the abstract biconditional with RH false solely on these grounds would require knowing RH true.

**Independent full finite ray check.** The second sieve in `full_ray` covers primes to $1.5\cdot10^8$ because the last tent extends beyond the last center. For all ten bins the counts in TeX 669–678 agree. In units $2^{-80}$ the binary log lookup has error below 31 units per entry by the same atanh remainder with 30 terms. The residual ratio uses $z<1/8192$ and three terms. Flooring $z$, its square and the two higher terms costs under 16 units including the remainder, by $|x^j-y^j|\le j|x-y|$ on $[0,1]$. Thus after division, `weight(p)` and `weight(p)+1024` bracket $2^{80}\log(p)/p$ for every sieved prime. Track the sums of weights and prime times weight in $(p/2,p]$ and $(p,3p/2)$. Their coefficients in $U_p$ are $2r-p$ and $3p-2r$, both nonnegative. Use upper weights and a lower $C$. The resulting $5{,}761{,}455$ strict comparisons prove the finite claim independently of the author's arithmetic. Certified lower margins are at least $0.050850816057$ for $p<5$ and $0.085761848265$ for $p\ge5$ in range. The displayed $0.0857618483$ is also rounded upward at 17. The sieve proves no infinite tail by itself.


<a id="transcript"></a>

## Saved CPU evidence and file integrity

The output below is shared by all three files. The scan label “all 10^8 centers” means prime centers through the cutoff $10^8$. The ten bin counts sum to 5,761,455. The final PASS includes expected failures. The script digest identifies the local source. No second copy of that script was supplied for comparison.

| Local file | Bytes | SHA-256 |
|---|---:|---|
| [verify_zenodo_25580159_astra.py](verify_zenodo_25580159_astra.py) | 39,913 | `8cd5701c0fdf49bbe11f6e5fde9b8393c199200e84ff05807682eb183c1d0a37` |
| [verify_zenodo_25580159_astra.out](verify_zenodo_25580159_astra.out) | 3,316 | `be9cedf6043a92d62488c8e7b95fc8b88f424b6b80e1cad6409e06ddfbcd1b8a` |
| [derived/optimized.out](derived/optimized.out) | 3,316 | `be9cedf6043a92d62488c8e7b95fc8b88f424b6b80e1cad6409e06ddfbcd1b8a` |
| [derived/warnings.out](derived/warnings.out) | 3,316 | `be9cedf6043a92d62488c8e7b95fc8b88f424b6b80e1cad6409e06ddfbcd1b8a` |
| [raw/ONE_Millennium.tex-9](raw/ONE_Millennium.tex-9) | 361,106 | `5e8fa442004d06b819351f114e882c91886850db7fc8380c18fe66852b80ba83` |
| [raw/github_companion/millennium__lean__axiom_audit.txt](raw/github_companion/millennium__lean__axiom_audit.txt) | 58,383 | `fd213843033283831728146e0f21a853565fc34f538d9823904dda89f2fe2b94` |
| [T0_CLAIMS_LEDGER.jsonl](T0_CLAIMS_LEDGER.jsonl) | 835,095 | `b79ea11cab3b550c9cf2587ebdc59426d5803b241c16da70504e1018f0aad64f` |
| [LINK_DAG.json](LINK_DAG.json) | 120,479 | `41d8197d57129ec3034c8f5b0fb86249d6a59dae2b29344144cde63129487578` |
| [derived/front.md](derived/front.md) | 14,481 | `3bd508d21cb1f23bc209c148b93226b5c3a5c2d4ef6c307b8e0aa29342607728` |
| [derived/arithmetic.md](derived/arithmetic.md) | 20,435 | `e673069ca2623d63d3c557ef1d55c55f848cf713985b5eae0a0083738796a7e8` |
| [derived/throat.md](derived/throat.md) | 31,198 | `8ac4da68c53fc7bc0564b1d3725e8cb4b01e8adbb49a799e3872b51515ea1a77` |
| [derived/counting.md](derived/counting.md) | 16,112 | `d6e530e14d45c5232d006896705277bea80ffaf72893a55ad80d21bbb43c1dc3` |
| [derived/disk.md](derived/disk.md) | 4,751 | `321f0359b2e467223056788227a4a060bd03b4b02d40d39d5c67566f661253f8` |

All three [deposit files](raw/FILE_MANIFEST.json), nine [companion files](raw/github_companion/GITHUB_COMPANION_MANIFEST.json) and sixteen [imported modules](derived/lean/manifest.json) match their locally recorded SHA-256 values. Each of the five chapter files appears as one contiguous byte sequence, totaling 86,977 bytes before separators.

```text
Pinned TeX + companion, 16 imports, 756 supplied audit rows (51 empty). No Lean execution.
Gram all N via tail: c=27/4 J=9 p[J+1]=29 terminal bits=71
Gram all N via tail: c=6792337/1000000 J=174 p[J+1]=1039 terminal bits=6334
Gram all N via tail: c=6792337/1000000 J=200 p[J+1]=1229 terminal bits=7386
Gram all N via tail: c=67923378519/10000000000 J=7980 p[J+1]=81611 terminal bits=499606
Uncorrected G4059: one negative pivot at 6.7923378521, so infimum < 6.7923378521
Both Lean prime/pivot lists independently valid, lengths 10/9 and 201/200
T B = I, endpoint term, prefix inverse, Green lift and weighted determinant PASS. L(1)=(1,-10/13).
Sturm N,level,rounded value,inertias 8 1 6.88296 [0, 1]
Sturm N,level,rounded value,inertias 10 1 6.838466267024652 [0, 1]
Sturm N,level,rounded value,inertias 10 2 21.585797165420 [1, 2]
Sturm N,level,rounded value,inertias 5000 1 6.792337852003778 [0, 1]
Sturm N,level,rounded value,inertias 5000 2 20.675647461513 [1, 2]
All five partial Green traces pass through N=50000
Controls: matrix order can fail, zero cycle map misses identity, single probe misses level 1/2.
E.1(ii) FALSE: eta-s*eta' has one zero in radius 10^-8 about 0.97387531176197+37.15635476605551i, eta nonzero.
RH finite only: 12252 centers through 131101 pass; mu(3)<0.050850816058. Analytic tail constants checked; tail argument assumes RH.
BSD actual mod-p reductions: K17/K29 and m0..4 pass. P(3500) incl. 2, floor(10^6 P)=9012572081
BSD eight duplications: half-height convention; ||G-G0||_2 < 190/10^6, both relative bounds pass.
Triad, gamma enclosure, contact, U(16) complex Gram, real common kernel {1,9}, W8/W16 PASS
67 sectors, Moebius, binary contrast/interaction sample, packet inequality and G0 strict upper PASS
  scaled slack leading minors 2347621331 5230135146384242584 14014949571306385697252434013 9982201130118205725531102079512949780
Tables TeX 797,1280,1767 fail: det Z8>1/10, det R4>31000, Hodge minimum>112/113
Hodge all M=2..8: product intersections/nodes PASS, signed d=6 Prony + Pascal PASS
  raw V(3,1)*(4,-9,5)=(0,0,1/5), weighted orthogonality fails by 3/4
Schur response: 24 graphs and both irrational fixed points PASS
Jacobi inertia 0,1,1,2: 6.0511253608471 < gap < 6.0511253608473. Strict u=0 FAIL.
1024-step ladder bounds plus tails PASS: Matthews 4.08680968255/4.05825, harmonic 3.52294/3.45054
GL3 det=1, min=1, 124 Leray checks, means 15,71,3/2 PASS
NS equal-angle counterexample: Omega=51, x^T D G x=-141, Omega'=178 > 0
SU(2) covariance: rational strong-coupling error bounds PASS, limiting covariance +1/45
Gauss: all 2198 quadratic Boolean polynomials d=0..4 vs sum and polar rank PASS, rank-20 case PASS
Tripartite parity masks 31,242, covers 0. Anchor sizes 3/4 and 0/1. Sharp carry 126, weighted 4660/37.
J4-I4: parity=32 anchored=24 exact=9 via brute, permanent and 256 Gauss sums. YES/NO thresholds PASS
Reconstructed rings B=2,3 and live-row DP including 20 independent pairs PASS (separate fixture)
RH all 10^8 centers PASS, deciles 664579 606028 587252 575795 567480 560981 555949 551318 547572 544501
  min certified lower margin in group at p = 3 scaled >=  50850816057 / 10^12
  min certified lower margin in group at p = 17 scaled >=  85761848265 / 10^12
PASS: all programmed checks, including expected counterexamples. No open problem inferred.
```

<a id="annex"></a>

## Source annex · Six bridges side by side with their formal statements

Each comparison reproduces Stephanie L. Onweller’s TeX theorem and ensuing proof, the corresponding line of the companion report and the complete Lean declaration. The excerpts preserve the source language, including claims challenged above. They document the original scope. The local audit involved no Lean execution.

<a id="source1"></a>

### E.1 · RiemannHypothesis

[TeX lines 3614–3625](raw/ONE_Millennium.tex-9#L3614)

```tex
\begin{theorem}[Riemann Hypothesis Translation Bridge]
\label{epi:thm:rh-bridge}
Let $\zeta(s)$ denote the classical Riemann zeta function, let $D_N(s) = \{z \in \C : |z - A_N(s)| \le B_N(s)\}$ be the positive nested-disk enclosure constructed in Chapter~1 with lower radial distance $L_N(s) = (|A_N(s)| - B_N(s))_+$, let $D(X) = C X - \mathrm{PW}(X)$ ($C = \log(27/16)$) be the piecewise-concave centered-contact ray functional of Theorem~\ref{rh:thm:centered-ray-lift} transported along prime admission by the lossless DNA relative lift $L = \binom{I}{g^{\mathsf T}G_n^{-1}}$, and let $\mathcal{Z}_{n,a} = W_a D_n^{1/2} G_n D_n^{1/2} W_a$ be the Native Minimal-Throat and Prime-Spine Centered-Contact Operator of Theorem~\ref{rh:thm:throat-prime-spine} ($\lambda_{\min}(\mathcal{Z}_{n,a}) \ge c\mu_*/(L_0^2 + a^2)$ with unique critical-waist curvature maximum at $\sigma = \tfrac{1}{2}$). Then the following three conditions are equivalent:
\begin{enumerate}[label=\textup{(\roman*)}, leftmargin=2.0em, itemsep=2pt]
  \item The classical Riemann Hypothesis holds ($\Rea(\rho) = \tfrac{1}{2}$ for every nontrivial zero $\rho$ of $\zeta(s)$).
  \item For every compact rectangle $K \subset \{s \in \C : \tfrac{1}{2} < \Rea(s) < 1\}$ there exists a finite truncation stage $N(K) \in \N$ such that $\inf_{s \in K} L_{N(K)}(s) > 0$.
  \item There exists a constant $B \ge 0$ such that the continuous centered-contact ray functional satisfies $D(X) \ge -B\sqrt{X}$ eventually (in particular, the discrete prime-center inequality $D(p/2) = \tfrac{1}{2}(p\log(27/16) - U_p) > 0$ holds for all primes $p$, certified across all $5{,}761{,}455$ prime centers through $10^8$ in Table~\ref{rh:tab:deciles}, coupled to the exact DNA prime-admission lift in Table~\ref{rh:tab:centered-dna-lift}, and monotonically stiffened on the minimal throat in Theorem~\ref{rh:thm:throat-prime-spine} and Table~\ref{rh:tab:throat-prime-spine}).
\end{enumerate}
\end{theorem}
\begin{proof}
Equivalence of (i) and (ii) follows from Chapter~1: the nested disks satisfy $D_{N+1}(s) \subseteq D_N(s)$ and $\bigcap_{N \ge 1} D_N(s) = \{M(s)\}$, where $M(s)$ vanishes if and only if $\zeta(s)=0$ on $\{1/2 < \Rea(s) < 1\}$, and $L_N(s) = \operatorname{dist}(0, D_N(s)) \uparrow |M(s)|$ monotonically; uniform positivity on compact rectangles $K$ together with $\xi(s)=\xi(1-s)$ is equivalent to absence of off-line zeros. Equivalence of (i) and (iii) is established by Theorems~\ref{rh:thm:prime-interval} and~\ref{rh:thm:centered-ray-lift}: piecewise concavity of $D(X)$ between consecutive half-prime centers extends discrete positivity $D(p/2) > 0$ to the entire ray $X \ge 1$, the nonvanishing Mellin kernel $H(s) = (1 - 2\cdot 2^s + 3^s)/(s(s-1))$ removes the boundary poles at $s = 0, 1$ while retaining every interior zero of $\zeta(s)$, and Landau's positivity theorem on $D(e^t) + Be^{t/2} \ge 0$ transfers the real-variable ray bound directly to $\Rea(\rho) = \tfrac{1}{2}$.
\end{proof}
```

[Companion report line 30](raw/github_companion/millennium__lean__REPORT.md#L30)

```text
    - **Conditional RH Bridge (`rh_conditional_bridge`):** combines `Mellin.norm_H_pos`, `norm_M_pos`, and `primeSpine_lambdaMin_ge_floor` (at `c = 6.792337`) with two explicitly named open hypotheses: `hRayPos` and `hLandauBridge`.
```

[Lean lines 393–405](derived/lean/RiemannHypothesis.lean#L393)

```lean
theorem rh_conditional_bridge {RH : Prop}
    (D : ℝ → ℝ)
    (hRayPos : ∀ X : ℝ, 1 ≤ X → 0 < D X)
    (hLandauBridge : (∀ X : ℝ, 1 ≤ X → 0 < D X) → (∀ s : ℂ, 0 < s.re → s.re < 1 → 0 < ‖H s‖) → RH)
    {n : ℕ} (hn : 0 < n) (μ ℓ : Fin n → ℝ) (a μs L₀ : ℝ)
    (ha : 0 < a) (hμs : 0 ≤ μs) (hμ : ∀ j, μs ≤ μ j) (hℓ : ∀ j, |ℓ j| ≤ L₀) :
    RH ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → 0 < ‖H s‖ ∧ 0 < ‖M s‖) ∧
      ((6792337 / 1000000 : ℝ) * μs / (L₀ ^ 2 + a ^ 2) ≤
        lambdaMin (Z (primeGramMatrix n) μ ℓ a)) :=
  ⟨hLandauBridge hRayPos (fun _ h0 h1 => norm_H_pos h0 h1),
   fun _ h0 h1 => ⟨norm_H_pos h0 h1, norm_M_pos h0 h1⟩,
   primeSpine_lambdaMin_ge_floor hn μ ℓ a μs L₀ ha hμs hμ hℓ⟩
```

<a id="source2"></a>

### E.2 · BSD

[TeX lines 3627–3637](raw/ONE_Millennium.tex-9#L3627)

```tex
\begin{theorem}[Birch and Swinnerton-Dyer Translation Bridge]
\label{epi:thm:bsd-bridge}
For an elliptic curve $E/\Q$ of conductor $N_E$, algebraic rank $r_E = \rank E(\Q)$, and completed $L$-function $\Lambda(E,s)$, let $\mathcal{M}_E$ denote the Mellin central-packet readout, prime-transfer operator, N\'eron--Tate height Gram enclosure, centered-contact elliptic ray envelope $D_E^{\mathrm{env}}(X) \ge 2D(X) > 0$ coupled to the lossless DNA prime-admission lift $L = \binom{I}{g^{\mathsf T}G_n^{-1}}$, and the Native Minimal-Throat and Prime-Spine Regulator Operator $\mathcal{R}_{E,a} = W_a\mathcal{G}_E^{-1/2}G_r\mathcal{G}_E^{-1/2}W_a$ formulated in Chapter~2 (certified on $234446\mathrm{a}1$ in Theorems~\ref{bsd:thm:centered-contact-lift} and~\ref{bsd:thm:throat-prime-spine}, with $P_E(3500) = 9{,}012.5721$, $\lambda_{\min}(\mathcal{R}_{E,a}) \ge \tfrac{9c}{10(L_0^2+a^2)}$, and $\det(\mathcal{R}_{E,a}) = \det(G_r)/[\Reg(E)\prod_j(\ell_j^2+a^2)]$). If for every elliptic curve $E/\Q$ the reversible prime-transfer lattice admits a certified central packet of exact vanishing order $\ord_{s=1} L(E,s) = r_E$ with positive-definite N\'eron--Tate Gram determinant $\Reg(E)$ satisfying the exact Tamagawa--Tate--Shafarevich balance
\[
  \frac{L^{(r_E)}(E,1)}{r_E!} = \frac{\Omega_E \cdot \Reg(E) \cdot |\mathrm{Sha}(E/\Q)| \cdot \prod_{p \mid N_E} c_p}{|E(\Q)_{\mathrm{tors}}|^2}
\]
(where $|\mathrm{Sha}(E/\Q)| < \infty$), then the classical Birch and Swinnerton-Dyer Conjecture holds for every $E/\Q$.
\end{theorem}
\begin{proof}
Immediate by direct identification of the invariants: Chapter~2 certifies the Mellin central-packet order, the reversible prime-transfer decomposition, the centered-contact Hasse envelope $D_E^{\mathrm{env}} \ge 2D > 0$ with lossless DNA lift transport, the canonical N\'eron--Tate Gram regulator $\Reg(E)$, and the unconditional minimal-throat prime-spine regulator stiffening law (Theorem~\ref{bsd:thm:throat-prime-spine}) across ranks $1$ to $4$; uniform validity of the same central-packet order equality $\ord_{s=1}L(E,s)=r_E$, finiteness of the Tate--Shafarevich group, and exact leading-term ratio across all conductors $N_E$ reproduces the classical Birch and Swinnerton-Dyer statement verbatim~\cite{CMIRules}.
\end{proof}
```

[Companion report line 41](raw/github_companion/millennium__lean__REPORT.md#L41)

```text
    - **Conditional BSD Bridge (`bsd_conditional_bridge`):** isolates four explicit open hypotheses: `hModularityContinuation`, `hShaFinite`, `hGlobalEllipticRayPos`, and `hRankBridge`.
```

[Lean lines 1102–1125](derived/lean/BSD.lean#L1102)

```lean
theorem bsd_conditional_bridge
    {r : ℕ} (hr : 0 < r)
    (G_E S G_invSqrt : Matrix (Fin r) (Fin r) ℝ) (ℓ : Fin r → ℝ) {a lmax L₀ : ℝ}
    (ha : 0 < a) (hlmax : 0 < lmax)
    (hS : G_E = Sᵀ * S) (hinv : S * G_invSqrt = 1) (hsym : G_invSqrtᵀ = G_invSqrt)
    (hub : ∀ u : Fin r → ℝ, qf G_E u ≤ lmax * ∑ i, u i ^ 2)
    (hℓ : ∀ j, |ℓ j| ≤ L₀)
    {ModularityContinuation ShaFinite GlobalEllipticRayPos BSD_RankEq : Prop}
    (hModularityContinuation : ModularityContinuation)
    (hShaFinite : ShaFinite)
    (hGlobalEllipticRayPos : GlobalEllipticRayPos)
    (hRankBridge :
      ((6792337 / 1000000 : ℝ) / (lmax * (L₀ ^ 2 + a ^ 2)) ≤
        lambdaMin (regulatorOp G_invSqrt ℓ a)) →
      ModularityContinuation →
      ShaFinite →
      GlobalEllipticRayPos →
      BSD_RankEq) :
    BSD_RankEq :=
  hRankBridge
    (regulatorOp_lambdaMin_ge_floor hr G_E S G_invSqrt ℓ ha hlmax hS hinv hsym hub hℓ)
    hModularityContinuation
    hShaFinite
    hGlobalEllipticRayPos
```

<a id="source3"></a>

### E.3 · Hodge

[TeX lines 3639–3650](raw/ONE_Millennium.tex-9#L3639)

```tex
\begin{theorem}[Hodge Conjecture Four-Way Translation Bridge]
\label{epi:thm:hodge-bridge}
On ONE's native minimal-throat carrier $\mathfrak{A}_M(a) = \prod_{j=1}^M S^2_{R_j}$ ($R_j = \sqrt{\ell_j^2+a^2} \ge a > 0$) coupled by the prime-spine Gram operator $G_d \succeq cI_d$ ($c = 6.7923378519$), Theorem~\ref{hodge:thm:triune-throat} and Table~\ref{hodge:tab:triune-throat} establish unconditional algebraic-cycle surjectivity ($Y_S \cdot D_T = \delta_{S,T}$), exact Triune zero-sum orthogonal splitting ($v_1+v_2+v_3 = 0$), exact rational receipt recovery over $\Q$, and monotone throat-pinch stiffening of the Hodge floor $\Delta_{\mathrm{Hdg}}^{(p)}(a) = c/(L_0^2+a^2)^p$. For any smooth complex projective variety $X$ and $p \ge 0$, let $\Rec_\infty : V_{M,p} \to \mathscr{R}_{M,p}$ be the lossless Hankel--Vandermonde receipt isomorphism from Chapter~3 on $\mathfrak{A}_M$, certified against the Triune Codon equilibrium and DNA carrier-extension lift $L_M$ in Theorem~\ref{hodge:thm:triune-bridge-cert} and Table~\ref{hodge:tab:triune-bridge}, and let $R : V_{M,p} \to \Hdg^{2p}(X,\Q)$ be a rational-linear correspondence surjection. Then the classical Hodge Conjecture $\Hdg^{2p}(X,\Q) = \im(\cl_X : \CH^p(X)_\Q \to H^{2p}(X,\Q))$ holds for $(X,p)$ if and only if there exists a rational-linear terminal receipt lift
\[
  \mathscr{T}_{X,p} : \mathscr{R}_{M,p} \longrightarrow \CH^p(X)_\Q
  \qquad\text{such that}\qquad
  \cl_X \circ \mathscr{T}_{X,p} = R \circ \Rec_\infty^{-1}.
\]
\end{theorem}
\begin{proof}
If $\mathscr{T}_{X,p}$ exists with $\cl_X \circ \mathscr{T}_{X,p} = R \circ \Rec_\infty^{-1}$, then for any $\alpha \in \Hdg^{2p}(X,\Q)$ choosing $v \in V_{M,p}$ with $R(v) = \alpha$ gives $\cl_X(\mathscr{T}_{X,p}(\Rec_\infty(v))) = R(v) = \alpha$, proving $\Hdg^{2p}(X,\Q) \subseteq \im(\cl_X)$ (and the reverse inclusion is classical~\cite{Deligne}). Conversely, if $\cl_X : \CH^p(X)_\Q \to \Hdg^{2p}(X,\Q)$ is surjective, choosing a $\Q$-linear right inverse $\sigma : \Hdg^{2p}(X,\Q) \to \CH^p(X)_\Q$ yields $\mathscr{T}_{X,p} := \sigma \circ R \circ \Rec_\infty^{-1}$, which satisfies $\cl_X \circ \mathscr{T}_{X,p} = R \circ \Rec_\infty^{-1}$, consolidating the four-way equivalence of Chapter~3.
\end{proof}
```

[Companion report line 52](raw/github_companion/millennium__lean__REPORT.md#L52)

```text
    - **Conditional Hodge Bridge (`hodge_conditional_bridge`):** isolates the single explicit global algebraic-geometry hypothesis `hTargetAlgebraicCorrespondence` (existence of an algebraic correspondence `Γ_R` realizing `Θ_R`, equivalently target basis cycles `Z_S ∈ CH^p(X)_ℚ`).
```

[Lean lines 971–994](derived/lean/Hodge.lean#L971)

```lean
theorem hodge_conditional_bridge
    {M p : ℕ}
    {W V Rsp H CH Corr : Type*}
    [AddCommGroup W] [Module ℚ W]
    [AddCommGroup V] [Module ℚ V]
    [AddCommGroup Rsp] [Module ℚ Rsp]
    [AddCommGroup H] [Module ℚ H]
    [AddCommGroup CH] [Module ℚ CH]
    (Rec : V ≃ₗ[ℚ] Rsp)
    (clA : W ≃ₗ[ℚ] V)
    (bW : Module.Basis (PSets M p) ℚ W)
    (E : H →ₗ[ℚ] V) (Rmap : V →ₗ[ℚ] H) (hRE : Rmap.comp E = LinearMap.id)
    (clX : CH →ₗ[ℚ] H)
    (push : Corr → (W →ₗ[ℚ] CH))
    (clCorr : Corr → (V →ₗ[ℚ] H))
    (hcompat : ∀ Γ : Corr, clX.comp (push Γ) = (clCorr Γ).comp clA.toLinearMap)
    (hbuild : ∀ Z : PSets M p → CH,
      (∀ S, clX (Z S) = Rmap (clA (bW S))) → ∃ Γ : Corr, clCorr Γ = Rmap)
    (hTargetAlgebraicCorrespondence : ∃ Γ : Corr, clCorr Γ = Rmap) :
    Function.Surjective clX := by
  have ⟨_, h23, h34⟩ :=
    four_way_hodge_equivalence Rec clA bW Rmap clX push clCorr hcompat hbuild
  have ⟨R_alg, hsq⟩ := h23.mpr (h34.mpr hTargetAlgebraicCorrespondence)
  exact (exact_cycle_extraction clA E Rmap hRE clX R_alg hsq).2
```

<a id="source4"></a>

### E.4 · YangMills

[TeX lines 3652–3665](raw/ONE_Millennium.tex-9#L3652)

```tex
\begin{theorem}[Yang--Mills Existence and Mass Gap Translation Bridge]
\label{epi:thm:ym-bridge}
For any compact simple gauge group $G$, let $H_G$ denote the infinite Gram-coupled non-Abelian prime-spine Hamiltonian of Chapter~4, whose Hilbert--Schmidt Green inverse establishes the strict spectral mass gap $\sigma(H_G) \subset \{0\} \cup [\Delta_G, \infty)$ with $\Delta_G > 0$, realized across four certified native and four-dimensional pillars in Chapter~4:
\begin{enumerate}[label=(\roman*), leftmargin=2.2em, itemsep=1pt, topsep=2pt]
  \item \textbf{Native Minimal-Throat and Prime-Spine Gauge Geometry ($\Sigma_a = \R_\ell \times S^2$):} Verified for $SU(2)$, $SU(3)$, and $SU(4)$ across throat radii $a \in \{2.00, 1.00, 0.50, 0.25\}$ with exact throat UV regularization ($R(\ell) = \sqrt{\ell^2+a^2} \ge a > 0$), exact $SO(3)\times G$ covariance ($\le 3.75 \times 10^{-12}$), sharp quartic bound $Q_3 \le \frac{1}{3}C_{\mathrm{ad}}\|X\|^4$, monotone throat-pinch mass-gap stiffening ($c\Delta_1 \uparrow 35.00, 40.50, 47.09$), and $\Cov_{12} < 0$ (Theorem~\ref{ym:thm:throat-prime-spine}, Table~\ref{ym:tab:throat-prime-spine});
  \item \textbf{Radial $SO(4) \times SU(N)$ Prime-Shell Reconstruction:} Verified for $SU(2)$ through $SU(6)$ with exact $SO(4)$ covariance, reflection positivity, and strict mass gap $\Delta_G = c_0 / C_2(\mathrm{adj}) > 0$ (Theorem~\ref{ym:thm:so4-reconstruction}, Table~\ref{ym:tab:so4-sun});
  \item \textbf{Four-Dimensional Translation-Invariant Prime-Spine Field:} Verified on $(\mathbb{Z}/L\mathbb{Z})^4$ with volume-independent spectral stiffening $m_{\mathrm{vec}} > m_{\mathrm{free}}$, negative connected gauge correlation $\Cov_{12} < 0$, and exact Osterwalder--Schrader reflection positivity (Theorem~\ref{ym:thm:4d-trans-wilson}, Table~\ref{ym:tab:4d-trans});
  \item \textbf{Locally Gauge-Invariant Four-Dimensional Wilson--Matthews Plaquette Scaling and Infinite-Volume Limit:} Verified for $SU(2)$, $SU(3)$, $SU(4)$, and $SU(5)$ on $\Lambda_6 = (\mathbb{Z}/6\mathbb{Z})^4$ with machine-precision local gauge invariance, strict Osterwalder--Schrader positivity, and positive weak-coupling glueball-to-string-tension ratios $m_{0^{++}}/\sqrt{\sigma} > 0$ (Theorem~\ref{ym:thm:4d-trans-wilson}, Tables~\ref{ym:tab:4d-wilson-scaling}--\ref{ym:tab:4d-wilson-su5}), together with the infinite-volume four-dimensional thermodynamic limit and analytic strong-coupling mass gap on $\Z^4$ (Theorem~\ref{ym:thm:inf-vol-sc-gap}).
\end{enumerate}
By Theorem~\ref{ym:thm:os-continuum-pres}, along any four-dimensional continuum scaling limit on $\R^4$ preserving uniform temperedness, asymptotic $SO(4)$ restoration, and the strict lower physical threshold $\Delta_{\mathrm{phys}} \ge \Delta_G > 0$, Osterwalder--Schrader reconstruction yields a four-dimensional quantum Yang--Mills theory for $G$ satisfying the Wightman axioms with strict positive mass gap $\sigma(H) \subset \{0\} \cup [\Delta_{\mathrm{phys}}, \infty)$.
\end{theorem}
\begin{proof}
By Osterwalder--Schrader reconstruction, any family of Euclidean Schwinger functions on $\R^4$ satisfying Euclidean invariance, reflection positivity, and clustering reconstructs a separable Hilbert space $\mathcal{H}$, a unique translation-invariant vacuum $\Omega$, a strongly continuous unitary representation of the Poincar\'e group, and a self-adjoint Hamiltonian $H \ge 0$ with $H\Omega = 0$. The four realizations (i)--(iv) establish minimal-throat UV regularization with monotone mass-gap stiffening, exact $SO(4)$ covariance, translation invariance, local gauge invariance, Osterwalder--Schrader reflection positivity, positive glueball-to-string-tension scaling across $SU(2)$--$SU(5)$, and the infinite-volume strong-coupling mass gap on $\Z^4$; preservation of the Chapter~4 spectral gap $\sigma(H_G) \subset \{0\} \cup [\Delta_G,\infty)$ in the continuum limit ensures $\sigma(H) \cap (0, \Delta_G) = \emptyset$, establishing the Clay Yang--Mills existence and mass-gap conditions~\cite{CMIRules}.
\end{proof}
```

[Companion report line 60](raw/github_companion/millennium__lean__REPORT.md#L60)

```text
    - **Continuum clustering preservation & conditional bridge (`ym:thm:os-continuum-pres` & Epilogue):** `clustering_preserved_in_limit` (unconditional) and `ym_continuum_mass_gap_bridge` isolating `hContinuumScalingLimit` and `hOSReconstruction`.
```

[Lean lines 216–225](derived/lean/YangMills.lean#L216)

```lean
theorem ym_continuum_mass_gap_bridge {WightmanQFTWithMassGap : ℝ → Prop}
    {α χ Cad : ℝ} {n : ℕ} (hα : 0 < α) (hn : 0 < n)
    (Δ_phys : ℝ)
    (hContinuumScalingLimit : (6792337 / 1000000 : ℝ) / poincareB α χ Cad n ≤ Δ_phys)
    (hOSReconstruction : ∀ Δ : ℝ, 0 < Δ → WightmanQFTWithMassGap Δ) :
    0 < Δ_phys ∧ WightmanQFTWithMassGap Δ_phys := by
  have hB := poincareB_pos (χ := χ) (Cad := Cad) hα hn
  have hΔG : 0 < (6792337 / 1000000 : ℝ) / poincareB α χ Cad n := by positivity
  have hΔpos : 0 < Δ_phys := lt_of_lt_of_le hΔG hContinuumScalingLimit
  exact ⟨hΔpos, hOSReconstruction Δ_phys hΔpos⟩
```

<a id="source5"></a>

### E.5 · NavierStokes

[TeX lines 3667–3678](raw/ONE_Millennium.tex-9#L3667)

```tex
\begin{theorem}[Navier--Stokes Existence and Smoothness Translation Bridge]
\label{epi:thm:ns-bridge}
Consider the classical three-dimensional incompressible Navier--Stokes equations on $\mathbb{T}^3$ (or $\R^3$) with viscosity $\nu > 0$ and smooth divergence-free initial data $u_0 \in H^s$ ($s > 5/2$). On ONE's native minimal-throat geometry $\Sigma_a = \R_\ell \times S^2$ coupled by the prime-spine operator $G \succeq cI$, Theorem~\ref{ns:thm:throat-prime-spine} and Table~\ref{ns:tab:throat-prime-spine} establish unconditional global enstrophy decay $\Omega(t) \le \Omega(0)e^{-2(\nu_s c + 2\nu/(L_0^2+a^2))t}$ for arbitrarily large smooth throat-shell data. On $\mathbb{T}^3$, let $u^{(M)}(t)$ denote the prime-address Fourier-lattice Galerkin approximation of Chapter~5 under unimodular reindexing ($n^T G_f n \le M^2$). Whenever the Chapter~5 prime-address dissipation, $2.5\mathrm{D}$ Ladyzhenskaya--Gronwall control, axial-capture balance, and arbitrary-base 3D perturbation stability (Theorems~\ref{ns:thm:sharp-dissip}, \ref{ns:thm:small-data}, \ref{ns:thm:cutoff-enstrophy}, and~\ref{ns:thm:3d-pert-stability}; Tables~\ref{ns:tab:cutoff-bench}--\ref{ns:tab:3d-capture-sweep}) yields the cutoff-independent enstrophy bound
\[
  \sup_{M \ge 1}\;\sup_{t \in [0,T]} \|\nabla u^{(M)}(t)\|_{L^2}^2 \le C(T, \nu, \|u_0\|_{H^s}) < \infty
  \qquad \forall\, T > 0,
\]
$u^{(M)}$ converges to a unique global smooth classical solution $u \in C^\infty([0,\infty) \times \mathbb{T}^3)$ of the three-dimensional incompressible Navier--Stokes equations.
\end{theorem}
\begin{proof}
Uniform $L^\infty([0,T]; H^1)$ control of the Galerkin / prime-address approximations $u^{(M)}$ implies uniform control of the vorticity $\omega^{(M)} = \nabla \times u^{(M)}$ in $L^\infty([0,T]; L^2)$ and, by parabolic bootstrapping of the Navier--Stokes energy inequality, uniform bounds in $L^\infty([0,T]; H^k)$ for all $k \ge 1$. Compactness yields a limit $u \in C^\infty([0,T] \times \mathbb{T}^3)$ for every $T > 0$, resolving global existence and smoothness~\cite{CMIRules}.
\end{proof}
```

[Companion report line 68](raw/github_companion/millennium__lean__REPORT.md#L68)

```text
    - **Native Throat & Prime-Spine global smoothness & conditional bridge (§5.5, Theorem 5.10):** `throat_sphere_laplacian_floor`, `throat_prime_spine_dissipation_floor` (directly from `primeGramMatrix_floor_6792337`), `throat_dissipation_rate_strict_mono`, `throat_enstrophy_global_decay`, and `ns_conditional_bridge` isolating `hGlobalLargeData3DRegularity`.
```

[Lean lines 703–715](derived/lean/NavierStokes.lean#L703)

```lean
theorem ns_conditional_bridge
    {GlobalLargeData3DSmoothness : Prop}
    (n : ℕ) (ℓ w : Fin n → ℝ) (L0 a ν νs : ℝ)
    (ha : 0 < a) (hν : 0 < ν) (hνs : 0 ≤ νs) (hℓ : ∀ j, |ℓ j| ≤ L0)
    (hGlobalLargeData3DRegularity : GlobalLargeData3DSmoothness) :
    (∀ m : Fin 3 → ℤ, m ≠ 0 → 1 ≤ quadGfInt m) ∧
    ((νs * cSpine + 2 * ν / (L0 ^ 2 + a ^ 2)) * (∑ j : Fin n, w j ^ 2) ≤
      ν * (∑ j : Fin n, (2 / (ℓ j ^ 2 + a ^ 2)) * w j ^ 2) +
        νs * qf (primeGramMatrix n) w) ∧
    GlobalLargeData3DSmoothness :=
  ⟨quadGfInt_ge_one,
   throat_prime_spine_dissipation_floor n ℓ w L0 a ν νs ha hν hνs hℓ,
   hGlobalLargeData3DRegularity⟩
```

<a id="source6"></a>

### E.6 · PvsNP

[TeX lines 3680–3691](raw/ONE_Millennium.tex-9#L3680)

```tex
\begin{theorem}[P versus NP and $\mathrm{FP} = \#\mathrm{P}$ Translation Bridge]
\label{epi:thm:pnp-bridge}
Let $\mathcal{L}(x)$ denote the anchored prime-labeled excess-pair incidence ledger of Chapter~6 associated with a Boolean formula or $0\text{--}1$ matrix instance $x$ of bit-length $L$. Then:
\begin{enumerate}[label=(\roman*), leftmargin=2.2em, itemsep=1pt, topsep=2pt]
  \item \textbf{Native Minimal-Throat and Fused-Codon Prime-Spine Track:} On ONE's native minimal-throat geometry $\Sigma_a = \R_\ell \times S^2$ coupled by the prime-spine Gram operator $G_n \succeq c I_n$ ($c = 6.7923378519$), Theorem~\ref{pnp:thm:throat-fused-codon} and Table~\ref{pnp:tab:throat-fused-codon} establish the exact prime-spine carry spectral gap $\mathcal{E}_G \ge 3c = 20.3770135557$ (with monotone throat-pinch stiffening $\Delta_{\mathrm{PNP}}(a) = 3c/(L_0^2+a^2)$), exact $O(d^3)$ symplectic Gauss-sum evaluation of every fused-codon carry character $\Phi_\alpha(x)$, and unconditional polynomial-time $O(N\cdot 2^{s_{\max}}\poly(n,m))$ exact counting across radial throat shells (verified up to $N = 20$, $2^{20} = 1{,}048{,}576$ parity states).
  \item \textbf{Exact-Counting Bridge ($\mathrm{FP} = \#\mathrm{P}$):} By Chapter~6's parsimonious $0\text{--}1$ permanent reduction (certified with lossless DNA prime-spine lift conservation $\le 1.39 \times 10^{-17}$ across $r = 4$ to $8$ in Subsection~\ref{pnp:subsec:bridge-cert} and Table~\ref{pnp:tab:bridge-e6}), any polynomial-time algorithm computing the exact solution count of $\mathcal{L}(x)$ computes $\perm(A)$ in polynomial time for every $0\text{--}1$ matrix $A$, and therefore implies $\mathrm{FP} = \#\mathrm{P}$ (and hence $\mathrm{P} = \mathrm{NP}$).
  \item \textbf{Decision-Only Bridge ($\mathrm{P} = \mathrm{NP}$):} By Chapter~6's global weighted-matching theorem running in time $O(3^{|S|}\poly(L))$ and constant-gap contact-ratio separation (certified across $|S| = 1$ to $4$ and $n = 4$ to $16$ in Subsection~\ref{pnp:subsec:bridge-cert} and Table~\ref{pnp:tab:bridge-e6}), if every 3-SAT instance of size $L$ admits a polynomial-time constructible active separator set $S$ with $|S| = O(\log L)$, then $\mathrm{3\text{-}SAT} \in \mathrm{P}$, and hence $\mathrm{P} = \mathrm{NP}$.
\end{enumerate}
\end{theorem}
\begin{proof}
Part~(i) is established unconditionally by Theorem~\ref{pnp:thm:throat-fused-codon}. Part~(ii) follows directly from Valiant's $\#\mathrm{P}$-completeness of the $0\text{--}1$ permanent~\cite{Valiant1979} composed with the exact parsimonious reduction constructed in Chapter~6. Part~(iii) follows from Karp's $\mathrm{NP}$-completeness of 3-SAT~\cite{Karp1972} composed with Chapter~6's $O(3^{|S|}\poly(L))$ weighted-matching decision algorithm, since $3^{O(\log L)} = \poly(L)$.
\end{proof}
```

[Companion report line 76](raw/github_companion/millennium__lean__REPORT.md#L76)

```text
    - **Native Fused-Codon & Throat Prime-Spine spectral isolation & conditional bridge (§6.6, Theorem 6.15):** `prime_spine_carry_spectral_gap` (directly from `primeGramMatrix_floor_6792337`), `partition_function_exact_cover_floor` (`⌊Z_G(β)⌋ = C`), `throat_carry_energy_gap` (`Δ_PNP(a) = 3 · 6.792337 / (L₀² + a²)`), `throat_pnp_gap_strict_mono`, and `pvsnp_conditional_bridge` (linking `Triune.sum_zero`, `tripartite_no_exact_cover`, and `throat_carry_energy_gap`, while isolating `hUniformLowerBoundTransfer`).
```

[Lean lines 975–990](derived/lean/PvsNP.lean#L975)

```lean
theorem pvsnp_conditional_bridge
    {PNeqNP : Prop}
    (n : ℕ) (ℓ c : Fin n → ℝ) (L0 a r0 : ℝ)
    (ha : 0 < a) (hℓ : ∀ i, |ℓ i| ≤ L0)
    (hbool : ∀ i, c i = 0 ∨ c i = 1) (h3 : 3 ≤ ∑ i : Fin n, c i)
    (hUniformLowerBoundTransfer : PNeqNP) :
    (vadd (vadd (v1 r0) (v2 r0)) (v3 r0) = (0, 0, 0)) ∧
    (∀ f : Fin 8 → Bool,
      ¬ (∀ v : Fin 9, (Finset.univ.filter (fun t : Fin 8 => f t = true ∧ v ∈ tripartiteTriples t)).card = 1)) ∧
    (3 * cSpine / (L0 ^ 2 + a ^ 2) ≤
      qf (primeGramMatrix n) (fun i => c i / Real.sqrt (ℓ i ^ 2 + a ^ 2))) ∧
    PNeqNP :=
  ⟨OneMillennium.Triune.sum_zero r0,
   tripartite_no_exact_cover,
   throat_carry_energy_gap n ℓ c L0 a ha hℓ hbool h3,
   hUniformLowerBoundTransfer⟩
```
