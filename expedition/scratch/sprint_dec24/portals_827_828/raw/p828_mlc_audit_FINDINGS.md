# Findings on cited statements and their use

[Assembly findings](verification/ASSEMBLY.md) · [Subsequent review](#subsequent-review) · [Original audit](audit/jaswal-audit.md) · [Register](register/README.md) · [Conventions](CONVENTIONS.md) · [Edition checks](register/OPEN.md)

The entries below record issues identified while checking sources against the 21 December manuscripts. A proposed reading or replacement argument is the auditor’s assessment. It does not imply that a source author has issued a correction or that an independent reader has accepted the argument. The original verdict and its qualifications remain in the audit. Its opening answers address the five cross-paper objections. Section 14 records the later objections and the evidence for their disposition.

## Which errors were in the original papers?

The clearest local omission I found in Jaswal’s five files is in the satellite argument on p. 156. It can be filled in a few lines. Other passages need care about the domain of an estimate or the meaning of a citation. I found no counterexample to a headline conclusion. The [assessment](manuscript/assessment.md) concerns the argument **with** the additions in this audit. The following examples distinguish their origins.

### In the five manuscripts

**A missing justification for continuation.** [T, p. 156](https://zenodo.org/api/records/25506943/files/jaswal-unbounded-denominators.pdf/content#page=156) invokes [N, Lemma 9.1](https://zenodo.org/api/records/25506946/files/jaswal-nearly-neutral-cycles.pdf/content#page=25) twice. The first use concerns the projection from pairs of parameters and cycles to their multipliers. Properness for this projection gives the finite covering used there. The second use needs holomorphic continuation of repelling cycles **over parameters** in the hyperbolic component $H$. A local coordinate and simple connectivity alone do not ensure that a lift can be continued to the end of a path.

Here is the extra step. The polynomial $f_c^p(z)-z$ is monic of constant degree. Its roots stay bounded for $c$ in a compact subset of $H$. Every root is simple there, since the multiplier for the full iterate is a power of an attracting or repelling multiplier. Thus all roots form a finite covering over $H$. For every divisor of $p$, uniqueness of local continuation keeps its fixed points on the same sheets. Exact period is preserved. Since $H$ is simply connected the sheets split globally, and the logarithm of the modulus of a repelling multiplier is positive harmonic. This justifies the Harnack step in (A.30). The proof of N 9.1 already contains the relevant compactness and simple-root ideas. See [E13](#e13) and [the check of both projections](verification/h/cross.md).

**Two domain checks.**

* [T, Lemma 10.1, pp. 45–46](https://zenodo.org/api/records/25506943/files/jaswal-unbounded-denominators.pdf/content#page=45). The reduction sends $d\ge n$ to $d'=d-j$. For instance $d=n$ and $j=n-1$ give $d'=1$. The argument in phase zero works for every $d'\ge0$. [RH27](verification/h/findings.md#rh27) checks the available orbit length in that wider range.
* [T, Lemma 16.8, pp. 85–86](https://zenodo.org/api/records/25506943/files/jaswal-unbounded-denominators.pdf/content#page=86). The stated conclusion uses the inner half disk. Cauchy estimates use a larger disk, where the output inverse at turn $j-1$ is not guaranteed by the stated radii alone. Define the outgoing error on the larger disk by $2-I(u_{j-1})-I(P)$, with $P$ given by the input inverse. The printed integral identity gives this formula. Evaluate the output inverse only on the smaller disk. This clarifies the argument without changing the estimate. See [RH33](verification/h/findings.md#rh33) and [the passage calculation](verification/h/h-passage.md).

**A distinction in the final paper.** [F, §5, p. 16](https://zenodo.org/api/records/25506929/files/jaswal-mandelbrot-locally-connected.pdf/content#page=16) uses holonomy to find a connected germ above a nearby parameter in $M$. A quasiconformal extension with a uniform dilatation bound agrees there because the germ is connected. The maps need not agree elsewhere. [B5](verification/e/bounded.md#b5-holonomy-in-both-directions-and-the-attracting-disks) makes this reasoning explicit. I regard this as a clarification. See also [the other passages to read carefully](manuscript/reading.md#clarifications-to-the-manuscripts).

### In cited works and in the audit

* The critical-point label in [E01](#e01) is in Milnor. The path counterexample in [E06](#e06) concerns a literal reading of Kahn. Jaswal’s own Appendix A.5 supplies the block argument used for that count. The [28 source qualifications](register/OPEN.md) count applications that needed further checking. Some were questions of access to the precise edition.
* [RI29](verification/ASSEMBLY.md#ri29) corrects **our** earlier claim $B+k\le 2k$. Fixing $k=2$ and increasing $p$ refutes it. [Jaswal’s p. 63](https://zenodo.org/api/records/25506943/files/jaswal-unbounded-denominators.pdf/content#page=63) uses the correct larger scale. [RI30](verification/ASSEMBLY.md#ri30) and [RI31](verification/ASSEMBLY.md#ri31) strengthen two arguments supplied by this audit. The [original report](audit/jaswal-audit.md) and intermediate versions remain available to compare.

## E01

**Milnor’s critical mark.** In Mil00b §8, p. 319, the final sentence of the proof of Lemma 8.1 calls $c$ the critical point. For $c=-7/8$ the period-two multiplier is $1/2$ but $(f_c^2)'(c)=4c(c^2+c)=49/128$. The map at the critical-value phase has critical **value** $c$. A preimage of $c$ under $f_c^n$ passes through $0$ on the last step. Use the closed strip test on $f_c^{nj}(c)$, starting at $j=0$. For the central convention pull the restriction back by $f_c$. This corrects the label used for interpreting T 3.1 and the alternative test in audit §1. See [MIL-STRIP](register/topics/03.md#mil-strip), [MC-VALUE](register/topics/08.md#mc-value) and [H5](notes/H5.md).

## E02

**The parameter base in Haïssinsky.** The thesis display before Proposition 10.1.7 uses $\Lambda_3$. The boundary motion in the proof and the choice in §10.3 use $\Lambda_2$. For T 3.1 the needed parameter set is the child copy together with the parent multiplier radius ending at its attachment. It misses the deleted parent root. Restrict the motion there and test all points of the marked orbit at once. A boundary limit would map outside the closed source. This gives the open and closed test in [HA-FAM](register/topics/10.md#ha-fam). The final 2000 chapter remains to be compared. See [HA-TUNE](register/topics/10.md#ha-tune) and [HA-WAKE](register/topics/10.md#ha-wake) for the separate embedding and wake obligations.

## E03

**First positive return.** IK12 v2 §1.2 and Definition 3.11 differ about allowing zero. Time zero would have degree one. For the unique critical vertex of the reference center, the $p$ successive classes are distinct and the next critical occurrence is at time $p$. This is the convention already stated in P B.13. See [IK-RETURN](register/topics/11.md#ik-return). Final printing open.

## E04

**Finite support of a puzzle.** Read IK12 v2 Definition 4.1 on the restricted supports in Lemma 4.12. Adjoining every rational singleton before checking push-forward can send the singleton $1/6$ to just one member of the basilica class $\{1/3,2/3\}$. P B.5 starts on a finite permuted support and takes full pullbacks. Adjoin the diagonal when forming the equivalence relation. See [IK-SUPPORT](register/topics/11.md#ik-support), [IK-GEN](register/topics/11.md#ik-gen) and [IK-CLOSE](register/topics/11.md#ik-close). Final printing open.

## E05

**The Beltrami coefficient is complex.** Lyu99 p. 406 gives the convention needed in S pp. 14–15. The modulus bars in Theorem 10.1 on p. 407 would erase the phase. The map $z+(i/2)\bar z$ separates the two readings. Use $\bar\partial h=\mu\,\partial h$. [H2](notes/H2.md) treats the principal normalization, the fixed support and passage to holomorphic dependence. See [LY-BEL](register/topics/13.md#ly-bel) for the use in F as well.

## E06

**Paths in a disked tree.** A triangle admits two vertex-injective paths with the same distinct endpoints, contrary to a literal reading of Kah06 v3 Lemma 4.4. Pass to the incidence tree of blocks and vertices. Its path gives compulsory flags with distinct blocks. This is the property needed for the count and proved in P Appendix A.5. See [KA-FLAG](register/topics/15.md#ka-flag) and [H3](notes/H3.md).

## E07

**Number of marked periods.** Kah06 Theorem 7.13(1) is stated with $p$ and $pq$. P uses the width at one period $p$. Localize at the central component of that cycle. The cyclic cover generated by its peripheral circuit gives width equal to core length divided by $\pi$. See [KA-LOC](register/topics/14.md#ka-loc) and the construction in [H3](notes/H3.md). No next renormalization is required for this identification.

## E08

**The two unit buffers.** A raw width $a<2$ contributes zero after both buffers are removed. Restoring two to the retained width gives $\max(a,2)$. The equality in the proof of Kah06 Lemma 2.6 must be read with this truncation. The desired inequality follows because $\kappa\ge1$. See [KA-MONO](register/topics/14.md#ka-mono) and [H3](notes/H3.md) for the homotopy and distortion hypotheses.

## E09

**Null sets and the satellite cusp.** Shi95 Theorem 4 is the published boundary statement. Its bibliography points to a proof in preparation. AM05 v1 Theorem F is the alternate statement, while Appendix B.1 alone is restricted to the recurrent case. In the reduction in Remark B.1, use countably many local quasiconformal charts away from each satellite cusp and restore the omitted point separately. Neutral loci for all periods are countable unions of projections of local analytic arcs. See [SHI-BOUND](register/topics/19.md#shi-bound), [AM-NULL](register/topics/19.md#am-null) and [AM-TRANSFER](register/topics/19.md#am-transfer). The local argument handles those reductions only. The proceedings version of AM05 remains to be collated.

## E10

**Levin’s signs and bibliographic data.** For a negative reduced numerator in Lev09 v1, conjugate the component and use the positive numerator. This gives the diameter bound with $|a|$ in the denominator. Use $e^{2\pi i t}$ in the multiplier coordinate. The heading of the addendum in Lev11b v4 gives volume 305 for the earlier article. The [original article](https://doi.org/10.1007/s00220-011-1228-7) is in volume 304. See [LEV-LIMB](register/topics/22.md#lev-limb), [LEV-SMALL](register/topics/22.md#lev-small) and [LEV-ADD](register/topics/22.md#lev-add). The new record bounds do not depend on importing these comparison rates.

## E11

**Crossed returns.** Mil00a v1 pp. 40–42 correct the unrestricted passage from a renormalization to a tuning. The cited fast example starts with actual tunings. For the finite-case reduction, use the theorem about infinitely many simple returns before recognizing copies. See [MIL-FAST](register/topics/23.md#mil-fast), [MC-TOWER](register/topics/08.md#mc-tower) and [YC-FIN](register/topics/01.md#yc-fin).

## E12

**Signed continued fractions.** The signed formula on Kap25 v4 p. 2 permits $-2/5=-1/(2+1/2)$. If one also imposes the same-index positive sign at every digit 2 from §2.1, this example becomes impossible. Finite tails have magnitude less than one by backwards induction. A negative first sign would force the first digit to be at least 3. The denominator $5/2$ forces exactly 3 and a tail $-1/2$. That tail would again need a digit at least 3 and thus have magnitude strictly less than $1/2$.

For CS15 v1 pp. 55–56, put $u=-1/x_i$ and choose its nearest integer $m$ with the specified ties toward zero. The residual is $x_{i+1}=u-m$. With $\epsilon'_i=\operatorname{sgn}(x_i)$ and $b_i=|m|$, the signed integer is $m=-\epsilon'_i b_i$. This distinguishes the residual from its nearest integer in (38). The comparisons in [KAP-LIMB](register/topics/23.md#kap-limb) and [CS-GROW](register/topics/23.md#cs-grow) use bounds on the digits and denominators. No result here depends on asserting uniqueness under the conflicting rule.

## E13

**Properness in two directions.** T p. 156 uses N 9.1 twice. Properness over multiplier space supports a covering of a punctured multiplier disk. To continue the other repelling cycles over a parameter component $H$, use the bounded roots of $f_c^p(z)-z$ over each compact subset of $H$. They are simple throughout $H$. Continuation for divisors preserves exact period. The covering splits over the simply connected component, and Harnack applies to the resulting positive harmonic functions. This supplies the parameter-space step separately. See [N-MULT-PROPER](register/topics/26.md#n-mult-proper), [N-PARAM-PROPER](register/topics/26.md#n-param-proper) and [H8](notes/H8.md).

## Subsequent review

**22 December 2026.** E01–E13 above are preserved from [the intake record](https://github.com/elliotglazer/mlc-audit/blob/d09a04a42482067bd596852522dd6057c765a248/FINDINGS.md). The following links give the current dispositions. Source access and the mathematical status of a particular use are separate questions. The [application register](verification/APPLICATIONS.md) gives the route used at each consumer.

| Earlier issue | Action and downstream check |
| --- | --- |
| [E01](#e01) | Use the value-phase strip and pull back to zero. See [strip](verification/c/strip.md), [R4](verification/e/returns.md) and [the use in T](verification/h/h-first.md). |
| [E02](#e02) | The [continuous disks](verification/c/moving.md) cover the child copy and the parent radius. The final chapter remains uncollated. |
| [E03](#e03), [E04](#e04) | Use the [finite generator](verification/b/Generator.md), [rational closure](verification/b/KW-CLOSED.md) and [membership via closed sectors](verification/b/Membership.md). Apply the positive return at the unique critical vertex. The general mapping-schema statements are dispensable. |
| [E05](#e05) | Apply the complex coefficient convention in [L8–L9](verification/e/charts.md), [J5e](verification/i/background.md) and [the recovery argument](verification/f/recovery.md). |
| [E06](#e06)–[E08](#e08) | The [surface argument](verification/f/width.md) proves the incidence, end and single-period estimates. [A second calculation](verification/d/primitive.md) checks the factor from the regular cover through the final bound. |
| [E09](#e09) | Replace the historical measure input by [the first-renormalization argument](verification/d/d-area.md), with [a check of the published proof and of null transfer](verification/f/finite-area.md). |
| [E10](#e10) | The [limb and derivative proof](verification/g/G3.md) and [rotation calculation](verification/g/tuning.md) use the exact angle and period. [G4](verification/g/G4.md) keeps the bibliographic issue in view. |
| [E11](#e11) | [R5–R6](verification/e/returns.md) handle unbounded unrestricted periods. Use [the copy test](verification/e/copies.md) after passing to simple returns. |
| [E12](#e12) | These sign conventions concern comparisons only. [The actual record alternatives](verification/h/h-chain.md) use reduced angle denominators. See [G4](verification/g/G4.md). |
| [E13](#e13) | Use [G1–G2](verification/g/G1.md) and [the T Appendix A cross-check](verification/h/cross.md) for the two projections, including the [exact-period exceptions](verification/g/G2.md). |

## Objection records by topic

The first eight collections contain 203 numbered mathematical or source-review entries and one further revision record, RB23. Several readers tested the same objection. The counts include questions that were resolved without changing the conclusion. They are not counts of distinct errors. The ninth collection records the coordinating review. Each index specifies its version and links to the evidence.

| Record | Main subject |
| --- | --- |
| [RA01–RA23](verification/a/findings.md) | Fibers, rational lines and open neighborhoods |
| [RB01–RB23](verification/b/findings.md) | Laminations, sectors, marked uniqueness and individual straightening |
| [RC01–RC17](verification/c/findings.md) | Landing, strips, composition and motions |
| [RD01–RD34](verification/d/findings.md) | Area, quotient, algorithms, bounded disks and the primitive estimates |
| [RE01–RE18](verification/e/findings.md) | Finite levels, level order, bounded type and chart compactness |
| [RF01–RF29](verification/f/findings.md) | Primitive amplification, quantitative recovery, Julia sets and the area transfer |
| [RG01–RG15](verification/g/findings.md) | Uniform charts, exceptional periods and limbs |
| [RH01–RH45](verification/h/findings.md) | Record estimates, sibling access, root coordinates and continuous chains |
| [RI01–RI14](verification/i/findings.md) | Postcritical claims, finite certificates, scope, normalizations and assembly |
| [RI15–RI28](verification/ASSEMBLY.md#ri15) | Revisions to the integrated assessment and reading |
| [RI29–RI31](verification/ASSEMBLY.md#ri29) | A false denominator bound in a cross-check, irregular boundaries and the last covering annulus |

The [submission inventory](verification/notes.json) keeps the submitted and retained digests distinct. A hash recorded by a reviewer refers to that stage only. The historical [source tables](register/OPEN.md) still mark every earlier open comparison. An alternate proof of an application does not certify the source edition or the unrestricted scope of the original attribution. The findings are author assessments using AI-assisted readings, without independent human adjudication.

## Changes after integration

The [integrated draft](https://github.com/elliotglazer/mlc-audit/tree/c7e484ca7252860f497bfd07077c9e7d6363d47c) exposed additional errors in our statements of the hypotheses. The [review of the assembly](verification/ASSEMBLY.md) lists their locations, the corrections and the affected conclusions. In particular, the label required at each point in a proposed tuning, the positive height range in S and the exclusion of multiplier zero for the distinctness assertion in T must all be retained. The [last eight readings](verification/ASSEMBLY.md#further-proof-checks) also found a bad intermediate comparison in the earlier cross-check of T and a missing justification for converting between two widths in the bounded proof. The [exact amendments](verification/corrections.json) preserve the earlier text beside the correction.
