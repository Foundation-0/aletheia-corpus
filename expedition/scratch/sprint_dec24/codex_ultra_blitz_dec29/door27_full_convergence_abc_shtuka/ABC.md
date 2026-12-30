# Door 27 arithmetic appendix · PI #79 and #80

**The direct dependency runs from the Sernau rewrite into the Foundation-0 package.** The Dec 29 tree and the rewrite have the same rational abc proposition and two matching uses of an adelic witness. I found no Git parent or attribution establishing dependence of the Dec 29 release on our package. Two different improvements survive comparison. The arithmetic improvement changes an explicit rational multiplier. The factor \(16/7\) changes a lower bound on the cost of a swap. Their inputs and quantifiers differ.

## Evidence keys

All local paths start at `[REDACTED_SECRET:unix_home_path]/Projects/expedition` unless specified. Set `P = scratch/portal_lsernau_abc_lean` and `S = scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door`. D2, D7, D8 and D13 under S mean `door2_closed_doors`, `door7_cross_repo_convergence`, `door8_tariff_and_saturation` and `door13_sharp_abc_hall_cone`. The GitHub keys below use immutable sources.

| Key | Source |
|---|---|
| L | [lsernau/abc-lean](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16) `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, also `P/repo`. N means `src/New/`. |
| E | [1337isnot1337/alpoge-lean-deobfuscated](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/tree/689036575fdc898ee63cf78a7255d1b9e98a8534) `689036575fdc898ee63cf78a7255d1b9e98a8534`. Guide line numbers use their **PR heads**. |
| G | [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) `9924a353b78b2920c20fdf585ae0e302d6206451`. Z means `GaussianModel/AbcAndZeta/`. Resolve local files via D7 `indexes/gln_union.tsv`, paths relative to D7. |
| M, F, C | Foundation-0/math0, definition, continuum. Resolve each PR to its head and merger in [ABC_registry.tsv](ABC_registry.tsv), then to its file and line in [ABC_sources.tsv](ABC_sources.tsv). The M objects are also accessible under `publish/math0` or `../math0` at many of the cited revisions. |

**How to read the inventory.** The 103 PR records are a focused arithmetic and adjacent-work index. Each had an individual GitHub GET between 16:11:50 and 16:12:15 UTC on Dec 29. The registry time records the end of that pass. Other open-PR tables may sample a different time. In particular M #214 merged during this audit at 16:08:37 UTC, #231 at 16:10:02 and #245 at 16:11:04. The historical D7 status columns predate these events. M #301 and F #12 were both opened by `orda-aska`, M #147 and #211 by `abu-aska`. Organization membership alone gives no individual authorship.

The 2,092 source rows keep whole changesets including unrelated files in bundled studies. M/F/C use D7 `indexes/Foundation-0__*.deltas.tsv` and `pr_declarations.tsv` joined on PR, path and blob. All the selected heads agreed with the current GETs. `+blob` indicates a fresh Git object hash check of the archived text. E and L use D7 `api/*.patch.*` with matching head URLs. Their additions column enumerates **individual runs**, excluding intervening context. The other paths use current files responses or the Atlas recovery below. `+git` denotes local head content checked against the blob. A declaration index is lexical and includes unchanged text. Empty fields can mean no scan. Thirteen unrelated Ground0 JSON patches have incomplete addition ranges, marked `partial`. For #192 GitHub reports zero files. A page or CI receipt cannot substitute for a theorem.

[ABC_scratch.tsv](ABC_scratch.tsv) adds 1,682 local source, data and documentation paths with SHA-256 and lexical Lean locations across P and the named early efforts. This includes 1,221 cached Erdős pages. It omits nested Git checkouts, logs, caches, build objects and symlinks. Use the project-wide inventory for other roots. [ABC_issues.tsv](ABC_issues.tsv) records all 19 returned E issues authored by `ahrazzle`, including issue #1556 about workflow. Issue claims and proof contributions count separately.

## What happened before Dec 29

| Record | Observable evidence and scope |
|---|---|
| Early versions and context | `cartography/frontier_portals.md:5832–5834,5864–5866`, `cartography/UNLOCK_FRONTIER.md:1267`, `cartography/PI_IDEAS_LEDGER.md:594–599,616–618`, `scratch/portal_alpoge_dec14_2026/{FINDINGS.md:1–7,MAINTAINER_GUIDANCE_1337.md:1–14}` describe P665/P669. `scratch/alpoge_dedekind159` is at `64457af217de6b073dfc7b30ebb2fd63d6b74151`. `scratch/collab_pulse_iter4/source/alpoge-lean-deobfuscated` is another source directory. |
| The edition | GitHub searches for E PRs authored by `ahrazzle`, with and without the merged restriction, both returned the same **36**, with no incomplete-results flag. The 36 individual records each show one file, every one under `Guides/`, across 24 distinct paths. PRs **#156, #157, #176, #187, #194, #205, #211, #216, #219, #223, #240, #244, #250, #254, #261, #320, #330, #346, #348, #352, #356, #360, #365, #368, #373, #378, #410, #415, #462, #470, #525, #536, #549, #574, #594, #595** all merged. [#410](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/410) at `664093f06df51f906a4a3a6c751bf0f02c68edf0`, `Guides/AbcInequalityFields.md:100–147`, follows the binary-form change of variables, scaling and six-unit product. #157 `Guides/ArtinHolomorphy.md:161–334` and #365 `Guides/VojtaConjecture.md:54–95` trace separate arguments. The edition's renaming machinery lives in E `scripts/edition.py:60,197,280` and `scripts/verify_entry.py:52,59,123,147`. These PRs justify credit for mathematical reading guides. They do not establish authorship of the renamer or a new proof of the cited theorems. |
| Opened before the Sernau rewrite | M #91 `dec12_engines/abc/{abc_scan.c,explicit.py,jets.py}`, #92 `certs/number-theory/diophantine/{docs/abc.md,diophantine/abc.py,c/abc.c}` supply finite certificate tools. M #97 `statements_only/AbcInequalityRationals.lean:40–49` deliberately leaves a proof hole. #98 `studies/alpoge-oai-tower-fidelity-bridge/README.md:3–9` compares constants. M #147 `studies/rational-abc-commentary/COMMENTARY.md:7–13` and `scratch/portal_math0_pr147_rational_abc/` concern the earlier 828-module rational library. M #151 `studies/rational-abc-cutoff-constant/README.md:3–13` pins E at `047631f8f9d7279aa479579e60ac30e918137ed5`. #154 `studies/rational_abc_operator_peel/README.md:5–15,101` improves the cutoff profile. Ground0 #57 `theorems/rational-abc-cutoff-profile-smith-factors/README.md:4–11` follows the Smith factors. |
| Dec 18 Sernau work | L `README.md:3–11` credits the original release to Alpöge et al. with Claude and the simplification to Luke Sernau with Claude. `cartography/frontier_portals.md:6497,7093–7100`, PI ledger `1084–1146,1185–1189,5379`, P `LOCAL_LEAN_VERIFY_RECEIPT.md:1–15`, `REPORT_FULL_EXCAVATION.md:10–27`, `astra_unlocks/Astra/Rational.lean:35–41`, and `scratch/math0_maintained_abc/PR_RECEIPT_CANONICAL_ABC.md:3–9` retain the earlier audit and implementations. L [#1](https://github.com/lsernau/abc-lean/pull/1) changed 13 files at `d8e7713d153babf820a48c67cbfa913f7136ce13`. It closed **unmerged** Dec 19 at 19:37:03 UTC. |
| Outreach omitted from a four-PR reconstruction | `cartography/UPSTREAM_PR_QUEUE.md:531–538` and P `astra_unlocks/FINAL_WAVE_CI.md:1–5` recover the full six. Google DeepMind Formal Conjectures [#10793](https://github.com/google-deepmind/formal-conjectures/pull/10793) merged, #10794 and #10795 remained open. See `FormalConjectures/ErdosProblems/936.lean:64–105`, `Wikipedia/FermatCatalanConjecture.lean:69` and `Wikipedia/BealConjecture.lean:51` under the same root. Facebook Research Atlas #59229, #59231 and #59233 remained open. See `library/MathlibExt/NumberTheory/{ErdosPowerfulFromAbc.lean:90–142,ErdosPowerfulBlocksFromAbc.lean:332–406,FermatCatalanBealFromAbc.lean:121,158}`. The relevant downstream statements retain an abc premise. At #10793 the three variants link a separate proof artifact and the Lean declarations themselves contain `sorry` at lines 76, 90 and 104. In #10794 and #10795 the submitted conditional variants contain proof bodies, separate from the original conjecture statements. |
| Subsequent tracks | PI ledger `1228–1237,1250–1253,1262–1268,1282–1293,1623–1634,1872` and `scratch/{lpi170_post_abc_frontier/S1_SUMMARY.md,lpi178_pingpong/pp_fork_join_abc_witt_wall/STAGE_S1_JOIN_ASTRA_LEAN.md:53–101,lpi282_alpoge_inverse_map/LPI282_PUBLIC_SYNTHESIS.md:3–14,lpi304_fast_witt_rank/DEF_ROOT_WAVE22_PR16_RECEIPT.md:1–10,math0_pr301/SUMMARY_PR301_58F8CC3.md}` cover later proofs, attempted refinements and reviews. See `ABC_scratch.tsv` for their respective programs and inputs. |

**Fork and branch recovery.** [ABC_forks.tsv](ABC_forks.tsv) records every branch returned at 16:20 UTC for the two `ahrazzle` forks. Their 37 non-main tips match the 36 E guide heads and the single L submission. The L fork's main equals L. The E fork's main at `382857a580c711970defaf0227f4519a8b00939d` differs from the edition's current main. D7 `indexes/branches.tsv` also records an M branch without a PR at its head, `feat/erdos-936-formal-conjectures-abc` at `485f78d707f79ef441d615a58d84e31c1727c9d7`. The local Git object in `publish/math0` preserves `studies/abc-erdos-closures/lean/Erdos936FromAbc.lean:48,119–123`. Its `neighbor_bound` and two power-of-two variants still take `h_abc`.

**Atlas exception.** [#59231](https://github.com/facebookresearch/atlas-lean/pull/59231) reports zero changed files and the files endpoint timed out. The compare request also failed. Local `../atlas-wt-59231` matches head `9c788a52fd7412759cfaff009ebee6473899b43f`. Its last four commits start after `696b1189bef69016b9ea711fa068979f635f58c8`. The exact local delta has nine paths, marked `local-four-commit-delta`. The remote base `3ac9fa9606e236cacdaea3768006b8da15ecbd3e` is absent in this shallow checkout. The subsequent [commit-level check](atlas_commits.tsv) verified all four parent links on GitHub, 15 file events and all nine final blobs against that checkout. The PR-level GraphQL files field was null. A [historical tree comparison](atlas_trees.tsv) provides a second check. Walking the history from the observed remote base up to 2026-12-20 17:57:35 UTC returns `7a78243baf222b8e483399e0b87ea310e57d3d16` first. Its tree and the tree of `696b1189bef69016b9ea711fa068979f635f58c8` are both `2aed4f208811cba2df3495b86c996979af23c8aa`, despite different parents. Thus the head differs by precisely those nine paths from a tree in the base history. This does not establish GitHub's chosen merge base.

## Stage A removes the labels. Stage B preserves the maps

### A · A common proposition and an interface used twice

Fix positive coprime \(a,b\), \(c=a+b\) and \(R=\prod_{p\mid abc}p\). The proposition asks for each \(\epsilon>0\) for a single \(K\) valid on **every** triple with \(c\le K R^{1+\epsilon}\). L `src/Theorems/Abc.lean:18–26` and G `AbcConjecture/Foundations/Statement/AbcConjecture.lean:11–13` differ by binder visibility and the order of two implications. The forward map swaps those arguments and keeps \(K\), as does the inverse. G `AbcConjecture/NumberFields/Foundations/Statement.lean:10–17` uses the identical radical by `Nat.radical_eq_prod_primeFactors`. Positivity of \(K\) follows at \(1+1=2\). D7 `checks/OldProof.lean:15–28` implements both maps and applies L. D7 `checks/Bridge.lean:28–34` separately invokes the sharper proof.

Atlas `AbcConjecture.lean:67–83,144,180,230` adds the signed and finite-exception equivalences. For signs, sort the three absolute values. The smaller two sum to the largest and are coprime. With a zero the other two equal one, so enlarge \(K\) to at least one. Restriction to positive integers gives the inverse implication. For the finite version use the bound at \(\epsilon/2\) on an exception at \(\epsilon\). Then \(R^{\epsilon/2}<K\), bounding \(R\), hence \(c\), hence both summands. Conversely enlarge one to the maximum exceptional height. This proves equivalence at the quantified level. It does not supply a computable choice of the finite set.

A second match is exact **as a dependency diagram**. In both trees the node `AdelicModel.nonempty K` is eliminated into two callers. The map on the three nodes and two labelled arrows is the following bijection, with inverse read right-to-left.

| Operation | N | Z |
|---|---|---|
| Produce an inhabitant | `Model/Adelic/Main.lean:83` | `Model/Adelic/Main.lean:27` |
| Map the inhabitant by `FiltrationCone.mk` | `Zeta/CastelnuovoSeveri.lean:122` | `Zeta/CastelnuovoSeveri.lean:83` |
| Choose a witness to construct digit height scales | `WittVanishing/DigitHeight/Scales.lean:82` | `WittVanishing/DigitHeight/OrdersOfMagnitude.lean:49` |

The diagram forgets the types' internal data. N `Model/Adelic/Defs.lean:52–93` and Z `Model/Adelic/Defs.lean:12–24` require a translator between the height presentation and `SubspaceHeight`. Forgetting a height cannot recover it from the dependency graph. G `Motives/AbelianVarieties/Shtukas/Statement/RepresentationHasShtuka.lean:30–47` additionally requires primewise Frobenius vector and bidirectional transport bounds. A mere map out of a nonempty type does not specify even one Frobenius operator.

G's default history returned exactly two commits, root `2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474` and the pinned child. D7 `indexes/tree_stats.tsv:2–5` and `parallel_paths.tsv:1–171` report zero identical L Lean files in G, 170 relative N/Z path pairs and one identical E Lean file in G. The latter is `Edition/Statements/SerreUniformityQuestion.lean` versus `AbcConjecture/SerreUniformity/Statement/SerreUniformityQuestion.lean`, blob `7aff76583ac18cd5d6b942aeec13983eee96cd6f`. A statement file can be identical while proof provenance remains undetermined. The dated M work precedes G's visible commits. This chronology cannot establish that the G authors used it or that their mathematics was first conceived on release day.

### B · Improvements with the same hypotheses

Express the bound at \(m=n+1\) as \(c\le \exp(2^{2^E}) R^{1+1/m}\). Each numerical comparison must retain its index and its meaning.

| Source | Exact operator and scope |
|---|---|
| L `src/Theorems/Abc.lean:31–34`, M [#190](https://github.com/Foundation-0/math0/pull/190) `studies/abc-erdos-closures/lean/Astra/Rational.lean:35–41`, [#199](https://github.com/Foundation-0/math0/pull/199) `studies/abc-improved/lean/AbcImproved/{Rational.lean:35–41,Comparison.lean:16–24}` | \(E=12n+89\) becomes \(B=\lfloor23n/2\rfloor+84\). Subtraction gives \(5+\lceil n/2\rceil>0\). The merger `e9e3b1fa9aa70091d77058950a9a2271e1ce035a`, `studies/abc-improved/README.md:3–30`, describes the copied and adapted proof modules, the retained upstream dependency, and the parts left in #190 and #196. |
| L `src/Theorems/PerfectPowers.lean:58–80`, M #196 `studies/effective-abc-bounds/lean/HallPillai.lean:150–166`, M #199 `studies/abc-improved/lean/Effective/HallPillai.lean:1–26,150–175,198` | L already states weak Hall. #199's `effective_hall_explicit` uses the **upstream** \(D=2^{2^{12n+89}}\) in \(d\ge e^{-D/r}X^{1/r-5/6}\), \(r=1+1/(n+1)\). Its `primitive_root` calls `Theorems.abc_explicit`. The sharper module and this consumer coexist without an import edge between them. |
| M #191 `studies/abc-curvature-rigidity/lean/{AbcSharp70.lean:2805,UniversalCurvatureRigidity.lean:214–217}`, #203 `studies/hilbert-book-signed-inertia/lean/Book.lean:66` | The quadratic bound, the conditional height-rigidity theorem and a nonflat model are separate declarations. The height conclusion retains the full-norm premise. #192 and #317 are presentation changes. |
| M #201 `studies/post-abc-internal-engine/{RationalAbcStep16.lean:130,RationalAbcStep32.lean:132,158}` | Two new families of rational multipliers. The second bound holds from zero. Its uniform strict comparison with the first has a later threshold. |
| M #214 `studies/gibbs-sub-8-4-rational-abc/lean/{GibbsBreakthroughAbc.lean:1287,1406,1417,ParametricRationalAbc.lean:137}` | Parameterized Gibbs bounds and a slope theorem with arbitrary positive slack. Merge `98ce6e826470e5362eb67ff86f6b15e70be05d10`. |
| M #268 `studies/sub-7-5-rational-abc-and-threshold-decoupling/lean/{Sub74ProjectiveAbc.lean:1659,1807,2024–2033,2178–2231,BelyiSyzygyAbcFusion.lean:568,658}` | `projective_abc_of_Bexp`, a slope \(11799/1600\) with logarithmic term, additional point bounds and separate Hall applications. |
| M #288 `studies/witt-jet-rank-wall-sub7-abc/{README.md:3–10,WittWall/Budget.lean:117,WittWall/Threshold.lean:255}` | The alternative cost slope \(11733/1600<22/3<11799/1600\) is a **budget certificate**. A proof fitting its new varying second-coordinate count into a real radical inequality is missing from those formal endpoints. |
| M #301 `studies/abc-improved/lean/AbcImproved/{Tuned.lean:439–454,PlainCount.lean:564–577}`, F #12 `archive/abc-improved-2026-12-21/lean/PlainCount.lean:564–577` | The two `PlainCount` blobs are identical, `cd295c1ed10e2ceeae8eca8d0fa5d277d793e4c6`. `Abc.PlainCount.abc_quadratic` gives \(E=59\) **only at \(n=0\)**. M #154's \(12j+59\) is instead a cutoff on log height. Its exponent \(j/(j-1)\) requires \(j=n+2\). Neither 59 can be inserted at the first Hall index. |
| M #202, #210, #211, #224, #241, #253, #270, #275, #279, #281, F #13/#18/#49, C #53/#58/#66/#80/#94 | Adjacent many-term, expansion, post-abc, curvature, pole, and reading projects are indexed with their full deltas. See e.g. M #241 `studies/sharp-expansion-subspace-descent/vendored/generic-many-term-abc-and-expansion/GenericManyTermAbc.lean:45–54` for an extra genericity premise and C #94 `studies/after-the-proofs-derivative-and-non-tree-distance/README.md:52–74` for the reading comparison. No stronger unconditional two-term exponent is inferred from these references. |

The ten common files in `studies/abc-improved/lean/AbcImproved/` have the same blobs at M #199's merger and #301's head. The local Git diff adds `PlainCount.lean`, `StableLevel.lean` and `Tuned.lean`. D7 `checks/inputs.tsv:1–13` records the hashes. D7 `checks/import_failure.log:1` identifies `WittVanishing.HasSmallInterpolants` as the duplicate declaration on a joint stock and sharp import. D13 `integration/prepare.py:14–22` adapts the projective endpoint to #199's `Range.lean:111–117` and isolates its imports. D13 `SharpEffectiveABCHall.lean:12–35,80–93,232–250,409,447–479,775–785` gives the optimizer. Fix \(t=n+2,\ \ell\ge6,\ D=3200\ell+6900,\ M=2^\ell,\ q=D-11799t>0\). For fixed depth the smallest legal width and base exponent are
\[
 r=\max(2,\lceil 8Dt/q\rceil),\quad
 A=\lceil(20(r+M)+1)r/D\rceil,\quad
 b=\lceil\log_2(2(M+1)A(2D+11799)+2)\rceil.
\]
The cost \(C=211815584\cdot25(15r+18)(M+1)(1+(M+2)b)\) is increasing in these inputs. Minimize \(\lceil\log_2 C\rceil\) over feasible depths. Once the current depth reaches the best exponent, \(C>2^\ell\) excludes all future improvements. At zero also take the quadratic 59. This gives \(E_*(0,4,5)=(59,95,103)\) in tuple notation. At 4 the older L, M #199, M #268 displayed formula, optimized stock and optimized sharp costs give exponents \(137,130,109,102,95\), respectively. Scope is the named families and feasibility inequalities. It excludes a global minimum over all possible proofs.

The integer multiplier \(K_*=2^{185\cdot2^{2^{E_*}-7}}\) suffices because \(e^{128}<2^{185}\). The verifier bounds \(e\) by the degree-12 sum and a tail bounded by \(14/(13\cdot13!)\). For \(z=2^{15}(n+2)\) and \(T_0(z)=z,\ T_{i+1}=2^{T_i}\), the source estimates \(n+27\le E_*<B<z\) imply \(z\le 2^{E_*}\) and
\[
 T_2(z)<K_*<T_3(z)<T_{10}(z).
\]
Indeed \(2^{2^{E_*}}<\log_2 K_*<2^{2^{E_*}+1}\), and \(2^{E_*}+1\le 2^z\). D13 `SharpEffectiveABCHall.lean:545–567`, `integration/{SharpApplication.lean:14–74,88–110,Computability.lean:63–73,RECEIPT.txt:1–25}` supply the earlier source and historical receipt. This improves G's **displayed rational** `AbcQTower`, `AbcConjecture/NumberFields/Statement/Explicit.lean:8–14`. G already has `natAt_K0`, `abcQTower`, `abcQEff` and degree-uniform targets in `AbcConjecture/NumberFields/Effective/Main.lean:25–39`. No ordering of the internal `K0` or improvement of `UniformTower` follows.

## A · Recovering the exact arithmetic information lost by Hall specialization

This section derives an additional equivalence for the audit. The prior sources are D2 `Standalone.lean:9–75` (`fromRealBound`, `hallGap`), D7 `checks/Hall.lean:5–13`, D13 `SharpEffectiveABCHall.lean:582–589,600–685` (`scaled_gap`, `hall_step`, `hall_of_natAt`, `hall_both`), `integration/SharpApplication.lean:111–126` and `integration/RealHall.lean:8–51`. The last file extends a threshold result to integral \(y\). The equivalence below works with strictly positive natural \(x,y\) and a nonzero gap. It is a paper derivation with exact checks, with no claim of priority or prior Lean certification.

Fix \(k\ge0\) integral, \(m=k+5\), \(K>0\), and write
\[
 X=\max(x^3,y^2),\quad A=\min(x^3,y^2),\quad d=X-A>0,\quad g=\gcd(X,A).
\]
Define \((a,b,c)=(A/g,d/g,X/g)\), \(R=\mathrm{rad}(abc)\), and keep both factors
\[
 U=\frac{xy(d/g)}{R},\qquad V=\frac{X^5}{(xy)^6}.
\]
The triple is primitive by the gcd algorithm. Each prime of \(R\) divides \(x\), \(y\) or \(d/g\), so \(R\mid \operatorname{lcm}(x,y)(d/g)\). Hence \(h=\gcd(x,y)\mid U\), and \(U\) is integral. Also \((xy)^6=(x^3)^2(y^2)^3<X^5\), so \(V>1\). Exact cancellation gives
\[
 \boxed{\quad
 \frac{X^k g^6}{d^{6(m+1)}}\ U^{6(m+1)} V^{m+1}
 =\left(\frac{c^m}{R^{m+1}}\right)^6 .\quad} \tag{A}
\]
The exponent of \(X\) on the left after substitution is \(k+5(m+1)=6m\). Thus abc at \(1+1/m\) with multiplier \(K\) is **equivalent** to bounding the left side of (A) by \(K^{6m}\) for all such \(x,y\).

For the converse every positive primitive \(a+b=c\) has *both* sections. Take \(x=ac\), and \(y=a^2c\) for the cube-larger case, \(y=ac^2\) for the square-larger case. Dividing by \(a^3c^2\) or \(a^2c^3\), respectively, recovers the desired triple. Each oriented fiber consists exactly of common weighted rescalings \((x_0\lambda^2,y_0\lambda^3)\) with positive rational \(\lambda\) giving integer coordinates. Indeed \(u=x/x_0,v=y/y_0\) obey \(u^3=v^2\), hence \(\lambda=v/u\) works. For each fixed orientation the quotient by weighted rescaling is therefore in bijection with primitive triples.

Replacing \(U\) by \(h\) and \(V\) by one refines the D13 conclusion at the same input \(n=m-1=k+4\).
\[
 X^k g^6 h^{6(m+1)}\le K^{6m} d^{6(m+1)}.
\]
At \((x,y)=(3,3)\) the support factor is exactly \(U=h=3\). At \((18,27)\), \(U=243\) and \(h=9\). Dropping \(h\) gives D13. At \(k=0\) its gap estimate is vacuous once \(K\ge1\) because \(g\mid d\). The first positive power of \(X\) uses \(n=5\).

**Sharp test of the converse at a fixed input.** Let \(k=0,K=1\). The primitive test \(8+1=9\) fails since \(9^5>6^6\). At \((2,3)\) the left side without \(V\) is one. At the rescaled \((8,24)\) the left side without \(U\) is at most one. Each omission can therefore accept a failing test on the same triple. This is a pointwise obstruction. It does not rule out using a whole family of estimates and a separate reconstruction theorem.

## C · Why \(63/2\) cannot be spent on the Hall exponent

G `GaussianModel/Foundations/CostComplexityMeasures/SupportingFunctionalsPrice/Main.lean:68–115` constructs an **existential lower price** from `Seed.Claim`, first choosing a common margin \(\gamma>0\), then for each desired scale bound a grid with \(\rho=6/(\gamma n)\). The displayed coefficient is \(\gamma^3\log 2/72\). For a grid write \(D_{ij}\) for the cost across rows, \(A,B\) for the row metrics, and
\[
 M_{ij}=D_{i,j+1}+D_{i+1,j}-D_{ij}-D_{i+1,j+1},\qquad
 H_{ij}=\min(D_{ij},D_{i+1,j+1}).
\]
D8 `SharpTariffAndSaturation.lean:69–94,121–142,426–460` imposes the triangle bounds, step caps \(1/n\), crossing sum at least \(1+\gamma\), vertical sum at most one, and \(A_{0i}+A_{in}+B_{0j}+B_{jn}\le1\). The local comparison gives \(M\le tH\) with \(t=x/\log 2\). Telescoping gives \(\sum M\ge\gamma\), forcing \(t>0\). Write \(T=n^2t\). D8 `Rows.edge_sum` at 367 and `Rows.uniform` at 426, with the real derivation at `DOOR8_TARIFF_AND_SATURATION_REPORT.md:59–81`, give
\[
 \gamma\le \frac T4(2-2\gamma+T+2(3/4+3T/8))
 \iff (1+T/2)(\gamma-7T/8)\le0 .
\]
Hence \(T\ge8\gamma/7\), i.e. \(x\ge \gamma^3(\log 2)\rho^2/(63/2)\). The gain relative to 72 is \(16/7\). At \(n=2,\gamma=1\), D8 `Two.mass_dual`, `Two.optimum` at 473–493 and 572–577 give \(\sum H\le5/2\), forcing \(t\ge2/5\). The grid
\[
 A_{ij}=B_{ij}=|i-j|/4,\quad
 D=\frac1{20}\begin{pmatrix}10&15&20\\15&16&15\\20&15&10\end{pmatrix}
\]
attains every cell bound with equality.

**A finite sharpness construction.** The following argument gives a separate check of the uniform constant without evaluating an integral operator. Take \(4\mid n\), \(\gamma=1/n\), \(b_i=\min(i/n,1-i/n,1/4)\), \(B^0_{ij}=1/2+b_i+b_j\). On cells put \(w_{ij}=\min(B^0_{ij},B^0_{i+1,j+1})\), \(Z=\sum w_{ij}\). These weights lie in \([1/2,1]\) and are invariant under exchange and simultaneous reversal. As \(\sum_{i<n} b_i=3n/16\) by summing two ramps and a plateau, \(7/8-2/n\le Z/n^2\le7/8\).

Set \(P_{ij}=\gamma\sum_{u<i,v<j}w_{uv}/Z\), \(S_i=P_{in}\), \(f_i=(1-\gamma)b_i+S_i/2\),
\[
 D_{ij}=1/2+f_i+f_j-P_{ij}.
\]
Use \(A_{ij}=B_{ij}=\max_k|D_{ik}-D_{jk}|\). The term \(S_i+S_j-2P_{ij}\) is mass of the two disjoint off-diagonal rectangles, between zero and \(\gamma\). Thus \(1/2\le D\le1\), so the supremum distances are at most \(1/2\) and all mixed triangles hold. Since \(\Delta S\le2\gamma/n\) and \(0\le\Delta_iP\le\Delta S\), the step cap follows from \((1-\gamma)/n+\Delta S/2\le1/n\). The first-endpoint distances equal \(f_i\) because \(D_{ik}-D_{0k}=f_i-P_{ik}\) ranges between \(f_i-S_i\) and \(f_i\). Reversal gives last-endpoint distances \(f_{n-i}\), and \(f_i+f_{n-i}\le1/2\). Both corner budgets hold at equality.

The mixed differences are exactly \(M_{ij}=\gamma w_{ij}/Z\) and \(H_{ij}\ge(1-\gamma) w_{ij}\). For \(t=\max M_{ij}/H_{ij}\),
\[
 8/7\le n^2t/\gamma\le n^2/((1-\gamma) Z)\longrightarrow 8/7.
\]
This proves sharpness in the projected metric problem over varying margins. The construction supplies no extension of these metrics to supporting functionals on all arrays.

**Failed substitution.** D13 `SharpEffectiveABCHall.lean:712–720` gives `tariff_obstruction`. At the first Hall index \(n=4\), \((\ell,r,b)=(21,1076,59)\) costs
\[
 C=22202300493830942919350164800>2^{94},\qquad 7C/16\le 2^{93}.
\]
Merely multiplying by \(7/16\) violates the required height condition. The sharp optimizer still needs 95 after varying the parameters. At the first positive power, \(n=5\), the same proposed discount would put the optimized cost below \(2^{102}\) since \(7/16<1/2\), yet the optimal exponent is 103. G `AbcConjecture/NumberFields/Plan/Final.lean:10–12` constructs its multiplier by `calcF, AOf, KOf`. Z `WittVanishing/VanishingRange.lean:73–80` imposes a degree and interpolant bound. Neither formula takes a row-swap price as a substitution parameter.

M #431 `studies/witt-carry-vs-border-rank/README.md:3–12` and #435 `studies/witt-carry-dual-quadratic-sieve/README.md:3–12` test a different question about cancellation of finite-field rank-one sums and lifting mod \(p^2\). Passing from the integers modulo \(p^2\) to the dual numbers over the prime field changes the characteristic. A unital ring isomorphism would preserve the additive order of one, so the two lifts cannot be identified by such a map. Neither this fact nor a rank certificate in a field supplies a map from the row data into G's `low` and `short` predicates. Compare the tensor appendix for the precise bilinear-rank scope.

**Verification boundary.** `check_abc()` in the accompanying verifier recomputes the finite arithmetic and counterexamples, both weighted sections, the exact factorization (A), and the grids. General arguments above use symbolic cancellation, monotonicity, or explicitly cited earlier theorems. No new Lean invocation, verification of the full external release, or certification of the analytic abc input occurred here.
