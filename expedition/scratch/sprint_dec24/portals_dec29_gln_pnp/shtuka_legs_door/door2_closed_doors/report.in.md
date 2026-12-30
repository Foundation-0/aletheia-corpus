# Door 2 · What the comparator actually asks for

**Decision.** Use the 29 `Results` statements as a conditional specification. The headline count of 516 counts source holes. The MIT input lists **3,858** distinct obligations. **Neither ABC nor Zilber–Pink is a named MIT result.** A separate source actually states **effective** rational ABC with a computable bound and a height-ten tower majorant. Its proof lies outside this audit’s verification claim. The most actionable immediate result is an independently checked reduction from a single ABC exponent to a two-sided coprime Hall inequality, with the full constant carried through.

## Evidence and scope

**C** means the [exact local Lean challenge](Challenge.lean), identical by SHA-256 to the [MIT challenge](https://math.mit.edu/~drew/gln/challenge/Challenge.lean). C numbers below are inclusive, one-based lines, counted by newline. [CLAUSES.md](CLAUSES.md) supplies verbatim blocks for **each of the 29** with first-level definitions. [DEFINITIONS.md](DEFINITIONS.md) is the shared transitive source index. For any short citation such as C24158–62, the matching Lean declaration and line interval are part of the evidence, including when only one line is quoted here. [Standalone.lean](Standalone.lean) has a separate line numbering. The `:= sorry` bodies are specification placeholders.

**S** paths start at [evidence/src](evidence/src), with [blob IDs](evidence/blobs.txt) for targeted sources from [constantterm/gln at 9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). **J** cites the local [Jihao Liu v2 text](../../../portals_dec29_dissection_jihaoliu/raw/2612.0205_fulltext.txt) using `nl -ba` line numbers including page breaks. Mathematical comparisons and open research proposals are distinguished from what Lean states. I did not download the full library or the solution export.

I used the [Round 1A report](../../OPUS56_GLN_SEMANTIC_AUDIT_REPORT.md) §8 and [Round 1B report](../../NEON_ROUND1B_GLN_WHYPEEL_REPORT.md) as leads. The counts, lines and closure checks below come from the raw files. For example `galois_to_automorphic` is C37661–62 and `shtukas_definition` is C37755. Round 1B’s nearby line references do not reliably identify those declarations. No previous semantic verdict was used to certify the proofs.

### 1 · Trust boundary and delta

@@score@@

Both local inputs also match the [pinned Git tree](evidence/root-tree.json) by blob ID, `5fce885445240d6c0f0cdb621c71ea8cbc56a400` and `e47fed318d4e0ae1b313a81cbad087de5677dd7e` respectively.

The MIT table counts challenge export among eight checks. `con-leche --compare` compares and checks both exports. Individual kernels recheck the solution export. Comparator also checks statement dependencies and the permitted axioms. The distinctions matter even when exit codes agree. [MIT record](https://math.mit.edu/~drew/gln/) lines 58–82 of the [snapshot](evidence/mit.html). The two older 4.36.0 declines on a reflexive member are outside this table. The 4.37.0-rc2 con-ron capacity message was `declined: arena: expr constructor at capacity`. A prefix success at 1,598,150 of 2,314,919 declarations gives no result for the full comparison.

@@github@@

[MIT’s patch](https://math.mit.edu/~drew/gln/record/build-gln3/final/patch/patch.diff) was retrieved separately. These are the five actual removed commands in [the diff](evidence/patch.diff).

@@patch@@

The first is documentation. Four are diagnostic guards around axiom printing. Removing them changes what the source build checks. None of those commands provides a mathematical declaration. MIT explains the missing doc comments and documents 942 simproc panic messages in four GaussianModel modules, with abort disabled for the build and enabled at export. That is an elaboration/reproducibility concern. A kernel checks the produced terms. Scope, statement equality, dependency identity and axiom control remain distinct questions. I did not independently replay those panics. C14–18 is another trust seam, resetting caches and optionally the main module name. C7186 sets a special module and C7250 restores `Challenge`.

### 2 · Census and reproduction

[Classifier](classify_516_targets.py) · [516 source declarations](targets_516_catalog.json) · [all 3,858 names](comparator_3858.json) · [screening observations](audit_516.json) · [three-run receipt](evidence/r4-normal.txt)

@@layers@@

- 29 results + 487 other explicit holes + 3,337 names ending in `._proof_N` + **5** other names = 3,858. No duplicate comparator names. C2910 and C9432 are supplied instances. C30223–24 derives the three completion instances. The five exact names and their Lean ranges are in the receipt. The source parser handles priority annotations (C9527, 9529, 25345, 32260) and proofs that introduce instances via `have` (C1737, 15194, 16494). The first `:=` on a line need not start its proof.
- Every record stores the exact declaration, lexical signature, fully qualified name, namespace, block, module, comparator position and one of the eight requested layers. The Lean type includes generalized section variables that are invisible in a line-only signature. `Results.All` is the specified solution entry module. The original defining file of an arbitrary auxiliary in the solution cannot be inferred from `new_file`. All 516 occur under the challenge module name `Challenge`.
- Layers are **editorial dependency families**, assigned by the ordered namespace rules in the classifier. Examples include flags, scores and crossings under Combinatorics, integer/constant/profile tools under Theta, schemes and anabelian geometry under Curves, automorphic and local transfer tools under Hecke, legs and boxes under Shtuka, remaining Gaussian infrastructure under World, and background arithmetic and period rings under Foundations. The graph records actual **specification** dependencies separately. No proof-layer inference from file order.

@@graph@@

**Trap rules.** A tests witnesses and consistency of hypotheses. An existence conjunct is an internal obligation. It still needs a witness. B checks where the desired property enters a definition, distinguishing a required input from a promised output. C tests zero rank, empty ranges, exceptional places, unanchored choices and missing converse or uniqueness. D compares the quantifiers and objects with the conventional statement. The 516-row scan records syntactic alerts and transitive local support for follow-up. It cannot certify semantic equivalence or consistency by automation. The tables below give the human checks. A guard left open is not a counterexample.

## 3 · Separate source claims, outside the MIT headline list

**Additional local verification.** [offlist.sh](offlist.sh) elaborated 13 targeted statement modules **unchanged** with the same Lean and Mathlib. [OffList.lean](OffList.lean) imports these and the standalone file, and records 354 local constants with their types and dependency edges, plus pretty-printed definition bodies in [the separate inventory](evidence/offlist.ndjson). The [24 individual closures](offlist_closures.json) recursively follow these definitions to the imported boundary. This is distinct from checking the solution assemblies or treating any of these propositions as a comparator theorem. [Execution and axiom receipt](evidence/offlist.log).

### 3.1 ABC has both existential and explicitly effective forms

S [AbcConjecture/Foundations/Statement/AbcConjecture.lean](evidence/src/AbcConjecture/Foundations/Statement/AbcConjecture.lean) 11–13

@@src:AbcConjecture/Foundations/Statement/AbcConjecture.lean:11-13@@

Mathlib v4.34.1 [Radical/Basic](evidence/Radical.lean) 144–45 and [NatInt](evidence/NatInt.lean) 49–50 identify the natural radical exactly.

@@src:../NatInt.lean:49-50@@

S [NumberFields/Foundations/Statement](evidence/src/AbcConjecture/NumberFields/Foundations/Statement.lean) 10–17, 21–37 uses the same product, permutes the last two premises and also specifies computability. S [Statement/Explicit](evidence/src/AbcConjecture/NumberFields/Statement/Explicit.lean) 8–14 and [Effective/Main](evidence/src/AbcConjecture/NumberFields/Effective/Main.lean) 25–39 go much further.

@@src:AbcConjecture/NumberFields/Foundations/Statement.lean:10-17@@
@@src:AbcConjecture/NumberFields/Statement/Explicit.lean:8-14@@
@@src:AbcConjecture/NumberFields/Effective/Main.lean:25-39@@

**A.** The triple (1,1,2) qualifies, forcing any valid real K positive. All positive coprime a,b qualify with c fixed by addition. Coprimality with c follows by subtraction. **B.** The first definition uses only Mathlib, no model or prior ABC. `AbcQEff` quantifies a single computable function for all n. `UniformOne` alone would be inadequate, because it selects just one ε without a positivity test (Foundations/Statement 37). **C.** The convention `radical 0 = 1` never applies. For arbitrary ε>0 choose m≥1 with 1/m≤ε, put n=m−1 and use monotonicity for radical ≥1. This yields K bounded by \(T_{10}(2^{15}(m+1))\), \(T_0(x)=x,\ T_{j+1}(x)=2^{T_j(x)}\), assuming the separate theorem. **D.** This is [ordinary positive-integer ABC](https://mathworld.wolfram.com/abcConjecture.html) plus a formal effectiveness claim. A tower expression is explicit but unsuitable for numerical enumeration.

**The definition comparison is itself proved.** The following Lean check uses the actual two imported statements, including the switch in premise order.

@@off:17-26@@

The named path is S [Plan/Final](evidence/src/AbcConjecture/NumberFields/Plan/Final.lean) 10–14 (B0, A0, K0), [Effective/Bounds/StatementRational](evidence/src/AbcConjecture/NumberFields/Effective/Bounds/StatementRational.lean) 23–24 (conversion by \(3^A\)), [TowerBound](evidence/src/AbcConjecture/NumberFields/Effective/TowerBound.lean) 151–163, then `natAt_K0 → abcQTower`. Contrast the scope of `uniform_of` in [Foundations/UniformReduction](evidence/src/AbcConjecture/NumberFields/Foundations/UniformReduction.lean) 97–107, which selects certificates and constants existentially. No identified theorem here depends *by its statement* on extracting an effective witness from the Gaussian ultraproduct. No verdict about the validity of the off-list proof follows from MIT’s scoreboard.

### 3.2 Which Zilber–Pink?

The [Habegger–Pila formulation, §2](https://ora.ox.ac.uk/objects/uuid%3Acaf6b366-e63a-492d-a0bb-901e8ab8fa1b/files/md80e5d2b8098134f96fec5a86eb7295e#page=6) uses special subvarieties of a mixed Shimura or semi-abelian ambient variety. In a special ambient S the excess inequality is \(\dim W>\dim V+\dim T-\dim S\) for a component of \(V\cap T\). A finite list of maximal atypical components covers every atypical component. Optimality uses strict increase of defect under proper enlargement inside V.

S [Shimura/Statement.lean](evidence/src/ZilberPink/Shimura/Statement.lean) 70–98

@@src:ZilberPink/Shimura/Statement.lean:74-98@@

**A.** Quantification is over an integral Lie lattice (7–10), a point satisfying a cubic adjoint identity and Killing-form positivity (14–21) and a finite-index domain-preserving integral automorphism subgroup (34–41). The zero-dimensional empty-matrix case gives a sanity check, no positive-dimensional classification. **B.** `Sound` is demanded as output. It includes orbit subvarieties, special subvarieties, the longest-chain dimension and least special closure. It is substantial. **C.** `AtypFinite` requires atypical members and containment of every atypical W. One cannot use S itself arbitrarily. `Optimal` compares *every* larger W′. The ℕ sup/inf defaults are a concern without the chain and closure obligations. **D.** The numerical inequality and optimality direction match. The ambient objects are custom. `dom` is a connected component, frames come from an i-eigenspace, forms satisfy analytic, determinant, invariance and boundedness tests, closed sets are common zeros, irreducibility is a binary-cover test and dimension is chain length (25–65). `Special` uses Γ-saturation of rational Lie-subalgebra domains (67–72). Equivalence of those closed/special sets with algebraic Shimura subvarieties is a separate comparison problem. There is no general mixed-ambient quantifier here.

| S variant and lines | A and B | C and D |
|---|---|---|
| [AbelianType/Statements/ZilberPink](evidence/src/ZilberPink/AbelianType/Statements/ZilberPink.lean) 12–28 | Requires an independent rational symplectic Lie representation and commuting central correction realizing the complex structure. `Sound` is output. | Same finiteness conclusion with a cover restriction. Cannot silently drop the cover. |
| [Siegel/Statement](evidence/src/ZilberPink/Siegel/Statement.lean) 1–90 | Congruence Γ contains a principal level, e.g. the full group. The [assembly theorem](evidence/src/ZilberPink/Siegel/Assembly.lean) 323–330 has additional inputs. | Full `ZilberPink` at 84–86 and a curve-only variant at 88–90 have different scope. Custom modular-form loci. |
| [Tori/Statement](evidence/src/ZilberPink/Tori/Statement.lean) 15–79 | `TermsRel` is a prior height bound on some pair in a nonzero zero-sum tuple. Tor requires a prime ideal avoiding every coordinate. | Rank of integer monomial relations, transcendence dimension and finite low-defect covers. Roots of unity are seen via multiples of relations. The implication alone needs the height input. |
| [ModularCurves/Main](evidence/src/ZilberPink/ModularCurves/Main.lean) 11–12 and [Statement](evidence/src/ZilberPink/ModularCurves/Statement.lean) 13–45 | The theorem returns a conditional proposition. A≥1 and `AbcPoly A B` are premises. Genericity excludes fixed CM and pair relations on all K-points. | A prime ideal of quotient Krull dimension one over algebraically closed K mapping to ℂ. Finitely many complex points carrying two distinct unordered special pairs, a diagonal meaning CM. This is a curve formulation. |

@@src:ZilberPink/ModularCurves/Statement.lean:39-45@@
@@src:AbelianVarieties/IsogenyEstimate/Statement.lean:24-26@@

Here [IsogenyEstimate/Statement](evidence/src/AbelianVarieties/IsogenyEstimate/Statement.lean) 12–26 uses absolute logarithmic height, a finite-place radical from valuations of t or 1−t differing from one, and log absolute discriminant divided by degree. The growth must be polynomial in degree with the *same* A,B over all number fields. Neither rational ABC nor the displayed degree-dependent tower supplies that growth rate by substitution. [Modular/Statement](evidence/src/ZilberPink/Modular/Statement.lean) 60–76 also carries this hypothesis. For the Shimura name I located a definition and a conditional reduction. The separate source checks are targeted, not an exclusion search across every off-list module.


## 4 · Functoriality and the hidden analytic premise

@@C:37658-37659@@

### Quantifiers before consequences

**A.** `IsLocalLanglandsData` requires reciprocity maps, ε factors and a local correspondence together (C8273). C8289–92 prescribes existence, uniqueness up to the stated equivalences and naturality. C37621 `words` explicitly owes this package. A conditional extracted alone needs a witness. With the package take s=1, E=F=ℚ and n=1 as a nondegenerate group test. C24303–04 supplies field and chart choices. C8796–98 spells out the WD and archimedean entries. The isobaric input is an actual realization requirement via C23577 and C8833–34. Neither a zero length product nor rank zero discharges the positive cases.

**B.** There is a much more serious issue in using the datum version as a proof strategy.

@@C:9884-9885@@
@@C:9890-9894@@

C9876–88 also requires both attachment directions, trace uniqueness, good-place and infinity compatibility, finite descent for a restricted Artin type and a separating form. C25292, 35002–03, 37667–69 quantify over an already Langlands datum. One cannot deduce independent evidence for RH by projecting its `equation`. Conversely C33093–99 **owes** a Weil candidate, a closure equivalence and compact Langlands data with ties for each such candidate given the local input. See also C33271. Proving existence with these fields would be substantial. The standalone global RH conjunct in C37637 does not have this premise. C23778 also defines a namespaced Selberg RH allowing gamma exceptions. It does not shadow the explicit root reference in the following line.

@@C:37637-37637@@
 These implications alone do not demonstrate circularity of the solution terms.

**C.** The weak version C32307–08 uses cofinite Frobenius multisets. For a single GL map C32302–05 instead intertwines every finite Weil action and the exponential of the monodromy for every complex scalar, plus the infinite action. In the product case C32388–98 requires charts over the place and compatible finite or infinite parameters. C32400–05 alone is a guarded universal, empty charts would suffice. Read the *preceding output* of C32839. It forces parameters and conjugacy, including existence at each place. C32292 defines `One` by a representative and an iff up to isomorphism, hence existence uses reflexivity, without literal equality of representatives.

@@C:32833-32842@@

**D.** The domain is decisive.

@@C:32335-32335@@
@@C:32343-32345@@

The Galois group permutes embeddings (C32337–41). This models products of restrictions of scalars of general linear groups. C32367–72 distinguishes continuity plus entrywise differentiability from the algebraic condition including an open kernel restriction. C32839–42 takes isobaric input families, every m and every such holomorphic representation to GLₘ. It asks for strong lifts, equivalence to isobaric plus cofinite matching, induced standard compatibility, central exponent bookkeeping and algebraic postcomposition. C34948–50 allows L-homomorphisms **between two groups of this form**. Arbitrary connected reductive input and output do not follow from the word `all`.

| C root component | Scope and failure test |
|---|---|
| `LawsOfLifts.Result` 34579 | Laws, Hom, tensor induction and Weil–Deligne operations away from ℓ. Do not move to residue characteristic ℓ in this clause. |
| `SubquotientsInductionsAboveEll` 34893 | Separate operations above ℓ, with their representation assumptions. |
| `LGroupGaloisRepresentationsTheorem` 25248 | Operations/lifts, transfers, functional equation, algebraic, representations, Shapiro, geometric, Buzzard–Gee, Satake, functorial, Serre, inductions, Asai and squares. These are fourteen predicates, no independent arbitrary root datum variable. |
| `FunctorialLifts.Result` 32860–61, 32878–81 | Operations, lifts, squares, tensor induction/Asai, Galois, models and L-group laws over number fields. Local guard above. |
| `Gq.Result` 34871–73 | Twists, binary sums for a given sum, tensor lifts, signs, Galois, models and L-groups. |
| `Gq.More` 34948–50 | Twisted transfers on the displayed products and a separate ℓ-adic admissible branch. |
| `Gq.OtherForms` 35002–03 and `LGroupGaloisRepresentations.OtherForms` 25292 | Further formulations using a supplied datum. Apply the B warning separately to both. |
| `WeilForm.Result` 32246 | Places, Langlands group over Weil group, grand RH, complex lifts and global parameters. These are obligations bundled together. |
| `Gr.Result` 33076–80, 33093–99 | Ties, places, representations, lifts, charts, poles and global comparison. Some universals require compactness and matching choices in addition to `IsLanglands`. |
| `Gr.ResultAdic` 33312 | Homological motive realisations for every number field under local data. |
| `BlockLifts.Result` 31818–42 | Block decompositions and splitting with explicit ranks. A decomposition of GL data does not supply an exceptional-group packet. |

C37770–75 speaks about Cartan and Chevalley data. C37380–83, 37469–78 constrain spectral parameters, with existence of groups, dual objects and inclusion of unitary parameters demanded at C37771–73. C37570–71 and 37592–608 concern generic Iwahori temperedness and examples. No target representation Π on an arbitrary H with a prescribed image of a source π occurs in these conclusions.

### Direct comparison with Jihao Liu, J216–262

| Test | Challenge C32335–32405, 32833–42, 34948–50 | J Theorems 1.2 and 1.3 |
|---|---|---|
| Base and groups | Number fields, GL products with embedding permutation, GL target or another such product | Function field of a smooth projective geometrically connected curve over a finite field. Connected reductive G, quasi-split connected reductive H. |
| Input | Isobaric families plus holomorphic representation or prescribed L-homomorphism | Admissible `r(g,w)=(f(g)a(w),w)` over the Weil group and irreducible automorphic π. Theorem 1.3 starts instead from a semisimple Weil parameter for H. |
| Output | Up to isomorphism with local tests including archimedean and monodromy in the strong version | Existence of irreducible automorphic Π. At **every** v where both groups are unramified, a trivial on inertia and π spherical as specified, Π is spherical with the prescribed Satake class. Theorem 1.3 allows a cuspidal choice if the centralizer of the image is finite modulo the fixed center. |
| Falsifier of a direct identification | Need a dual exceptional group and a global descent to H. A faithful matrix realization alone cannot produce this. | Theorem 1.2 imposes no type or characteristic restriction in its statement. Its unramified conclusion alone does not give archimedean or all bad-place matching. |

The [author’s listing](https://jihaoliu.org/abs/2612.0205/) is indexed locally as liuxiv:2612.0205v2. J9131–38 discusses restrictions in an intermediate argument, including the twisted even A case. J10559–66 uses positive characteristic in a branch. J13884–13916 Theorem 12.9 uses universal local acyclicity, a one-leg Satake summand with vertical alternatives and specialization of a total cofiber. Reading these as a number-field theorem would require new comparison results. These references concern the local manuscript, with no independent proof or Lean check of J.


## 5 · The section conjecture is a bundle of independent obligations

Read C37699–37723 in [CLAUSES.md](CLAUSES.md) as conjunctions. The following ledger covers each named component, the extra existence clauses and the distinctions between them.

### Proper, open and birational

@@C:29493-29501@@

**A.** Number fields, smooth relative dimension one, proper, geometrically connected, genus ≥2. C37699–700 also asks for at least one such curve per field. This prevents the entire quantified class from being empty if the package holds. It does not require a rational point on every such curve. **B.** C29429–37 constructs genus from compatible Kähler differentials. C29445–53 builds fibres over geometric or rational points of finite étale covers. C29461–68 tests action on constant covers and gives the fibre functor automorphisms with evaluation topology. C29470–75 requires a continuous homomorphism above the identity and conjugation by an element above 1. C29477–89 independently tests origin from the rational fibre action. A general section does not carry a point in its input. **C.** Projection must be continuous and onto with the correct graph. Equivalence is asserted before quotienting. The iff for each representative rules out an arbitrary cardinality bijection. Empty sets on both sides remain possible for individual X, correctly. **D.** This matches the number-field proper form of [Grothendieck's point–section question](https://www.math.uni-frankfurt.de/~stix/research/preprints/owr-STIX-Aug12.pdf) subject to the fibre-functor, genus and topology identifications. No all-finitely-generated-fields clause or effective enumeration.

@@C:35070-35077@@

- **Open, C35041–83. A** requires an integral open U inside such a smooth proper X, with \(2<2g+\#\) missing geometric points. A nontrivial mathematical test is the thrice-punctured line. **B** decomposition is tested by valuations and centres, independently of being a point section. **C** repeats geometric basepoint, projection and equivalence. Every section must have a rational centre and unique closed-point/subgroup pair in the displayed relation. Interior membership iff point section. Exactly one interior point and no cusp, or exactly one rational cusp and no interior point. Injection onto the noncuspidal classes, with a section for each rational cusp. **D** no uniqueness of the section above a cusp. Cusp degree is a cardinal, so identifying it with the classical boundary uses finiteness for curves.
- **Birational, C35087–105. A** includes integrality and an embedding of closures, no genus inequality, hence test even the projective line. **B** continuous splitting acts correctly on constants. **C** surjective compatible projection, a unique closed centre and valuation subring satisfying the decomposition criterion per section, and a section with such a valuation for each rational point. **D** the claim reverses the point-to-section implication without claiming uniqueness of the splitting attached to a point.

### Additional anabelian statements

Here A/B specify the input and possible built-in conclusions. C/D specify the actual output and its limits. The extension’s hyperbolicity uses a surface presentation and cusp conjugacy (C29608–10). `IsCurve` demands geometric identification with the étale group and cusp information (C29715–19). C29764–77 distinguishes natural-density-one local realization plus some finite ramification from Dirichlet-density-one weights plus an odd prime with tests at every place over it, finite ramification and no finite constituents. The Weil and automorphic layer tests quantify over every prime and level. 

| C predicate | A / B | C / D |
|---|---|---|
| `ReciprocityLaw` 29779–97 | Hyperbolic extension over a number field. `HasWeilNumbers` uses semisimple characteristic-polynomial agreement and weight one, `MatchesForms` cofinite Frobenius (29748–54). | TFAE for curve, local curve, weights, Weil layers, automorphic layers. Every open subgroup realizes a level with layers for every ℓ. Density-one sufficiency permits refinements. Curves give all-place tests, all-prime finite ramification, no finite constituents, compatibility and matching forms per level. |
| `LawComplements` 31536–65 | Extension identification iff curve. Completion, type and hyperbolic inequality are themselves obligations. | Geometric points and realization, uniqueness up to iso when hyperbolic, covers, proper Jacobians and Tate objects, nonempty layers, equivariant linear comparison, embeddings detecting places and some positive-rank layers. No universal nonzero rank assertion. |
| `LocalLaw` 35422–33 | Finite extension of ℚₚ, odd p, g≥2, type (g,0), chosen embedding. | Curve **or graph of curves** iff weights 0/1 with both present on every R, iff allowed weights on all and weight 1 on some R. Disjoint cases, graph existence. |
| `LawWithoutRamification` 35587–91 | Hyperbolic. Still uses cofinite local or weight conditions. | TFAE with cofinite local realization and with cofinite weights plus one prime having no coinvariants at any level. |
| `OnePlaceCriterion` 35593–96 | Surface generators, hyperbolic inequality, Hodge–Tate plus realization at one place on RHS. | Existence of cusp data on each side. Two existential choices need not coincide. |
| `SmoothOrNodal` 35598–601 | Hyperbolic, Hodge–Tate, odd p, local Hodge–Tate and presence of weight one. | Curve iff non-nodal and separately iff no finite orbit. Dropping weight one changes the test. |
| `HodgeTateComplements` 35603–07 | Hyperbolic type. Levels for the empty-cusp replacement. | Every open subgroup has layers for all primes. Curve gives local Hodge–Tate and weight one for odd primes. |
| `BothCasesOccur` 29799–801 | For each hyperbolic (g,n), field existential. | Same-type geometric and non-geometric examples over a common field. |
| `EntirenessCriterion` 29919–31 | Hyperbolic, fixed-prime TFAE additionally needs admissibility. | Curve iff entire layers. With the extra input, full, partial and no-pole-at-two tests equivalent. Curve implies Hasse–Weil on layers. |
| `LObjectTheorem` 30121–33 | A character ε is produced for each prime. Values need actual Frobenius choices. | Frobenius existence, unique object for each ordering and φ, permutation values, cyclotomic identification only on curves. |
| `LObjectArtinValues` 30184–96 | Given object, lifts, finite quotient and matrix representation over a finite ℓ-adic extension. | Three cohomology polynomials per place and evaluation of the formal product. No automatic analytic continuation. |
| `LObjectEntirenessCriterion` 31613–28 | Requires the object package, ordered places and Frobenius choices. Layer calculation assumes eventual unramifiedness. | Eventual local numerator via inertia-degree substitutions. Both ε and cyclotomic curve criteria require p≠2. |
| `LGroupTheorem` 30455–61 | Drinfeld pairs compared by outer automorphism. Characteristic zero in the field part. | Rigidity of pair data, tripod equality and self-value, group theory at hyperbolic types, embeddings and Galois theory. |
| `CurvesAreParameters` 35706 | Given smooth curve over characteristic zero. | Produces `GivenCurve` data in that direction. |
| `SpectralDecomposition` 30738–40 and `MultiplicityOne` 35655–56 | g≥2, prime p, pro-surface P. Curve and P existence required in the former. | Decomposition and each-once statements **eventually** in k, no rate or all-level claim. |
| `IharaIsomorphism` 30345–62, 30478–85 | Nonempty closure embedding required, then every θ. Commutator closure, two-cycle, hexagon, profinite pentagon and generator actions define the pairs. Target subgroup fixed by equality to the Drinfeld-pair construction in `Out Tripod`. | Topological Galois isomorphism with graph prescribed by `IharaValue`, plus first-projection isomorphism onto admissible automorphisms for every hyperbolic type. A separate major claim. Identifying this particular GT presentation with a chosen literature presentation still needs comparison. |

@@C:30478-30485@@

### Pro-p and tower statements

@@C:36104-36106@@

- **A/B** `ProPLawAtEveryPrime` and `CurvesAreGeometric` C37110–12, 36108–10 require a pro-surface group, g≥2. The displayed geometric premise already demands local curves at **every** place over p. **C/D** both directions, plus C37710–12 demands for every K,p,g in range a geometric example and an everywhere unramified non-geometric one. Thus an unramifiedness-only inference would contradict this package.
- **A/B** `ProPLawWithCuspsAtEveryPrime` and `PuncturedCurvesAreGeometric` C36425–48, 37205–07 use the corresponding local realizations with cusp data for pro-hyperbolic groups. **C/D** two directions, `PuncturedCurveIsUnique` up to isomorphism and `BothCasesOccurWithCusps` over **some** common number field per p,g,n, including the everywhere unramified negative case (C36450–57).
- **A/B** `ClosedProPReciprocityAtEveryPrime` C37132–36 needs empty cusp groups and pro-surface type. `ProPReciprocityAtEveryPrime` C37127–30 assumes pro-hyperbolicity. **C/D** each gives equivalences to Weil and automorphic layers and uniqueness up to isomorphism. The separate `CurveIsUnique` C37026–29 explicitly excludes p=2. `CurveIsUniqueUpToUniqueIso` C37186–89 has uniqueness **respecting given identifications**. It does not imply trivial curve automorphisms.
- **A/B** `EigenformsAreCurves` and `AsymmetricEigenformsAreCurves` C37059–65, 37089–95 require a full cyclotomic ρ and \(p≥4g-1\), respectively g≥2 and g≥3. **C/D** normalized towers and curves with prescribed Tate module, respectively asymmetric towers and the prescribed asymmetric curves, produce each other. Isomorphism iff isomorphism for produced pairs.

**Tower dictionary.** C36265–79 makes character, invariants, deck, base, abelian and congruence tests part of integrality. C36697–707 builds conditions including trace compatibility into the eigenform input. Calling any classical eigenform an input without those checks would beg a question. In this table H abbreviates g≥2 and prime \(p≥4g-1\), H′ strengthens g to ≥3. Number-field rows with fixed ρ and ι use the full cyclotomic representation and coefficient equivalence where specified in the quoted declarations.

| Tower predicate, C | A / B premise | C / D actual demand |
|---|---|---|
| `MetabelianTheorem` 36304–11 | H, level one lying over ρ | All lifts integral. Integral unimodular family gives agreeing lift unique up to iso and irreducibility for open-kernel nontrivial characters. |
| `LiftingTheorem` 36313–21 | H, k≥2, lies over ρ | All lifts integral. Integral family gives lift unique up to iso for generic twist matching, generic irreducibility on covers. |
| `LimitTheorem` 36332–37 | Prime, profinite base, chain or extension | Each extension admits a chain and cone. Each chain has such an extension with comparison isomorphism respecting levels. No uniqueness of the comparison specified. |
| `OuterActionTheorem` 36529–32 | g≥2 | Extension description for surface and derived quotients k≥2. |
| `ExampleTheorem` 36534–37 | g≥2 | Some profinite base and full representation, extension and liftable levels for each k≥1. |
| `EigenformTheorem` 36776–84 | H, k≥1, lies over ρ, eigenform | Lift up to twist unique up to iso. Generic length one, at k=1 all kernel-nontrivial types. |
| `AutomorphyTheorem` 36786–93 | H, supplied lift | Exact matching eigenform iff unimodular and Weil at level one, iff Weil for k≥2. |
| `DeterminationTheorem` 36795–803 | H, two towers, extension test at induction step | Injective surjection initially and compatible next-level map. No free step for arbitrary identifications. |
| `TowerTheorem` 36805–13 | H | Cone matching up to twist, normalized realization iff lies over ρ with unimodular family and Weil layers, iso detection for normalized limits. |
| `CurveTheorem` 36815–21 | H, type (g,0) curve | Quotient exists. Matching cyclotomic quotient has normalized tower limit. |
| `DeRhamCriterion` 36553–65 | Continuous ℚₚ representation, prime and ι. Weight-one condition on dual includes geometric, pure and conditional weights 0/1. | Weil numbers iff characteristic polynomials agree for all σ with product from irreducible constituents of this kind. Does not assert splitting of the original representation. |
| `FullCurveTheorem` 36839–42 | Every K, g≥2, p≥5 | Curve, quotient and full representation lying underneath. |
| `MultiplierTheorem` 36844–47 | g≥2, curve quotient over ρ | Cyclotomic multiplier required as output. |
| `TowerExistenceTheorem` 36849–52 | H | Coefficient equivalence exists and some cyclotomic ρ works for all ι with normalized towers. |
| `NormalisationTheorem` 36885–93 | H′, multiplier with infinite-order value, asymmetric level, integrality, nonzero weights, generic twist and exact transition compatibility | Agreement at every level. No normalization without the compatibility condition. |
| `NormalisationExampleTheorem` 36954–65 | H′ | Examples of this pattern over an existential profinite group. |
| `ExactMatchingTheorem` 36915–23 | H′, asymmetric tower | Normalized and exact matching at every level for each cone. Open-in-kernel normal subgroups descend to a level. |
| `ExactTowerTheorem` 36925–33 | H′ | Limits exist and detect asymmetry. Asymmetric realization iff asymmetric over ρ with unimodular family and Weil layers. Iso detection. |
| `ExactCurveTheorem` 36935–41 | H′, asymmetric quotient over ρ from a type (g,0) curve | Limit tower and isomorphism to towers from such quotients of the same extension. |
| `AsymmetricCurveTheorem` 36981–85 and `AsymmetricTowerTheorem` 36987–91 | H′ | For every K there is a number field L with a K-algebra structure giving the example. The tower clause also requires existence of the coefficient equivalence. Do not fix an arbitrary full ρ. |


## 6 · Hasse–Weil, one conjunct at a time

@@C:37692-37697@@

**A.** Check projective space and the point over ℚ in the intended interpretation. They should have H⁰, and a projective line should have H² with eigenvalue q. These are sanity tests, no new Lean instance claims. `IsVariety` is **projective**. A separate predicate truly says **proper**. C26111 includes the implication from the former to the latter. The local correspondence guard of the first branch needs `words` as in §4.

@@C:9620-9622@@
@@C:26086-26086@@

**B.** There is a concrete cohomology construction. The path goes through constant sheaves C6810, Ext C7267, torsion C7488, compatible reductions C7491–94, tensor with ℚℓ and pullback C7510–14, base change and a basis C9685–88. It is not enough to pick a convenient array of Euler factors.

@@C:7267-7267@@
@@C:7493-7494@@
@@C:7510-7514@@
@@C:9685-9688@@

**C.** For general smooth proper objects C26711–13 requires existence at each prime and rank agreement for every realization. For projective objects C24198–200 does this with continuity and polynomials. There is a weak auxiliary purity test, `∃ᶠ` in the cofinite filter means infinitely many, not all but finitely many. It occurs as **output** in C24259 and **input** in C24285. C24203 independently demands exact absolute values at every good place in the projective system. At i>2d, zero rank is specifically required. The polynomial matching tests exclude residue characteristic ℓ where stated. Tests of counts at m=0 quantify over fields of cardinality 1 and therefore impose no requirement (C9773–74).

@@C:24164-24169@@

**D.** The following nine entries cover C37692–97. The first is expanded immediately below. Analytic continuation, functional equations and zero location are stronger than mere existence of a zeta function.

| Conjunct | A / B inputs | C / D content |
|---|---|---|
| 1. `Field.HasseWeilSerre` C24290–91 | Every number field under local data, smooth projective | Single b,P system then a family, factors and m in every degree. |
| 2. `Projector.Result` C25858–64 | `Words`, Weil cohomology of W, trace map, duality, traces. Finite linear combination of given correspondences idempotent on one realization. | Automorphic motive for its realizations with twists. No generation of arbitrary invariant classes asserted. |
| 3. `Chow.MotiveResult` C25906, 25998–26007, 26040–68 | Ring result (examples, composition, polynomials, lifting), laws, pushforward and roofs. Morphisms use specified algebraic families. | Homological motive realizations, idempotent completion, functors, automorphy. An algebraicity input cannot imply surjectivity onto every cohomological class. |
| 4. `Chow.TensorResult` C26430–33 | Künneth and category data for char-zero coefficients | Preadditive, linear, monoidal, binary biproduct, symmetric, tensor identifications. Existence of motive construction over number fields, unique reciprocity with coefficient field and embedding specified. |
| 5. `Proper.GoodReduction` C26711–13, 26760–67 | Number-field model k, smooth proper all i | b and vanishing above 2d, A,U,D,m with Galois and analytic system outside S. Every excluded place is bad. This does not require excluding every bad place. |
| 6. `Complete.Result` C26872–85 | Endomorphisms and traces, projector traces and duality over arbitrary number fields. Local data for subsequent obligations. | Projector and ordinary endomorphisms, motives, twists, Tate-twist subquotients, good reduction, charts and cohomology transport. **One** finite S before ∀i. C26724–34 gives all-v Euler polynomial and equation, pure predetermined P and Satake outside S, Galois-side compatibility and descent. |
| 7. `ProperChow.Result` C26957–59 | Duality, examples, motive, roofs, traces, motives, endomorphisms | Additional projector traces and complete duality, guarded endomorphism, motive, twist, subquotient and good-reduction clauses. Read the shared obligations once, without counting independent confirmations. |
| 8. `FiniteType.Whole` C35171, 35204–22, 35241–45, 35293–35321 | Separated finite type and an open U for the relative cohomology construction. Properness and a preserving endomorphism in the trace test. | Words, matrix existence, continuity, finite exceptional set, unique weight filtration with pure quotient systems and constituents, geometric results, compactifications including equivariant ones, traces and guarded isotypic parts. C35309–18 tests idempotents preserving U, characteristic-polynomial multiplicities, degree ranges and alternating sums by embedding. No smooth-pure assertion about all mixed cohomology. |
| 9. Final pullback C37696–97 | Model `k : Fld`, no explicit `[NumberField k]` here. Starts from `IsVariety`. | Preserves that projective predicate and d over Qb. No L-function conclusion in this conjunct. |

### Full first branch

@@C:24290-24291@@

1. **Weil system C24196–214.** Cofinite good reduction. For each ℓ and i actual representations exist, all with the prescribed ranks, continuous and with common integral P at good v away from ℓ. Vanishing above 2d, monicity, degree, purity and duality \(α\mapsto q^d/α\) at good primes. Point counts for each local model over residue extensions, existence of an integral model, and eventual trace and count identities for each such model. The arithmetic Frobenius condition is followed by the inverse power \(g^{-m}\).
2. **Cohomological L-function C24268–78.** Main analytic and automorphic package plus Galois package for every realization. Every v has monic integral Q with inverse Euler factor \(\prod(1-αq^{-s})\), squared absolute values \(q^j\) for some \(j≤i\) per root, Q=P at good v. Good places demand unramified Satake with degree −1 convention. Completed equation has sign ±1 and reflection \(s\mapsto i+1-s\). Hodge comparison for every qualifying immersion and embedding. Model descent gives further local data. C23955–58 also requires nonempty closure and coefficient isomorphisms before comparing every realization.
3. **Main C24241–45 and C24158–62, 24175–81.** Algebraic isobaric at exponent −w/2, inverse factors and ε agreement (the latter when `a.c = 1`), existence of completion, zero line \((w+1)/2\), conductor and local root-number identity. C9833–36 sets positive conductor, unit root number, entire completed numerator, conjugated reflection, gamma factors and paired pole denominators on Re s>1. The analytic test requires order and strip conditions, a holomorphic numerator with no right-half zeros beyond 1/2 after shift, Euler product divided by the stated pole power, Lindelöf and a Selberg witness with matching degree, gamma and conductor. Thus RH is **inside the demanded output**. An argument starting with `IsCompleted` already has it.
4. **Galois side C24249–64.** Geometric and frequent purity, matching iff iso among isobaric families, irreducible iff cuspidal realization, characterization of factors, Tate multiplicity and chart models. Compatibility includes exact matching, Serre factors, existence and identification of Frobenius semisimplification for given WD data, purity at degree −1 and Artin conductor agreement. C24169 sets odd multiplicity zero and even multiplicity by occurrence of a Tate character. The predicate says nothing about producing a cycle from an invariant vector.
5. **Hodge caveat.** C23412–27 uses the coordinate cone and C20026 de Rham classes. Its Betti number is a complex finrank there. Finite dimensionality, span, dimension sum and symmetry of pieces plus C24275–76 compatibility are substantial, yet a comparison with classical singular rational cohomology and the rational cycle-class surjectivity statement would be additional theorems.

@@C:24271-24276@@


## 7 · Remaining headline ledger and false friends

The five wrappers C37730–38 reuse types. `ramanujan` takes the Ramanujan–Selberg bundle. `riemannForMotives` combines purity, Galois-to-automorphic and Hasse–Weil. `automorphyOfMotives` takes the last two. `grandRiemann` pairs the two RH bundles. `eigenvalueOneQuarter` pairs the quarter and Artin-type bundles. **A–D** are inherited conjunct by conjunct. These are separate proof obligations in the comparator. They add no new mathematical quantifier.

### Arithmetic and analytic tests

| C target | A / B | C / D |
|---|---|---|
| `words` 37621–25 | Existence, uniqueness and compatibility are obligations. C22741–86 requires `rec'` to work, field, parameter and component dictionaries, multiplicities, norm powers and temperedness. | LLC, completed data, extensions, dictionaries, multiplicity one, choices, Flath, Deligne, period rings and Fontaine, all-field applications/weights/places, WD/de Rham/ring comparisons, existence and Frobenius. Unit implies temperedness here too. Using this entire conjunction as a neutral background axiom would assume serious results. |
| `cusp_forms_are_covers` 37627–28 | Positive rank. C15347–51 requires an equipped large world and an absolute cover. C23272–75 shows the shape of an existence obligation. | Labels nonempty, then every labeling has continuous unitary realization with cofinite Frobenius and irreducibility by invariant subspaces. C32677–81 separately owes positive-rank cusps with each real central exponent. The everywhere predicate has additional comparison premises. |
| `cusp_forms_equiv_irreducible_representations` 37650–56 | C21351–53 includes a bijection in `IsModel`. The uniqueness clause comparing two models already assumes models. C23272 `Carries` includes a compact datum. | WD, groups, Borel–Jacquet compatibility, comparisons, free and uniqueness, same/isogenous over ℚ, weak automorphy iff representable under equipment, claims and nonemptiness, foundations, lifts, extensions, unique Artin P and two good-object clauses. No bare equivalence to all abstract representations. |
| `ramanujan_selberg` 37630–32 | Unitary **cuspidal** π, `words` guard. C31430 demands examples in positive rank for embeddings, C31131–32 also requires eigenforms. | C23632 tempered π, tempered local family when matched and norm one for every supplied Satake entry. C4274–75 forces imaginary Maass parameters and \((n^3-n)/24\), exactly 1/4 at n=2. C31131–32 covers Selberg, hyperbolic, Hecke and rational levels N>0. No arbitrary nonunitary bound. |
| `riemann_hypothesis_standard_and_pairs` 37634–37 | C23636–39 positive summand counts, isobaric sums and tensor-family test. The final Mathlib conjunct has no premise. | Pole multiplicities from absolute twists and contragredient pairs. Includes other normalization, growth, orders and factor clauses. Pairs here are **tensor L-functions**, unrelated to pairs of zero ordinates. |
| `base_change_induction_strong_artin` 37639–41 | C23641–49 any number field K over F, no solvability premise. Continuous complex representations, e.g. trivial rank one. | Restriction preserves rank, induction multiplies by degree, isobaric output for each, Artin correspondence and cuspidality iff irreducible, conjugacy, RH for positive rank with invariants counted, converse via archimedean restriction on the complex subgroup (C8720–21). Extension, cyclic descent, Clifford and twists are separate. |
| `purity_and_riemann_hypothesis` 37643–45 | C18669–78 bundles basics, purity, RH, pieces, equation, continuation and coefficients. **C7688–700 already assumes** continuity, good polynomials over a number field, integral coefficients and all-embedding purity away from S. | C7701–24 inertia-invariant charpolys, shifted completion and zeros, odd m=0 and even filtration count. Product **omits v over ℓ** with a bounded β correction at ℓ. This clause alone does not identify β place by place. Read C22436ff and C24284–85 separately. |
| `eigenvalue_one_quarter_implies_artin` 37647–48 | C30759–67 assumes eigenform/representation data, C31070–74 uses the stated level, parity and nonzero condition for integrality. | Unique up to conjugation, fibre and converse in rank two, Artin and conductor tests, cyclotomic integrality for the specified eigenvalues and converse with complex-conjugation determinant condition. No rank-free inference from an eigenvalue. |
| `galois_to_automorphic` 37661–62 | Local data and geometric input. C24287–88 insists on algebraic isobaric realization. | Matching iff iso among isobaric families, irreducible gives some weight under the frequent test. Also compatibility and Tate-twist subquotients. Does not treat arbitrary discontinuous representations. |
| `automorphic_to_galois` 37672–75 | C8796–98, 8833–34, 23577 use WD and archimedean families realized by isobaric sums and quotients. C23721–29 needs algebraicity in the forward construction. | Geometric semisimple output and converse for semisimple geometric input, uniqueness up to C9167–68 or conjugacy, cuspidality iff irreducibility, plus conditional local matching, rationality, conjugates and crystalline clauses. No all-Maass ℓ-adic realization. |
| `arithmetic_representations_de_rham` 37677–79 | C8549–64 requires continuous, unramified off finite S with prescribed inverse Frobenius polynomials, integral coefficients, a single natural weight under **every** complex embedding and invariant complements. Trivial rank one passes these input tests. | De Rham conclusion, plus separate Fontaine–Mazur and dictionary clauses. Stable complements are a semisimplicity hypothesis. Merely being finitely ramified would not suffice for this deduction. |
| `weight_monodromy_theorem` 37681–82 | C26088–111 smooth proper over finite local extensions and global models. C25628–44 additionally tests positive rank, irreducibility or frequent equal norms in the geometric case, arithmetic with de Rham or semisimplicity in another. | C9665–69 positive degree, nilpotent, exponential, commutation and purity. Away from p, p-adic Jannsen with subgroup semistability, and global all-place versions. C25644 demands weight-space spanning and bijections by powers of N. Do not merge the guards. |
| `artin_type_implies_artin` 37684 | C9989 has unitarity and triviality on a finite-field-extension subgroup already. C23613–16 transports continuous complex representations. C6536–44 needs finite ramification and **finite inertia image above ℓ**. | C22706–14, 22724 genuine analytic Artin formulation with conductor, ε, completion, zero line and Euler numerator divided by the invariants pole. Finite image is a separate ℓ-adic conclusion. No inference from a weight label alone. |
| `weights_zero_one_iff_abelian_varieties` 37686–90 | Proper geometrically integral group object C19092–96. C19287–302 requires semisimplicity and cofinite weight-one Weil polynomials on one side. C29367–70 requires geometric irreducible and specified weights on the other branch. | Sum of constituents, uniqueness to isogeny/permutation, pair/form bijection modulo cofinite equality, index, rank, real trace and Lie dimensions (C19316–41). Alternatives in C29368–70 are finite, finite after twisting, or dual constituent. C24540–48 matches dual Tate data, with a conditional semisimplicity step. |
| `riemann_hypothesis_automorphic_and_sato_tate` 37664–70 | Analytic lifts and orders plus joint and group comparisons guarded in part by §4’s datum. C24297–301 separately covers geometric ρ, projective cohomology and algebraic isobaric families. | C6582–88, 6603–19 constructs the cyclotomic-slice algebraic group by polynomial vanishing, maximal compact existence and conjugacy, unitary Frobenius classes and natural means against continuous class functions. Automorphic K is existential closed unitary with roots divided by norm cofinally. No specified SU(2) law without group identification. |
| `p_curvature_theorem` 37725–28 | C35887–92 smooth integral characteristic-zero base with finite locally free bundle, connection and reduction predicate. Trivial connection is a test. | Vanishing iff trivialization on a finite étale surjection, plus differential Galois minimality C35962–66, function-field, coordinate, line C36051ff, scalar and independence clauses. No arithmetic enumeration algorithm. |
| `periodRings` 37757 | C27256–60 at each prime, supplied representation for functorial statements. | Envelope, universal, laws, crystalline, constants, regularity, admissibility, coefficients and WD. Filtration assumes de Rham, weak admissibility and full faithfulness assume semistability. |

### Specific searches with positive controls

[Pattern log](topic_scan.json) gives all expressions, matching source lines, named comparator hits and closure hits. A negative here means no formulation identified in these targets after signature review and this search. It is not an impossibility result for consequences or an assertion about every repository file.

- **Tate.** There is a Tate endomorphism assertion C19254–63. Existence of Tate modules and semisimplicity are also required here. The commutant inclusion below plus §6’s pole formula do not assert the full higher-codimension cycle conjecture.
- **BSD and Gross–Zagier.** C29356–61 and C29384–85 provide the abelian variety Euler product, conductor, holomorphic completion, reflection and zeros on Re s=1. C18899–901 includes a height limit. No equation of analytic order with Mordell–Weil rank, leading term with regulator and arithmetic factors, or derivative with Heegner height was found. **Hodge** has the decomposition described in §6. **Deligne** includes local constants, reciprocity normalization, Haar mass and Frobenius convention C19589–93 and Weil bounds C24203. The many `WeilDeligne` strings do not give a general special-values conjecture.
- **Langlands–Tunnell.** No named solvable rank-two theorem. C23645–49 specializes to its automorphic direction for continuous irreducible two-dimensional complex input. Comparing with a particular weight-one newform convention also needs the parity, conductor and classical-form dictionary (C30759–67, 31070–74). No extra named theorem is counted.
- **Dirichlet and prime number theorems.** Character occurrences include oldforms and systems (C20496, 24957–58). No separately named Dirichlet progression theorem. C13727–29 is a smooth logarithmic prime limit, with an instance guarded by charged-bit models with swaps at C15194. C19933–39 is stronger in a different direction. Prime ideals are weighted by log norm, the error constant is implicit. Test d=1 with the trivial representation in its second clause to get main term x when the predicate is available. C25347–50, 25421, 33193 and 33602–10 also have pole-weighted main terms and logarithmic means. C33608 asks for infinitely many zeros for positive m. No assertion of simple zeros or independence.
- **Pair correlation, LI, Katz–Sarnak.** No normalized two-level statistic, family conductor limit or rational relation test located. `PairsSpan` (C19021) and `GrandRiemannPairs` (C37636) do not supply them. No named Stark or Hilbert 12 conclusion detected either.

@@C:19259-19263@@
@@C:19933-19939@@
@@C:23645-23649@@

The two remaining structural `Results` roots, C37753 and C37755, are audited in §8. Together with §§4–6, C37770–75 and the five aliases this covers the 29.


## 8 · What the engine actually supplies

A source expression illustrates a proposed proof route. Only a successful proof check of the relevant statements would justify using its conclusions.

**1. Seed and volumes.** In S [PlanarCrossing/Defs](evidence/src/GaussianModel/Foundations/PlanarCrossing/Defs.lean) 28–39 and [Main](evidence/src/GaussianModel/Foundations/PlanarCrossing/Main.lean) 17–20 the polarity is crucial.

@@src:GaussianModel/Foundations/PlanarCrossing/Defs.lean:34-39@@

Negating the quantifiers gives *some* δ>0 and C with arbitrarily late failures. It gives neither a numerical δ nor failures at every sufficiently large k. The quantification over C in the positive statement is unrestricted. S [Cube/Volumes/Defs](evidence/src/GaussianModel/Foundations/Cube/Volumes/Defs.lean) 40–56 specifies tails, an integral, mean comparison, agreement on short full matrices and a limit. [Main](evidence/src/GaussianModel/Foundations/Cube/Volumes/Main.lean) 145–51 takes a complexity measure family, and even handles the case of **no** coefficients with that U and N by contradiction under the later guards.

@@src:GaussianModel/Foundations/Cube/Volumes/Defs.lean:52-56@@
@@src:GaussianModel/Foundations/Assembly/RiemannHypothesis.lean:14-18@@

**2. Where quantitative data disappear.** S [Theta/Main](evidence/src/GaussianModel/Foundations/Theta/Main.lean) 16–23 chooses c from eventual existence, then a limit along an ultrafilter. A property on an ultrafilter-large set has no chosen least threshold and need not hold eventually in the original order. A compactness proof does not by itself prove that a computable rate is impossible. Lines 46–49 invoke `CodesGiveWeil`, so the displayed fragment is conditional on that class. S [Hecke/Defs](evidence/src/GaussianModel/Foundations/Hecke/Defs.lean) 12–15 is a **one-sided** estimate on a selected test for each character and ε. It does not give the estimate for arbitrary oscillatory tests.

@@src:GaussianModel/Foundations/Theta/Main.lean:20-23@@
@@src:GaussianModel/Foundations/Hecke/Defs.lean:12-15@@

**3. Points and zeros, C37753. A** C19015–26 requires the listed world, field, sheaf, place and flow data. The reverse direction adds characteristic zero and `Hard`. C19039–42 owes an actual hard example. C18901 requires H¹ existence in the rational-points package. **B** C18967 defines a rank of a span of vectors obeying a character equation. Equality to an analytic order is an output C19010. **C** pair spanning, duality, multiplicities and quaternionic cup conditions need their stated objects. No distinctness of frequencies is required. **D** this is a spectral multiplicity assertion. The CAT(0) identity and midpoint inequality in S [Basic](evidence/src/ForMathlib/CatZeroCone/Basic.lean) 21–26 have no statistic of gaps.

@@C:18967-18967@@
@@C:19008-19011@@
@@src:ForMathlib/CatZeroCone/Basic.lean:21-26@@

**4. Shtukas, C37755. A** C37222–23 owes noises, a base, sites and a heighted place system, membership, scaling, realization, a Lang theorem and positivity. The root also requires κ’s specification and a non-bottom thin filter for every base. **B** C27550 and 28684–89 demand a nontrivial finite-dimensional semisimple number-field representation with cofinite **integral** traces of prescribed growth for every Frobenius choice. These are real restrictions. **C** C28665–82 asks for low lattices, scale agreement, fibre lattices, two bounded conjugations, short vectors, uniqueness in the generic comparison and algebra/trace compatibility. C28577–80 scaling is for good primes under visibility, height and support conditions. **D** C28275–83 spreads a flag over a frame, then moves the tensor along a residue equivalence. C13673–86 and 14047–60 use `Maass.Legs` for cover points, periods and primes over p. C26139 defines a dense-open scheme modification in another context. I found no identification with a moduli stack of moving Hecke modifications with fusion. That identification is a proposed research step everywhere below.

@@C:28282-28283@@
@@C:28684-28689@@
@@C:37222-37223@@

**5. Curve.** C10655–61 gives abstract tensor, degree, packing and slope structure. C12681–89 gives constants and a continuous injective family of subobjects with a height bound and translated-rank property. S [RiemannRoch/Statement](evidence/src/GaussianModel/Foundations/RiemannRoch/Statement.lean) 15–47 uses derived families closed under limits and extensions, and sections in the limit. None of those lines identifies `Curve` with `Spec ℤ` or defines a Euclidean ball of a fixed covolume.

@@C:10655-10656@@
@@C:12681-12687@@

## 9 · Eight doors beyond the headline list

I use the [SOP-22 schema](../../../../../cartography/UNLOCK_FRONTIER.md) line 8. Each row states U-1 composition, U-2 removal of an auxiliary choice, U-3 the first scale where a result would beat the stated baseline, U-4 the missing statement paired with its candidate tool, and U-5 a two-step consequence. The thresholds are tests or symbolic inequalities. There is no measured finite crossover when constants or rates are missing. These are eight research directions, including existing conditional results and checks against known theorems. No claim of priority or numerical expected value is intended.

| Door | U-1 | U-2 | U-3 crossover test | U-4 missing fact and tool | U-5 depth two |
|---|---|---|---|---|---|
| I.1 prime distribution | C23645 + character orthogonality | All finite Galois quotients with fixed field data | Main term exceeds explicit error plus bad-prime loss | Uniform conductor estimates with explicit formula | Chebotarev → Kummer exclusion sieve → primitive roots |
| I.2 power gaps and special points | S `NatAt` + radical divisibility | All exponents ≥2 with one ≥3 | \(c^{(1-5ε)/6}>K h^{2+ε}\) rules out fixed gap h | Numerical K from an independently verified bound | Gap inequality → finite search → certified list |
| II.3 zero statistics | C19010 + finite trace identity | Basis-free, multiplicities retained | Off-diagonal remainder o(N) after main-term subtraction | Uniform two-trace estimate and separate nonresonance test | Smoothed pairs → density limits. LI separately → phase averages |
| II.4 heights and BSD | C29356 + two marked cycles | Descent independent of model and auxiliary choices | Error smaller than nonzero normalized first derivative in a rank-one test | Arithmetic intersection identity with local corrections | Height formula → non-torsion → rank bounds with descent |
| II.5 explicit constants | `Seed.claim` + effective finite estimates if obtained | Uniformity before taking the limit | Computed \(B(n)<T_{10}(2^{15}(n+2))\) with identical exponent | Modulus of approximation plus valid arithmetic transfer | Certificate → K → Hall bound |
| II.6 exceptional transfer | J one-leg construction + C28577 scaling | Tensor-compatible all representations, no chosen faithful embedding | First non-GL test, two distinct legs and diagonal in type G₂ | Fusion and global automorphic descent | Local tensors → compatible parameters → global H packets |
| II.7 explicit class fields | C22706 + prescribed local valuations | Generator orbit independent of label choices | Rank of logarithm matrix reaches the predicted rank | Exact reciprocity and integrality of a candidate unit | Units → ray class action → field generation |
| II.8 arithmetic lattices | C12681 + finite quotient collisions | Invariant under change of integral basis | More than \([L:M]\) points force a collision | Calibrated lattice measure and norm comparison | Difference bound → short vector → packing estimate |

### Class I · What actually follows by short composition

**I.1.** The inputs have to be verified in the conventions of the external theorem. The following are conditional deductions, without rerunning the deep external proofs.

- For finite Galois L/K specialize C23645–49 to the quotient representations and C22706–14 to the correctly transported Artin factors. With the classical conductor, Euler and gamma comparisons, the permutation representation yields the Dedekind-zeta GRH needed for effective Chebotarev. For fixed extension, writing a conjugacy-class indicator as a sum of irreducible characters yields a log-weighted main term \(|C|x/|G|\) from the trivial character. The nontrivial contributions are \(O_{L/K}(\sqrt x\log^2 x)\) given the corresponding prime-sum estimates. Finite bad places cost a bounded term for first powers. Positivity follows once the main term dominates. A **uniform numerical** least prime needs an external [explicit Chebotarev bound under GRH](https://sites.unimi.it/molteni/research/papers-pdf/44-molteni-An_explicit_Chebotarev_density_theorem_under_GRH.pdf) or explicit control of constants. C19933 alone carries no such constant.
- Over ℚ the cyclotomic case gives every reduced progression with the usual Dirichlet dictionary. [Lamzouri–Li–Soundararajan](https://arxiv.org/abs/1309.3595) give the GRH-scale least prime \(O((\varphi(q)\log q)^2)\) for q≥3. This improves a scale, without reopening existence in Linnik's theorem. For a fixed integer a other than −1 and not a square, use *all* the fields \(\mathbb Q(\zeta_m,a^{1/m})\) in [Hooley’s conditional theorem as surveyed by Moree](https://webdoc.sub.gwdg.de/ebook/serien/e/mpi_mathematik/2012/53.pdf). The positive-density primitive-root conclusion imports the sieve and tail estimates. A one-page implication is possible by citation. A one-page derivation of those estimates from RH is not supplied.
- Ordinary RH gives a short-interval test once [the explicit prime ideal theorem](https://arxiv.org/abs/1312.4463) over ℚ supplies \(|\psi(x)-x|≤C\sqrt{x}\log^2 x\). Subtract the errors at x and x+h and remove higher prime powers, \(O(\sqrt{x}\log^2 x)\) by counting exponents separately. Sufficiently large constant times \(\sqrt{x}\log^2 x\) then suffices. [Ternary Goldbach](https://arxiv.org/abs/1312.7748) already has an unconditional proof. Binary Goldbach would need additional additive cancellation. The [Rubinstein–Sarnak race](https://www.math.uwaterloo.ca/~mrubinst/publications/Chebyshev.pdf) requires attention to LI for its usual strong conclusions. Zero location alone gives no phase independence.
- C23632 gives the local inequality \(|\sum α_j^m|≤n\) immediately by the triangle inequality for n unit roots. C32839–42 then permits algebraic symmetric-power tests where the isobaric input, normalization and representation conditions hold. At a good place the corresponding trace is a sum of \(\binom{n+m-1}{m}\) unit monomials. The local inequality needs no conjecture about zeros. Deriving a particular Sato–Tate law requires identifying the compact group or proving vanishing of the relevant nontrivial character means.

**I.2.** The separate ABC and Zilber–Pink hypotheses belong to §3. The section input belongs to §5.

- **Hall with ε loss.** Write \(c=\max(x^3,y^2)\), \(d=|x^3-y^2|>0\) for positive coprime x,y. Then \(\operatorname{rad}(x^3y^2d)≤xy d≤c^{5/6}d\). ABC gives \(c^{(1-5ε)/6}≤K d^{1+ε}\). Choosing ε small yields \(d\gg_\delta x^{1/2-\delta}\). See §10 for the exact proved integral form. Nothing removes δ. The distinction matters for [Hall's conjecture](https://mathworld.wolfram.com/HallsConjecture.html).
- **Pillai-type fixed differences.** If \(c=\max(x^p,y^q)\), h is the positive gap, bases ≥2 and p,q≥2, divide the additive triple by \(g=\gcd(x^p,y^q)≤h\). Its radical is at most \(xyh\). Unless p=q=2, \(1/p+1/q≤5/6\), so \(c^{(1-5ε)/6}≤K h^{2+ε}\). Use ε<1/5. Bounded c bounds both bases and exponents. Two squares reduce to factoring h. This gives finiteness, and an explicit cutoff conditional on a certified explicit K.
- **Non-Wieferich primes.** Fix integer a>1. If only finitely many primes ever occurred to exponent one in \(a^n-1\), their product would be bounded by B. All other prime factors occur at least twice, so the radical of \(a^n-1\) is ≤\(B\sqrt{a^n-1}\). Applying ABC to \(1+(a^n-1)=a^n\) contradicts growth for ε<1. A simple prime factor p has \(p\nmid a\). If \(p^2\mid a^{p-1}-1\), the order mod p² divides p−1 and equals the order mod p, forcing \(p^2\mid a^n-1\). Thus infinitely many **non**-Wieferich primes. For the quantitative literature see [Silverman](https://www.sciencedirect.com/science/article/pii/0022314X88900194). This argument does not produce infinitely many Wieferich primes.
- **Atypical points and rational points.** Assume the appropriate §3 variant and the ambient identification. For a curve V, if every atypical component is zero dimensional, the finite cover by atypical components gives finitely many such points. Without the dimension condition a single positive-dimensional component defeats this inference. Separately, C29497 gives \(X(K)=\varnothing\) iff there are no section classes, and an effective complete list of classes with an effective inverse would give an effective list of points. The mere equivalence supplies neither procedure nor a height bound. Effective Mordell–Faltings requires extra quantitative input.


### Class II · Six structural programs, all with missing implications

**II.3 · Montgomery and LI.** Target the off-diagonal ordered zero sum for \(0<γ,γ'≤T\), counted by indices with multiplicity, divided by N(T), tested on even Schwartz f at \((γ-γ')\log T/(2π)\). The proposed limit is \(\int f(u)(1-(\sin πu/(πu))^2)\,du\), with the value at zero by continuity. See the [pair-correlation formulation](https://arxiv.org/abs/2310.01913). C18967 and C19010 supply a candidate multiplicity dictionary. Apply theorem 2 below to phases \(z_{ia}=\sqrt{w_a}\exp(it_aγ_i)\) with nonnegative weights. Subtract exactly \(N(\sum_a w_a)^2\) for the index diagonal. This reduces **these finite squared kernels** to trace energies. Extending to all f also needs an approximation and tail argument. First test a compact Fourier window extending beyond unit support and prove a uniform error o(N) after the predicted terms. **Kill** a curvature-only argument with a Hilbert space carrying the diagonal unitary flow with frequencies 1 and 2, or 1 and 1. It satisfies the flat midpoint identity and has a resonance or a repeated frequency. Even perfect pair statistics do not rule out an isolated exact rational relation. LI of positive ordinates separately requires nonvanishing of every nontrivial finite integer combination. A fixed finite cutoff in coefficient size only rules out the relations tested.

**II.4 · BSD and heights.** The starting point C29356–61 has the right central point 1. For sign −1, inserting s=1 forces Λ(1)=0 since the conductor is positive. It gives no derivative or rank. Define a candidate arithmetic pairing on two cycle modifications including archimedean Green contributions and bad-place terms. First require descent through principal cycles and bilinearity. On a modular elliptic curve and an imaginary quadratic field satisfying the Heegner conditions, recover the **normalized** [Gross–Zagier identity](https://math.bu.edu/people/svh/GZ1.pdf) with modular degree, periods and local factors fixed independently. **Kill** if a principal cycle changes the value, rescaling a differential changes the predicted normalized value, or the pairing is identically zero in a known non-torsion case. Extension to higher cycles requires a Beilinson–Bloch height and a derivative comparison. [Full BSD](https://virtualmath1.stanford.edu/~conrad/BSDseminar/Notes/L1.pdf) also needs upper rank control, finiteness of Sha, and the leading coefficient including regulator, Tamagawa factors and torsion. A sign or a zero line establishes none of these.

**II.5 · Explicit ABC.** The first issue is evidence for an **already stated** explicit bound, not extraction from an established ultraproduct proof of ABC. S [NumberFields/Main](evidence/src/AbcConjecture/NumberFields/Main.lean) 11–12 has `uniform`, existential per ε,d. S [Effective/Main](evidence/src/AbcConjecture/NumberFields/Effective/Main.lean) 22–39 supplies named certificate terms. S [TowerBound](evidence/src/AbcConjecture/NumberFields/Effective/TowerBound.lean) 151–63 distinguishes the degree-dependent height-nine bound and rational height-ten bound. First independently re-export those off-list theorems with their definitions, check allowed axioms and compare the radical and height normalization. This exceeds the targeted-source scope here. To compete by a finite method, require computable δ, C, an upper bound on the next failed scale above each cutoff in `CrossingBuilt`, explicit volume tails and rates of passage, and a theorem converting that data to `HeightBoundAtDegree 1 ε A`. Then S `NatAtOfAt` 23–24 specifies the auxiliary rational-height comparisons and \(K=3^A\). **Kill** at any dependence on the input triple or an unbounded choice of scale for fixed ε. Arbitrarily late failures do not supply this modulus. No verified map from Seed to that arithmetic hypothesis was found. A polynomial bound in degree for `AbcPoly` is a separate objective.

**II.6 · Function fields to number fields.** Begin with split G₂, then F₄, E₆, E₇ and E₈ individually. For G₂ test preservation of the defining invariant alternating three-form in a seven-dimensional model, together with the group and coefficient hypotheses needed to reconstruct the dual group. A necessary identity to prove first for modifications is interchange at distinct legs and tensor-product specialization on collision, compatible with Frobenius and the unit. The formal identity in C28577–80 only compares scaling at one good p. Reproduce the comparison of J13884–13916 or give a replacement for specialization and its acyclicity arguments over an arithmetic base. Even a full GL transfer of each matrix representation via C32839 gives no descent of the image to an automorphic representation of H. **Kill** if two constructions for the same tensor operation have inconsistent Satake classes or the global descent step assumes the required packet. For each remaining exceptional type one must supply its own tensor description, local ramification, archimedean parameters and descent.

**II.7 · Stark, Brumer–Stark and Hilbert 12.** Use C22706–14 for the Artin analytic input. Fix an abelian L/K and S with a chosen split place. A rank-one test would produce an S-unit up to roots of unity with Galois-indexed log absolute values matching the correctly projected derivative at 0 after the chosen normalization. Verify the product formula, character projections, integrality conditions and exact Artin action. A determinant formula in higher rank would need an independent lattice of units. The [integral Brumer–Stark theorem](https://arxiv.org/abs/2310.16399) and [explicit class field work](https://arxiv.org/abs/2103.02516) are baselines. The remaining proposed target is a construction in this model and an extension of explicit generators to other base fields. **Kill** if the output is only a real logarithm vector, fails the product formula, or has a larger stabilizer than the desired subgroup. Generating a desired class field requires an algebraic element and proof of its orbit and field, beyond the ideal relation.

**II.8 · Arithmetic Riemann–Roch and packing.** First demand an identification of the model degree with \(-\log\operatorname{covol} L\) in a fixed measure convention. Test the [Arakelov theta identity](https://reneschoof.github.io/arakelov.pdf) for a Euclidean lattice of rank n and dual \(L^*\),
\[
 \log\Theta_L(t)-\log\Theta_{L^*}(1/t)=-\log\operatorname{covol} L-\tfrac n2\log t,\qquad
 \Theta_L(t)=\sum_{v\in L}e^{-\pi t\|v\|^2}.
\]
For \(L=a\mathbb Z\) at t=1 the difference must be \(-\log a\), which tests sign and scaling. Prove invariance under integral basis changes before moving to ideal lattices with archimedean metrics. The local `incentre-lattices` example at [BrocotUnimodularLattices.lean 1217–19](../../../../../../incentre-lattices/studies/brocot-unimodular-lattices/BrocotUnimodularLattices.lean#L1217) only gives an SL₂ inverse. Theorem 3 below gives many nonzero kernel differences with multiplicity. Passing to Minkowski requires a measure/count approximation, the covolume normalization and a symmetric convex body. **Kill** any putative packing improvement that counts repeated differences as new short vectors or cannot recover the elementary \(2^n\det L\) threshold. A sphere-packing upper bound for all packings requires control beyond lattices.

## 10 · Class III · Three standalone proofs delivered

**Status.** [Standalone.lean](Standalone.lean) imports Mathlib only. [Lean receipt](evidence/standalone.log) lists `propext`, `Classical.choice` and `Quot.sound` for all three theorems and the ABC adapter. No imported challenge, repository solution, added axiom or placeholder. These are N1 **candidates for formal reuse**, ranked by direct use, generality and proof cost. The inequalities and trace identity have elementary derivations. I make no N2 originality or first-formalization claim. The local [math0 example, lines 6–17](../../../../../../math0/results/oeis-all-r-fuss-catalan-quasimodular/VerifyAxioms.lean#L6) uses a stricter constructive-core axiom budget in that particular project. These proofs do not meet that stricter budget. Neither external repository was modified. The inspected revisions were `bb2f250e2ebd0c4d0298f21e966a91a6d15c0ad6` for math0 and `e42a5c881bdf5a303e5479698123cbf64c2ecc7d` for incentre-lattices.

### 1 · A single ABC exponent gives both coprime Hall directions

@@stand:9-16@@
@@stand:39-42@@

Raise the real estimate at ε=1/m to the mth power, giving K=Bᵐ. Coprimality passes to the gap by subtraction. Apply the hypothesis to the smaller power and d. The radical divides xyd since \(x^3y^2d\mid(xyd)^3\). With c the larger power, \((xyd)^6≤c^5d^6\). Raise to the sixth power and cancel \(c^{5(k+6)}\). For k>0 this gives the gap exponent \(k/(2(k+6))\) in x. Under the off-list tower claim use n=k+4 and \(B=T_{10}(2^{15}(k+6))\). The proof works for k=0 but then gives no useful growth. **Kill gate** reject any adapter that accepts K=1 at m=6, since \(8+1=9\) and \(9^6>6^7\). Check both signs, x=y=1 excluded by d>0. The proof is an implication. No ABC bound was assumed as an axiom.

The separate integration test instantiates the standalone proof with the imported tower statement as its **explicit hypothesis**. This is the exact constant, including both powers.

@@off:28-36@@

### 2 · Finite trace energy with repeated ordinates

@@stand:78-80@@

Expand each squared complex norm as a product with its conjugate, distribute, and commute the finite sums. This is the equality of squared Frobenius norms of the two Gram matrices. It handles rectangular and empty arrays. **Kill gate** two identical one-entry unit rows give 4 on both sides, of which exactly 2 is index diagonal. Any distinct-value shortcut loses the other 2. This test also excludes an inference of simplicity from the equality.

### 3 · Quantitative finite quotient collisions

@@stand:103-107@@

For fibre sizes \(n_q\), \(\sum n_q=|s|\) and \(\sum n_q^2=|s|+\sum n_q(n_q-1)\), valid including empty fibres. Apply finite Cauchy–Schwarz against the constant vector. If \(|s|>|Q|\), two distinct points agree under π. For a quotient homomorphism their difference is a nonzero kernel element. **Kill gate** two fibres of size two give equality \(16=2(4+4)\). Unordered counting would fail. A bijection has zero excess so the strict size threshold cannot be relaxed.

[Independent checks](small_checks.py) use only integers, including pairs of integers for complex entries. The receipts give 2,630 cube-above and 600 square-above cases with minimum local K for that one triple, 8,517 test matrices and 25,389 quotient maps. A different K per triple cannot establish ABC. These tests supplement the Lean proofs.

## Decision and residual risk

Use the three finite results independently. Treat the large challenge as conditional pending the current checks and the remaining comparison work. The sharpest separate verification target is `AbcNumberFields.abcQTower` with a full dependency export. The most consequential semantic risks are quantifying over already-analytic data, admitting only GL-product transfers, and confusing prescribed lattice boxes with geometric modifications. Unfolding a predicate does not certify equivalence with a conventional definition. No inference here certifies all proofs in the repository, settles an additional open conjecture or certifies outside verification in progress.

# VERDICT: DOOR2_HARVEST_AND_UNLOCK_MAP_COMPLETE
