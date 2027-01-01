# Findings and dispositions

[Manuscript](borel-prognostics.pdf) · [Application ledger](verification/ARGUMENT.md) · [Source checks](verification/SOURCES.md) · [History](RESEARCH.md) · [Release](RELEASE.md)

The findings below concern the Borel classification. The preserved [earlier ledger](research/december/earlier-findings.txt) and [earlier obligations](research/december/earlier-applications.txt) describe a narrower claim. Their original decisions remain unchanged. Historical source hashes, including the successive standalone drafts D1–D3, are in [SOURCES.tsv](research/SOURCES.tsv). **P** denotes the supplied paper as hashed in [PROJECT.md](PROJECT.md). **L** denotes the original [Lean archive](BorelPrognostics.zip) identified in the project scope. This is a tracked author check. No independent referee report on P has been supplied.

## Earlier concerns with a bearing on P

<a name="h01"></a>

**H01. The spreadability assumption.** The [October audit](research/early/completion-audit-2026-10-26.txt) separated the minimum order under arbitrary selections from the null ideal under permutations. In that version equality of the whole permutation-only order remained open. Assuming all selections to obtain countable closure on the original space would leave a circle. Compare the [investigation](research/early/permutation-order-investigation.txt), [strict case](research/early/permutation-strict-comparison.txt) and [subsequent equality argument](research/early/permutation-full-equality.txt). In P, F2 and N1–N3 are first applied on co-infinite coordinate copies. L1–L3 handle global nullity. M1–M4 then prove equality and domination without global spreadability. M5 uses the resulting equality to remove the assumption and only then proves global closure. **Resolved in P.**

<a name="h02"></a>

**H02. The constant term of the Hilbert-space basis.** The earlier [full-preorder text](research/early/full-preorder.tex) prompted the correction in the October audit. Products indexed by nonempty sets cannot span the constant. P lines 954–955 give the mean-zero assertion and add the constant separately. M2 checks the bound on the mean-zero part before introducing the constant contribution $u^2$. **Incorporated.**

<a name="h03"></a>

**H03. F1 and B1–B4 of the earlier release.** The [old proof](research/december/bias-selection.tex) took the bias comparison representation as a hypothesis. Its A1–A6 only cover the selection step. The old decision was correct for that conditional claim. The four additional checks for P have been carried out separately.

| Previous open premise | Check for the present paper | Disposition |
|---|---|---|
| B1, binary exchangeability | N3 gives the compactness, sampling and cylinder-determination argument inside the model containing the codes. | Proved in the argument for P. |
| B2, compression | S1 verifies a published full-semigroup formulation and the exact restricted graph. N2–N3 check the defect and the objects that transfer. | Published input matched, including completeness of the omitted section. |
| B3, simultaneous matching | M1 constructs paths and colors before fixing the probability. M2–M3 verify the estimates, finite generators, label weights and both endpoint laws. | Uniform conclusion established directly. |
| B4, reconstruction | R1–R4 verify the two comparison directions, null tests and recovery of arbitrary bias sets. C1 and L3 address the uniformity and coding concerns. | The conditional input of the old release is discharged for P. |

The separate questions about other spaces and models in the parent project do not enter P. No older verdict or certificate has been reapplied to a changed proof.

<a name="h04"></a>

**H04. F2, exchangeability and (P6).** In a mixture a conditional comparison can depend on the data. The requirement in Definition 1.1 uses the same relation on every section. X2 computes both mixtures, including the example with two atoms in §9.3. The paper never invokes exchangeability to prove (P6) for such a mixture. C2 applies the product formula to a single bias before intersecting the relations. **Resolved by maintaining the distinction.**

<a name="h05"></a>

**H05. Additivity with no choice.** [D1](research/drafts/01-first-standalone.tex) mentioned countable additivity without qualification in its abstract, although its lines 69–74 already limited the internal convention to coded operations. [D2](research/drafts/02-choice-correction.tex) changed the abstract and conventions, restricted the countable operations and added Corollary 8.8. [D3](research/drafts/03-citation-layout.tex) and P subsequently changed the presentation of the matching citation. Comparing the three consecutive TeX diffs locates the later changes at the beginning of §7.1. The [choice note](research/december31/savage-totality-and-zf-sigma-additivity-boundary.md) explains the problem. In P and this verification, only an actual supplied or constructed sequence of codes is used for the ZF proof. R5 separately supplies such a sequence under countable choice for sets of reals. **Corrected upstream in P.** No assertion that this is the weakest sufficient choice principle is needed.

## Checks on the supplied edition

<a name="p01"></a>

**P01. Kernel codes outside the inner model.** An integral formula for old parameters alone would leave the new sections untreated. C1 checks the rank argument of lines 268–288 and supplies another proof by recursion on finite lists of code nodes. In the latter proof finite inclusion and exclusion always decreases the list rank. In L2–L3 only one fixed section needs a cover at a time. The exceptional event is the single coded kernel test. **Resolved.**

<a name="p02"></a>

**P02. Transfer of an orbit injection.** An injection on the old reals, viewed literally as a set of pairs, would have the wrong domain. P lines 628–637 transfer the coded partition and its image and saturation identities. S1 and N3 verify those exact assertions. The [direct argument](verification/ORBIT.md) also constructs the injection on all boards of the coded saturation in ZF. **Resolved.**

<a name="p03"></a>

**P03. Overlap, finite pasting and multiplicities.** The two events need not be disjoint. F1 proves the finite pasting identity with only within-family disjointness. In N2 even ties in the ranks allow a weak bound on a nonwinning track. Six tracks give enough patterns to cancel one group and leave a second. The five-track two-copy version would fail the pair count. This does not rule out other arguments with fewer tracks. The [alternative shortenings](research/december31/two-local-proof-shortenings.md) are optional. **Resolved using the version actually printed.**

<a name="p04"></a>

**P04. One matching across all biases.** The cited single-measure conclusion alone would not justify an exchange of quantifiers. M1 proves local edge stabilization within a stage, then estimates the exceptional vertices of the liminf over stages separately for each probability. M3 deals with overlap on the two labels, including the factor of two for translated covers. The uncovered sets omit both endpoint atoms. **Resolved.**

<a name="p05"></a>

**P05. Reconstructing an arbitrary parameter set.** A proof that unions the null singleton tests over all missing biases is invalid without a closure principle. The event at lines 1240–1248 is one coded event and (P6) is applied to each of its sections. The unknown $P$ itself is never used as a Borel parameter. R2 separately checks that the target mass at the endpoints vanishes. **Resolved.**

<a name="p06"></a>

**P06. Reading conventions for three sentences.** These are clarifications for the unchanged source pair.

- Lines 201–204 describe Luce and Narens, Theorems 5 and 6, as a combined route. The hypotheses on the joint order belong to Theorem 5. Theorem 6 constructs the product algebra and, given the law, the finite product measure. S4c and X4 separate both from the uniqueness claim in Theorem 7.
- Line 1309, on selecting one bias by totality, is in the nontrivial case. Taken in isolation it misses the empty set. Corollary 8.5 and lines 1300–1305 give the correct qualification.
- Line 1423 compares the zero-one values at each $p$ **in $P$**. Without the restriction the assertion fails for a missing singleton test versus the empty set. The preceding words of line 1422 and the target of the quotient specify this restriction.

These readings are used throughout the verification. They change no statement of a theorem. Both supplied files are retained with their original hashes.

<a name="p07"></a>

**P07. Scope of the finite examples.** An ordinary real product representation on all finite repetitions gives uniqueness by the signed logarithm comparison in X4. It does not give existence on the Borel algebra. X3 verifies the counterexample under a free ultrafilter and X4 keeps the ordered-field example on the finite algebra. **Resolved with the hypotheses in §9.**

## Companion evidence

<a name="l01"></a>

**L01. Initial source availability.** The earlier source snapshot ending at `e056c514` had no Lean project. [The subsequent study import](https://github.com/elliotglazer/prognostics/commit/07d67339c0e4601ef35cef5a06451d22f65e6686) contains the original Borel distribution. Its [ZIP](BorelPrognostics.zip), [unpacked files](BorelPrognostics/README.md), [internal manifest](BorelPrognostics/SHA256SUMS) and [historical check](BorelPrognostics/Verification.txt) are here. The build snapshot agrees with all 97 Lean files in the distributed ZIP. **Source recovered.**

<a name="l02"></a>

**L02. Classical formalization and the choice-free argument.** L treats the earlier Borel classification in the ordinary Mathlib setting. Its transitive axioms include classical choice. It cannot serve as a formal proof in ZF that arbitrary unions of individually codable events are codable or that choice can be removed from the paper. The [declaration audit](verification/lean/README.md) checks the actual ranking arguments, support and product predicates, universal comparison, bijection and restrictions to measurable events. C1–X4 are the separate verification of P. **Scopes separated.**

<a name="l03"></a>

**L03. Working files and released files.** The 27 extra mathematical modules and 10 research probes in the [companion handoff](research/lean/README.md) are outside the pinned project. The original aggregate entry point and example belong to the release archive. They were not replaced by the entry point for a larger forcing development. **Deliberate scope boundary.**

<a name="l04"></a>

**L04. Declaration counts and the two generated entries.** The [original project replay](verification/lean/original/README.md) distinguishes 1,583 module entries from 1,576 names. Seven repeated theorem statements have the same proof in this project. The two entries outside kernel replay are the compiler-generated recursive implementations of `Matching.Partial.before` and `OrbitQuota.chain`. They are recorded explicitly in the [results](verification/lean/checks.txt). They are not unproved hypotheses. Lean checks the safe definitions, and the library-wide dependency check found only the three standard axioms identified in [V4](verification/COMPUTATIONS.md). **Reproduced on this build.**

## Document checks

<a name="d01"></a>

**D01. Two binary representations of the PDF.** The delivered PDF and the TeX compiler output have different byte lengths. Rebuilding at the recorded epoch reproduces the historical compiler digest. The supplied artifact has its own unchanged digest. The extracted layouts and every one of the 21 page renderings agree. See [reproduction details](verification/COMPUTATIONS.md). This tests correspondence of visible content at the recorded resolution and does not assert that all PDF metadata or object streams agree. **Resolved by retaining the supplied PDF.**
