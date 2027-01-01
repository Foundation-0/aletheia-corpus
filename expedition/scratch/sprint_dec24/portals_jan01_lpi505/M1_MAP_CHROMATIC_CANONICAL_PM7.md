# M1 map: Chromatic-7, canonical models, and Post-Millennium #7

## Scope and evidence boundary

Phase-1 discovery only. No Grok use, no Lean or R4 boilerplate, and no Mathlib `lake build` was run. Sources were read as text and source files. Downloaded artifacts are under `raw_t0/`. This file is the required map `M1_MAP_CHROMATIC_CANONICAL_PM7.md`.

Claims are separated from checks below. A recorded log is not a fresh replay. A source file without `sorry` is not a kernel verification. The exact Python probe uses only `int` and `Fraction` arithmetic.

## Findings at a glance

| Target | Claim | Exact checkable core | Remaining gap | Audit priority |
|---|---|---|---|---|
| Chromatic-7 | The plane has chromatic number 7 | Tiling arithmetic, spindle combinatorics, SAT source and manifest | No explicit finite 7-chromatic graph; transfer theorem and generated certificates need independent audit | 2 |
| Canonical model | A canonical AD model refutes the HOD conjecture from extendibles | Definitions and relative formal statements in ordinal-determinacy | Theorem 3.10 is self-described as vague; prose to Lean correspondence is unverified | 1 |
| Ordinal determinacy | Determinacy on every ordinal and ordinal UA | Recorded three-kernel exports with negative controls | Large-cardinal existence and consistency are assumptions; full replay was not run here | 1 |
| Post-Millennium #7 | Which of five computational worlds we inhabit | Shannon counting and P subset P/poly over FinTM2 | PKE and two cryptographic reductions remain hypotheses; no world is identified | 3 |

The leading anomaly is the canonical-model claim. A refutation of a central inner-model conjecture rests on a theorem the author calls “somewhat vague,” while the accompanying formal work proves relative statements under a Vopěnka-cardinal premise. This needs an independent mathematical audit before any cross-pollination claim is treated as established.

## 1. Chromatic-7

### 1.1 Claimed proof architecture

The manuscript states Theorem 1.1 at `raw_t0/n1_chromatic7/text/chromatic7_real.txt:24`. Its upper bound is the Isbell seven-color tiling. Its lower bound has these steps:

1. Start with an arbitrary proper six-coloring.
2. Apply the external transfer theorem [34, Theorem 1.3], restated as Theorem 5.1 at lines 638–641, to obtain a weak measurable six-coloring.
3. Construct a stationary regular closed cover using Theorem 5.3 at lines 645–650.
4. Encode local boundary configurations as monadic SAT problems. Proposition 8.1 at lines 1677–1690 gives a one-sided refutation guarantee.
5. Exclude sixfold points in Theorem 10.1, then use the Book and Band computations to obtain Corollary 27.2 at line 7148 and the Ribbon Theorem 29.1 at line 7640.
6. Split into a winding-number obstruction and an icosahedral positive-curvature obstruction. The conclusion is at lines 12111–12120.

The arbitrary-coloring step is therefore not proved by the 248-page manuscript alone. It depends on the earlier transfer paper.

### 1.2 Finite obstruction check

Corollary 4.1 at lines 457–466 derives a finite seven-chromatic unit-distance graph by de Bruijn–Erdős compactness. Line 466 says explicitly: “This argument gives no explicit witness or upper bound on its size.”

Consequently:

- Moser's spindle supplies an exact four-chromatic finite core, not a seven-chromatic witness.
- de Grey, Heule, and Parts supply finite lower-bound obstructions for five colors, not the claimed six-color exclusion.
- No explicit finite seven-chromatic graph or vertex list is supplied in the manuscript or cached supplement.
- The finite-graph corollary is a consequence of Theorem 1.1, so it cannot independently validate Theorem 1.1.

### 1.3 Exact adversarial probe

Files:

```text
chromatic7_exact_probe.py
chromatic7_exact_probe.out.json
```

Run:

```bash
python3 -I -B chromatic7_exact_probe.py
```

The probe represents points as `(a,b)` meaning `(a*sqrt(3),b)`. All distances and dot products are rational. It checks Proposition 3.1 rather than assuming its arithmetic.

Observed results:

- `|2-omega|^2 = 7` and the shortest same-color displacement has squared length `21/4`.
- The claimed gap endpoint has squared length `7/4`, so the endpoint is `sqrt(7)/2`.
- All six shortest displacement classes have exact polygon distance squared `7/4`.
- Enumerated classes with quadratic-form value 3, 4, or 7 have larger exact distances.
- The supporting-half-plane maximum dot product is exactly zero.
- Closed hexagons have three antipodal vertex pairs at distance one. The lexicographic boundary rule excludes selecting both endpoints in all three checks.
- Eighteen sample translation checks preserve the selected nearest center.
- The abstract Moser-spindle graph has 7 vertices, 11 edges, zero proper 3-colorings, and 384 proper 4-colorings.

The probe found no arithmetic counterexample to the tiling lemma. It does not check the lower-bound proof, the SAT encoding, or the geometric case split. The spindle check is combinatorial; it does not reconstruct the standard radical coordinate embedding.

Probe SHA-256:

```text
5839f182a8a9fc179eaa6306da305caf6399b391bed3877f812c756eff5591be  chromatic7_exact_probe.py
ba57dac8e192ea4b43da6e98233045f12e426b269f5a20ee11d799bb5450733a  chromatic7_exact_probe.out.json
```

### 1.4 Source and computation audit update

The initially cached comparator file `raw_t0/n1_chromatic7/oai/lean/ComparatorChallenges/PlaneColoring.lean` is only a placeholder with `sorry`. That stale artifact is not the whole repository state.

The pinned repository commit `c2ab1aacf3956511db957253dc2a81f987ce529a` was queried directly. The downloaded solution `oai/Erdos508.lean` transports the theorem from `OAI.Geometry.PlaneColoring.Main`; it is not a `sorry` stub. A recursive import fetch obtained 568 static PlaneColoring Lean files. No `sorry`, `admit`, `axiom`, or `sorryAx` declaration was found in those static files.

Five imports are generated files and return 404 in the repository:

```text
Pipes/CertRaw/Jobs.lean
Band/CertificateData.lean
Parity/Verified/Jobs.lean
Sixfold/Cut/Jobs.lean
Sixfold/TileVerified/Jobs.lean
```

The generator documentation at `oai/generator/lean/scripts/plane-coloring/README.md:21–28` says the build generates these certificates and writes them under `.lake/build/plane-coloring`. Thus the static source is substantial, but the top-line theorem was not elaborated in this Phase-1 run. The generator source was downloaded for direct reading; no build command was run.

The computational supplement is now present at `raw_t0/n1_chromatic7/verification/`. All 30 entries in `original.sha256` passed `sha256sum -c`. The recorded `verification.log` ends in `OK` and reports 20 minutes 40.4 seconds. This is a recorded result, not a fresh replay. Appendix A at lines 12223–12243 describes the same supplement and acceptance criterion.

The load-bearing audit questions are:

1. Does the earlier transfer theorem actually cover arbitrary color classes in ZFC?
2. Does every geometric configuration satisfy the fan and table hypotheses used by the generators?
3. Does each `False` answer carry a valid checked clause core under Proposition 8.1?
4. Do the generated Lean certificates match the Python and Rust computation?
5. Can an independent implementation reproduce the Book digest and the final Band assertions?

### 1.5 Recursive why-peeling

| Peel | Question | Answer from evidence |
|---|---|---|
| L1 | What is claimed? | Exact chromatic number 7 for arbitrary plane colorings |
| L2 | What reduces the problem? | An external arbitrary-to-weak-measurable transfer theorem |
| L3 | What is computed? | Local SAT exclusions and finite Book/Band tables |
| L4 | What remains geometric? | Regular-cover persistence, two obstruction arguments, and coverage lemmas |
| L5 | What is independently checked here? | Tiling arithmetic, spindle combinatorics, source presence, and supplement hashes |
| L6 | What is still not established? | A fresh end-to-end proof replay and an explicit finite seven-chromatic witness |

## 2. Canonical models and ordinal determinacy

### 2.1 Claims in the Berkeley manuscript

`raw_t0/n1_canonical_det/text/CanonicalModel.txt` records a December 31, 2026 manuscript by the Berkeley Inner Model Theory Group. Its main claims are:

- Construct an inner model `N` satisfying AD, with `omega_1` supercompact in `N` and theory invariant under set forcing.
- Make large cardinals above the first extendible absolute to `N`.
- Refute the HOD conjecture from a proper class of extendible cardinals in Theorem 3.11 at lines 865–890.

The definition of canonical sets uses invariance of `j(S)` under stationary-tower generic ultrapowers. Definition 2.1 is at lines 94–103 and the invariance theorem is at lines 115–127. The model is built by closure under canonical sets and club-filter predicates in Definition 2.2 at lines 105–113.

Theorem 3.10 is introduced at lines 857–862 with the words “We state the next theorem somewhat vaguely.” This is a direct evidence boundary, not an independent refutation of the theorem.

The AI statement at lines 893–965 says the main contribution is a definition produced through conversations with GPT-6.3 Astra. It also records dependence on recent preprints and unpublished notes. These facts increase the need for independent review; they do not themselves falsify the mathematics.

### 2.2 Bare structural operators

| Domain label | Structural operator after stripping labels |
|---|---|
| Canonical set of ordinals | Invariance of a set under a family of generic ultrapower embeddings |
| Galvin–Hajnal least function | Selection of a least representative at a fixed rank |
| Inner model `N` | Iterated closure under invariant sets and filter predicates |
| Poveda forcing | Recovery of a generic filter from countable elementary substructures |
| Sealing and absoluteness | Persistence of canonical images under forcing |
| Weak extender model | Approximation and cover properties giving inner-model rigidity |
| Determinacy game | Existence of a winning strategy for a length-omega game |
| Referee game | Strategy existence when a referee may make legal choices |
| Ultrafilter comparison | Internal comparability of countably complete measures on ordinal domains |
| Graph law in `Review.lean` | A unique joint measure with prescribed marginals and conditional families |

The ordinal-determinacy abstract at `raw_t0/n1_canonical_det/hexagon_2612_11755v3.html` claims a countable transitive ZFC model `W` from a Vopěnka cardinal, ordinal-definable determinacy in `W`, dependent choice and Taranovsky's axiom in `D=N^W`, ordinal UA in `D`, and failure of comparison in `W` at measurable cardinals.

### 2.3 What the formal source actually checks

The downloaded `od_v3/full/lean/V3Becker/Review.lean` defines `NewOpening` and proves `with_opening` from `Standard.StructureVopenka Ω`. The `v3.0.0` tag resolves to commit `945131d4bd17d50454a94099e61a6e927960883f`, matching the repo-scout report. Its statement includes the canonical-model identification, ordinal UA, failure of arbitrary UA, game conclusions, and the forcing-invariant inner model.

The recorded file `od_v3/audit/verification/Corollary243.txt` lists only `propext`, `Classical.choice`, and `Quot.sound` for three roots. `od_v3/audit/verification/cases.tsv` records proof and deliberate-corruption hashes for nine export cases. `VERIFICATION.md` reports acceptance by Lean, Doppio, and Nanoda and rejection of the corruptions.

These are recorded verification results. No fresh kernel replay was run. The same verification file states the limits:

- The Vopěnka-cardinal existence premise is not proved.
- The syntactic consistency inference is not proved.
- Several written examples and deductions are outside the formal claims.
- Stored dependency summaries omit dependencies at 121 declarations in the final joint selection, although explicit walks and exports agree.
- Mathematical review is still needed for prose-to-Lean correspondence.

The Berkeley manuscript itself has no formalization in the examined cache. The ordinal-determinacy formalization should not be cited as a formal proof of every Berkeley prose claim.

### 2.4 Recursive why-peeling

| Peel | Question | Answer from evidence |
|---|---|---|
| L1 | What is the headline? | A canonical universal AD model and a HOD-conjecture refutation |
| L2 | What is the new object? | Canonical sets selected by generic-embedding invariance |
| L3 | What gives rigidity? | Stationary towers, Poveda forcing, approximation, and cover |
| L4 | What gives determinacy? | Universal Baireness, AD+, and the referee-game axiom |
| L5 | What is formalized? | Relative ordinal-determinacy statements under an explicit large-cardinal premise |
| L6 | What remains open? | The vague universality statement, prose correspondence, and independent consistency review |

### 2.5 Cross-pollination with the local corpus

Queries against `cartography/epistemic_rag.sqlite` found 2,070 nodes. Searches for `Batzoglou`, `Taranovsky`, `Vopenka`, `determinacy`, `ultrapower`, `supercompact`, `extendible`, and `CanonicalModel` returned no relevant nodes. The canonical-determinacy cluster is not indexed there.

The local Boolean-actor record concerns a two-operation Boolean-relation actor. It has zero graph edges in the current database. Its claimed links to Foundation-0 and the P1+P2+P4 restriction are not substantiated by graph edges.

The available Foundation-0 `definition` snapshot concerns adelic models, valued modules, rank modules, and height lattices. Its domain is number theory, not inner-model theory. The shared vocabulary of matrices and rigidity is not enough to claim a mathematical convergence.

There is one precise structural comparison worth preregistering:

1. Canonical sets are fixed by invariance under all relevant generic embeddings.
2. The Boolean actor preserves NOR and relational composition while fixing a membership generator.
3. The ordinal graph law asks for a unique coupling with fixed marginals and conditionals.

All three are rigidity questions for structure-preserving maps. This is a structural hypothesis, not a proved cross-pollination.

There is no literal `I_1` content in the Berkeley or ordinal-determinacy sources. The Berkeley AI statement discusses `I0`, a different large-cardinal notion. `Review.lean` also uses `I₀` for a forcing-invariant inner model, creating a naming collision that must be kept explicit.

The local adversarial audit of the Boolean actor reports an existential equivalence, a counterexample to the literal Kuratowski-pair-only recipe, and failure of the full-algebra variant. It provides no consistency proof for `I_1`. Those limits carry over to any proposed bridge.

## 3. Post-Millennium Problem #7

### 3.1 The actual problem

Baez's page is titled “Which Computational Universe Do We Live In?” The extracted text is at `raw_t0/n1_pm7/text/baez_pm7.txt`.

At lines 563–568, Baez says a proof in Lean is not a solution, though it can be a step toward one, and names the seventh problem. At lines 597–642, he says the problem is open-ended, the universes are described informally, and finding the right definitions is part of the challenge.

The five worlds are Algorithmica, Heuristica, Pessiland, Minicrypt, and Cryptomania. The mathematical task is to define the relevant computation and cryptography notions, establish the reductions between them, and determine which world is actual. A partition theorem over uninterpreted flags does not answer that question.

### 3.2 Repository claim versus source

The repository problem file `raw_t0/n1_pm7/pmp/problems/p-vs-np-successor.md` says that nothing in `PvsNPSuccessor.lean` formalizes a classification among the five worlds. Its later “Current State” section lists substantially more material added in `Simulation.lean`.

The downloaded source gives two levels:

- `PvsNPSuccessor.lean:44–52` defines an abstract `ComplexityModel` with arbitrary predicates for P, NP, and P/poly.
- `PvsNPSuccessor.lean:394–406` defines `ImpagliazzoModel` with `hasAvgCaseNP`, `hasOWF`, and `hasPKE` as `Prop` fields. The three implication fields are assumptions of the structure.
- `PvsNPSuccessor.lean:430–466` proves exhaustiveness and pairwise disjointness by case splits and those assumed implications.
- `Simulation.lean:2226–2244` proves `P subset P/poly` over FinTM2 and instantiates `tm2ComplexityModel`.
- `Simulation.lean:2255–2272` gives concrete FinTM2 definitions of average-case NP easiness and one-way functions.
- `Simulation.lean:2276–2289` proves the worst-case-to-average-case bridge.
- `Simulation.lean:2295–2305` still takes `hasPKE`, `pke_implies_owf`, and `owf_implies_not_avgCaseNP` as explicit hypotheses.

The concrete update matters. It is inaccurate to say that all OWF and average-case notions are bare flags in the latest source. The remaining gap is narrower but decisive: public-key encryption and the two cryptographic reductions are not proved, and no actual world is selected.

### 3.3 Exact checkable core

The self-contained mathematical core is:

1. Shannon's counting lower bound for Boolean circuits.
2. Circuit encoding and evaluation lemmas.
3. `NPNotInPPoly` implying `PNeNP` using `P subset P/poly`.
4. The FinTM2 simulation infrastructure and the concrete worst-case-to-average-case bridge.

These are useful formal components. They do not define a complete PKE scheme, prove the two reductions, or solve Baez's open-ended classification problem.

### 3.4 Recursive why-peeling

| Peel | Question | Answer from evidence |
|---|---|---|
| L1 | What is asked? | Which computational universe we inhabit |
| L2 | What is formalized abstractly? | Five labels and a conditional partition |
| L3 | What is grounded? | FinTM2 time, circuits, average-case easiness, and OWF predicates |
| L4 | What is proved? | Counting bounds, P subset P/poly, and one average-case bridge |
| L5 | What is assumed? | PKE and the two cryptographic reductions |
| L6 | What would solve the problem? | Accepted definitions, proved reductions, a determined world, and refereed human-readable mathematics |

## 4. Cross-source convergence and non-convergence

| Shared shape | Chromatic-7 | Canonical/determinacy | PM7 | Assessment |
|---|---|---|---|---|
| Invariance under maps | Color comparisons across contacts | Canonical sets under generic embeddings | World reductions | Similar word, different mathematics |
| Finite certificates | SAT and Book/Band tables | Recorded kernel exports | Circuit and simulation proofs | Each needs its own soundness audit |
| Rigidity | Regular-cover geometry | Inner-model approximation and cover | Complexity-class reductions | No direct theorem transfer |
| Boolean/matrix operators | Monadic SAT variables | Coupling and measure matrices | Boolean circuits | Possible common formal toolkit only |
| Fixed generator | Unit-distance rule | Membership-like canonical predicates | Membership in complexity classes | A preregistered comparison, not a convergence result |

The strongest legitimate cross-pollination is methodological: use exact finite checks to test the operational core, then separately audit the informal coverage theorem that connects those checks to the headline claim.

## 5. Forward Unlock Horizon

### U-1: Make the claim objects explicit

- Chromatic: obtain the earlier transfer paper and state its exact hypotheses and proof boundary.
- Canonical: replace the vague universality wording with a precise list of large-cardinal properties and prove each required instance.
- PM7: define PKE over the same FinTM2 model and state the two reductions as theorems rather than structure fields.

### U-2: Replay the operational cores independently

- Chromatic: run the 30-file supplement in a clean environment, then independently check the monadic SAT refutation cores and generated Lean certificates.
- Canonical: replay the ordinal-determinacy exports and map every prose theorem to a formal declaration, including exclusions listed in Section 25.
- PM7: prove `pke_implies_owf` and `owf_implies_not_avgCaseNP` over the concrete model, with negligible-error definitions checked against the cited literature.

### U-3: Test the frontier connection

- Construct an explicit finite seven-chromatic unit-distance graph or prove that the compactness witness can be extracted with a bound.
- Compare the canonical invariance operator with the Boolean actor only after both sides have precise carrier, map, and fixed-generator definitions.
- Use the PM7 concrete model as a test case for whether a five-world partition has any empirical or mathematical content beyond its assumptions.

## 6. Number-one frontier anomaly for ultra audit

**Audit target:** the Berkeley canonical-model refutation of the HOD conjecture and its use as a foundation for ordinal-determinacy claims.

Why this ranks first:

1. The claimed consequence is a refutation of a central conjecture, not just a new definition.
2. Theorem 3.10 is expressly introduced as vague at `CanonicalModel.txt:857–862`.
3. The main definition is documented as AI-assisted at lines 893–965.
4. The related formal source proves relative statements from `Standard.StructureVopenka Ω`, not the existence or consistency of that premise.
5. The local RAG has no indexed canonical-determinacy cluster and no substantiated edge to the Boolean `I_1` thread.

Requested audit tests:

- Formalize Theorem 3.10 as a finite list of precise statements and identify every additional hypothesis.
- Check the HOD refutation without using any unproved universality shorthand.
- Verify that `D=N^W` in the ordinal paper is the same object as Berkeley's `N`, including all filter predicates.
- Separate `I0`, `I_1`, and the local `I₀` inner-model notation.
- Reproduce the recorded kernel exports and deliberately corrupt one load-bearing declaration.
- Reject any cross-pollination claim that relies only on shared words such as rigidity, matrix, or canonical.

The Chromatic-7 claim is the second audit target because its arbitrary-coloring transfer and generated certificate chain can be tested independently, and its finite-witness corollary is explicitly nonconstructive.

## 7. Artifact ledger

```text
94b692e32940f7e57da8c3af112f0c4b61b4dee55017efe703f54351376d7c75  raw_t0/n1_chromatic7/chromatic7_real.pdf
38985d00d6b03c4cf0c4bbd7b2570bc8d50bf9983b71dc003dcc99448acdd307  raw_t0/n1_canonical_det/CanonicalModel_12_31_2026.pdf
db6462957cfa642957fffc4c248ab2c2d1ba895b583d58fb7d4af856c7d69f58  raw_t0/n1_canonical_det/od_v3/full/lean/V3Becker/Review.lean
47b6a470083fde19846c519797fd6d2fa9b2234c38e5140eb389e8aeb46ae152  raw_t0/n1_pm7/baez_pm7.html
0a6f2996c79293830884f17e2e4e457288d49f48cbcdb05fa165d8cdc880cb6b  raw_t0/n1_pm7/pmp/lean/PostMillenniumProblems/Complexity/PvsNPSuccessor.lean
e3b9203de93a010b2a7d9baf55f0972e9311eb59fc989a5e9bad36c896497a5d  DISCOVERY_MAP_N1_CHROMATIC_CANONICAL_PM7.md
613bd3ccfb6f120163e359ee6bdb44d254925d30ea3e1e520516f14dab7ffbe4  spherical_curvature_check.py
d951ddffd21dbf55b358487782f481299a2e6328081f7631ba7cf3420bbce1fb  spherical_curvature_check.out.json
```

Source URLs:

- `https://www.alphaxiv.org/pdf/2612.chromatic-number-of-the-euclidean-plane-is-seven`
- `https://math.berkeley.edu/~goldberg/Papers/CanonicalModel_12_31_2026.pdf`
- `https://hexagonmath.org/2612.11755v3`
- `https://github.com/SerafimBatzoglou/ordinal-determinacy/tree/v3.0.0`
- `https://johncarlosbaez.wordpress.com/2026/12/31/post-millennium-problem-7/`
- `https://github.com/Stratum-Research-Group/Post-Millennium.Problems/tree/main`

No publication, deployment, shared-system change, or Mathlib build was performed.

## 8. Cross-family sync addendum

The Neon N1 sync raises four points that change the audit wording, not the main verdict.

- Chromatic source presence is not a fresh kernel verification. The 404 for `Band/CertificateData.lean` is consistent with the generator documentation because that module is a build product. The comparator setting `enable_nanoda: false` does prevent a Nanoda-backed claim for this challenge. The required test is generator replay followed by kernel and axiom-closure checks.
- The sync's spherical values exceed the manuscript's limiting integer bounds because finite-s spherical triangles have positive excess. Lemma 44.4 displays 340/352, and Proposition 44.6 displays 352/356. `DISCOVERY_MAP_N1_CHROMATIC_CANONICAL_PM7.md:113–117` supplies the same edge lengths and small-s choices. Independent binary64 replay in `spherical_curvature_check.py` reproduces 354.5115/358.5067 at s=0.30 for Lemma 44.4 and 359.4432/359.0266 at s=0.20 for Proposition 44.6. It also reproduces the documented failure cases. The raw N1 script remains absent, so this is a numeric consistency check, not a proof or raw-artifact verification.
- `V3Main/Further.lean:44–52` proves `exact_remainder : NoMeasures W ↔ LowerBound W` under `Integration.Joint`. The open issue is the unconditional measurable-cardinal ceiling, not the existence of this equivalence. `from_literature` at lines 54–56 has the extra `BeckerLowerBound` premise, and the verification guide excludes that route from the joint check.
- No randomized-algorithm definition appears in the four downloaded PM7 Complexity files. This supports the sync's hold and adds to the already identified PKE and reduction hypotheses.

The recorded 33,771 declaration count and the 118–121 cached-dependency omissions remain reasons to prefer explicit dependency walks and fresh replay over a bare “triple-verified” label. The number-one audit target remains the precise universality and HOD-refutation chain.
