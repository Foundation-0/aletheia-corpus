# VERDICT: LPI423_EXCAVATED_PEELED_AND_WOVEN

**LPI-423** · `dtq1997/polygon-dissection` × `jihaoliu.org/2612.0205` · SOP-27 Why-Peel & Convergence Weaving
**Date:** 2026-12-29 · **Classification:** CPU-only, zero GPU, zero Lean builds · **Disk:** no clones (repo 149 MB > 50 MB threshold; captured via `gh api`)

---

## STAGE 1 — LOSSLESS T⁰ SYNTHESIS

### Portal 1: `dtq1997/polygon-dissection` (GitHub, Lean 4)

**Repo metadata (verbatim):** created 2026-12-21T17:06:11Z, pushed 2026-12-29T09:40:55Z, 38 stars, 2 forks, 4 open issues, ~149 MB (152,503 KB), language=Lean, default branch=`main` (ONLY branch — zero non-main branches), private=false. Description: *"Results on dissecting polygons into congruent parts. 收录关于等分多边形的结果."* Author `dtq1997` (Beijing, joined 2017-11-19, 16 public repos, 10 followers). 1,573 entries in git tree.

**Problem solved (verbatim from README + Lean source):** Dissecting regular polygons into *congruent* parts — parts are finite unions of closed convex polygons with pairwise disjoint interiors, mutually congruent under plane isometries (reflections allowed), parts may be disconnected.

**Exact theorem statements (verbatim from Lean source):**

- **Proposition 1** (`RegularPolygon/Three.lean`):
  `regularPolygon_three_congruent_dissection_iff (n : ℕ) (hn : 3 ≤ n) : (∃ (Q : Set Plane) (g : Fin 3 → (Plane ≃ᵢ Plane)), Polygonal Q ∧ (⋃ i, g i '' Q) = polygon n ∧ Pairwise fun i j => Disjoint (interior (g i '' Q)) (interior (g j '' Q))) ↔ n = 4 ∨ 3 ∣ n`
  → A regular n-gon admits a trisection into 3 congruent parts **iff n = 4 or 3 | n**.

- **Proposition 2** (`RegularPolygon/Four.lean`):
  `regularPolygon_four_congruent_dissection (n : ℕ) (hn : 3 ≤ n) : ∃ (P : Set Plane) (f : Fin 4 → (Plane ≃ᵢ Plane)), Polygonal P ∧ (⋃ i, f i '' P) = polygon n ∧ Pairwise ...`
  → **Every** regular polygon can be divided into 4 congruent parts. For odd n the proof is **nonconstructive** (OddFour module): fixes 4 isometries, reduces to finding a 1-regular spanning subgraph (perfect matching) of an infinite 4-regular graph (`Frame.X`, each vertex has 4 neighbors), where the source set must satisfy a finite semi-linear `Rule` (boolean combination of strict affine inequalities); `polygonize` (`OddFour/Cells.lean`) recovers the closed convex polygon union. Draws on Laczkovich 1990 circle-squaring equidecomposability techniques.

- **Pentagon.lean** (19,900 bytes): Fully constructive, Lean-verified dissection of the regular pentagon into 4 congruent parts via `prototype.txt` coordinates and 4 explicit isometries (identity, 144° rotation about `turnCenter`, reflection across symmetry axis, composition). Exact pointwise coverage including boundary + pairwise disjoint interiors proved in `EuclideanSpace ℝ (Fin 2)`.

**Explicit constructions (Python/C++ integer-verified, not Lean):** pentagon→4, heptagon→4, nonagon→4, dodecagon→9, octagon→6, decagon→8 (54 interior components/part, Issue #1 by Konstantin Knop, improving prior 242-component construction), decagon→6, decagon→12, plus a large `gallery/` of (n,k) dissections.

**Branches (SOP-9):** Only `main`. **PRs:** #2 open ("Cursor/readme dissection pictures 7281", body=null). **Issues:** #1 open (decagon-8, 54 components, Konstantin Knop, with embedded gzip payload + `restore.py` repro script); #2 open (= PR #2); #3 open ("Regular n-gon into 3n congruent equilateral polygons: a circular-arc chain extension"); #4 open (doc correction: README overstates "every 1-regular subgraph ↔ dissection" — actually need `Rule`/semi-linear condition + interior=1/exterior=0 counting; `finite.md` referenced in comments is missing from repo; **Lean kernel verification passes** — `#print axioms` shows only `propext, Classical.choice, Quot.sound`, no `sorryAx`).

**Key references (README):** Laczkovich 1990 (circle squaring); Beeson 2018 (equilateral triangle, no prime >3 tiles); Laczkovich 2020 (elliptic curves `y²=x(x-k)(x+3k)`, `y²=x(x+k)(x-3k)`, weak BSD → rules out primes p≡7 mod 24); Maltby 1994 (square trisection → rectangles); Yuan/Zamfirescu 2016 (5 parts); Maldonado/Roldán-Pensado 2022 (7,9 parts); Basit & Lángi 2024 (3 congruent disc-parts only when 3|n, cyclically permuted by 120° rotation); Patrakeev 2016/2017 (triangle into 5); Kuyanov 2024/2025 (SAT solver, hexagon into 5,7).

**SOP-10 Author-Graph Scan — `dtq1997` 16 public repos:**
| Repo | Lang | Stars | Highlight |
|---|---|---|---|
| `polygon-dissection` | Lean | 38 | **This portal** — congruent dissections |
| `li2-half-irrationality` | Lean | 7 | Li₂(1/2) irrationality formalization |
| `zeta2-zeta3-linear-independence` | Lean | 7 | ζ(2)/ζ(3) linear independence over ℚ |
| `Schwartz-5PointEnergyDLC` | Lean | 1 | 5-point completely monotone potential crowdsourced formalization |
| `spherical-configuration-ecology-I` | — | 1 | Spherical configurations |
| `Stokes-Matrix` | TypeScript | 1 | Interactive Stokes matrix / path algebroid visualizer (n×n, n=4) |
| `mirror-symmetry-atlas` | Python | 1 | Mirror symmetry interactive knowledge platform |
| `oai-math-722` | HTML | 3 | OpenAI math research achievements, Chinese translations |
| `open-math-os-harness` | Python | 1 | Sanitized math research harness + .skill/ packages |
| `claude-academic-config` | Python | 2 | Claude Code academic config seed pack (math) |
| + 6 Steam/gaming tools | Python/JS | 1–25 | `Steam-Library-Manager` (25 stars) etc. |

### Portal 2: `jihaoliu.org/2612.0205` — «Global Langlands reciprocity and functoriality over function fields»

**Metadata (verbatim from abs page):** Author: **Jihao Liu (刘济豪)**, Peking University, School of Mathematical Sciences. Posted v1 2026-12-28 08:49:52 UTC (2,596 pages), v2 2026-12-29 09:11:03 UTC (**396 pages**, rewritten shorter, new title). PDF SHA-256 (v2): `708dfe6a1a43134fd4fa054101f4718d486f440bb2e04ab5d19270e5ed1a3423`. **AI-generated:** first version written by AI system (agent: Danus_v6.3; base models: GPT 6.3-Astra + Opus 5.6; writing model: Opus 5.6). **Machine-verified: ✓ yes. Human-verified: ✗ no.** Stars: ★★★. Subjects: Number theory; Representation theory; General algebraic geometry. MSC: 11F70, 11R39, 14D24, 22E57. Keywords: Langlands functoriality, reciprocity, global function field, automorphic representation, excursion operator, Hecke eigensheaf, Whittaker coefficient, oper. Authorship is temporary; formalization explicitly welcomed as collaboration.

**Main theorems (verbatim):**

- **Theorem 1.2 (Functoriality):** Let X be a smooth projective geometrically connected curve over a finite field, function field F. G, H connected reductive over F, H quasi-split, r: ᴸG → ᴸH admissible homomorphism over W_F. π irreducible automorphic representation of G(A). U = closed points where G,H unramified, a trivial on inertia, π_v has non-zero vector fixed by hyperspecial maximal compact. Then ∃ irreducible automorphic Π of H(A) such that for any v∈U, Π_v has non-zero vector fixed by H(O_v) and **s_v(Π_v) = r_v(s_v(π_v))**. *No assumption on p, on types of G,H, or on ramification outside U. G need not be quasi-split, π need not be cuspidal, unitary, or generic.*

- **Theorem 1.3 (Reciprocity):** Let H be quasi-split connected reductive over F, ρ: W_F → Ĥ(Q_ℓ) ⋊ ∆ a semisimple parameter, U = points where H,ρ unramified. Then ∃ irreducible automorphic Π of H(A) with **s_v(Π_v) = ι[ρ(Frob_v)]_ss** for v∈U. If the centralizer of im(ρ) in Ĥ is finite modulo Z(Ĥ), Π can be chosen cuspidal.

- **Theorem 25.6 (Occurrence property — capstone):** For D quasi-split, simply connected, absolutely almost simple over F, U⊂X nonempty open where D unramified, δ: π₁(U) → Ď(Q_ℓ) ⋊ ∆ continuous with reductive Zariski-closure identity component and finite centralizer. Then **V_D(δ)^{K_D(U)} ≠ 0** — there exists a non-zero cuspidal function on D(F)\D(A) with compact support, invariant under D(O_v) for v∈U, on which any excursion operator S_{I,g,(γ_i)} acts as multiplication by g((δ(γ_i))_{i∈I}).

- **Theorem 25.5:** Same occurrence property for exceptional types G₂, F₄, E₆, ²E₆, E₇, E₈, ³D₄, ⁶D₄.

**Proof architecture (5 Parts, 25 Sections, 396 pages):**

| Part | Sections | Content |
|---|---|---|
| **1** | §2–3 | Attach Weil parameters ρ_π to automorphic reps; reduce Theorems 1.2/1.3 to Theorem 25.6 (occurrence property) for simply connected, absolutely almost simple groups via Eisenstein series + passage to simply connected cover of derived group |
| **2** | §4–9 | **Classical groups** (types A,B,C,D except triality D₄). Start from GL_n cuspidal reps [Laf02], reach D by residues of Eisenstein series, descent, theta lifts (as in [Hu26d] for split groups). Non-zero Whittaker integrals → find one function fixed by D(O_v) at ALL unramified places simultaneously (Lemma 4.3). Type C via theta lifts preserving level |
| **3** | §10–12 | **KEY NOVELTY — Whittaker coefficient specialization.** Prove Whittaker coefficient does NOT change under specialization in ANY characteristic, also when D is NOT split (Theorem 12.9). Prior wall [Hu26c]: only split D when p ∤ \|Weyl group\|, via non-degenerate invariant form on Lie algebra. New mechanism: change of Whittaker coefficient measured by a complex on affine space of Higgs fields φ (sections of dual of adjoint bundle twisted by canonical bundle L with poles at level-structure places); show complex is zero. In positive characteristic, φ may annihilate Lie algebra of a Borel subgroup NOT defined over the function field → move several Hecke modifications to one general point x₀, consider Chern class c of adjoint bundle at x₀; at φ only the closed set of modifications where φ stays regular contributes (Lemma 10.10); since Borel not defined over function field, φ does not vanish at x₀ on this set, forcing c=0 there, so cup product with c is zero at φ; but the component supported where all modifications are at x₀ is a non-zero endomorphism of a representation of the dual group (Lemma 10.12) → complex is zero at φ (Theorem 10.13). Remaining Higgs fields form one orbit of a unipotent group; compute cohomology with compact support (Prop 12.8) |
| **4** | §13–20 | **Hecke eigensheaves for varying D₄ and E₆ in characteristic zero.** Twisted bundles, nilpotent singular support, moving legs, generic opers, critical level. Existence AND uniqueness of simple perverse Hecke eigensheaf for local system with reductive monodromy and finite centralizer, for non-constant triality D₄ or non-constant quasi-split E₆ (Theorem 20.3). Extends [GR25] (constant groups) via oper structures [Ari16]/[BD]. Frobenius acts because simple perverse eigensheaf is determined by local system up to isomorphism |
| **5** | §21–25 | **Exceptional groups, triality, main theorems.** Lift X and δ to characteristic zero (any p, any ramification); glue lifted curve to another curve; deform union to smooth projective curve C where parameter is everywhere unramified and Frobenius still acts (Prop 21.12). Specialize Hecke eigensheaf for C to the union, pass to lifted curve by direct image over all gluings, specialize to eigensheaf F for X. Alternating sum of Frobenius traces on stalks of F = function f_F on bundles on X. If f_F ≠ 0, yields non-zero cuspidal function with excursion operators acting through δ (Prop 25.2). Control f_F by Whittaker coefficient W(F): tr Frob W(F) = Σ_ε ±f_F(E_ε) over Frobenius-fixed ε∈{0,1}ⁿ. Direct image over gluings multiplies trace by non-zero number (Prop 24.3). Theorems 25.5/25.6 close the occurrence property → Theorem 1.3 → Theorem 1.2 |

**Prior wall broken (verbatim from intro):** Semisimple parameters were known automorphic ONLY for: (1) H = GL_n [Dri80, Laf02]; (2) H split, p>3 if G₂/F₄ factor, p>5 if E₆, p>7 if E₇/E₈ [Hu26b,c,d]; (3) H split semisimple, ρ irreducible and everywhere unramified, p satisfying [AGK+20, §14.4.1, §D.1.1]. **This paper removes ALL restrictions: all quasi-split groups, all characteristics, all ramification.**

**Companion code/Lean:** None linked ("Links: none"). Formalization explicitly invited ("Formalization is also very welcome and can count as collaboration").

**SOP-10/18 Outbound-Link & Author Scan — `jihaoliu.org`:**
- **336 liuxiv entries** (AI-assisted papers, May–Dec 2026), including:
  - `liuxiv:2612.0261` «A finite K3 group that does not embed in the Monster» (42 pp, answers Oguiso–Zhang–2011 Q1.9 negatively)
  - `liuxiv:2608.0001` «The equality case of Ehrhart's volume conjecture» (★★, human-verified ✓, arXiv:2608.01040)
  - `liuxiv:2609.xxxx` «Non-hyperlinear groups exist» (★★★, superseded by joint arXiv:2609.37761 with Alekseev & Thom, human-verified)
  - `liuxiv:2607.0001` «Syzygy bundles on Picard rank one varieties need not be stable» (answers Sarkar–2026 Q1.1 negatively)
  - `liuxiv:2606.0001` «Factorial asymptotics of the Matryoshka numbers» (proves Kotěšovec conjecture, human-verified ✓)
  - `liuxiv:2605.0001` «On a conjecture of Esser, Totaro, and Wang» (disproves Conjecture 7.4/7.10, verified by Louis Esser)
- Site sections: «Exceptional del Pezzo surfaces», «MMP in positive and mixed characteristic and for foliations», «Resolution of singularities: It's not over»
- ~80 arXiv links on homepage (2017–2026), Zenodo records, Google Scholar, collaborators at PKU/BICMR, Northwestern, Utah

**Key dependencies cited:** [Laf18] V. Lafforgue (Chtoucas pour les groupes réductifs, JAMS 2018); [Laf02] L. Lafforgue (Chtoucas de Drinfeld, Invent. 2002); [Hu26b,c,d] Hu (split groups, large char); [GR25] Gaitsgory–Rozenblyum (eigensheaves, constant groups); [AGK+20] Arkhipov–Gaitsgory et al.; [BD] Beilinson–Drinfeld; [Ari16] Arikawa (opers); [Dri80] Drinfeld.

---

## STAGE 2 — LAW-5 STAGE A→B BARE-OPERATOR DISTILLATION & SOP-19 INTERPOSITION

### Stage A (domain-labeled) → Stage B (bare operators)

**Portal 1 (polygon-dissection) bare operators:**
1. **Piecewise-isometric decomposition**: partition of a compact convex body into finitely many convex polyhedral cells, transported by a finite group of isometries
2. **Congruence-invariant obstruction**: necessary conditions on (n,k) for congruent k-part dissection of regular n-gon (arithmetic: n=4 ∨ 3|n for k=3)
3. **Perfect matching on infinite regular graph**: reduce existence of dissection to 1-regular spanning subgraph of infinite 4-regular graph; semi-linear selection rule (finite boolean combination of strict affine inequalities) constrains which matchings are realizable as polygonal dissections
4. **Equidecomposability / valuation obstruction** (Laczkovich circle-squaring lineage): discrepancy bounds, invariant measures
5. **Constructive coordinate certificate**: explicit rational/coordinate prototype + integer-arithmetic verification script

**Portal 2 (jihaoliu Langlands) bare operators:**
1. **Parameter-to-representation correspondence**: map from Galois/Weil-side semisimple parameters to automorphic-side representations preserving local Satake data at unramified places
2. **Reduction to simply-connected almost-simple factors**: Eisenstein series + derived-group cover peel general reductive → simple building blocks
3. **Invariant-under-specialization proof via vanishing complex**: show a measuring complex on an affine space of Higgs fields is zero, using Chern-class cup-product non-vanishing at isolated modification locus vs. vanishing at regular locus
4. **Characteristic-zero lift + deformation + specialization**: lift curve+parameter to char 0, glue, deform to smooth unramified curve, construct eigensheaf there, specialize back
5. **Trace-function non-vanishing via Whittaker coefficient**: alternating Frobenius trace on eigensheaf stalks expressed as signed sum over Frobenius-fixed extension classes; non-zero Whittaker trace ⇒ non-zero cuspidal function
6. **Excursion operators as eigenvalue witnesses**: cuspidal function diagonalizes excursion operators with eigenvalues read off the parameter

### SOP-19 Interposition Results (7 pillars)

**Portal 1 (polygon-dissection):**
| Pillar | Hit | Score | Matched primitives | Classification |
|---|---|---|---|---|
| `pure_math_formal` (math0/quotient-lp/point-charges/incentre) | ✓ | 3 | `formal_lean_certificate`, `asymptotic_complexity_constructivity` | **PARTIAL/STRUCTURAL** — Lean formalization culture matches; the specific operators (infinite-graph perfect matching, semi-linear dissection) are NOT already in math0 |
| `historical_heritage` (Bayt al-Ḥikma) | ✓ | 1 | `classical_exact_operators` (term: "polyhedral") | **VOCABULARY-ONLY (REJECTED)** — "polyhedral" is a shared word; no exact operator transfer to Islamic geometric discontinuation traditions |
| `architecture_silicon` | ✗ | 0 | — | CONFIRM_NA |
| `bio_connectome` | ✗ | 0 | — | CONFIRM_NA |
| `optimization_quantization` | ✗ | 0 | — | CONFIRM_NA |
| `physical_engineering` | ✗ | 0 | — | CONFIRM_NA |
| `verification_swarm` | ✗ | 0 | — | CONFIRM_NA |

**Portal 2 (jihaoliu Langlands):**
| Pillar | Hit | Score | Matched primitives | Classification |
|---|---|---|---|---|
| `pure_math_formal` | ✓ | 2 | `collective_sheaf_game_topology` | **PARTIAL/STRUCTURAL** — sheaf-theoretic machinery is adjacent to math0's formal proof culture but the specific Langlands operators (excursion operators, Hecke eigensheaves, Whittaker specialization) are NOT in the archive |
| `bio_connectome` | ✓ | 1 | `signed_connectome_topology` | **VOCABULARY-ONLY (REJECTED)** — "topology"/"sheaf" word overlap with connectome graph sheaves; zero operator overlap |
| `verification_swarm` | ✓ | 1 | `eval_governance_efficiency` | **VOCABULARY-ONLY (REJECTED)** — "verified"/"efficiency" word overlap; no operator transfer |
| `architecture_silicon` | ✗ | 0 | — | CONFIRM_NA |
| `optimization_quantization` | ✗ | 0 | — | CONFIRM_NA |
| `physical_engineering` | ✗ | 0 | — | CONFIRM_NA |
| `historical_heritage` | ✗ | 0 | — | CONFIRM_NA |

**Law-5 honesty:** Zero EXACT-OPERATOR TRANSFER hits across both portals. The interposition confirms these are genuinely novel operators relative to the existing 880-node archive. All hits are PARTIAL/STRUCTURAL (shared formalization culture) or VOCABULARY-ONLY (rejected).

---

## STAGE 3 — SOP-22b CONVERGENCE WEAVING (BRAIDING)

### Braid candidates (A × B) with typed maps, kill gates, and explicit rejections

**Braid 1: Portal-1 infinite-graph perfect matching × LPI-422 `constantterm/gln` comparator architecture**
- **Typed map:** Both reduce an existence problem to finding a constrained subgraph/matching in a large (possibly infinite) graph. Portal-1: 1-regular spanning subgraph of infinite 4-regular graph with semi-linear Rule constraint. gln: 18.2M-line Lean library with comparator-driven structural recognition.
- **Falsifiable kill gate:** If the gln comparator library contains a verified perfect-matching-on-infinite-graph module that subsumes the OddFour `Frame.X`/`Sources.lean` construction, the braid is REAL. If not, REJECT.
- **Verdict:** **PARTIAL/STRUCTURAL** — shared "reduce existence to constrained subgraph selection" meta-pattern, but no shared concrete operator. The semi-linear Rule constraint (finite affine inequality boolean combination) is specific to polygon dissection and has no gln analog.

**Braid 2: Portal-2 characteristic-zero-lift-deform-specialize × LPI-421 `CLOCK_WALL` obstruction / equilibrium-derivative laws**
- **Typed map:** Both deal with "does an invariant survive a limiting/specialization process?" Portal-2: Whittaker coefficient invariant under specialization (Theorem 12.9), proved by showing a measuring complex vanishes. LPI-421: equilibrium-derivative laws and sharp floors under CLOCK_WALL obstruction.
- **Falsifiable kill gate:** If LPI-421 has a proved theorem of the form "derivative/invariant X is preserved under limit process Y, with the obstruction measured by complex Z which is shown zero via argument W" that matches the Higgs-field/Chern-class mechanism, the braid is REAL.
- **Verdict:** **VOCABULARY-ONLY (REJECTED)** — both use "obstruction" and "invariant under limit" language, but the mathematical content (Higgs fields, Chern classes, Hecke modifications vs. equilibrium derivatives, clock walls) shares zero operators.

**Braid 3: Portal-1 congruent dissection × math0 / incentre-lattices / point-charges (SOP-16 geometric constructions)**
- **Typed map:** Portal-1 partitions regular polygons into congruent convex polyhedral cells under isometry group actions. math0/point-charges/incentre-lattices deal with exact rational geometric configurations, lattice packings, point-charge equilibria.
- **Falsifiable kill gate:** If math0 contains a verified theorem about partitioning a regular polygon into congruent convex cells under a finite isometry group, the braid is REAL.
- **Verdict:** **PARTIAL/STRUCTURAL** — both operate in "exact rational Euclidean geometry with convex polyhedral cells verified in Lean" but the specific problem (congruent dissection existence/classification) is not in math0. The interpose confirms `pure_math_formal` hit is at the formalization-culture level, not operator level.

**Braid 4: Portal-2 excursion operators / Hecke eigensheaves × HoloSphere / SiliQuant / Weft (partition/tiling/quantization operators)**
- **Typed map:** Portal-2: excursion operators S_{I,g,(γ_i)} act on cuspidal functions as multiplication by g((δ(γ_i))). Hecke eigensheaves are sheaves preserved by Hecke functors, indexed by representations of monodromy centralizer. HoloSphere/SiliQuant/Weft: quantization codebooks, partition functions, tiling operators on weight spaces.
- **Falsifiable kill gate:** If any HoloSphere/SiliQuant/Weft module implements an operator algebraically identical to "family of operators indexed by group elements acting as scalars read off a parameter, with simultaneous eigenspace decomposition" — i.e., a simultaneous diagonalization / spectral decomposition operator — the braid may be REAL.
- **Verdict:** **VOCABULARY-ONLY (REJECTED)** — "eigensheaf"/"eigenvalue"/"partition" are shared words. The Langlands excursion operator is a specific construction from V. Lafforgue's chtouca theory with no analog in neural network quantization. The interpose confirms zero hits on `architecture_silicon` and `optimization_quantization`.

**Braid 5: Portal-2 AI-generated-proof pipeline × Aletheia (formal-verification operators)**
- **Typed map:** Portal-2 was first-drafted by an AI system (Danus_v6.3, GPT 6.3-Astra + Opus 5.6), machine-verified ✓, human-verified ✗. Aletheia is the expedition's formal-verification swarm.
- **Falsifiable kill gate:** If Aletheia's audit pipeline can ingest a 396-page algebraic geometry paper and produce a meaningful verification verdict, the braid is REAL. (Near-certainly false for a paper at this complexity level.)
- **Verdict:** **PARTIAL/STRUCTURAL** — shared "AI-generated mathematics needs independent verification" meta-pattern. The jihaoliu abs page itself flags "Human-verified: ✗ no" and "Readers should independently check every mathematical claim." This is a process/methodology braid, not an operator braid. **Highest-EV action: route specific lemmas from this paper to Aletheia/mistral-5-0-flash for targeted verification.**

**Braid 6: Portal-1 × Portal-2 (combined bare operators)**
- **Typed map:** Portal-1: piecewise-isometric decomposition + congruence obstruction + infinite-graph matching. Portal-2: parameter-to-representation correspondence + specialization invariance + trace non-vanishing.
- **Shared bare operator:** Both prove EXISTENCE of a mathematical object (dissection / automorphic representation) by reducing to a combinatorial/algebraic condition on a discrete structure (matching on graph / parameter with finite centralizer) and then constructing the object via a non-constructive or deformation argument.
- **Falsifiable kill gate:** None — this is a meta-level structural similarity, not an operator-level braid.
- **Verdict:** **VOCABULARY-ONLY (REJECTED)** as an operator braid. Useful only as a methodological observation about "existence via reduction to discrete condition" proof patterns.

---

## STAGE 4 — SOP-25 × SOP-27 RECURSIVE WHY-PEEL & T1–T4 FALSE-BEDROCK SIEVE

See companion file: `SOP27_WHY_PEEL_LPI423_DISSECTION_JIHAOLIU.md`

**Summary verdicts:**
- **Portal 1 (polygon-dissection):** T4 CERTIFIED BEDROCK for Propositions 1 & 2 (Lean kernel-verified, only standard axioms). T2 representation swap (dissection → infinite-graph matching) is the key insight. T1 naming/doc issues flagged in Issue #4 (README overstatement, missing finite.md) do NOT affect kernel verification.
- **Portal 2 (jihaoliu Langlands):** T1 AI-GENERATED FIRST DRAFT — machine-verified ✓, human-verified ✗. This is NOT T4 certified bedrock. The 396-page proof requires independent human/expert verification. The abs page itself disclaims: "Readers should independently check every mathematical claim before relying on or citing it." **Law-2/3/4 honesty: this is a claimed proof, not a verified proof.**

---

## STAGE 5 — TOP 3 HIGHEST-EV FRONTIER STRIKES + SOP-12 REGISTRATION

### Strike 1: Targeted verification of jihaoliu 2612.0205 key lemmas
- **Model routing:** `mistral-5-0-flash` (verification/packaging) → `claude-opus-5-6` (pure math deep-check)
- **Experiment:** Extract Theorem 12.9 (Whittaker coefficient specialization invariance — the KEY NOVELTY) and Theorem 10.13 (complex is zero at φ via Chern class argument) from the 396-page PDF. Route to mistral-5-0-flash for structured claim extraction + internal consistency check, then to claude-opus-5-6 for mathematical deep-check of the proof mechanism against prior art [Hu26c].
- **Stage-1 kill gate:** If the Theorem 12.9 proof mechanism (Higgs field complex vanishing via Chern class cup product) cannot be coherently reconstructed from the paper text by an expert reader, or if it contradicts [Hu26c]'s established results, KILL. If the mechanism is coherent and genuinely extends [Hu26c] to non-split/all-characteristic cases, PROCEED to full verification staging.
- **EV:** Very high — this is a claimed proof of the Langlands functoriality conjecture over function fields, one of the central conjectures in number theory. Even partial verification of the key novel lemma is high-value.

### Strike 2: Lean formalization of polygon-dissection Proposition 1 (trisection criterion) in math0
- **Model routing:** `claude-opus-5-6` (pure math/Lean)
- **Experiment:** The dtq1997 repo proves `regularPolygon_three_congruent_dissection_iff` in Lean 4 with Mathlib. Port the *statement* and a *simplified proof* of the necessary direction (n=4 ∨ 3|n) as a pure-`Init` Lean theorem in `Foundation-0/math0`, following the track-s21h point-charges Lean compiler pattern. The sufficient direction (construction) can reference the explicit constructions.
- **Stage-1 kill gate:** If the necessary-direction proof cannot be completed in pure-`Init` Lean within 500 lines, or if it requires non-standard axioms beyond `propext/Classical.choice/Quot.sound`, KILL. If a clean pure-`Init` proof emerges, SHIP as math0 PR.
- **EV:** High — adds a concrete, verified geometric dissection theorem to math0's portfolio; the source repo already confirms kernel-verifiability.

### Strike 3: Cross-portal methodology braid — "AI-generated mathematics verification pipeline"
- **Model routing:** `gpt-6.3-astra` (numerical/algorithmic/ML) → `mistral-5-0-flash` (verification/packaging)
- **Experiment:** Jihao Liu's liuxiv platform (336 AI-assisted papers, machine-verified ✓/human-verified ✗/✓ mixed) represents a new paradigm: AI-first mathematical research with explicit verification status labels. Build a structured ingestion pipeline that: (a) extracts theorem statements + verification status from liuxiv abs pages, (b) cross-references against the expedition's epistemic_rag.sqlite 880-node archive for operator collisions, (c) flags highest-EV candidates for targeted human/AI verification. Start with the 5-10 most recent ★★★ papers.
- **Stage-1 kill gate:** If the pipeline cannot extract structured theorem claims from liuxiv abs pages with >90% accuracy on a 10-paper test set, KILL. If it succeeds, PROCEED to full 336-paper scan.
- **EV:** High — systemic opportunity to mine a prolific AI-assisted mathematics producer for operator-level collisions with the expedition's portfolio.

### SOP-12 Registration (LPI-423)
- WIP check: **25/25 at cap** → closed stale row 34 (`EXP-PULSE13-SPHERICAL-STRESS-CONES`, QUEUED since 2026-12-17, 12 days stale) 1-for-1 → **25/25 maintained**
- Registered in: `PI_INBOX.jsonl`, `PI_IDEAS_LEDGER.md` (ALIVE), `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md` (new row 151), `verification/AUDIT_LOG.md` (SHA-256 receipt)

---

## DELIVERABLES CHECKLIST
- [x] `PORTALS_LPI423_DISSECTION_JIHAOLIU_REPORT.md` (this file, Line 1 = `# VERDICT: LPI423_EXCAVATED_PEELED_AND_WOVEN`)
- [x] `SOP27_WHY_PEEL_LPI423_DISSECTION_JIHAOLIU.md`
- [x] `raw/` — repo_metadata.json, README.md, file_tree_full.txt (1,573 entries), branches.json, prs_all.json, issues_all.json, dtq1997_repos.json, lean_*.lean (7 key files), jihaoliu_abs_2612.0205.html/.txt, 2612.0205.pdf (396 pages, 4.4 MB), 2612.0205_fulltext.txt (33,750 lines, 2.6 MB), jihaoliu_index.html, jihaoliu_liuxiv.html/.txt, interpose_portal1.json, interpose_portal2.json
- [x] SOP-12 registration: PI_INBOX.jsonl, PI_IDEAS_LEDGER.md, frontier_portals.md, EXPERIMENTATION_QUEUE.md (≤25 WIP verified), AUDIT_LOG.md
- [x] Zero GPU, zero Lean builds, zero temp clones, 0 `__pycache__`
