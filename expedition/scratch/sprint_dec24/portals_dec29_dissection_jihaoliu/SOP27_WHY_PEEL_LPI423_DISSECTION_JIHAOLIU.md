# SOP-27 WHY-PEEL — LPI-423: `polygon-dissection` × `jihaoliu 2612.0205`

**SOP-25 × SOP-27 Recursive "Why?" Peeling + T1–T4 False-Bedrock Sieve**
**Date:** 2026-12-29 · **Analyst:** Mistral Vibe (CPU-only) · **Classification:** LPI-423

---

## FUTURE-BACK INVERSION: What does "success" look like from the other side?

Both portals claim to resolve long-standing open problems. Future-back inversion asks: *if these results are correct, what does the mathematical landscape look like on the other side, and what had to be true about the prior wall for this breakthrough to be possible?*

- **Portal 1:** If every regular polygon can be dissected into 4 congruent parts (Prop 2) and the trisection criterion is exactly n=4 ∨ 3|n (Prop 1), then the "congruent dissection spectrum" of regular polygons is fully mapped for k=3,4. The prior wall was that only *connected* parts had been classified (Basit–Lángi 2024: 3 connected congruent disc-parts only when 3|n). **The inversion: dropping the connectedness requirement on parts is what unlocked the general problem.**
- **Portal 2:** If reciprocity holds for ALL quasi-split reductive groups in ALL characteristics, then the Langlands correspondence over function fields is complete (modulo ramified places and multiplicity). The prior wall was that reciprocity was known only for GL_n, split groups in large characteristic, and irreducible unramified parameters. **The inversion: the characteristic-zero lift + deformation + specialization strategy bypasses positive-characteristic difficulties entirely, rather than confronting them head-on.**

---

## PORTAL 1: `dtq1997/polygon-dissection` — RECURSIVE WHY-PEEL

### Why did this succeed where prior approaches hit a wall?

**Layer 0 (the question):** For which (n,k) can a regular n-gon be dissected into k congruent parts?

**Layer 1 (prior wall):** Prior results focused on *connected* parts. Basit–Lángi 2024 proved that for connected disc-homeomorphic parts, trisection exists only when 3|n and parts are cyclically permuted by 120° rotation. For connected parts, strong geometric restrictions apply (Maltby 1994: square trisection → rectangles; Beeson 2018: triangle tiling, no prime >3).

**Why-1: Why was the connected case so restrictive?**
→ Because connectedness forces the isometries between parts to be "rigid" — a connected piece moved by an isometry must map boundary to boundary continuously, creating strong combinatorial constraints on how pieces can fit together.

**Why-2: What assumption was dropped?**
→ **Connectedness of parts.** The repo explicitly allows each part to be a *finite union of polygons* (possibly disconnected). This single relaxation transforms the problem from a rigid geometric puzzle into a measure-theoretic/combinatorial one.

**Why-3: What new technique does dropping connectedness enable?**
→ **Reduction to infinite-graph perfect matching.** With disconnected parts allowed, the problem becomes: fix k isometries, then find a "source set" E such that its k images under the isometries partition the polygon. This is equivalent to finding a 1-regular spanning subgraph of an infinite k-regular graph (each point has k pre-images under the k isometries; select exactly one). The semi-linear `Rule` constraint (finite boolean combination of strict affine inequalities) ensures the source set is "polygonal" (recoverable as a finite union of convex polygons via `polygonize`).

**Why-4: Why does the infinite-graph matching approach work when finite approaches failed?**
→ Because the graph is infinite (uncountably many vertices — one per point of the polygon), a perfect matching always exists by set-theoretic arguments (Laczkovich's circle-squaring machinery: equidecomposability via discrepancy bounds and invariant measures). The finite semi-linear constraint then "tames" the matching into a polygonal dissection. **The hidden basis swap: from "geometric construction" to "measure-theoretic existence + semi-algebraic taming."**

**Why-5: What is the certified bedrock?**
→ The Lean kernel verification. `#print axioms` on both main theorems shows only `propext, Classical.choice, Quot.sound` — the three standard Lean axioms. No `sorryAx`, no custom axioms. Issue #4 (2026-12-29) independently rebuilt with `lake build RegularPolygon` (5,590 build steps, zero errors/warnings) and confirmed the axiom profile.

### T1–T4 False-Bedrock Sieve — Portal 1

| Tier | Assessment | Evidence |
|---|---|---|
| **T1** (prototype/bug/naming) | **PASS with caveats** | Issue #4 flags: README overstates "every 1-regular subgraph ↔ dissection" (need `Rule` + interior=1/exterior=0); `finite.md` referenced in comments is missing. These are documentation issues, NOT proof issues. Lean kernel verification unaffected. |
| **T2** (representation/basis swap) | **GENUINE NOVELTY** | The core insight: dissection existence ↔ 1-regular spanning subgraph of infinite graph + semi-linear Rule constraint. This representation swap (geometric → graph-theoretic → measure-theoretic) is the breakthrough. Prior work (Basit–Lángi) stayed in the connected/geometric regime. |
| **T3** (dual/quotient/inversion flip) | **PARTIAL** | The Laczkovich circle-squaring lineage (equidecomposability, discrepancy, invariant measures) provides the existential machinery. The "flip" is from constructive geometry to non-constructive existence + semi-algebraic recovery. Not a true dual/quotient flip but a constructive→non-constructive inversion. |
| **T4** (certified bedrock / open boundary) | **CERTIFIED BEDROCK** | Lean 4 kernel-verified. Only standard axioms. Independent rebuild confirmed (Issue #4). Prop 1 (trisection iff n=4 ∨ 3\|n) and Prop 2 (universal 4-part dissection) are T4-certified. Explicit constructions (pentagon→4, etc.) are integer-arithmetic-verified. **Open boundary:** the general (n,k) classification beyond k=3,4 remains open; Issue #3 (3n congruent equilateral polygons via circular-arc chains) is an open extension. |

### Law-2/3/4 Honesty — Portal 1

- **Proved (T4):** Prop 1, Prop 2, pentagon-4 construction — all Lean kernel-verified.
- **Proved (integer-verified, not Lean):** heptagon-4, nonagon-4, dodecagon-9, octagon-6, decagon-8 — Python/C++ integer arithmetic verification.
- **Conjectured/open:** General (n,k) classification; Issue #1 (decagon-8 with 54 components, "no claim of minimality"); Issue #3 (circular-arc chain extension to 3n parts).
- **First falsifiable test:** Run `lake build RegularPolygon` independently and `#print axioms` on both main theorems. (Issue #4 already did this — confirmed clean.)

---

## PORTAL 2: `jihaoliu.org/2612.0205` — RECURSIVE WHY-PEEL

### Why did this succeed where prior approaches hit a wall?

**Layer 0 (the question):** Does every semisimple Langlands parameter correspond to an automorphic representation? (Reciprocity → functoriality over function fields.)

**Layer 1 (prior wall):** Reciprocity was known only for: (1) GL_n (Drinfeld, L. Lafforgue); (2) split groups in large characteristic (Hu: p>3 for G₂/F₄, p>5 for E₆, p>7 for E₇/E₈); (3) split semisimple groups with irreducible everywhere-unramified parameters under [AGK+20] conditions. The wall had TWO dimensions: **characteristic restrictions** (p must be large) and **splitness restrictions** (group must be split, not just quasi-split).

**Why-1: Why did prior approaches require large characteristic?**
→ Hu's approach [Hu26c] used Hecke eigensheaves in characteristic zero, then specialized to positive characteristic. The specialization step required controlling how the Whittaker coefficient changes, which Hu could only do when p ∤ |Weyl group| (using a non-degenerate invariant form on the Lie algebra, which exists only in large characteristic).

**Why-2: Why did prior approaches require splitness?**
→ The eigensheaf construction in characteristic zero ([GR25]) treated *constant* groups. Non-split (quasi-split but not split) groups correspond to *varying* forms along the curve, which [GR25] does not handle. The oper-based construction ([BD], [Ari16]) was also only for constant groups.

**Why-3: What assumption was dropped or inverted?**
→ **TWO assumptions dropped simultaneously:**
1. **Characteristic restriction dropped:** Theorem 12.9 proves the Whittaker coefficient is invariant under specialization in ANY characteristic, via a completely different mechanism — not a non-degenerate invariant form (which fails in small char) but a **vanishing complex on the affine space of Higgs fields**, shown zero by a Chern-class cup-product argument at isolated Hecke modifications. The key sub-lemma: in positive characteristic, a Higgs field φ may annihilate the Lie algebra of a Borel subgroup NOT defined over the function field; by moving several Hecke modifications to one general point x₀ and considering the Chern class c of the adjoint bundle, the cup product with c is zero at φ (because φ doesn't vanish at x₀ on the relevant locus) yet the component supported at x₀ is a non-zero endomorphism — forcing the complex to be zero.
2. **Splitness restriction dropped:** Part 4 constructs Hecke eigensheaves for *varying* (non-constant) forms of D₄ and E₆ in characteristic zero, extending [GR25] beyond constant groups via oper structures on the local system outside finitely many points.

**Why-4: What is the overall proof strategy inversion?**
→ **From "confront positive characteristic directly" to "lift to characteristic zero, solve there, specialize back."** The strategy: (a) lift curve X and parameter δ to characteristic zero; (b) glue to another curve and deform to a smooth curve C where the parameter is everywhere unramified; (c) construct the eigensheaf on C (where characteristic-zero techniques apply); (d) specialize back to X via direct image over gluings; (e) the Frobenius trace function on the specialized eigensheaf gives the cuspidal automorphic function. **The hidden inversion: positive-characteristic difficulties are bypassed by going through characteristic zero, not by solving them in situ.**

**Why-5: What could break this? (False-bedrock check)**
→ The entire edifice rests on Theorem 12.9 (Whittaker coefficient specialization invariance). If this theorem is wrong, Parts 3 and 5 collapse and the main theorems fail for exceptional groups and non-split groups. The classical groups (Part 2) use a different approach (Eisenstein series, descent, theta lifts from GL_n) and are more likely correct independently.

### T1–T4 False-Bedrock Sieve — Portal 2

| Tier | Assessment | Evidence |
|---|---|---|
| **T1** (prototype/bug/naming) | **CRITICAL CAVEAT** | The abs page states: *"The first version of this paper was written by an AI system"* (Danus_v6.3, GPT 6.3-Astra + Opus 5.6). **Machine-verified: ✓ yes. Human-verified: ✗ no.** Authorship is "temporary and only for citation before the final version." The paper itself says: *"Readers should independently check every mathematical claim before relying on or citing it."* This is a T1-level provenance flag of the highest severity. |
| **T2** (representation/basis swap) | **GENUINE NOVELTY (claimed)** | Two representation swaps: (a) Whittaker coefficient change measured by a complex on Higgs field space (instead of invariant form on Lie algebra); (b) characteristic-zero lift + deformation + specialization (instead of direct positive-characteristic construction). Both are claimed as new. |
| **T3** (dual/quotient/inversion flip) | **GENUINE NOVELTY (claimed)** | The Chern-class cup-product argument (Theorem 10.13) is a dual-type argument: the cup product vanishes at φ on the "regular" locus (because φ doesn't vanish there) but is non-zero on the "all-modifications-at-x₀" locus (non-zero endomorphism of dual group representation) — the tension between these two facts forces the complex to be zero. This is a genuine cohomological dual argument. |
| **T4** (certified bedrock / open boundary) | **NOT T4 — CLAIMED PROOF, UNVERIFIED** | No Lean formalization exists ("Links: none"). Machine-verified by an internal AI verifier (not formal verification). Human-verified: ✗. 396 pages of cutting-edge algebraic geometry / number theory (geometric Langlands, Hecke eigensheaves, opers, perverse sheaves, étale cohomology). **This is a claimed proof of one of the central conjectures in number theory, produced primarily by an AI system, with zero human verification to date.** The mathematical community has not yet reviewed it. |

### Law-2/3/4 Honesty — Portal 2

- **Proved (claimed, unverified):** Theorems 1.2, 1.3, 25.5, 25.6, 12.9, 10.13, 20.3 — all claimed in a 396-page paper, machine-verified by AI, NOT human-verified, NOT formally verified.
- **Conjectured:** None explicitly — the paper claims full proofs.
- **Empirical:** The "machine-verified ✓" label refers to an internal AI verifier, the nature and rigor of which is not specified.
- **Open:** Human verification of the entire 396-page argument; formal verification (Lean) of any component; independent expert review.
- **First falsifiable test:** Route Theorem 12.9 (the linchpin novelty) to `claude-opus-5-6` for expert-level mathematical review. Specifically: can the proof mechanism (Higgs field complex vanishing via Chern class cup product at isolated Hecke modifications) be coherently reconstructed? Does it correctly generalize [Hu26c]'s Theorem 10.4? If the mechanism is incoherent or contradicts established results, the paper's exceptional-group results collapse.

---

## COMBINED OBSERVATION: What do both portals share?

Both portals exhibit the same meta-pattern: **an existence problem reduced to a discrete/combinatorial condition, then resolved by a non-constructive or deformation argument.**

- Portal 1: dissection existence → 1-regular subgraph of infinite graph → measure-theoretic existence (Laczkovich) + semi-algebraic taming.
- Portal 2: automorphic representation existence → parameter with finite centralizer → characteristic-zero eigensheaf construction + specialization.

Both also share a **provenance concern at different severity levels**: Portal 1 is Lean-kernel-verified (T4) but has documentation issues (T1 caveats). Portal 2 is AI-generated and human-unverified (T1 critical). The expedition's verification swarm (Aletheia) and formal proof infrastructure (math0) are precisely the tools needed to address Portal 2's verification gap.

---

## FIRST FALSIFIABLE TESTS (PRIORITY ORDER)

1. **Portal 2, Theorem 12.9:** Expert reconstruction of the Whittaker specialization invariance proof. Kill gate: mechanism incoherent or contradicts [Hu26c].
2. **Portal 1, independent rebuild:** `lake build RegularPolygon` + `#print axioms` on both main theorems. (Already done by Issue #4 reporter — confirmed clean. Independent confirmation still valuable.)
3. **Portal 2, classical groups (Part 2):** Check the Eisenstein series / descent / theta lift constructions for types A,B,C,D against [Hu26d] and [Lom09/Lom19]. These are more likely correct independently of the Part 3 novelty.
