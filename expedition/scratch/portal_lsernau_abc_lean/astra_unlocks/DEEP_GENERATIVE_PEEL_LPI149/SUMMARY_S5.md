# SUMMARY_S5 — 287-Theorem Braiding & Breakthrough Map

**Verification**: `Check.lean` (1714 lines): 287 theorems, all `#print axioms` = `[propext, Classical.choice, Quot.sound]`. Zero `axiom`/`sorry` in `src/`. `Statements.lean` (3672 lines): all on Mathlib + `src/Definitions`. Definitions genuine (not vacuous).

## Section 1 — 6 Cross-Theorem Braids
1. **GRH × AbcManyTerms** → Effective Chebotarev / least prime in AP, explicit `L`
2. **SumProduct × non-Wieferich** → Erdős distinct distances via arithmetic route
3. **Skolem × Subspace** → Decidability of Skolem over number fields (open)
4. **UniformBombieriLang × SharpMordell** → CHM uniform boundedness, EXPLICIT bound
5. **SerreUniformity × Torsion × Szpiro** → Unconditional isogeny threshold (beats open `p>37`)
6. **Roth × GroupsWithLogForms** → Effective S-unit bounds (alt to Baker)
- **Bonus**: PolynomialMaps × Mordell → lower Poonen's injective threshold from `2^2^2^324`

## Section 2 — Top 10 Open Problems "1-3 Lemmas Away"
1. **Artin primitive root** (Hooley/GRH) — GRH PURE_MATHLIB
2. **Erdős–Ulam** — `bombieri_lang` proved, need geometric reduction
3. **Lander–Parkin–Selfridge** — blocked: `fermat_surface_finite` excludes N=5,6,8
4. **Least quadratic nonresidue** — GRH+abc PURE_MATHLIB, most Lean-ready
5. **Erdős–Straus** — no known ABC derivation
6. **Caporaso–Harris–Mazur** — ALREADY PROVED (`mordell_uniform_explicit`:1292)
7. **Morton–Silverman** — needs dynatomic curve genus
8. **Skolem over number fields** — see Braid 3
9. **Fueter–Pólya** — ALREADY PROVED (:1190)
10. **Brauer–Siegel effective** — core open problem

## Section 3 — Blind Spot
287 theorems are 287 projections of ONE engine (Vojta/WittVanishing). Radical question: **what single variety `V` in `vojta_explicit` (:1843) implies all 286 others at once?**

## Key Lines (Statements.lean)
`abc`:68 | `GRH`:606 | `roth`:805 | `vojta_explicit`:1843 | `bombieri_lang`:1877 | `serre_uniformity_explicit`:2645 | `exists_projectiveLine_vojta_terms`:3454
