# Strike S1 — Deep Generative Why-Peel of the 15 Unpeeled `src/New/` Engine Modules & All 287 `Check.lean` Theorems

You are performing a ruthless, frontier-mathematics **Generative Recursive Why-Peel & Constraint-Drop Inversion** (SOP-27 v2) on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo`.

## Context of What Failed Previously (DO NOT REPEAT THIS MISTAKE)
Our prior "whole-proof peel" (`SOP27_FULL_ABC_LEAN_WHOLE_PROOF_PEEL.md`) ONLY inspected 3 of 18 `src/New/` directories (`Seed`, `Zeta`, `WittVanishing`) and ~5 of 287 `Check.lean` theorems (`Abc`, `Fermat`, `AbcNumberField`, `Riemann`), and mostly wrote descriptive commentary ("how the existing code works").

Your job is the EXACT OPPOSITE: inspect the **15 UNPEELED `src/New/` directories** (`Abelian`, `Corollaries`, `Curves`, `Extras`, `Faltings`, `Foundations`, `GeneralType`, `Lift`, `Mixed`, `Model`, `ModP`, `Period`, `Shimura`, `Vojta`) and ALL `src/Theorems/` + `Check.lean` (`287` proved theorems) to uncover **PROFOUND UNEXTRACTED MATHEMATICAL REALIZATIONS & NEW DISCOVERIES** that NOT EVEN the original author extracted.

## Strict Rules
- **READ-ONLY on `repo/`** — DO NOT edit any file inside `repo/`.
- Write your full technical treatise to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/DEEP_GENERATIVE_PEEL_LPI149/S1_MISSING15_ENGINE_ASTRA.md`
- Write a compact executive summary (`<=30` lines, exact citations + verbatim theorem names + top 5 discoveries) to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/DEEP_GENERATIVE_PEEL_LPI149/SUMMARY_S1.md`
- **Brutal Law-3 Adversarial Honesty:** NEVER assume a theorem in `Check.lean` is non-vacuous or uses standard Mathlib definitions just because of its name! Inspect `Statements.lean` and `src/Definitions/` directly. Explicitly classify theorems as:
  - **`PURE_MATHLIB_STRONG`** (genuine standard mathematical statement using Mathlib definitions, zero vacuity),
  - **`CUSTOM_DEF_FAITHFUL`** (hand-rolled definitions that faithfully capture the real mathematical conjecture — verify non-vacuity!),
  - **`CUSTOM_DEF_RESTRICTED_OR_WEAK`** (hand-rolled definitions with extra hypotheses, finiteness/model restrictions, or potential vacuity — cite exact `file:line`!).
- **Zero vocabulary smuggling (Law 5):** Every claim must cite exact `file:line`, Lean declaration names, and mathematical mechanisms.

## Required Deliverables (5 Sections)

### Section 1 — Complete 18-Module Architecture DAG & 287-Theorem Law-3 Trust Audit
1. Map the REAL dependency DAG across all 18 `src/New/` directories (`Foundations`, `Seed`, `Model`, `ModP`, `Lift`, `Period`, `Zeta`, `WittVanishing`, `Vojta`, `Curves`, `Abelian`, `Faltings`, `GeneralType`, `Shimura`, `Mixed`, `Corollaries`, `Extras`, plus `src/Theorems/`).
2. Audit ALL major families among the 287 theorems in `Check.lean` (`Abc*`, `Fermat*`, `Riemann`/`GRH`, `Artin`, `Roth`, `Subspace`, `Thue`, `Siegel`, `Mordell`/`SharpMordell`, `Faltings`/`FaltingsHeight`, `Szpiro`, `BombieriLang`/`UniformBombieriLang`, `BogomolovMiyaokaYau`, `LangVojta`/`LangSilverman`, `GroupsWithLogForms`, `PolynomialMaps`, `Positivity`, `SerreUniformity`, `Shafarevich`/`ShafarevichVarieties`, `Skolem`, `SumProduct`, `Torsion`, `ZilberPink`). Classify each family's Law-3 trust tier (`PURE_MATHLIB_STRONG` / `CUSTOM_DEF_FAITHFUL` / `CUSTOM_DEF_RESTRICTED_OR_WEAK`) with exact `Statements.lean:line` citations!
3. Highlight any **SHOCKING SURPRISES** (e.g., stronger-than-expected pure-Mathlib theorems we completely missed, OR subtle definition caveats we must know before building on them).

### Section 2 — 6-Layer Generative Why-Peel & Constraint-Drop Inversion of the Missing 15 Engine Directories
Peel the unpeeled spine (`Foundations -> Model -> ModP -> Lift -> Period -> Vojta -> Curves/Abelian/Faltings -> GeneralType/Shimura/Mixed`) using **Generative Inversion Questions** (NOT mere code summaries):
- **L1 (Core Mechanism):** What SINGLE unifying structural trick connects `Seed`/`Zeta`/`ModP`/`Lift`/`Period` to `Vojta`, `Faltings`, `GeneralType`, and `Shimura`/`Mixed`?
- **L2 (Minimal-Axiom Stripping):** What is the MINIMUM set of properties each bridge (`ModP->Lift`, `Lift->Period`, `Period->Vojta`, `Vojta->Shimura`) actually uses?
- **L3 (Constraint-Drop Inversion):** What happens if you DROP the arithmetic/number-field restriction, or drop dimension/genus/degree/compactness constraints? What MORE GENERAL theorem is ALREADY proved inside the intermediate lemmas without being exported?
- **L4 (Hidden Bottleneck):** Where does the engine lose strength (e.g., double-exponential constants, fixed-degree bounds, uniformity gaps, rank restrictions) — and WHY structurally?
- **L5 (Future-Back Inversion):** Standing in a future where this engine is standard textbook mathematics, what obvious default assumptions in `repo/src/New/` look artificially narrow?
- **L6 (Bedrock):** Where does marginal mathematical yield hit genuine bedrock?

### Section 3 — Top 5 Profound Unextracted Mathematical Discoveries Latent in This Engine
Identify the **5 MOST PROFOUND NEW MATHEMATICAL THEOREMS / OPEN-PROBLEM CLOSURES** that are latent inside `repo/src/` right now — results that **NOT EVEN `lsernau` stated or proved**, explicitly testing high-value targets against the ACTUAL Lean definitions in `Statements.lean`:
- Check concretely (don't guess — verify signatures!):
  1. **Erdős–Ulam problem** (no dense subset of $\mathbb{R}^2$ with all rational distances — via `UniformBombieriLang` / `BombieriLang` / `Vojta` / `GeneralType`? Check whether `BombieriLang` is strong enough or what is missing!)
  2. **Artin's Primitive Root Conjecture / Hooley's Theorem / Landau–Siegel-zero-free / Effective Class Number / Deterministic Primality** (via `Theorems/Riemann.lean` GRH + `Theorems/Artin.lean`!)
  3. **Morton–Silverman Uniform Boundedness of Preperiodic Points / Dynamical Mordell–Lang** (via `Theorems/PolynomialMaps.lean` + `Vojta`/`Torsion`!)
  4. **Effective Baker / Linear Forms in Logarithms / Irrationality Measures / Effective $S$-unit & Thue–Mahler** (via `Theorems/Subspace.lean` + `Roth.lean` + `Thue.lean` + `AbcManyTerms.lean`!)
  5. **Lander–Parkin–Selfridge / Generalized Euler Sums of Powers / Multi-term Fermat-Catalan** (via `Theorems/AbcManyTerms.lean` + `Subspace.lean`!)
  6. **Unlikely Intersections (Manin–Mumford / André–Oort / Pink–Zilber on $Y(1)^n$) & Arithmetic Geometry (Caporaso–Harris–Mazur Uniformity / Perfect Cuboid / Rational Points on Surfaces)** (via `Shimura`/`Mixed`/`UniformBombieriLang`/`BogomolovMiyaokaYau`!)
  7. **Higher-moment Analytic NT / Sum-Product (`SumProduct.lean`) / Automata & Recurrences (`Skolem.lean`)**!
- Rank your **TOP 5** by genuine mathematical depth × honest Law-3 soundness × formalizability. For EACH of the 5 give:
  - Exact mathematical theorem statement (and Lean 4 signature sketch),
  - Exact upstream `repo/src/Theorems/` & `repo/src/New/` dependencies (`file:line`),
  - Exact Law-3 trust tier (pure Mathlib vs custom def),
  - Proof architecture (what lemmas are needed, where the non-trivial step sits),
  - Falsifiable Stage-1 kill gate (what would falsify or block this discovery).

### Section 4 — Hidden Intermediate Lemmas Worth Exporting Immediately
List the top 5–8 **already-proved internal lemmas** buried inside `src/New/` that have major standalone mathematical value outside `lsernau/abc-lean` (with exact `file:line` and why they matter).

### Section 5 — Executive Verdict & Highest-EV Next Lean Proof Strike
State clearly which single discovery has the highest mathematical impact + cleanest pure-Mathlib statement to formalize and ship FIRST.

When done, verify both output files exist and are non-empty.
