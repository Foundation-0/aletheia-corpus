# Frontier Pure-Math & Formal-Semantics Audit Brief — `constantterm/gln` (`Challenge.lean`, 37,779 lines) + `math.mit.edu/~drew/gln/`

**Environment & Hygiene Rules (STRICT):**
- Pure static / mathematical / Python AST audit only: `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`.
- **ZERO `lake` / `lean` / `leanchecker` executions!** (A GPU job is active on this machine.)
- **DO NOT `git clone` `constantterm/gln`** (it is 370 MB and `/home` has only 26 GB free). `Challenge.lean` (1.9 MB) and `comparator.json` (227 KB) are ALREADY downloaded locally under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/raw/`. For inspecting any individual source file in `constantterm/gln` (e.g., `Results/*.lean` or `GaussianModel/*.lean`) or GitHub issues, use targeted read-only `gh api` calls only!
- Read-only on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/raw/`.
- Any Python parser/auditor script you write goes in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/gln_audit/` and must pass R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s).

---

## Mission (Highest-EV Frontier Pure-Math Audit)
On 2026-12-29 (today!), Andrew V. Sutherland (MIT, `https://math.mit.edu/~drew/gln/`) posted isolated-machine kernel verification receipts (`con-leche`, `con-leche --compare`, `nanoda` PASSED; `comparator` & `Lean paranoid` running; zero rejections; 3 standard axioms only: `propext`, `Classical.choice`, `Quot.sound`) for an anonymous 129,496-file, 18,164,373-line Lean 4.34.1 library (`constantterm/gln`) claiming formal proofs of:
- Langlands reciprocity for `GL_n` over number fields
- Grand Riemann Hypothesis (`Results.grandRiemann`, `Results.riemann_hypothesis_standard_and_pairs`, `Results.riemann_hypothesis_automorphic_and_sato_tate`)
- Ramanujan & Selberg conjectures & algebraicity of `λ = 1/4` Maass forms (`Results.ramanujan`, `Results.eigenvalueOneQuarter`)
- Riemann & automorphy for motives, weight-monodromy, Hasse-Weil, Fontaine-Mazur for abelian varieties
- Grothendieck section conjecture & `p`-curvature conjecture

Sutherland's page states the single decisive open question that kernel checkers CANNOT answer:
> *"The statements checked are those of the author's challenge file. Whether they say what their names suggest is a separate question, which these checks do not answer: the challenge defines everything its statements use on top of Mathlib, in 37,779 lines."*

Your mission is to answer that question with **total mathematical rigor, zero handwaving, zero credulity, and zero premature dismissal** (Laws 2, 3, 4, 5 + SOP-25/27 T1–T4 false-bedrock sieve).

---

## Step 1 — Ground-Truth Check & Community Issues Scan
1. Verify exact SHA-256 of local raw files:
   - `raw/mit_gln_challenge.lean` == `7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d`
   - `raw/mit_gln_comparator.json` == `ed38cb3f4b485b1110c11b77529d609d00f75b31283bc1e75ced2452e8e7b18e`
2. Fetch all issues & issue comments on `constantterm/gln` via `gh api repos/constantterm/gln/issues?state=all` (and comments URLs) so we know what early readers have already noticed or questioned.
3. Inspect lines 1–40 (`import`, `new_file` macro) and lines 37,600–37,779 (all 29 `Results.*` headline theorems) of `raw/mit_gln_challenge.lean`.

## Step 2 — Automated Structural & Dependency-Graph Audit (`gln_audit/audit_gln_challenge.py`)
Write a clean, deterministic Python parser (`R4 3/3`, zero bare `assert`s) over `raw/mit_gln_challenge.lean` and `raw/mit_gln_comparator.json`:
1. Index every declaration (`def`, `noncomputable def`, `abbrev`, `structure`, `class`, `inductive`, `theorem`, `lemma`, `axiom`, `opaque`, `instance`, `namespace`, `new_file`) with exact line numbers.
2. Check every occurrence of `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, `macro`, `elab`, `sorry`, `Classical.choose` in `Challenge.lean`. Note carefully which `sorry`s are inside theorem proofs (expected in a challenge file) vs inside `def`/`structure` bodies (and cross-check against `comparator.json`'s 3,858 targets!).
3. Extract the exact **Mathlib / Lean Core leaf footprint** actually invoked by the definitions reaching the headline `Results.*` theorems (e.g., does `grandRiemann` ever touch `riemannZeta`, `DirichletCharacter`, `LSeries`, `Complex.log`, `MeasureTheory`, `NumberField`, `Adeles`, `UpperHalfPlane`, `Scheme`, `Spec`, `AlgebraicGeometry`? List exact Mathlib constants!).
4. Check the `new_file` command (lines 14–18): confirm precisely what Lean environment state it modifies (module name + generated lemma/matcher caches) and whether it can create any soundness gap under `con-leche --compare` / `lake comparator` (which compares exported kernel expressions).

## Step 3 — Line-by-Line Deep Semantic & Vacuity (`I3`) Audit of Headline Theorems
Trace the COMPLETE definition chain from the headline statement ALL THE WAY DOWN TO MATHLIB / LEAN CORE LEAVES (citing verbatim Lean declarations and exact line numbers in `Challenge.lean`!) for these **6 priority targets**:

1. **`Results.grandRiemann`** (`riemann_hypothesis_standard_and_pairs` + `riemann_hypothesis_automorphic_and_sato_tate`):
   - Unpack every single clause!
   - How are `L`-functions defined? Are they standard `Dirichlet`/Hecke/Rankin-Selberg/Godement-Jacquet `L`-functions (or linked to Mathlib `riemannZeta` / `LSeries`)?
   - Does `grandRiemann` literally imply the **classical Riemann Hypothesis for `riemannZeta`** (all nontrivial zeros of `riemannZeta` have `Re s = 1/2`), or is `riemannZeta` absent / replaced by an abstract axiomatic object / hidden hypothesis?
2. **`Results.ramanujan` & `Results.eigenvalueOneQuarter`** (`ramanujan_selberg`, `eigenvalue_one_quarter_implies_artin`, `artin_type_implies_artin`):
   - Unpack the definition of Maass cusp forms, Laplace eigenvalue `1/4`, Satake parameters, and Artin representations all the way down to Mathlib leaves (`UpperHalfPlane`, `SL(2, Z)` / congruence subgroups, `Δ = -y²(∂_x² + ∂_y²)`, Hecke operators).
3. **`Results.galois_to_automorphic` & `Results.automorphic_to_galois`** (Langlands reciprocity for `GL_n`):
   - Unpack `GaloisRepresentation` and `AutomorphicRepresentation` / `Cuspidal` / `L`-packet / Frobenius-Satake matching at unramified primes down to Mathlib leaves (`NumberField`, `AbsoluteGaloisGroup`, `DedekindDomain`, `Adeles`, `GL`).
4. **`Results.section_conjecture_theorem` & `Results.p_curvature_theorem` & `Results.hasse_weil_smooth_proper`**:
   - Sample and trace key clauses down to Mathlib schemes / smooth proper varieties / étale fundamental group / Frobenius / connections.
5. **`Results.words`, `Results.cusp_forms_are_covers`, `Results.points_are_zeros_definition`, `Results.shtukas_definition`, `Results.arthurForm`, `Results.genericTempered`**:
   - Why are `words`, `cusp_forms_are_covers`, `points_are_zeros_definition`, and `shtukas_definition` in the `Results` headline list?! What do they say mathematically?
6. **5-Trap Adversarial & Steelman Test Matrix** on every audited theorem:
   - **Trap A (`I3` Vacuity):** Could any quantified type/structure/class in the hypotheses be uninhabited or secretly contradictory (e.g., an impossible combination of fields on a `structure` or an empty universe of cusp forms / motives)? Check whether concrete standard mathematical witnesses (like the trivial representation / Riemann zeta / `GL_1` / `Δ` discriminant modular form / `ℚ` / elliptic curves) ACTUALLY SATISFY the challenge's exact hypotheses!
   - **Trap B (Circular / Baked-In Definition):** Does ANY structure or definition smuggle in Ramanujan, purity, GRH, analytic continuation, or reciprocity as a field/constructor/predicate?
   - **Trap C (Degenerate Conclusion):** Could the conclusion hold trivially (e.g., empty set of zeros, `0 = 0`, finite exceptions swallowing everything, or weak existential instead of universal)?
   - **Trap D (Semantic Drift from Standard Math):** Exact list of every place where a custom definition matches textbook mathematics vs diverges/weakens/abstracts it.
   - **Trap E (Genuine Steelman & Proof-Architecture Peek — Law 2):** If the definitions ARE faithful (either fully or on substantial theorems!), state that with crystal clarity — zero false cynicism! — and use targeted `gh api` reads on `constantterm/gln` (`Results/` + `GaussianModel/` + top-level directory listings) to understand what mathematical proof strategy the 18.2M-line library actually uses!

## Step 4 — Mandatory SOP-25 × SOP-27 T1–T4 False-Bedrock Sieve
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/SOP27_WHY_PEEL_GLN_PORTALS.md` applying T1–T4 across the `LPI-422` portal batch (`constantterm/gln` semantic audit + brief structural check on `helenristov/pnp-lab` Note 41 and `arXiv:0808.2669v1` CTC resolvent $R_z = z(I-(1-z)M)^{-1}$), classifying every claim as T1 (prototype/naming), T2 (definition/representation artifact), T3 (conditional/scoped), or T4 (certified mathematical bedrock or explicit open boundary).

## Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/gln_audit/audit_gln_challenge.py` (R4 3/3 verified)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/OPUS56_GLN_SEMANTIC_AUDIT_REPORT.md` starting on Line 1 with one exact verdict:
   - `# VERDICT: VACUITY_OR_CIRCULARITY_FOUND` (if an exact irrefutable Trap A/B/C defect is proved with verbatim Lean lines)
   - `# VERDICT: SEMANTIC_MISMATCH_FOUND` (if definitions systematically diverge from standard GRH/Langlands/Ramanujan with verbatim Lean lines)
   - `# VERDICT: DEFINITIONS_FAITHFUL_PROOF_ARCHITECTURE_EXTRACTED` (if the audited headline theorems genuinely reduce cleanly to standard Mathlib/textbook mathematics with non-vacuous concrete witnesses!)
   - `# VERDICT: MIXED_PARTIAL_FAITHFULNESS_DETAILED` (if some headline theorems are genuinely standard while others have defects/abstractions — specify exactly which!)
   Include: verbatim Lean quotes + exact line numbers, Mathlib leaf inventory, concrete witness check (e.g. `riemannZeta` / `GL_1` / classical cusp forms), open GitHub issues summary, and exact next highest-EV action (e.g., exact public audit report / Lean counter-witness / deep proof-technique extraction!).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/SOP27_WHY_PEEL_GLN_PORTALS.md`
