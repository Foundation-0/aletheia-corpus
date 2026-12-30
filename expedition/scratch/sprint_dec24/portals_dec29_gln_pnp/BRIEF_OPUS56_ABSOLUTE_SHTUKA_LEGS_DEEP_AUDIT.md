# Frontier Pure-Math Deep Audit: Absolute Shtukas via Modifications at Legs (`constantterm/gln` × `jihaoliu 2612.0205`)

**Scope:** Pure mathematics & Lean 4 formal semantics ONLY (`--scope pure-lean`; zero ML/RL/LLM content).
**Ground Rules (Laws 1–5):**
- Zero hype, zero premature canonization (`N0` until independent verification). Distinguish sharply between (a) what is **literally proved in Lean 4** (and whether MIT `comparator`/`Lean paranoid` finished), (b) whether the custom formal definitions faithfully encode classical mathematical objects (**Trap A–D** audit: vacuity, hidden assumptions, custom-wrapper drift, scope mismatch), and (c) what **genuinely new mathematical structures or standalone theorems** exist inside or beyond `constantterm/gln`.
- Read verbatim T⁰ sources ONLY — zero speculation from names or vocabulary!

## Primary T⁰ Sources on Disk
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/raw/mit_gln_challenge.lean` (`1.93 MB` — search `Maass.Legs` around L13673–14150, `ShtukaTheory` around L27598–28350, `Results.shtukas_definition`, `Results.cusp_forms_are_covers`, `Results.points_are_zeros_definition`, `World`, `Theta`, `Cover`, `Hecke`, `Fibre`, `W.toSystem`).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/raw/mit_gln_comparator.json`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/OPUS56_GLN_SEMANTIC_AUDIT_REPORT.md` & `NEON_ROUND1B_GLN_WHYPEEL_REPORT.md` (previous blinded Round 1A/1B reports — cross-check & go MUCH deeper on Shtukas/Legs!).
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_dissection_jihaoliu/JIHAOLIU_PART3_EXTRACTION_AND_5PT_SCAN.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_dissection_jihaoliu/raw/2612.0205_fulltext.txt` (Jihao Liu's function-field Langlands Part 3, §10–12: moving Hecke modifications at legs to a general point $x_0$!).
5. You may fetch specific targeted source files from `https://raw.githubusercontent.com/constantterm/gln/main/...` (or `gh api` — do NOT clone the entire 18M-line repo onto disk; `/home` has limited space!) to inspect proof bodies of `ShtukaTheory`, `Maass/Legs`, `FormsAsCovers`, `PointsAreZeros`, `World`, and `patch.diff` / `new_file`!

## Required Analytical Deliverables (6 Deep Sections)
1. **Verbatim Anatomy of "Absolute Shtukas via Modifications at Legs" in `constantterm/gln`:**
   - Trace EVERY definition, structure, instance, and theorem across `Maass.Legs`, `ShtukaTheory`, `Fibre`, `W.toSystem`, `CoverPoint`, `primesAbove`, and `Results.shtukas_definition` (with exact file:line citations!).
   - Explain in crystal-clear, unvarnished mathematics: What IS the base curve ("true integers" / `World L` over `Site := ℝ` / `Theta` / `Curve X`)? What IS a **leg**? What IS a **modification at a leg**? What plays the role of **Frobenius** ($\mathrm{Frob}$) in the number-field setting where there is no $\mathbb{F}_q$?
   - Explicitly inspect how `Maass.Legs` (`CoverPoint`, `primesAbove`) feeds into `cusp_forms_are_covers` and `ShtukaTheory`!
2. **Adversarial Trap A–D Faithfulness & Non-Vacuity Audit (Steelman THEN Attack):**
   - For `Results.shtukas_definition`, `Results.cusp_forms_are_covers`, `Results.points_are_zeros_definition`, `Chevalley.InSpectrum`, and `Results.words`:
     - Could any witness be trivially satisfied (e.g., degenerate `Fibre`, empty legs, tautological `eigen`, or vacuous universal quantifier)?
     - Does `ShtukaTheory` actually specialize to classical Drinfeld/Lafforgue/Varshavsky shtukas over a function field $C/\mathbb{F}_q$ (or is it an *analogy* / *category-theoretic surrogate* that lives inside `World L`)? Be ruthlessly honest!
   - Also inspect the **trust boundary** flagged in Round 1B: `patch.diff` (if present in `constantterm/gln`), `new_file` (`setMainModule` / cache clearing), and why 4 `GaussianModel` modules had `942` `simp` simproc panics (do any affect kernel soundness?).
3. **Exact-Operator Cross-Weave: `constantterm/gln` (`Maass.Legs` / `ShtukaTheory`) ↔ `jihaoliu 2612.0205` (§10–12 Moving Hecke Modifications at Legs) (Law 5):**
   - Strip all labels (Stage A→B): Compare the exact leg-modification operator in `constantterm/gln` against Jihao Liu's Thm 10.13 / Lemma 10.12 / Prop 12.8 / Thm 12.9 (moving Hecke modifications at legs to a general point $x_0$ so adjoint Chern class $c=0$ annihilates non-$F$-rational Borel obstructions in char $p$).
   - Also audit Jihao Liu's `§3.3 GAP FLAGS` (especially `G3` char-$p$ forcing at L10561–10562 of `2612.0205_fulltext.txt`) with Frontier Pure-Math rigor: Is Jihao Liu's §10–12 proof genuinely sound, or is there a fatal gap in small char $p$ / non-split $D$ / Hitchin regular locus?
   - Verdict: `EXACT_OPERATOR_ISOMORPHISM`, `PARTIAL_STRUCTURAL_TRANSFER`, or `VOCABULARY_ONLY_NO_BRIDGE` — with exact obstruction or transfer map!
4. **The Long-Closed Pure-Math Doors Opened by `World L` + Absolute Shtukas at Legs (SOP-22 `U-1..U-5` + SOP-27 Why-Peel to T4 Bedrock):**
   - Suppose `World L` + `ShtukaTheory` (modifications at legs) + `CatZeroCone` + `RiemannRoch` + `WeilBound` holds as a mathematical framework. Identify the **Top 5 genuinely long-closed doors BEYOND what `constantterm/gln` already proves** that become newly attackable:
     - e.g., Explicit-formula zero repulsion / Pair Correlation / Linear Independence (LI) of zeta zeros; BSD & Gross–Zagier heights via leg-modified absolute shtukas; Effective ABC / Vojta; Stark conjectures / Brumer–Stark / $p$-adic $L$-functions; Higher-rank motivic Galois group & Fontaine–Mazur / Siegel modularity; Number-field ↔ Function-field transfer of Jihao Liu's Whittaker specialization theorem!
   - For each door: state the **exact missing lemma/obstruction**, why it was closed before, how `ShtukaTheory`/`World L` changes the obstruction, and what a **self-contained, independently provable standalone sub-theorem** looks like (provable WITHOUT assuming the 18.2M-line repo!).
5. **SOP-27 Recursive "Why?" Peel (T1–T4 Bedrock Certificate):**
   - Peel WHY "modifications at legs in a real-rank sited abelian category `World L`" sidesteps the classical $\mathbb{F}_1$ impossibility barrier (why $\operatorname{Spec}\mathbb{Z} \times_{\mathbb{F}_1} \operatorname{Spec}\mathbb{Z}$ fails in commutative rings yet survives via disjoint-support monoidal tensoring + leg modifications!). Stop at certified mathematical bedrock.
6. **Ping-Pong Handoff Protocol for `gpt-6.3-astra` & `Gemini Neon`:**
   - Give 5 ultra-specific, falsifiable questions / computational or formal targets for Astra and Neon to attack next!

## Output
Write your complete report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/OPUS56_ABSOLUTE_SHTUKA_LEGS_AUDIT.md`
End with a clear `# VERDICT: ...` line (e.g., `# VERDICT: SHTUKA_LEGS_GENUINE_NEW_ENGINE_WITH_NAMED_GAPS` or `# VERDICT: SHTUKA_LEGS_CUSTOM_SURROGATE_BOUNDARY_MAPPED` — choose strictly what the T⁰ code proves!).
