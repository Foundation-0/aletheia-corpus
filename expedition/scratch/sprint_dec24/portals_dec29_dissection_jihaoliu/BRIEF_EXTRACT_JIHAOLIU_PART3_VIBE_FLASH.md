# Worker Brief — Lossless Extraction & Consistency Pre-Audit of `jihaoliu 2612.0205` Key Novelty (§10–12 + §21/§24–25) & `dtq1997/Schwartz-5PointEnergyDLC`

**Environment & Hygiene Rules (STRICT):**
- CPU / network only: `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`. **ZERO GPU use, ZERO Lean builds.**
- Source text ALREADY extracted locally at:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_dissection_jihaoliu/raw/2612.0205_fulltext.txt` (33,750 lines, 2.6 MB).

---

## Task 1 — Exact Verbatim Extraction & Proof-Chain Audit Prep of `jihaoliu 2612.0205` Core Novelty
From `raw/2612.0205_fulltext.txt`, extract verbatim (with exact line numbers and page numbers) the statements, hypotheses, and proof steps of the claimed breakthrough spine:
1. **Part 3 (§10–12 — Whittaker coefficient specialization invariance in all characteristics & non-split groups):**
   - Lemma 10.10 (regular locus of Higgs field $\varphi$ under Hecke modifications at $x_0$)
   - Lemma 10.12 (diagonal component at $x_0$ = non-zero endomorphism of dual-group representation)
   - Theorem 10.13 (vanishing of the measuring complex at $\varphi$ via Chern-class cup product $c = 0$)
   - Proposition 12.8 (remaining Higgs fields form one unipotent orbit + compactly supported cohomology)
   - Theorem 12.9 (Whittaker coefficient invariant under specialization in ANY char $p$ & non-split $D$)
2. **Part 5 (§21, §24–25 — Lift/Glue/Deform/Specialize & Capstone):**
   - Proposition 21.12 (char-0 lift + gluing + deformation to everywhere-unramified smooth curve $C$ with Frobenius action)
   - Proposition 24.3 (direct image over gluings multiplies Frobenius trace by non-zero scalar)
   - Proposition 25.2 & Theorems 25.5 / 25.6 (occurrence property for exceptional types & general quasi-split $D$)
3. **Internal Dependency & Suspected-Gap Map (for Frontier `Opus 5.6` / `Astra` Deep Audit):**
   - List EVERY external citation (`[Hu26b,c,d]`, `[GR25]`, `[Laf18]`, `[AGK+20]`, `[Ari16]`) and EVERY internal forward/backward lemma reference used inside the proofs of Lemma 10.10, Lemma 10.12, Thm 10.13, Thm 12.9, Prop 21.12, Prop 24.3!
   - Flag ANY place where a step appeals to "similar to", "as in [Hu26c]", char-$p$ smoothness/separability, non-split twisting, torsion in cohomology, or vanishing of a characteristic-$p$ Chern class without explicit justification.

## Task 2 — Quick T⁰ Scan of `dtq1997/Schwartz-5PointEnergyDLC` (Exact `point-charges` Convergence Check!)
Via `gh api` (no cloning!), inspect `https://github.com/dtq1997/Schwartz-5PointEnergyDLC` (README, file tree, branches, PRs, Lean statements) and check exact-operator overlap with our `Foundation-0/math0` / `point-charges` 5-point energy formalization!

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_dissection_jihaoliu/JIHAOLIU_PART3_EXTRACTION_AND_5PT_SCAN.md` starting with `# VERDICT: PART3_EXTRACTED_FOR_FRONTIER_AUDIT`!
