# Task: Full Portal Excavation — `https://galilei.com/research/who-specs-the-provers/`

Perform a deep, rigorous, anti-skim excavation under The Aletheia Method (Laws 1–5 + SOPs 9, 10, 16, 18, 19, 27, 28).
Workspace output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_galilei_specs/`

## Step 1 — Fetch Full Portal & Excavate Nested Links (`SOP-18`) + Linked Repos/Authors (`SOP-9`, `SOP-10`)
1. Fetch `https://galilei.com/research/who-specs-the-provers/` (curl/python urllib — strictly public URLs, 0 CAPTCHA bypass!). Extract the COMPLETE article text (every section, quote, table, case study, taxonomy, benchmark number, citation, and outbound link — zero skimming!).
2. Follow ALL high-signal outbound links (`depth 1 -> 2`, cycle-safe, public only): linked papers, GitHub repos, Lean/Coq/Isabelle code, benchmark datasets, author profiles, and sibling articles on `galilei.com/research/`. Save the outbound link DAG to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_galilei_specs/LINK_DAG.json`.
3. For any linked GitHub org/repos (e.g., Galilei org, authors' public repos): enumerate public repos (`SOP-10`), non-`main` branches, and open PRs (`SOP-9`).

## Step 2 — Own-Terms-First Technical Dissection & Audit Against Our Own Verification Stack (`Laws 2, 3, 4, 5`)
1. **Own-Terms-First (`Stage A -> B`):** Reconstruct the EXACT thesis, failure-mode taxonomy (vacuous hypotheses, definition drift, weak/trivialized statements, axiom smuggling, typeclass/coercion traps, autoformalization gaming, spec-to-informal misalignment, etc.), empirical statistics/case studies, and proposed solutions in the authors' own terms first!
2. **Direct Forensic Audit Against Our Own Workflows & Recent Formalizations:**
   - Cross-check EVERY failure mode identified by Galilei directly against:
     * our `aletheia` audit stack (`[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/` — `audit-check`, `--lean-audit`, `R4_AST_LEAN_HYGIENE.md`),
     * our freshly pushed `Foundation-0/math0#191` (`UniversalCurvatureRigidity.lean`, `AbcSharp70.lean`, `Erdos977OrderClass.lean`, `ManyTermsUnlocks.lean`, `BrownianGramDirichlet.lean`),
     * our `plasma-ai/erdos#76..#80` / `atlas-lean` / `formal-conjectures` submissions, and
     * `anthropics/rattle` (if we already have notes under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/`!).
   - Be brutally honest: WHERE do we already close Galilei's failure modes, and WHERE do we still have a genuine blind spot / spec-verification gap we can immediately harden?!
3. **Gestalt-First Puzzle-Artwork Peel (`SOP-27` §10):**
   - `Q1` Attractor (what single formal/epistemic principle governs specification fidelity — e.g., semantic witnessability, non-vacuity duals, bi-directional specification checking, adversarial countermodel hunting?),
   - `Q2` Erasure Boundary (where does kernel verification end and specification ambiguity begin?),
   - `Q3` Dual Pistons (what two opposing checks — e.g., positive instantiation/witness existence vs negative perturbation/falsification — trap vacuous or drifted specs?),
   - Empty Slots (what concrete, machine-checkable spec-auditor mechanism is missing in current Lean 4 / `aletheia` tooling?).

## Step 3 — Turn-0 Domain-Stripped Interposition (`SOP-19` + `SOP-16`)
Strip labels to bare formal/verification primitives and run:
```bash
python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py \
  --title "Galilei Who Specs the Provers" \
  --text "<concise bare-operator summary of the portal's exact primitives>" \
  --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_galilei_specs/INTERPOSE_GALILEI.json
```
Inspect hits across our 7 pillars (especially `Aletheia`, `math0`, `Bayt al-Ḥikma` `SOP-16`) with strict Law-5 honesty.

## Outputs
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_galilei_specs/REPORT_GALILEI_SPECS.md` (complete technical dissection, taxonomy, empirical numbers, linked repos/papers, self-audit against our own Lean stack & `math0#191`, Gestalt peel, interposition verdict, and concrete Stage-1 engineering/math strikes).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_galilei_specs/SUMMARY_GALILEI_SPECS.md` (**strictly `<=35 lines`** for razor-thin coordinator ingestion: core thesis + key empirical data/taxonomy, outbound repos/links, exact self-audit findings on our Lean/Aletheia stack, `Q1/Q2/Q3`, `SOP-19` hits, and top 2 concrete next actions!).
