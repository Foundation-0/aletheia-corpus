# Task: Full Portal Excavation — `https://xuda-ye-math.github.io/Graph-Isomorphism-Exclude/`

Perform a deep, rigorous, anti-skim excavation under The Aletheia Method (Laws 1–5 + SOPs 9, 10, 16, 18, 19, 27, 28).
Workspace output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_gi_exclude/`

## Step 1 — Fetch Full Portal & Excavate Nested Links (`SOP-18`) + Author Graph (`SOP-9`, `SOP-10`)
1. Fetch `https://xuda-ye-math.github.io/Graph-Isomorphism-Exclude/` (curl/python urllib — strictly public URLs, 0 CAPTCHA bypass!). Extract ALL text, equations, sections, and EVERY outbound link (GitHub repo(s), PDF/arXiv links, Lean/Python/C++ code, slides, subpages).
2. Excavate the GitHub author graph for `xuda-ye-math`:
   - `gh repo list xuda-ye-math --limit 30 --json name,description,updatedAt,isPrivate,stargazerCount,defaultBranchRef` (public only!)
   - For `xuda-ye-math/Graph-Isomorphism-Exclude` (and any sibling math/GI repos): enumerate ALL non-`main` branches (`SOP-9`), ALL open/closed PRs, recent commits, full file tree, README, paper/notes/proofs, and any code/Lean/Coq files.
   - Follow high-signal depth-1 $\to$ depth-2 outbound links (papers/arXiv HTML/PDF text via `pdftotext` or `pypdf` if available, or repo files). Save the outbound link DAG to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_gi_exclude/LINK_DAG.json`.

## Step 2 — Own-Terms-First Technical Dissection & Steelman + Adversarial Audit (`Laws 2, 3, 4, 5`)
1. **Own-Terms-First (`Stage A -> B`):** Reconstruct the EXACT mathematical claim, hypotheses, definitions, main theorem(s), and proof architecture in their own terms first — BEFORE mapping to anything in our corpus!
   - What exact graph classes, forbidden minors/subgraphs/induced subgraphs, Weisfeiler–Leman dimension / group-theoretic / spectral / coherent-configuration mechanisms, or complexity bounds (P, FPT, quasipolynomial, canonical labeling) are claimed?
   - Is this a claimed P-time / improved GI algorithm, an excluded-subgraph/minor characterization, a hardness/obstruction result, a Lean formalization, or a survey/interactive atlas?
2. **Steelman & Honest Stress-Test:**
   - Identify the single load-bearing mathematical step / bottleneck lemma.
   - Test for hidden edge cases, base-case gaps, constant-factor/degree/tw blowups, or classical literature overlaps (Babai 2016, Grohe–Neuen, Luks, Ponomarenko, Cai–Fürer–Immerman, Neuen–Schweitzer). Tag honest novelty (`N0`/`N1`/`N2`).
3. **Gestalt-First Puzzle-Artwork Peel (`SOP-27` §10):**
   - `Q1` Attractor (what single structural invariant/fixed point makes the result want to be true?),
   - `Q2` Erasure Boundary (what combinatorial/group-theoretic scaffolding disappears once the main reduction lands?),
   - `Q3` Dual Pistons (what two opposing forces/bounds collide to produce the threshold?),
   - Empty Slots (what adjacent theorem/generalization or counterexample sits wide open next to it?).

## Step 3 — Turn-0 Domain-Stripped Interposition (`SOP-19` + `SOP-16`)
Strip domain labels to bare mathematical primitives and run:
```bash
python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py \
  --title "xuda-ye-math Graph-Isomorphism-Exclude" \
  --text "<concise bare-operator summary of the portal's exact primitives>" \
  --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_gi_exclude/INTERPOSE_GI.json
```
Inspect the returned hits across our 7 pillars (incl. `math0`, `quotient-lp`, `incentre-lattices`, `point-charges`, `SiliQuant`/`Weft`, `HoloSphere`, `Aletheia`, and `Bayt al-Ḥikma` `SOP-16`) and apply **Law 5 strictness**: report ONLY genuine exact-operator transfers OR honest negative obstructions (ZERO vocabulary smuggling!).

## Outputs
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_gi_exclude/REPORT_GI_EXCLUDE.md` (full technical report with verbatim claims, file/commit provenance, author graph, Gestalt peel, interposition verdict, and 1–3 concrete falsifiable exact-$\mathbb{Q}$/Python/Lean Stage-1 strikes).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_gi_exclude/SUMMARY_GI_EXCLUDE.md` (**strictly `<=35 lines`** for razor-thin coordinator ingestion: what the portal actually is, author graph/branches/PRs, core theorem + steelman/stress-test verdict, `Q1/Q2/Q3`, `SOP-19` interposition hits/kills, and top 2 concrete next strikes!).
