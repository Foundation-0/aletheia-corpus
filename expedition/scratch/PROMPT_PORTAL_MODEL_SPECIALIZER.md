# Task: Full Portal Excavation (`P710` / `LPI-141`) — Google Research "Model Specializer" (`arXiv:2612.25603v2`)

**STRICT `H4` COMPLIANCE:** Zero Claude tools/APIs. Pure non-Claude scientific excavation.

## Target URLs (Read BOTH IN FULL — NEVER skim abstract only!)
1. Blog: `https://research.google/blog/beyond-the-bottleneck-rapid-ai-prototyping-with-model-specializer/`
2. Full Paper: `https://arxiv.org/html/2612.25603v2` (if HTML is truncated or missing figures/tables, also check `https://arxiv.org/abs/2612.25603v2` and/or `https://arxiv.org/src/2612.25603v2` / `https://arxiv.org/pdf/2612.25603v2` — public URLs only, zero CAPTCHA bypass).

## Mandatory Aletheia Protocol Steps
1. **Full-Text Technical Extraction (Own Terms First — Law 5):**
   - Extract exact problem statement, core mechanism/architecture of **Model Specializer**, all key equations verbatim (loss functions, distillation/routing/hypernetwork/LoRA/adapter/synthetic-data/optimization equations), exact model families & scales tested, compute/latency/data budgets, benchmarks & quantitative tables, ablations, negative results, and stated limitations/failure modes.
2. **SOP-18 Nested-Link & Portfolio Excavation:**
   - Extract ALL outbound links (depth 1 -> 2, cycle-safe, public-only): GitHub repos, Hugging Face models/datasets/spaces, author public repos, companion papers, demo/Colab/code releases. Save DAG to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_model_specializer/link_dag.json`.
   - Check licenses carefully on any linked code/weights/datasets!
3. **SOP-19 Turn-0 Domain-Stripped Interposition:**
   - Strip domain labels to bare mathematical/systems operators (`Stage A -> B`), and run:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "Model Specializer (arXiv:2612.25603v2)" --text "<concise bare-operator summary + key equations>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_model_specializer/sop19_interpose.json`
   - Inspect top RAG hits across our 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`, `math0`/`quotient-lp`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Hikma`) and check our local ML findings (`SGQ4`, `PC-WSC` $H_a=H+aI$, `P537` weight-space Laplacian $\mathrm{tr}(L_{ws}\Delta W G_b \Delta W^\top)$, `S220/222` RoPE bias factoring, `transverse-interp`, plus recent math breakthroughs like `atlas-lean#41883` Hadamard Gaussian tails, Faddeev-LeVerrier $O(Nd^2)$ resolvents, Schur-complement inertia, tropical Newton polygons, exact quotient-LP).
   - For every claimed convergence, apply **Law 5 Exact-Operator Transfer** (distinguish genuine shared operator/obstruction vs surface vocabulary overlap!).
4. **SOP-27 Future-Back Inversion & Recursive "Why?" Peeling (3+ layers until physical/information-theoretic bedrock):**
   - Peel the hidden assumptions inside Model Specializer (what bottleneck does it actually eliminate vs shift? Where does its specialization map hit rank/information/Hessian/distillation walls?).
5. **Falsifiable Stage-1 Experiments & Braids:**
   - Propose 3 concrete, falsifiable Stage-1 experiments (with exact kill gates, matched nulls, and compute/VRAM budget for our local 8 GiB VRAM / 31 GiB RAM machine vs small cloud), INCLUDING specifically how Model Specializer braids with a clean open base model (e.g. `inkling-2-mini-base`) and our `SiliQuant` / `transverse-interp` / `SGQ4` / `P537` stack!

## Output Files (Required!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_model_specializer/REPORT.md` — thorough technical dossier (verbatim equations, tables, outbound links/licenses, SOP-19 RAG hits, SOP-27 Why-Peel, 3 falsifiable experiments + kill gates).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_model_specializer/FINDINGS.md` — **strictly `<=35 lines`** executive summary (exact mechanism, verbatim core equation(s), key numbers, code/license status, top 3 exact-operator convergences w/ our stack, top falsifiable Stage-1 experiment + kill gate).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_model_specializer/sop19_interpose.json` and `link_dag.json`.
