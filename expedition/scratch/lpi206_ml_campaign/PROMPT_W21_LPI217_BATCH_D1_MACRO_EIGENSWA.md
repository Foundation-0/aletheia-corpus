You are executing **Deep Portal Excavation Batch D1 (`LPI-217`: Macro Architecture + arXiv:2605.04418v2 + Fermion Research `GPT-2 in 2265 steps` + `fermionresearch/eigen-swa` — ZERO SKIMMING, `K-11`, `SOP-9/10/18/19/22b/27`)**.

### Portals to Excavate in Full
1. **`https://erstinan.github.io/blog/macro/`** AND **`https://arxiv.org/html/2605.04418v2`**
   - Fetch FULL text of BOTH the blog post and the arXiv HTML paper (zero skimming!).
   - Extract exact equations, macro-architecture/routing/optimizer/scaling laws, empirical speedups/perplexity gains, failure modes/ablations, and scan `erstinan`'s public GitHub repos (`SOP-10`, `isPrivate==false`).
2. **`https://fermionresearch.com/`**, **`https://fermionresearch.com/research/gpt-2-in-2265-steps/`**, AND **`https://github.com/fermionresearch/eigen-swa`**
   - Fetch FULL text of both Fermion Research pages (plus any linked technical posts/papers, `SOP-18`).
   - Inspect full source code, math, hyperparameters, non-`main` branches, and open PRs (`SOP-9`) of `fermionresearch/eigen-swa`, PLUS scan all public repos under `fermionresearch` (`SOP-10`, `isPrivate==false`).
   - Extract the **EXACT mathematical operator of `Eigen-SWA`** (how eigenvectors/spectral subspaces/covariance/SWA iterate averaging are computed and applied, exact step counts, val loss at 2265 steps, overhead, and ablation gaps!).

### Mandatory Cross-Pollination (`SOP-19` + `SOP-22b` Braiding + `SOP-27` Why-Peel)
1. Strip domain labels to bare mathematical operators (Stage A -> B) and run:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "<portal>" --text "<bare operators>" --json`
   separately for (a) `macro + arXiv:2605.04418v2` and (b) `fermionresearch/eigen-swa + gpt-2-in-2265-steps`.
2. **Exact-Operator Braiding Analysis (Zero Vocabulary Smuggling!):**
   - How does `Eigen-SWA` (spectral subspace averaging / low-curvature directions) connect mathematically to:
     - Our **Paper 2** (*The Radial Blind Spot in RMSNorm Transformers* — radial vs tangent updates, Value-Brake layers, and `PC-WSC` $H_a = H + a I$)?
     - Our **Paper 3** (*Diffusion Scan Cycle* — does `Eigen-SWA` / spectral trajectory smoothing apply to **diffusion LLM training or scan-cycle weight/logit trajectories** without the absorbing-mask context-jump smear we saw in Wave 1B/1C?!)?
     - Our **math0 / continuum** spectral/Schur/moment operators?
   - Propose **1-2 crisp, falsifiable Stage-1 experiments** (with matched nulls and exact kill gates!) that test the strongest braided hypothesis!

Write a crisp, deeply technical, equation-rich report (`<= 65` lines, zero em dashes!) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI217_BATCH_D1_MACRO_EIGENSWA.md`
covering every portal in full, exact equations, `SOP-9`/`10`/`19` hits, `SOP-22b` braiding opportunities, and falsifiable next experiments.
