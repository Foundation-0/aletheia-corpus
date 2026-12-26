You are executing **Deep Portal Excavation Batch B (`LPI-215`, arXiv + Inference/Systems — ZERO SKIMMING, `K-11`, `SOP-9/10/18/19`)**.

### Portals to Excavate in Full
1. `http://arxiv.org/html/2610.33391v1` (also try `https://arxiv.org/html/2610.33391v1` and `https://arxiv.org/abs/2610.33391`):
   - Fetch the FULL paper HTML/text (zero skimming!). Extract exact title, authors, date, core problem, exact equations/algorithms/theorems, key quantitative results, failure modes/obstructions, and outbound code/HF links (`SOP-18`).
2. `https://github.com/meta-models/muse-inference`:
   - Inspect full repo structure, README, license (check carefully for any Meta proprietary/ToS restrictions — note license verbatim; NEVER copy proprietary raw files into our repos if restricted!), key source modules, non-`main` branches, open PRs (`SOP-9`), and scan `meta-models` public repos (`SOP-10`, `isPrivate==false`).
   - Specifically evaluate how `muse-inference` handles inference, kernels, quantization, KV-cache, speculative/diffusion decoding, or Muse Glimmer 1.5 / Spark / Ember / Wonder compatibility, and what exact operators or PR/benchmark/quant unlocks connect to our `Moissanite-Labs` work!
3. `https://github.com/jesdga95/basalt`:
   - Inspect full repo structure, README, license, key source files, non-`main` branches, open PRs (`SOP-9`), and scan `jesdga95`'s public repos (`SOP-10`, `isPrivate==false`).
   - Extract exact architecture/math/ML/systems primitives and check for convergence with our C++20 bare-metal stack, quantization, diffusion, or interpretability pillars!

### Mandatory `SOP-19` Domain-Stripped Interposition + `SOP-25/27` Lens
- Strip domain labels from each of the 3 portals to raw mathematical/systems primitives (Stage A -> B) and run:
  `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "<portal>" --text "<bare operators>" --json`
  for EACH of the 3 portals!
- For every real match, state the exact typed transfer OR concrete obstruction (Law 5, zero vocabulary smuggling!).
- Check if any concrete upstream bug fix, benchmark, or synergy (`SOP-23`) exists on these repos.

Write a crisp, dense, evidence-first report (`<= 65` lines, zero em dashes!) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI215_BATCH_B_SYS.md`
covering all 3 portals in full depth, exact equations/architectures, `SOP-9`/`SOP-10` findings, `SOP-19` interposition hits, and concrete next actions.
