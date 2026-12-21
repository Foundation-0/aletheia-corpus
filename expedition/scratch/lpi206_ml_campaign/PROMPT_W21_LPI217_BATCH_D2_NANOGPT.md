You are executing **Deep Portal Excavation Batch D2 (`LPI-217`: Modded-NanoGPT PR #421 + arXiv:2602.07145 AND PR #427 + arXiv:2607.27731 — ZERO SKIMMING, `K-11`, `SOP-9/10/18/19/22b`)**.

### Portals to Excavate in Full
1. **Pair 1: `https://arxiv.org/pdf/2602.07145` + `https://github.com/KellerJordan/modded-nanogpt/pull/421`**
   - Fetch FULL text of `arXiv:2602.07145` (try `https://arxiv.org/html/2602.07145` first; if unavailable, download PDF to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pdfs/` and extract full text via `pdftotext` or Python `pypdf`/`fitz` — ZERO skimming of abstract only!).
   - Fetch FULL diff, description, comments, review discussion, and benchmark wall-clock/val-loss numbers of `KellerJordan/modded-nanogpt#421` (via `gh pr view 421 --repo KellerJordan/modded-nanogpt --comments` and `gh pr diff 421 --repo KellerJordan/modded-nanogpt`!).
2. **Pair 2: `https://arxiv.org/pdf/2607.27731` + `https://github.com/KellerJordan/modded-nanogpt/pull/427`**
   - Fetch FULL text of `arXiv:2607.27731` (try HTML first, else download PDF and extract full text cleanly — ZERO abstract-only skimming!).
   - Fetch FULL diff, description, comments, review discussion, and benchmark wall-clock/val-loss numbers of `KellerJordan/modded-nanogpt#427`!
   - Also check the latest `modded-nanogpt` record log & recent open/merged PRs around `#421`–`#427` (`SOP-9`) so we don't miss context or follow-up reverts/improvements!

### Mandatory Cross-Pollination (`SOP-19` + `SOP-22b` Braiding + Ledger Sync)
1. Strip labels to exact mathematical/optimization/architectural operators (Stage A -> B) and run:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "<pair>" --text "<exact equations and bare operators>" --json`
   for BOTH Pair 1 (`PR #421 + 2602.07145`) and Pair 2 (`PR #427 + 2607.27731`).
2. **Exact-Operator Convergence Check:**
   - How do the exact operators in PR `#421` (`2602.07145`) and PR `#427` (`2607.27731`) intersect:
     - Our **Paper 2** (*The Radial Blind Spot in RMSNorm Transformers* — radial vs tangential step geometry, Value-Brake layers, attention/MLP opposition, `PC-WSC` / quantization)?
     - Our **Paper 3** (*Diffusion Scan Cycle* — text/code dLLM pretraining, architectural speedups, discrete diffusion convergence)?
     - Our **Moissanite-Labs** inference/quantization/custom-C++ stack?
   - Propose **1-2 concrete, falsifiable Stage-1 tests** (including whether any PR `#421`/`#427` operator transfers directly to training or decoding **text/code diffusion LLMs** or fixing radial blind spots!).
3. Register all 9 portals cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (check highest existing `LPI-*` number so ZERO ID collision!) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (strictly append cleanly without disturbing prior rows!).

Write a crisp, equation-rich, deeply technical report (`<= 65` lines, zero em dashes!) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI217_BATCH_D2_NANOGPT.md`
covering both papers and both PR diffs in full depth, exact equations & speedrun timings, `SOP-19` interposition hits, braiding unlocks, and ledger sync confirmation.
