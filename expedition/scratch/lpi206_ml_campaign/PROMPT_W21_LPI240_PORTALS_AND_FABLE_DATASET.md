# Task: `LPI-240` Full `K-11` Source Excavation, `SOP-9`/`10`/`18`/`19` Interposition & `LPI-239` Integration

## Objective
Excavate four high-signal portals at full source depth (`K-11` — read actual code, formulas, branches, open PRs, and dataset metadata/samples, NEVER skim READMEs alone!) so every exact mathematical/engineering operator and dataset spec feeds directly into our from-scratch bare-metal C++20 diffusion architecture (**`LPI-239`**).

## Targets
1. **`https://github.com/RitOnchain/llm-inference-engineering`**
   - Clone shallow `--depth 1` into `/tmp/lpi240_portals/llm-inference-engineering`, enumerate ALL branches & open PRs (`SOP-9`), inspect license, commit SHA, and core source code/kernels/benchmarks.
   - Extract exact bare-metal/C++/CUDA/SIMD inference operators, memory-layout tricks, or obstructions relevant to `LPI-239` and our `Moissanite-Labs/{diffusion,kernels,quant}` stack.
2. **`https://github.com/Niko1221/Strata`** (+ **`SOP-10` Author-Graph Scan of `Niko1221`**)
   - Clone shallow `--depth 1` into `/tmp/lpi240_portals/Strata`, enumerate ALL branches & open PRs (`SOP-9`), inspect license, commit SHA, architecture/math/source code at full depth.
   - Run `SOP-10` public repo enumeration (`gh api users/Niko1221/repos --paginate` filtering `isPrivate==false`) and flag any high-signal sibling repos by `Niko1221`.
   - Extract exact `Stage A -> Stage B` operators & check direct fit/obstructions for `LPI-239`.
3. **`https://github.com/ErstinAn/titanprecond`** (Deep Source Verification beyond Portal 737)
   - First check existing entry for Portal 737 in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_BATCH_E_DEPTH2_PORTALS.md`.
   - Clone shallow `--depth 1` into `/tmp/lpi240_portals/titanprecond`, check latest commit SHA, ALL branches & open PRs (`SOP-9`), and extract exact preconditioning equations (e.g., Kronecker/Shampoo/SOAP/eigenbasis/spectral norm/spherical preconditioner details!), computational cost $O(\cdot)$, numerical stability guards, and exact C++20 implementability for `LPI-239` Stage-3 from-scratch training!
4. **`https://huggingface.co/datasets/DSFFGFG456/fable-5-coding-and-debugging-traces`** (+ **`SOP-18` Public HF Portfolio Scan of `DSFFGFG456`**)
   - Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (`huggingface_hub.HfApi`) — **DO NOT download the full dataset to disk and NEVER put dataset files in `expedition/`!**
   - Inspect exact pinned commit SHA, card metadata, license/provenance/ToS, file listing & total byte size, column schema, row count, token/character length distribution (stream ONLY the first ~20–50 rows via HF datasets server API or HTTP range/parquet header!), and check data quality/formatting (do rows contain iterative `bug -> reasoning/debug trace -> patch -> test` refinement chains? Code languages? Any safety/license/ToS caveats?).
   - Also enumerate `DSFFGFG456`'s public HF models/datasets/spaces/collections (`SOP-18`).
   - Design a clean, lightweight **streaming/sharding plan** to pull a small verified byte-level slice (e.g., 5–20 MB staged in `/tmp` or `$HOME/hf-datasets/`, NEVER in `expedition/`) for our **`LPI-239` Stage-3 pure C++20 from-scratch training benchmark**!

## Mandatory Protocol Steps
1. **Run `SOP-19` Turn-0 Domain-Stripped Interposition** for each of the 4 portals using:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "..." --text "..." --json > /tmp/lpi240_portals/interpose_<name>.json`
   (redirect JSON to files to avoid stdout truncation, then summarize exact pillar hits & Law-5 obstructions in your report!). If a repo has many open PRs (like `Strata`), list them compactly via `gh pr list --limit 50 --json number,title,headRefName,updatedAt` and deeply inspect the top 5 highest-signal architecture/kernel/training PRs. You MUST complete the full report AND update `cartography/frontier_portals.md` before finishing!
2. **Register new portals in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`:**
   - Check the highest existing Portal ID first (last was Portal 754) and append strictly sequential new Portal IDs (755, 756, 757, ...; update/cross-reference Portal 737 for `ErstinAn/titanprecond` instead of duplicating it!).
   - ZERO em dashes (`—`)!
3. **Clean up `/tmp/lpi240_portals` before finishing.**
4. **ZERO heavy PyTorch training / full dataset downloads / weights in `expedition/`.**

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI240_PORTALS_AND_FABLE_DATASET.md` (zero em dashes!) containing:
1. Summary table of all 4 portals (pinned commit SHAs, licenses, branches/open PRs, Portal IDs, `SOP-19` pillar hits).
2. Deep `Stage A -> Stage B` operator extraction + obstructions for `llm-inference-engineering`, `Strata`, and `titanprecond` (plus `Niko1221` author-graph gems).
3. Full audit of `DSFFGFG456/fable-5-coding-and-debugging-traces` (size, row count, license/provenance, schema, sample structure, `DSFFGFG456` HF portfolio) + concrete 5–20 MB streaming/tokenization-free byte-slice recipe for **`LPI-239` Stage-3 pure C++20 from-scratch training**!
4. Direct integration recommendations for **`LPI-239` Stage-2 Frontier Ping-Pong (`gpt-6.3-astra` x `mistral-5-0-flash`)**.
