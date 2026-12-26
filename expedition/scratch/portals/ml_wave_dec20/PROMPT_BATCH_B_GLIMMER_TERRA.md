You are executing a thorough, zero-skim (`K-11`) Portal Excavation + `SOP-9`/`10`/`18`/`19` + **Muse Glimmer 1.5 (`siliglimmer`) Convergence Synthesis** on Batch B (7 portals; `LPI-205`).

### Batch B Portals (Excavate ALL 7 Deeply)
1. **`https://github.com/Moissanite-Labs/siliglimmer`** — **PI PRIORITY ANCHOR (Muse Glimmer 1.5 — best pareto frontier open model!):**
   - Clone into `$HOME/Projects/expedition/scratch/portals/ml_wave_dec20/siliglimmer_repo` (read-only inspection).
   - Enumerate ALL branches, open/merged PRs (`SOP-9`), issues, commits, scripts, architecture configs, quantization recipes, benchmarks, and current blockers/next steps!
2. **`https://labs.baseten.co/articles/nibbling-open-source-post-training`**
   - Fetch full article text (+ check outbound links `SOP-18`), extract concrete post-training techniques, cost/efficiency findings, and direct applicability to `siliglimmer` / SiliQuant!
3. **`https://thinkingmachines.ai/news/inkling-2-mini-base/`**
   - Fetch full post + outbound links/HF checkpoints (`SOP-18`), map exact base-vs-instruct diff opportunities (recall we already have SiliQuant / SiliKling work — check `$HOME/Projects/expedition/cartography/` for existing `inkling` / `silikling` / `siliqing` notes!).
4. **`https://thinkingmachines.ai/news/tinkerbench/`**
   - Fetch full post + outbound links/repos (`SOP-18`), extract benchmark design, tasks, evaluation harness, and how it fits our post-training/specializer/Glimmer 1.5 work!
5. **`https://research.google/blog/beyond-the-bottleneck-rapid-ai-prototyping-with-model-specializer`**
   - Fetch full post + linked paper/code (`SOP-18`), extract exact Model Specializer mechanism, and design concrete experiments fusing **Model Specializer + Inkling-2-Mini base/instruct diffs + Muse Glimmer 1.5 (`siliglimmer`)**!
6. **`https://github.com/lxe/inference-optimization/`**
   - Inspect repo structure, branches/PRs (`SOP-9`), author public repos (`SOP-10`), core kernels/techniques/benchmarks, and exact transfer targets for `siliglimmer` / `SiliQuant` / `SiliKernels`!
7. **`https://github.com/Sudhendra/pretrain-index`**
   - Inspect repo structure, branches/PRs (`SOP-9`), author public repos (`SOP-10`), exact indexing/retrieval mechanism over pretraining corpora, and how it intersects with base-vs-instruct diffs, `siliglimmer`, and our `epistemic_rag` / corpus work!

### Mandatory Interposition & Why-Peel (`SOP-19` & `SOP-27`)
- Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "<portal>" --text "<bare-operator primitives>" --json` for each portal.
- Strip marketing/ML buzzwords to bare operators (`Stage A -> Stage B`), perform concise `SOP-27` Why-peeling on the strongest cross-portal pattern (especially around `siliglimmer` + post-training nibbling + specializer + pretrain-index + inference-opt), and propose **3–5 concrete falsifiable Stage-1 experiments** (with exact kill gates, zero paid cloud spend unless flagged!).

Write the complete technical report to:
`$HOME/Projects/expedition/scratch/portals/ml_wave_dec20/REPORT_BATCH_B_GLIMMER_POSTTRAIN.md`
AND write a dense executive receipt (`<=35` lines) to:
`$HOME/Projects/expedition/scratch/portals/ml_wave_dec20/RECEIPT_BATCH_B.md`.
