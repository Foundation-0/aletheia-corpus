# Task: Full Portal Excavation (`P711` / `LPI-142`) — Thinking Machines Lab `inkling-2-mini-base`

**STRICT `H4` COMPLIANCE:** Zero Claude tools/APIs. Pure non-Claude scientific & systems excavation.
**DO NOT download multi-GB model weights** in this excavation pass — inspect web pages, HF API/model cards, `config.json`, `tokenizer_config.json`, GitHub repos, and eval/training metadata ONLY!

## Target URL
- `https://thinkingmachines.ai/news/inkling-2-mini-base/`

## Mandatory Aletheia Protocol Steps
1. **Full Page & SOP-18 Nested-Link Excavation:**
   - Fetch `https://thinkingmachines.ai/news/inkling-2-mini-base/` completely (public HTTP/curl/python urllib; zero CAPTCHA bypass).
   - Extract EVERY outbound link (depth 1 -> 2, cycle-safe): Hugging Face model/dataset/collection URLs, GitHub repos, technical blog posts, Tinker/training docs, eval suites, sibling checkpoints (especially comparing `inkling-2-mini-base` vs `inkling-2-mini` instruct/post-trained and any intermediate checkpoints!).
   - Query Hugging Face public API / raw `config.json` & `README.md` (if hosted on HF) to get **EXACT specs**:
     * Total params & active params (dense vs MoE vs hybrid),
     * Architecture class (`model_type`, layers, hidden size, FFN/MoE dims, heads/KV heads, RoPE base/theta/scaling, norm type, tied embeddings, vocab size, context length, dtype),
     * License & ToS / redistribution constraints,
     * Training tokens / data / benchmarks reported vs peer open base models,
     * Exact weight size on disk & VRAM footprint in BF16, FP8, INT4 (`SiliQuant` 4-bit / 3-bit / 2-bit), and whether it fits natively on our local **8 GiB VRAM / 31 GiB RAM** GPU (`nvidia-smi` check optional, don't allocate GPU!).
   - Save full link DAG to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_inkling2_mini_base/link_dag.json`.
2. **SOP-19 Turn-0 Domain-Stripped Interposition:**
   - Run:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "Thinking Machines inkling-2-mini-base" --text "<concise technical + architectural + base-vs-posttrained summary>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_inkling2_mini_base/sop19_interpose.json`
   - Cross-map against our ML repos (`Moissanite-Labs/{siliquant,transverse-interp,weft,holosphere,...}`) and verified operators:
     * **Interpretability / Base-vs-Tuned Diffing:** `transverse-interp`, `P537` weight-space Laplacian $\mathrm{tr}(L_{ws}\Delta W G_b \Delta W^\top)$, `SGQ4` orthogonal sub-updates $\cos(\Delta W_{A2},\Delta W_{A4})=-0.00085$, `A_safe = min(0, r - \bar{r})`, Schur-complement / Faddeev-LeVerrier spectral probes.
     * **Quantization & Inference:** `SiliQuant` (`PC-WSC` $H_a=H+aI$, `S220/222` affine RoPE bias factoring, Hadamard/FWHT + `atlas-lean#41883` Gaussian Hadamard tails, `HoloSphere`).
     * **Post-Training / Specialization:** pairing `inkling-2-mini-base` as a clean reference base model with Model Specializer-style rapid adaptation, LoRA/rank-controlled fine-tuning, and matched-null ablations.
3. **SOP-27 Future-Back Analysis & Concrete Experiment Menu:**
   - What unique experiments become possible specifically because we have BOTH an open **base** checkpoint (`inkling-2-mini-base`) AND its post-trained counterpart (or clean controlled specialization trajectories from base)?
   - Propose 3 concrete, falsifiable Stage-1 experiments ranked by `EV / cost` (exact local vs small-cloud hardware fit, matched nulls, kill gates).

## Output Files (Required!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_inkling2_mini_base/REPORT.md` — full technical spec sheet, license/ToS check, outbound links/repos, local 8 GiB VRAM feasibility analysis, SOP-19 RAG hits, and 3 concrete Stage-1 experiments + kill gates.
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_inkling2_mini_base/FINDINGS.md` — **strictly `<=35 lines`** executive summary (exact architecture/params/license/HF link, local 8 GiB VRAM fit verdict, top 3 research avenues for interpretability/training/quantization, top falsifiable Stage-1 experiment + kill gate).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_inkling2_mini_base/sop19_interpose.json` and `link_dag.json`.
