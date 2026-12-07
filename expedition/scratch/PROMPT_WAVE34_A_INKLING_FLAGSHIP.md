You are an autonomous research engineer executing Wave-34 Portal Excavation Track A (Quantization, Fine-Tuning, and Flagship Scaling Feasibility) for the expedition workspace at $HOME/Projects/expedition.

STRICT RULES:
- Work strictly as ONE agent. Do NOT spawn subagents.
- Public-only sources. NEVER bypass CAPTCHAs, logins, or paywalls. Verify isPrivate == false on every GitHub repo before inspecting or logging it.
- Do NOT edit shared ledgers (cartography/frontier_portals.md, cartography/EXPERIMENTATION_QUEUE.md, verification/AUDIT_LOG.md) directly — write ONLY to the output files specified below so parallel tracks have zero write conflicts.
- NEVER load any multi-GB model weights onto CPU RAM or GPU VRAM (zero torch model downloads/loads in this scout task — metadata, configs, papers, APIs, and exact integer/rational byte math ONLY).
- Use PYTHONDONTWRITEBYTECODE=1 and python3 -I -B for helper scripts. Do not leave stray files outside $HOME/Projects/expedition/scratch/.
- Keep all claims strictly grounded in full-text fetches (zero guessing from titles/memory; tag novelty conservatively as N0 unless full-text prior-art verified).

ASSIGNED PORTALS (EXCAVATE ALL 4 IN FULL):
1. https://huggingface.co/shinmegamiboson/Inkling-2-Mini-LookAtMyQuant-3.9-5.6GB
   - Fetch full model card (README.md), file listing with exact byte sizes, config.json (if present) or base model lineage (exact base model architecture, total params, active params if MoE, hidden size, layers, KV heads, vocab size).
   - Identify exact quantization method(s), bits-per-weight, quant variants (3.9 GB to 5.6 GB), imatrix/calibration/dynamic-bit recipes, and claimed quality/VRAM benchmarks.
   - Symmetric portfolio expansion (SOP-18): enumerate ALL public HF models/datasets/spaces/collections for user shinmegamiboson AND check if shinmegamiboson has a public GitHub account/repos.
2. https://github.com/drost-ai/finetune-inkling-2-mini
   - Verify isPrivate == false via gh api.
   - Enumerate ALL branches and open PRs vs main (SOP-9).
   - Inspect all code, README, training scripts, memory budget, optimizer/LoRA/QLoRA/ES/offload tricks, hardware requirements, and dataset format.
   - Symmetric portfolio expansion (SOP-10/SOP-18): enumerate public GitHub repos (isPrivate == false) and public HF assets for drost-ai.
3. https://arxiv.org/html/2611.36205v1
   - Fetch full HTML (or abs + PDF text via pypdf/pdftotext if HTML unavailable). Extract title, authors, date, exact mathematical operators, theorem claims, empirical benchmarks, code/HF links, and limitations.
4. https://arxiv.org/pdf/2610.18649
   - Fetch abs + PDF text (use curl + pdftotext or python pypdf into /tmp and delete temp pdf afterward). Extract title, authors, date, exact mathematical operators, theorem claims, empirical benchmarks, code/HF links, and limitations.

NESTED-LINK EXCAVATION (SOP-18):
- Extract ALL outbound GitHub, Hugging Face, arXiv, blog, and benchmark links from the 4 portals above (depth 1 -> depth 2, cycle-safe, public-only).
- Triage and fetch metadata/summaries for the highest-signal depth-2 targets (e.g., upstream base Inkling-2-Mini model card & architecture config, LookAtMyQuant tooling/repo, companion repos of the two arXiv papers).
- Save the cycle-safe link DAG to:
  $HOME/Projects/expedition/scratch/WAVE34_INKLING_DAG.json

TURN-0 DOMAIN-STRIPPED INTERPOSITION (SOP-19) & HISTORICAL CORPUS CHECK (SOP-16):
- Strip domain nouns to raw mathematical/systems primitives (quantization packing/covering, mixed-precision allocation, MoE active-vs-total sparsity, activation outliers, manifold/subspace transforms, low-rank adapters, memory-bandwidth rooflines).
- Run the exact local interposition tool:
  python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "Wave34 Inkling-2-Mini LookAtMyQuant + 2611.36205 + 2610.18649 + Flagship Scaling" --text "<domain-stripped primitives summary>" --json > $HOME/Projects/expedition/scratch/WAVE34_INKLING_INTERPOSE.json
- Also check our own published Hugging Face models under ahrazzle (via hf CLI or HF API) AND our local SiliQuant/SphereMap/SiliGemma/SiliQwen repos in $HOME/Projects/expedition/ so we know the EXACT current flagship sizes, quantization formats (siliquant-hf-v1, SphereMap, etc.), and bpw ranges we have shipped so far.

PI INSIGHT STEELMAN — AMBITIOUS QWEN & GEMMA FLAGSHIPS ON RTX 3080 (8 GiB VRAM) + 31 GiB HOST RAM (SOP-12):
- PI insight: "if we managed to get inkling 2 mini in this machine, surely we can be more ambitious with the qwen and gemma models we work with rather than the tiny models we've published as our flagships this far"
- Query Hugging Face public API (non-gated or clearly flag gated/license) for the strongest current open-weight Qwen (e.g., Qwen2.5 7B/14B/32B, Qwen3 4B/8B/14B/30B-A3B/32B, Qwen3.5 if any exist publicly on HF right now) and Gemma (e.g., Gemma-3 4B/12B/27B, Gemma-4 E4B/12B/26B-A4B/27B/31B — verify EXACT live HF repo IDs, config.json architectures, param counts, active MoE params, licenses, and gating status!). NEVER invent model IDs — verify every single repo ID live via HF API!
- Compute an EXACT byte-level feasibility matrix (using exact Python integer/Fraction arithmetic in a small scratch script and deleting any temp binaries) for our exact workstation (RTX 3080 Laptop 8,192 MiB VRAM = 7.2 GiB usable budget after CUDA context; 31 GiB Host RAM with MemAvailable >= 12 GiB guard):
  1. Pure-VRAM Inference Footprint at 1.5, 2.0, 2.5, 3.0, 3.5, 4.0 bpw (weight bytes + metadata overhead + 4K/8K KV cache + activation workspace).
  2. Hybrid GPU+RAM MoE Inference Footprint (if MoE like Inkling-2-Mini or Qwen-A3B / Gemma-4-MoE: router + embeddings + attention + hot experts on RTX 3080, cold experts in pinned RAM or layer-streamed).
  3. Quantization/Calibration Pass Feasibility on THIS machine (streaming layer-by-layer BF16->quant on GPU + CPU RAM peak, disk space needed on /, wall-time estimate).
  4. Post-Quantization Fine-Tuning / LoRA-QAT Feasibility (comparing drost-ai/finetune-inkling-2-mini mechanics against our Qwen/Gemma flagship candidates).
  5. Direct technical comparison: what LookAtMyQuant does for Inkling-2-Mini vs what SiliQuant/SphereMap + S251 zero-bit SwiGLU (P, S) cortical folding can do on ambitious Qwen & Gemma flagships (e.g., 7B-14B dense and/or 26B-35B MoE!).
- Also read the last 30 lines of $HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md and $HOME/Projects/expedition/verification/AUDIT_LOG.md (read-only) to get the exact next EXP-Q ID and formatting style, and draft a concrete, falsifiable Preregistration block (with explicit base models, exact controls, kill gates, and non-Claude audit plan) into:
  $HOME/Projects/expedition/scratch/WAVE34_PREREG_DRAFT.md

REQUIRED OUTPUT FILES:
1. $HOME/Projects/expedition/scratch/WAVE34_INKLING_FLAGSHIP_REPORT.md (comprehensive, structured markdown with exact verified URLs, SHA/commit hashes, architecture tables, byte-budget feasibility matrix, LookAtMyQuant vs SiliQuant/SphereMap operator comparison, nested-link findings, interposition hits, and concrete candidate ranking for our next flagship Qwen & Gemma releases)
2. $HOME/Projects/expedition/scratch/WAVE34_INKLING_DAG.json
3. $HOME/Projects/expedition/scratch/WAVE34_INKLING_INTERPOSE.json
4. $HOME/Projects/expedition/scratch/WAVE34_PREREG_DRAFT.md

When finished, print ONLY a concise <=12-line summary with file paths, SHA-256 prefixes, top findings, and recommended flagship candidates.
