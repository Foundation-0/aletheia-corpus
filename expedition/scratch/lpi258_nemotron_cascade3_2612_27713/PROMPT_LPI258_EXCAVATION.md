# LPI-258 Zero-Skim Excavation & Priority-1 Model Architecture / Quantization Blueprint (`vibe/mistral-5-0-flash`)

## Strict Rules
- **ZERO em dashes (`—`)** anywhere in prose, tables, code comments, or receipts!
- **STRICT H4 & PRIVACY AIR-GAP:** Work strictly in public `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`. Do NOT read or mention `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]/` or `[REDACTED_SECRET:private_org_ref]/`.
- **WEIGHTS=0 IN EXPEDITION:** NEVER download model weight files (`.safetensors`, `.bin`, `.gguf`) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`! Fetch ONLY lightweight metadata (`README.md`, `config.json`, `tokenizer_config.json`, `generation_config.json`, `model.safetensors.index.json`, HF API JSONs, arXiv/AlphaXiv paper text & linked public repos).
- **NAMING & CONSUMER VALUE RULES:** ZERO `sili-` prefixes anywhere. Target suffix `-mlabs`. Every quantization/research spec must deliver concrete consumer-hardware value on **NVIDIA RTX 3080 (8-10 GiB VRAM)** and/or **Apple Silicon M1 Max (32-64 GiB unified memory)** with standard runtime compatibility (no custom-ingredient incompatibility that fails to fit or run!).
- **K-11 ZERO-SKIM:** Read the full text of `arXiv:2612.27713` (HTML/PDF + AlphaXiv page/comments/code links) and the full HF repo metadata + paper/tech-report + community quants of `nvidia/Nemotron-Labs-Cascade-3-30B-A3B`.

## Mission Part 1: Full Zero-Skim Excavation of `https://www.alphaxiv.org/abs/2612.27713`
1. Fetch `https://www.alphaxiv.org/abs/2612.27713`, `https://arxiv.org/abs/2612.27713`, and the full text (`https://arxiv.org/html/2612.27713v1` or PDF via `pypdf`/`pdftotext` saved inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3_2612_27713/`). Also check any AlphaXiv overview/discussions and follow outbound GitHub/HF/author links (`SOP-9/10/18`, save link DAG to `LPI258_LINK_DAG.json`).
2. Earlier a 24-portal batch left only a 1-line note (`reverse-KL log-ratio variance bound`). Excavate the ENTIRE paper cleanly:
   - Exact problem statement, theorem statements, verbatim formulas, proofs, assumptions, failure modes, and empirical results.
   - Strip labels (`Law 5 Stage A -> B`) to bare mathematical operators.
   - Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "arXiv:2612.27713" --text "<clean summary + bare operators>" --json` (`SOP-19`) across our 7 pillars.
   - Apply `SOP-27` Recursive "Why?" Peeling + False-Bedrock Sieve (`T1-T4`): why does this exact operator / variance / bound structure appear here, what hidden default does it expose, and how does it connect concretely (or hit an exact `DI-1` obstruction) against:
     - `nvidia/Nemotron-Labs-Cascade-3-30B-A3B` (Cascade RL / post-training / distillation / quantization!),
     - `LPI-239` `Tidepool` (our bare-metal spherical/Walsh diffusion model and KL/G4/G2 walls!),
     - `Moissanite-Labs/{quant,interp,weft,kernels}` (our `SGQ4`, `PC-WSC`, `S220`, and `A_safe` advantage/KL work!).

## Mission Part 2: Complete Technical & Consumer-Value Blueprint for `https://huggingface.co/nvidia/Nemotron-Labs-Cascade-3-30B-A3B` (#1 Top Priority Model)
The PI has promoted `nvidia/Nemotron-Labs-Cascade-3-30B-A3B` to **#1 top priority** ahead of:
1. `nvidia/Nemotron-Labs-Cascade-3-30B-A3B`
2. `Glimmer 1.5` (`Muse Glimmer 1.5`)
3. `Inkling 2 Mini`
4. `Qwen 4`
5. `Gemma 4` (`E4B` only; plus MacBook-only `Mistral 5 Nano` side-track in `quant`)

Perform a thorough metadata & ecosystem audit (ZERO weight downloads into `expedition/`!):
1. Fetch HF API metadata, `README.md` (model card), `config.json`, `model.safetensors.index.json` (or file listing via HF API), and any linked technical report / NVIDIA repo (`SOP-9/10/18`).
2. Extract the **exact architecture anatomy**:
   - Total params, active params, layer schedule (hybrid Mamba-2 / SSM / GQA attention / MoE FFN exact pattern!), number of routed/shared experts, top-k routing, hidden dim, MoE intermediate dim, KV-head count, vocab size, context length, dtype (`BF16`/`FP8`?), license, and tensor-group parameter counts from `index.json` / `config.json`!
   - Compute exact **memory & bandwidth footprints** across precisions (`BF16`, `FP8`, `Q4_K_M`, `IQ4_XS`, `IQ3_XXS`, `IQ2_XXS`, `Q2_K`, `MLX 4-bit / 3-bit / mixed-bit`, mixed-precision keeping Mamba/SSM/attention/router at high precision and experts at low bitwidth!).
3. **Audit Existing Public HF Quants & Derivatives:** Query HF Hub API (`https://huggingface.co/api/models?search=Nemotron-Labs-Cascade-3-30B-A3B` and related `Cascade-3-30B` / `Nemotron-3` queries) to see what GGUF / MLX / AWQ / FP8 / EXL3 quants ALREADY exist, what bitwidths they use, and WHERE the genuine consumer-value gap is!
4. **Design Concrete Research + Consumer-Value Release Specs (RTX 3080 + Apple Silicon M1 Max):**
   - **RTX 3080 (8-10 GiB VRAM + 31 GiB host RAM):** Can a hybrid-precision GGUF (`llama.cpp` / `ik_llama.cpp` standard-compatible!) fit fully in VRAM or run blazingly fast with GPU-resident SSM/attention/shared-expert + CPU-offloaded/quantized routed experts (`-ot` tensor offload recipe + imatrix + our `PC-WSC` / Hessian-damped / layer-sensitivity recipe)? Compute exact GiB numbers!
   - **Apple Silicon M1 Max (32-64 GiB unified memory):** Design exact standard-compatible **MLX** and/or **GGUF** mixed-bit quantization spec (`Nemotron-Labs-Cascade-3-30B-A3B-<tag>-mlabs`) leveraging 3B-active bandwidth advantage + hybrid SSM/Attention protection (keeping Mamba/SSM state projections & router gates at 6-8 bit while compressing routed experts with sensitivity-weighted bit allocation), ready to hand off cleanly to the MacBook team in `Moissanite-Labs/quant`!
   - **Deeper Research & Cross-Pollination (`SOP-19` + `SOP-22`):** Check what Cascade RL / hybrid Mamba-MoE architecture reveals for our interpretability (`interp`), `quant`, `weft`, and `Tidepool` (and any direct intersection with `arXiv:2612.27713`!).

## Mission Part 3: Exact R4 Verifier (`verify_lpi258_operators.py`)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3_2612_27713/verify_lpi258_operators.py`:
- Pure exact arithmetic (`int`, `fractions.Fraction`), `0` floats, `0` bare `assert`s.
- Verify BOTH:
  1. Exact algebraic identities / bounds / counterexamples from `arXiv:2612.27713` (with explicit boundary tests!), AND
  2. Exact parameter-count & byte-budget conservation for `nvidia/Nemotron-Labs-Cascade-3-30B-A3B` from its live `config.json` / `index.json` across candidate NVIDIA RTX 3080 and Apple Silicon M1 Max quantization profiles!
- Run 3-mode R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm identical stdout SHA-256 and `rc=0`.

## Required Outputs (all inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3_2612_27713/`, ZERO em dashes!)
1. Full report: `EXCAVATION_LPI258_2612_27713_NEMOTRON_CASCADE3.md`
2. Outbound link DAG: `LPI258_LINK_DAG.json`
3. Exact R4 verifier: `verify_lpi258_operators.py`
4. Compact receipt (`<=14L`, `0` em dashes, key findings + exact `2612.27713` theorem/interposition + exact Nemotron Cascade-3 arch/VRAM/quant gap + SHA-256s): `RECEIPT_LPI258.md`
