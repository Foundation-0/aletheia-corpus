Execute Track 1 of `LPI-206`: Run our preregistered **`EXP-ML205-02`** (`Inkling-2-Mini-Base` vs `Inkling-2-Mini` FULL `1244/1244` streamed tensor diff + `Model Specializer` controller-vs-gate routing check) AND produce a deep, quantitative Base → Post-Trained interpretability analysis of the 26.4B 3-pass looped MoE architecture!

STRICT RULES:
- ZERO network downloads, ZERO cloud spend, ZERO writes to model checkpoints!
- Wrap any multi-GB tensor streaming command via:
  `time env PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --timeout-seconds 360 -- <cmd>`
- Keep RAM strictly streaming tensor-by-tensor (never load all 39 GB into RAM!).

Steps:
1. Inspect `$HOME/Projects/expedition/scratch/portals/ml_wave_dec20/ml205_stage1.py` around target `02` to see exact local paths of `Inkling-2-Mini-Base` and `Inkling-2-Mini` safetensors and the exact `Model Specializer` router gate (`ḡ >= 0.10`, `p <= 0.05`).
2. Run the preregistered target `02` (`--cpu` via `host_resource_guard.py` using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`) and save the exact JSON output to:
   `$HOME/Projects/expedition/scratch/lpi206_ml_campaign/exp_ml205_02_seed205.json`
   Verify 3× R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) on a fast deterministic subset or confirm zero bare `assert`s & zero warnings!
3. Write and run a fast streaming analysis script (`$HOME/Projects/expedition/scratch/lpi206_ml_campaign/analyze_inkling2_1244.py`, 0 bare `assert`s, streaming tensor-by-tensor) across ALL `1244/1244` matched tensors of `Inkling-2-Mini-Base` vs `Inkling-2-Mini` (and compare summary structure against our cached `ahrazzle/SilInkling-2-Mini-FormA` if present in `~/.cache/huggingface/hub/`!) computing:
   - Exact tensor taxonomy breakdown: **Pre-loop layers (0..5)** vs **3-pass Looped Core (`core_start=6..18`)** vs **Post-loop layers (`19+`)**, AND **loop-controller / gate tensors (`gate_rank=64`)** vs **MoE routers** vs **MoE experts** vs **attention Q/K/V/O** vs **embeddings/norm/lm_head**.
   - Exact per-tensor relative Frobenius shift `||ΔW||_F / ||W_base||_F`, cosine alignment, spectral/singular-value concentration (top-k energy / effective rank `exp(H(σ²))` on representative 2D weight diffs!), and `sign-exchangeability` permutation p-value!
   - Exact `Model Specializer` routing verdict: where did post-training concentrate its weight-space change (loop controller vs routers vs experts vs attention)? What concrete implication does this have for **targeted quantization (`SiliKling-v2` — allocate high precision ONLY to high-ΔW/controller/router tensors, aggressive dyadic low-bit to low-ΔW experts!)** and **targeted post-training / LoRA / `REINFORCE-K` specialization**?
4. Write the full quantitative report to:
   `$HOME/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_T1_INKLING2_1244_DIFF.md`
5. Write a concise `<=25`-line receipt to:
   `$HOME/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_T1.md`
   with exact `EXP-ML205-02` gate verdict (`PASS`/`FALSIFIED`), `1244/1244` match status, top-10 largest relative-ΔW tensors, exact loop-core vs pre/post vs controller-vs-gate ratios, and concrete `SiliKling-v2` optimization implications.
