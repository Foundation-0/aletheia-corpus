# Dory-2.0-4B Cross-Silicon Breakthrough Benchmark & Staging on RTX 3080 (Strict H4: Astra 6.3, ZERO Claude)
# Head-to-Head: `H_64 + D_64 + LUT4 (+ LS3 / Loop-Protected)` vs `SphereMap-v2 IH-4` vs `BF16`

Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/dory2_4b_lut4_rtx3080/`
Staging directory for winning release (ALL weights MUST live ONLY here; `WEIGHTS=0` inside `$HOME/Projects/expedition/`!):
`$HOME/hf-releases/dory-2.0-4b-spheremap-v3-lut4/`

## Mandatory Skills & Rules to Read First
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before staging the model card and manifest.
2. **K-06 Host & GPU Guard (MANDATORY):**
   - Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (with `HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`).
   - Wrap EVERY GPU run in:
     `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds <N> -- <cmd>`
   - Initialize `cuda:0` before `reset_peak_memory_stats`, chunk logits `< 8 GiB`, free tensors + `torch.cuda.empty_cache()`, verify `torch.cuda.memory_allocated() == 0` AND `nvidia-smi < 50 MiB` after EVERY GPU subprocess!
   - NEVER store any `.safetensors`, `.bin`, `.pt`, or `.pth` files inside `$HOME/Projects/expedition/`. Put all checkpoints/weights strictly inside `$HOME/hf-releases/dory-2.0-4b-spheremap-v3-lut4/`.

## Scientific & Engineering Objective
Apple Silicon M1 Max (`Moissanite-Labs/quant#226`) just discovered that **`H_64 + D_64 + LUT4`** (64-point Walsh-Hadamard transform + diagonal sign-flip `D_64` + 4-bit non-uniform `LUT4` codebook + selective high-precision `LS3` protection on top outlier `down_proj` layers) closed **97.7%** of the `down_proj` KL spike while running **1.40x faster and 1.52x lower GPU energy** than `SphereMap-v2 IH-4` on Metal!

Now test whether that exact breakthrough transfers to **NVIDIA RTX 3080 Laptop GPU (`sm_86`, 8 GiB VRAM)** on **`nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16`** (cached locally at `$HOME/.cache/huggingface/hub/models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/snapshots/`), a cutting-edge **4-loop recurrent Householder transformer** (`14` input + `4 × 24` recurrent + `14` output = `124` effective layers, `relu2` MLP, `hidden_size=3072`, `intermediate_size=12288`)!

## Exact Experimental Protocol (Apples-to-Apples, Zero Shortcuts!)
1. **Inspect Existing Baselines Locally:**
   - Base BF16 cache: `$HOME/.cache/huggingface/hub/models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/snapshots/`
   - Prior Tier-2 `IH-4` staging: `$HOME/hf-releases/dory-2.0-4b-spheremap-v2/tier2_cuda_metal_ih4/` (inspect `dory_spheremap.py`, `quant_manifest.json`, `eval_protocol.json`).
   - Also inspect `$HOME/Projects/expedition/scratch/sprint_dec24/gemma4_e4b_v2_release/` for clean SphereMap-v2 staging conventions and `publish_hf_artifact.sh` requirements.
   - Check local WikiText-2 test corpus path (find existing local cached `wikitext-2` test split in `$HOME/.cache/` or `$HOME/Projects/expedition/` — remember `HF_HUB_OFFLINE=1`!).
2. **Diagnostic Pass on Dory-2.0-4B Recurrent Architecture:**
   - Measure per-layer weight kurtosis before and after `H_64` vs `H_64 + D_64` across input layers (`0..13`), the 24 shared recurrent layers (`14..37`, executed 4 times per token!), and output layers (`38..51`), specifically highlighting `mlp.down_proj` (`relu2` spikes!) and recurrent Householder projections.
   - Compute weight SQNR (mean, min, p10) comparing:
     - **A (`IH-4` baseline):** `H_64` TFP6 IH-4 (`4.25` bpw)
     - **B (`LUT4-H64-D64` pure):** `H_64 + D_64` + 16-entry optimal Gaussian/Lloyd-Max `LUT4` (`4.25` bpw, group-64 fp16 scales + 4-bit packed indices)
     - **C (`LUT4-H64-D64 + LS3/Loop-Protected`):** Same `4.25` bpw `LUT4-H64-D64` on mixer layers, plus selective 8-bit (`w8`) protection ONLY on the highest-leverage outlier/recurrent layers (`<= 3–6` projections, keeping total checkpoint payload `<= 2.75 GiB` — smaller than CrystalSpec v2's `3.04 GiB` and matching/beating Tier-2 `IH-4`'s `2.64 GiB` footprint!).
3. **Fused RTX 3080 CUDA / Triton Kernel Microbenchmark & End-to-End Decode Benchmark:**
   - Implement a clean, self-contained, zero-overhead **fused Triton (or PyTorch CUDA extension) `lut4_h64_d64` matvec/GEMV kernel** (dequantizing 4-bit LUT4 indices + group-64 scale + fused 64-point FWHT + `D_64` sign flip on-the-fly in registers/shared memory without materializing a full BF16 weight matrix!) AND benchmark it head-to-head against the existing `IH-4` decode path AND BF16 (layer-streamed/resident where fits) on RTX 3080 Laptop 8 GiB!
   - Measure with **real NVML polling** (`pynvml`, sampling at `>= 20 Hz` during full steady-state decode):
     - Decode throughput (`tok/s`, steady-state 128–256 tokens, warm-up excluded, 3 repeats median),
     - Peak VRAM (`MiB`, both PyTorch `max_memory_allocated` and NVML board `used_mib`),
     - Real NVML power & energy (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + full-board NVML disclaimer!).
4. **Full Held-Out Evaluation (Apples-to-Apples vs Exact BF16 Reference!):**
   - Score ALL variants (`BF16` exact reference via layer-streaming or CPU/GPU chunked offload so zero OOM on 8 GiB, `IH-4` baseline, `LUT4-H64-D64`, and `LUT4-H64-D64 + Loop/LS3 Protection`) on:
     - **Held-out WikiText-2 test split** (at least `16,384` tokens — or full `wikitext-2` test split if fast enough within budget, using identical stride/BOS/4-loop config across all models!), reporting exact **PPL, ΔPPL vs BF16, mean KL(BF16 || quant) in nats, top-1 agreement %, and 4-loop hidden-state contraction/drift diagnostics** across loops `1 -> 2 -> 3 -> 4`!
     - **Real multi-domain greedy generation sanity suite** (arithmetic, Python coding, scientific reasoning, prose coherence — zero garble/repetition).
5. **Stage the Winning Checkpoint Cleanly Under `$HOME/hf-releases/dory-2.0-4b-spheremap-v3-lut4/`:**
   - ONLY stage the winning configuration if it strictly improves over `IH-4` (better quality OR better speed/energy at parity; report honestly if any sub-claim fails!).
   - Include: root `config.json` (matching upstream `Dory2ForCausalLM` + `custom_code` / `dory_lut4.py` self-contained loader & fused Triton/CUDA kernel with clean pure-PyTorch fallback so it runs on BOTH CUDA and Apple Silicon Metal/CPU!), `configuration_dory2.py`, `modeling_dory2.py`, `tokenizer*`, `chat_template.jinja`, `generation_config.json`, upstream `LICENSE` + `LICENSE-APACHE-2.0.txt` + `NOTICE_UPSTREAM_LICENSE.txt`, `quant_manifest.json`, `eval_nvml_receipt.json`, `README.md` (with full YAML frontmatter, `apros` Raz voice, zero em-dashes U+2014, zero `/home/` paths, zero internal IDs, exact NVML board-power disclaimer, exact apples-to-apples BF16 vs IH-4 vs LUT4-H64-D64 table!), and `SHA256SUMS` (`sha256sum -c SHA256SUMS` RC=0).
   - Verify `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" "$HOME/hf-releases/dory-2.0-4b-spheremap-v3-lut4/README.md" --dupes --strict` passes `0/0`!
   - Write a compact summary (`<= 40` lines, `apros 0/0`) to `$HOME/Projects/expedition/scratch/sprint_dec24/dory2_4b_lut4_rtx3080/FINDINGS.md` (NO weights in `expedition/`!).
   - Confirm `nvidia-smi < 50 MiB` at exit!
