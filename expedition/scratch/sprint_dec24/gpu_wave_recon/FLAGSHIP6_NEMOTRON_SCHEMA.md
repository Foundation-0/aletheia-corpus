# FLAGSHIP #6 Recon — LUT4 + Nemotron Schema (read-only)

## 1. `_build_scripts/` Nemotron pipeline (llama.cpp only)
- Model: `nvidia/Nemotron-Labs-Cascade-3-30B-A3B` (MoE), cache `$HOME/hf-releases/cache/nemotron-cascade-3-30b-a3b` (62G).
- Tools: `tools/llama.cpp/bin/llama-b13578` (imatrix/quantize/perplexity/cli); HF→GGUF convert_hf_to_gguf.py+gguf-py; python `$HOME/.venvs/aletheia-gpu`.
- `build_nemotron_cascade3_r3080_gguf.sh`: **guarded, exit 1** unless `--dry-run`. BF16 GGUF→imatrix→hybrid quants; expert regex `blk\.[0-9]+\.ffn_(up|down)_exps\.weight`: 8GB=Q8_0+IQ1_M, 10GB=Q8_0+IQ2_XXS, uniform IQ2_XXS base→PPL.
- `run_nemotron_stage2_pipeline.sh`: convert→audit→imatrix (-c 512,-ngl 0,-t 8)→3 quants (Q6_K fallback)→smoke→PPL (-c 512 --chunks 16)→SHA256SUMS+rm BF16.
- State: staging has 8GB gguf; rest pending.

## 2. LUT4 release dirs (`$HOME/hf-releases/`)
- `dory-2.0-4b-spheremap-v3-lut4/`: model.safetensors(2.9G), config.json, modeling/configuration_dory2.py, dory_lut4.py, tokenizer*, chat_template.jinja, LICENSE+NOTICE_UPSTREAM, README.md, FINDINGS.md, quant_manifest.json, eval_nvml_receipt.json, eval_protocol.json, eval_windows.json, nvml_decode.csv.gz, SHA256SUMS(20).
- `gemma-4-e4b-it-spheremap-v3-lut4/`: model.safetensors(6.5G), config.json, gemma4_lut4.py, tokenizer, LICENSE+NOTICE(+UPSTREAM), README.md, FINDINGS.md, quant_manifest.json, eval_nvml_receipt.json, SHA256SUMS(14).

## 3. HF cache `models--nvidia--NVIDIA-Nemotron-3.5-Decision-8B-BF16`
- Snapshot `cb83b363e8cbef0b2345a5f656eee0c5fc820146`: **only config.json+README.md, 44K — no weights/tokenizer.**
- config: `NemotronForDecision`, model_type=`ministral3`, 34L, hidden 4096. **No hybrid_override_pattern/Mamba — dense Transformer** (Mamba-2 prompt = Cascade-3).

## 4. Python entrypoints (scratch/sprint_dec24/)
- `dory2_4b_lut4_rtx3080/`: build.py→quantize.py (Triton `_nearest`)→dory_lut4.py (LUT4 g64); evaluate.py (PPL), telemetry.py (NVML ctypes), stage.py (→ahrazzle/Dory-2.0-4B-SphereMap-v3-LUT4).
- `gemma4_e4b_lut4_rtx3080/`: identical pattern with gemma4_lut4.py + protocol.py/teacher.py.
- `portal_dec26_tensorxray_llkv/tensor_xray_pr_work/`: `tensor-xray` v1.0.1, CLI `tensor-xray`=`tensor_xray.cli:main`; safetensors/gguf/peft/subspace xray modules; numpy only.

## 5. SOP-13 publish
- `$HOME/.agents/skills/aletheia-hf-publish/SKILL.md`; helper `scripts/publish_hf_artifact.sh` exists. Gates: hf auth, hf-releases staging (no weights in expedition/), config.json, license+NOTICE, SHA256SUMS. Flags: `--type --repo --dir --message --sha256 --dry-run`.
