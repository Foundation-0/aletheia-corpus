# Light Read-Only Recon: Exact Flagship #1-#5 `SphereMap-v3 LUT4` + `Nemotron` Script Schema

Strictly read-only (NO GPU, NO Lean, NO downloads, NO edits). Write a concise (`<= 2600 bytes`) exact summary to:
`$HOME/Projects/expedition/scratch/sprint_dec24/gpu_wave_recon/FLAGSHIP6_NEMOTRON_SCHEMA.md`

## Inspect
1. `$HOME/hf-releases/_build_scripts/`: list files and inspect `build_nemotron_cascade3_r3080_gguf.sh` and `run_nemotron_stage2_pipeline.sh` (what model path, exact flags, what tools/venvs/llama.cpp or python quantizers they call).
2. `$HOME/hf-releases/dory-2.0-4b-spheremap-v3-lut4/` and `$HOME/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/`: list exact top-level files (card, JSON manifests, SHA256SUMS, safetensors/gguf format, NVML receipt fields, `tensor-xray` outputs if any).
3. `$HOME/.cache/huggingface/hub/models--nvidia--NVIDIA-Nemotron-3.5-Decision-8B-BF16/`: check snapshot directory path, total size (`du -sh`), `config.json` key architecture fields (`architectures`, `model_type`, `num_hidden_layers`, `hidden_size`, `hybrid_override_pattern` if Mamba/Transformer hybrid!), and tokenizer files.
4. `$HOME/Projects/expedition/scratch/sprint_dec24/dory2_4b_lut4_rtx3080/` and `gemma4_e4b_lut4_rtx3080/` and `portal_dec26_tensorxray_llkv/tensor_xray_pr_work/`: identify the exact Python entrypoints used to build `SphereMap-v3 LUT4` weights, run RTX 3080 eval/perplexity/NVML telemetry, and run `tensor-xray`.
5. Check `$HOME/.agents/skills/aletheia-hf-publish/SKILL.md` for the exact path of `publish_hf_artifact.sh` or current SOP-13 staging/audit checklist.
