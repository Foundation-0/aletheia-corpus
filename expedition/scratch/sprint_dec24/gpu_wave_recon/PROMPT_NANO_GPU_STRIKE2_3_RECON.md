# Light Read-Only Recon for RTX 3080 GPU Strikes 2 & 3

Do a fast, strictly read-only reconnaissance (NO GPU execution, NO Lean builds, NO git pushes, NO downloads of model weights!) and write a compact summary (`<= 2800 bytes` total!) to:
`$HOME/Projects/expedition/scratch/sprint_dec24/gpu_wave_recon/GPU_STRIKE2_3_RECON.md`

## Items to Inspect (Read-Only)
1. **`Moissanite-Labs/kernels` (`WD-CSD` current state):**
   - Run `gh pr list -R Moissanite-Labs/kernels --state open --limit 30 --json number,title,headRefName` and check `gh api repos/Moissanite-Labs/kernels/git/trees/main?recursive=1` (filter for `wd_csd`, `gather`, `bronze`, `sram`, `v5`, `v6`, `.cu`, `bench`).
   - Check `$HOME/Projects/expedition/scratch/sprint_dec24/` for our prior `wd_csd`, Paper 7 SRAM width (`paper7` / `sram`), and Bronze Dial `(23,31)` bank map artifacts (`find ... -maxdepth 3` — list exact verified file paths!).
   - Answer clearly: what is the latest shipped `WD-CSD` version in `Moissanite-Labs/kernels` (main vs open PRs), and what exact source files/parameters implement Paper 7 SRAM width + Bronze Dial `(23,31)` bank map?
2. **`Nemotron-3.5-Decision-8B-BF16` + `SphereMap-v3 LUT4` + `tensor-xray` Readiness:**
   - Check `df -h "$HOME"` (available disk GiB) and `ls -la "$HOME/hf-releases/"` (what's already staged, especially Flagships #1-#5 and any `nemotron` dirs).
   - Check `$HOME/.cache/huggingface/hub/` for any cached `nemotron` or `Nemotron` models.
   - Check `hf models search Nemotron-3.5-Decision` (or `ls`/`rg` in `$HOME/Projects/expedition/cartography/` and `scratch/sprint_dec24/` for the exact HF repo ID of `Nemotron-3.5-Decision-8B-BF16` or whichever Nemotron 8B model is queued as Flagship #6!).
   - Locate our exact working scripts for `SphereMap-v3 LUT4` quantization/benchmarking, `tensor-xray`, NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`), and `publish_hf_artifact.sh` (give exact file paths!).
3. **Output Format:**
   - Keep `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_wave_recon/GPU_STRIKE2_3_RECON.md` strictly concise (`<= 2800 bytes`, clean bullet list with exact paths, PR numbers, repo IDs, and disk free GiB).
