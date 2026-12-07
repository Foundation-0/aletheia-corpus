# Brief: `ti-scale-h200` — `EXP-TI-SCALE-01` (`14B-31B` Transverse Interpretability Scale-Up on Modal `1x H200`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first (NEVER load from `publish/aletheia-corpus/`). Keep context `<350K` (`rg -n` + `<=120L` slices). Strict `H4`: ZERO Claude models/tools.

## Mission
Execute locked preregistration **`EXP-TI-SCALE-01`** (`$HOME/Projects/expedition/verification/prereg/PREREG_EXP_TI_SCALE_01.json`, `sha256:17a7d806...`) on **Modal `1x H200`** (`<= $3.00` cap), mounting persistent Modal Volume **`wc-spec-scale-cache` READ-ONLY** to reuse ALREADY-CACHED BF16 weights (`Qwen/Qwen3-14B`, `google/gemma-4-26B-A4B-it`, `google/gemma-4-31B-it`) at `$0` re-download!

## Strict Public-Repo Isolation
- Target codebase: `$HOME/Projects/transverse-interp` (`isPrivate=false`, `main@2f9a51f3cddb`).
- Stage ALL code/results on a new local git branch **`feat/exp-ti-scale-01`** off `main`. **DO NOT push to `main` or open a PR yet** (wait for independent external audit first!). **NEVER** touch PR `#6`, Issue `#2`, or `wc-spec` git files.
- You may inspect `$HOME/Projects/wc-spec/experiments/round_02_scale_ladder/` read-only ONLY to confirm the Modal Volume `wc-spec-scale-cache` mount path & `HF_HOME` layout. ZERO private `wc-spec` code, internal IDs (`EXP-*`, `Track S*`, `KG-*`, `SOP-*`, `CS-*`, `#45xx`), or host paths may appear in `$HOME/Projects/transverse-interp`!

## Experimental Protocol (Per Locked Preregistration)
1. **CPU Pre-Flight (`CUDA_VISIBLE_DEVICES=""`):** Validate scoring, whitening (`W_white` ZCA/polar vs unwhitened orthogonal vs unconstrained linear), Henrici non-normality, `PR`, `kappa_64`, `Arm 3E` `Had.16.3` vs `Block-H4` spectral perturbation, and `R5` controls (shuffled-token + random-orthogonal nulls) on synthetic tensors via `3x -I` before launching Modal GPU.
2. **Modal `1x H200` Live Run (`<= $3.00`):**
   - Mount `wc-spec-scale-cache` read-only; assert `HF_HUB_OFFLINE=1` (zero re-download!).
   - Measure across BF16 `Qwen/Qwen3-14B`, `google/gemma-4-26B-A4B-it`, `google/gemma-4-31B-it`:
     (a) Per-layer `PR`, `kappa_64`, and Henrici non-normality across KV-sharing / MoE transitions (testing `>= 2.0x` Henrici drop transfer from `E2B`).
     (b) Strictly disjoint train/eval prompt splits (`>= 512` tokens/split): `W_white` ZCA/polar vs unwhitened orthogonal vs unconstrained linear alignment across `14B <-> 26B-A4B`, `14B <-> 31B`, and `26B-A4B <-> 31B`, plus shuffled-token (`<= 5%` gap closure) and random-orthogonal `R5` controls.
     (c) `Arm 3E` `PolymerLean` / `Had.16.3` vs `Block-H4` spectral perturbation peak drop at `14B`, `26B-A4B`, and `31B` (matching Gemma-4 `512.0` RoPE/arch handling from `simplex-polymer/`), plus cheap `<15s` unnormalized `H_4`/`H_16` vs normalized `H_8` BF16 cast-error probe.
   - Record real NVML energy (`nvml_avg_power_w`, `energy_wh_run`) and evaluate all 3 preregistered kill gates honestly (`PROMOTE` vs `FALSIFIED_AT_SCALE`, zero spinning).
3. **Stage Clean Module & Verify:**
   - Commit clean reproducible package under `scale-14b-31b/` (`run_modal_scale.py`, `verify_scale.py`, `results.json`, `REPORT.md`, `SHA256SUMS`) on local branch `feat/exp-ti-scale-01`.
   - Pass `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_scale.py` + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/transverse-interp --safety-scan` (`0` findings, `0` internal IDs, `0` host paths).
4. **Receipt & Handoff:** Write full receipt (including kill-gate table, spend, commit SHA, and SHA-256s) to `$HOME/Projects/expedition/scratch/EXP_TI_SCALE_01_RECEIPT.md`. Close your final turn with `post_message` (`<=8L`, `<=1500 B`, `[done]`, path + SHA-256 + headline results + spend) AND `swarm_wait(since=5874)` in the same turn.
