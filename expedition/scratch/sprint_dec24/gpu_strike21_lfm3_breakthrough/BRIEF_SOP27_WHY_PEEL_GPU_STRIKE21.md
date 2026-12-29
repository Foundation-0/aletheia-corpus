# SOP-25/27 Recursive Why-Peel & Cross-Architecture Design: GPU Strike 21 (`GS_S1 γ=0.90`, `M2_damp`, `LUT_per_proj` on `LFM3-1.7B`)

Perform a concise, code-and-JSON-grounded **SOP-27 Recursive Why-Peel** (with T1–T4 false-bedrock sieve) and **SOP-22 Unlock Horizon** on `GPU_STRIKE21` (zero GPU needed).

## Primary Files to Read
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike21_lfm3_breakthrough/ASTRA_GPU_STRIKE21_REPORT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike21_lfm3_breakthrough/deliverable/results/` (`audit.json`, `drift.json`, `eval.json`/summary JSONs)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike17_gemma4_deconv/` (report/deliverable README for `Gemma-4-E4B-IT` architecture specifics: 95 LUT4 + 248 W8, PLE, 18× KV sharing, untied `norm.weight`)

## Four Core Peels
1. **Why did deconfounded `GS_S1 γ=0.90` beat `M2` on ALL FOUR splits (`35/56` wins, `+5.94 / +4.60 / +4.85 / +6.55 pp` over `v1`) while `GS γ=1.0` LOST to `M2` on hyper-val (`+0.000382`) and GSM8K (`+0.000251`)?**
   - Peel the exact interaction between **sequential Gauss-Seidel propagation** and **step damping `γ = 0.90`**! Why does undamped Gauss-Seidel (`γ = 1.0`) overshoot while damped Gauss-Seidel (`γ = 0.90`) AND damped Jacobi (`M2_damp`, `38/56` wins!) both lower `R` toward `3.18` and improve KL?
2. **Why did `LUT_per_proj` (`+4.9 KiB`, `0.00037%` storage) crush `LUT_fixed` on ALL FOUR splits (`43/56` wins vs `M2`, `R = 3.17`, LOWER PPL on all 4 splits!) while `LUT_global` only won `3/4` splits?**
   - Inspect per-layer centroid shifts in `deliverable/results/`! Do attention `q/k/v/o` projections, short-conv projections, and SwiGLU `gate/up/down` projections have systematically different optimal 16-point non-uniform codebooks (kurtosis / heavy-tail / asymmetry differences across layer types)?
   - Quantify how much of the remaining `95.6%` non-scale SSE was recovered by `LUT_per_proj` — and whether **`GS_S1 γ=0.90 + LUT_per_proj` (jointly!)** is an even bigger zero-FLOP breakthrough (`+4.9 KiB` / `0.0004%` bytes!).
3. **Why did `M2+R` reduce PPL on EVERY split (`4/4`) yet lose to `M2` on `kl + 0.05·nll` selection?**
   - Quantify the exact trade-off (`ΔPPL` vs `ΔKL`) on `embedding_norm.weight` for tied-head `LFM3-1.7B` vs untied `Gemma-4-E4B-IT`.
4. **Exact Pre-Registered Spec for `GPU_STRIKE23` (`Gemma-4-E4B-IT` v2):**
   - Given Strike 21's exact lessons (`GS_S1 γ=0.90`, `M2_damp`, `LUT_per_proj` +4.9 KiB, untied `norm.weight`), write the crisp falsifiable recipe & kill gates for `Gemma-4-E4B-IT` (95 LUT4 + 248 W8 + PLE + 18× KV sharing)!

## Output Requirement
Write your concise report (`<= 120` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike21_lfm3_breakthrough/SOP27_WHY_PEEL_GPU_STRIKE21.md`
with exact file:line / JSON citations, a T1–T4 False-Bedrock Sieve table, and the `GPU_STRIKE23` (`Gemma-4-E4B-IT`) spec table.
