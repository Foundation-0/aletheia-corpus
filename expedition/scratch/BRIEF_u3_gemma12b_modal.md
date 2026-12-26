# Worker Brief: `u3-gemma12b-modal` — PI-Greenlit Live Cloud GPU Benchmark for `U-3` (`Gemma-3-12B` `G&A` Top-2% + `S220`/`S222` + `CW(3840, 100)`)

## Profile & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` (and `apros` for any PR update prose).
- **STRICT `H4` (`0` Claude):** Quantization / inference benchmark — ZERO Claude CLIs/models.
- **CONCURRENT MODAL WORKERS:** Sibling workers (`halo-modal-v2-run`, `u1-sgq4-v2c-modal`) are running separate Modal apps concurrently! Use ONLY your own unique Modal app name (`siliquant-u3-gemma12b-dec08`) and NEVER stop or kill other workers' Modal apps — ONLY verify `siliquant-u3-gemma12b-dec08` terminates cleanly when done!
- **HARD SPEND CAP:** **`$6.00`** strictly enforced (target `~$1.50–$4.00` on Modal H200/A100-80GB). Abort cleanly before `$6.00`!
- **LOCAL RAM & WEIGHTS GUARD:** Lightweight Modal launcher only (`< 500 MiB` local RAM, `0` local GPU/model loads, **`WEIGHTS=0` in `expedition/`**, `PYTHONDONTWRITEBYTECODE=1`, `0` `__pycache__`).

## Mission (`U-3` Cloud GPU Validation on Real Gemma-3-12B)
1. Inspect `Moissanite-Labs/siliquant#146` (`fix/h8d-commutator-ga-2pct-cw3840@0576ed243f84`), specifically `bench_gemma3_12b_cloud.py` (`4ef4d0f57cd7`) and `scratch/FINDINGS_U3_SILIQUANT_DEC08.md`.
2. Launch `bench_gemma3_12b_cloud.py` on Modal GPU (`H200` or `A100-80GB`, unique app `siliquant-u3-gemma12b-dec08`, `<= $6.00` cap, real NVML telemetry) against real **Gemma-3-12B** (check HF token / `gemma-3-12b-it` or `gemma-3-12b-pt` availability cleanly on Modal; if gated/unavailable, check local HF token in `chabi/` or Modal secret cleanly without printing tokens!) measuring:
   - **Part A — Real `CW(3840, 100)` vs Block-Local `I_15 \otimes H_256` on Gemma-3-12B `d=3840` Layers:** Measure real activation/weight quantization SQNR (dB), peak-to-average incoherence, and downstream WikiText-2 PPL / KL divergence comparing `CW(3840, 100)` vs `I_15 \otimes H_256` (testing honestly whether real Gemma-3-12B `d=3840` layers exhibit cross-block correlated spikes where `CW` wins or block-local spikes where `I_15 \otimes H_256` wins!).
   - **Part B — Top-2% `G&A` Head Protection + `S220`/`S222` `K3V2` + `0-bpw` `k_bias` on Real Gemma-3-12B:** Measure real NIAH / WikiText-2 PPL / KL (`<= 0.019999` kill gate, `>= 30%` NIAH/quality-drop reduction vs unprotected uniform `K3V2`) + exact-$\mathbb{Q}$ bit-rate (`2.3679 bpw` / `2.8313 bpw`).
   - **Part C (Bonus if cheap `< 30s` on same GPU container):** Verify `D7` `(W D) H_8` vs legacy `(W H_8) D` and `PC-WSC#7` M2.2 Strang `(D^{1/2} Q D^{1/2})` OOD vs isometric `(W D) Q` on real Gemma-3-12B layer weights!
3. Capture real NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_wh_run`), exact Modal wall time + USD spend, and save JSON receipt under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/RESULTS_U3_GEMMA12B_MODAL_DEC08.json`.
4. Push a clean commit (or PR comment + JSON receipt) updating `Moissanite-Labs/siliquant#146` with the real Gemma-3-12B GPU results (`apros` prose, `0` internal IDs/host paths/secrets, CI green!).
5. Verify `siliquant-u3-gemma12b-dec08` stopped cleanly, run `aletheia audit-check` PASS (`PYCACHE=0`).
6. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_U3_GEMMA12B_MODAL_DEC08.md` (`<=30L`: exact real Gemma-3-12B PPL/KL/SQNR/NIAH numbers, honest Law-4 verdict, NVML & Modal USD cost, PR update SHA, `sha256`), post `[done]` (`<=8L`, `<=1,500 B`) + `swarm_wait` in the same final turn.
