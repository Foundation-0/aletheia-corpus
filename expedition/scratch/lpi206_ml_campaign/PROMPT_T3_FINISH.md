You are finishing Track 3 of the LPI-206 Deep Mathematical Interpretability campaign (0 Claude, 0 Neon, $0.00 cloud spend).
The previous worker already built `scratch/lpi206_ml_campaign/probe_t3_interp_tomography.py` (39 KB) and produced live model tomography results in `scratch/lpi206_ml_campaign/t3_interp_results.json` (272 KB), then hit the 480s wall-clock deadline before completing R4 verification and writing the final report and receipt.

Your exact mission (work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition`):
1. Inspect `scratch/lpi206_ml_campaign/t3_interp_results.json` and `scratch/lpi206_ml_campaign/probe_t3_interp_tomography.py` (check for any bare `assert`s or incomplete probes, and verify all 4 probes ran cleanly on real cached models:
   - Probe 1: NeDO SO(d) chirality / improper reflection det(Q)=-1 blindspot invisible to Gram-CKA / Procrustes / PRH.
   - Probe 2: Empirical `muat` (E_obs, E_rep, E_sel) quotient-section & holonomy obstruction across real layers.
   - Probe 3: `Yang-Poggio` bi-Lipschitz topological breakdown vs quantization / post-training sensitivity concentration.
   - Probe 4: `HasFullNorm` multi-scale filtration & holospheric S^{d-1} angular-vs-radial residual decomposition).
2. Run 3x R4 parity verification (`-I -B`, `-I -O -B`, `-I -B -W error` using `$HOME/.venvs/aletheia-gpu/bin/python3`) on the probe script (or a fast deterministic verification mode `--r4-smoke` if full multi-model forward passes exceed 60s/run; verify deterministic metric identity across all 3 modes with timing fields stripped, and wrap any GPU/heavy model load in `python3 -I -B scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle -- ...`). Do NOT exceed 180s on compute so you have ample time for deep analysis and report writing.
3. Apply full Law-3 / Law-4 / Law-5 / SOP-27 recursive Why-Peeling (including the 4-test false-bedrock sieve T1-T4) + Puzzle-Artwork framing to every live finding and any unexpected result or falsification in `t3_interp_results.json`:
   - Clearly separate VERIFIED discoveries vs PARTIAL/FRAGILE vs FALSIFIED claims.
   - Explain concretely what these live measurements reveal about **how neural networks are internally arranged** and how that feeds back into designing better models & quantization/post-training methods (including direct transfer to Muse Glimmer 1.5 and looped/MoE models).
4. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_T3_INTERP_BREAKTHROUGHS.md` (complete technical report with exact numbers, p-values/matched nulls, SHA-256 of script+JSON, R4 parity table, and SOP-27 Why-Peel layers).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_T3.md` (STRICTLY <=25 lines executive summary with exact numbers, verdict per probe, top architectural insight, and file SHAs).
