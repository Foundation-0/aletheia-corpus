# W18-S1S2-LIVE — Live `Qwen2.5-1.5B` Experimental Test of `W18-BRIDGE1` Strikes 1 & 2: RMSNorm Tikhonov Radial-vs-Tangential Annihilation & Full-$\Sigma_a$ Tangential-Fisher Clipping (`vibe/mistral-5-0-flash`)

## Scientific Motivation (`W18-BRIDGE1` Breakthrough + `SOP-27` Peel of `B4` & `B7`!)
`W18-BRIDGE1` (`REPORT_W18BRIDGE1_HOLOSPHERIC_MATH_ML.md`, `345` exact rational checks `3× R4` PASS) just proved:
1. **`B1` (Exact Operator Unification):** The exact Jacobian of final RMSNorm is literally a rank-1 **Woodbury–Tikhonov / Sherman–Morrison resolvent**:
   $$J_x = \rho^{-1}\left(I + \frac{x x^\top}{d\varepsilon}\right)^{-1}, \qquad \rho = \sqrt{\frac{\|x\|_2^2}{d} + \varepsilon}$$
   which damps radial perturbations $\delta h_\parallel \parallel x$ relative to tangential perturbations $\delta h_\perp \perp x$ by the exact factor $\frac{d\varepsilon}{\|x\|_2^2 + d\varepsilon} \approx \frac{\varepsilon}{\rho^2}$!
2. **`B4` (`OBSTRUCTED`):** Diagonal-$\Sigma_a$ block-separable quantization risk **strictly reverses** the true Kronecker risk ranking $\operatorname{tr}(G_{\text{out}} \Delta W \Sigma_a \Delta W^\top)$.
3. **`B7` (`OBSTRUCTED` / `FALSE_BEDROCK_SUSPECT`):** Per-block weight MSE DOES NOT explain why extended `0.35–1.00` 2-bit `L27 W_down` clipping slashed prose KL **`4.87×` (Base `B`) and `5.07×` (Instruct `I`)**!

**THE HYPOTHESIS WE ARE TESTING LIVE NOW (Preregistered Before Running):**
- **H1 (Strike 2 — Direct `B1` Radial-vs-Tangential Test):** On live `Qwen2.5-1.5B` Base (`B`) and Instruct (`I`), matched-$\ell_2$-norm perturbations injected into the final pre-RMSNorm residual stream $x$ yield $\mathrm{KL}_{\text{radial}} / \mathrm{KL}_{\text{tangential}} \ll 1/10$ (matching the analytical $(\varepsilon/\rho^2)^2$ scaling up to nonlinear higher-order terms). **Kill gate:** if median $\mathrm{KL}_{\text{radial}} / \mathrm{KL}_{\text{tangential}} > 1/10$, H1 is FALSIFIED.
- **H2 (`B7` Mechanism Peel — Radial vs Tangential Decomposition of Actual 2-bit `L27 W_down` Clipping Error!):** Decompose the ACTUAL 2-bit `L27 W_down` quantization output perturbation $\delta h(c) = \Delta W_{\text{down}}(c)\, a$ across `c ∈ {0.35, 0.45, 0.55, 0.65, 0.80, 1.00}` into:
  - total $\ell_2$ error $\|\delta h(c)\|_2^2$,
  - radial component $\|\delta h_\parallel(c)\|_2^2 = \frac{(\delta h \cdot x)^2}{\|x\|_2^2}$,
  - tangential component $\|\delta h_\perp(c)\|_2^2 = \|\delta h\|_2^2 - \|\delta h_\parallel\|_2^2$, and
  - exact linearized Fisher-RMSNorm quadratic risk $\delta h^\top J_x^\top W_U^\top F_p W_U J_x \delta h$!
  Test whether **tangential / Fisher-RMSNorm risk** (NOT raw weight MSE or raw total $\ell_2$ output error!) explains the `4.87× / 5.07×` KL collapse!
- **H3 (Strike 1 — Full-$\Sigma_a$ + RMSNorm-Tangential Fisher-Weighted 2-Bit `L27 W_down` Block Clipping vs Baselines & Matched Null):**
  On BOTH `Qwen2.5-1.5B` Base (`B`) and Instruct (`I`), reuse the exact prose calibration/eval split and cached Layer-27 activations from our verified `W18-A5C` harness (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/` — inspect `probe_w18a5c_fast_cached.py` first so splits & quantization grid match 100% cleanly!):
  - Compare 2-bit per-block (`g=64`) clipping objectives on `L27 W_down` over `c ∈ [0.35, 1.00]` (step `0.05`):
    1. `RAW` (unweighted per-block weight MSE),
    2. `ACT_DIAG` (existing diagonal $\Sigma_a$ activation-weighted clipping),
    3. `KRON_SIGMA` (full off-diagonal block covariance $\Sigma_a^{(b)}$ — i.e., $\operatorname{tr}(\Delta W_b \Sigma_a^{(b)} \Delta W_b^\top)$ — exact Kronecker input coupling!),
    4. `TANG_KRON` (full $\Sigma_a^{(b)}$ input covariance **coupled with** RMSNorm-tangential / output-Fisher projection weight on output rows — testing BOTH input Kronecker AND output RMSNorm-Tikhonov geometry!),
    5. **Matched Null (`SHUFFLED_SIGMA`):** same calibration eigenvalues/norms but randomly permuted column indices of $\Sigma_a$ across 3 seeds!
  - **Strict Kill Gate (H3):** `KRON_SIGMA` or `TANG_KRON` is PROMOTED ONLY IF held-out prose KL improves by **`>= 3%`** over the best existing `W18-A5C` objective (`RAW`/`ACT_DIAG`/`FROB`) on BOTH `B` and `I` AND strictly beats ALL 3 `SHUFFLED_SIGMA` null seeds (out-of-sample, strictly calibrated on cal split and evaluated on held-out eval split — zero eval leakage!). If `< 3%` or null matches, report HONEST `FALSIFIED / NULL`!

## Execution & Host Guard Rules (`K-06` + `R4`)
- **CPU ONLY!** `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`.
- **Wrap the heavy run in `host_resource_guard.py`:**
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 10 --timeout-seconds 1500 -- ...` (check exact script path under `expedition/scripts/` or `$HOME/.gemini/config/plugins/aletheia-research/scripts/` first!).
- **Inspect existing cached `W18-A5C` script first:** read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w18a5c_fast_cached.py` (or `ls` that folder) so we reuse the EXACT cached `Qwen2.5-1.5B` local Hugging Face paths, prompt splits, and 2-bit quantizer! (Remember we only run the forward pass up to L27 ONCE per model to cache $a_{\text{cal}}, x_{\text{cal}}, a_{\text{eval}}, x_{\text{eval}}, p_{\text{eval}}$ — then ALL clipping variants run in pure linear algebra in **seconds**, NOT minutes!)
- **ZERO bare `assert`s**, deterministic seeds, run `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) on the verification/analysis post-check (or fast replay verification of the saved JSON), and record exact SHA-256!
- **Record full `SOP-27` Why-Peel (`T1–T4`):** write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W18BRIDGE1_RADIAL_KRONECKER.md` incorporating both `W18-BRIDGE1`'s exact rational findings AND our live `Qwen2.5-1.5B` H1/H2/H3 empirical verdicts (honestly tagging `CERTIFIED` vs `FALSIFIED` vs `OPEN_BOUNDARY`)!

## Outputs
1. Script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w18_s1s2_radial_kronecker.py` (`0` bare `assert`s)
2. Results JSON: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w18_s1s2_radial_kronecker_results.json`
3. Peel Report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W18BRIDGE1_RADIAL_KRONECKER.md`
4. Strictly **`<= 18 lines`** Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_S1S2_LIVE.md` summarizing: H1 radial/tangential KL ratio (`B` & `I`, PASS/FAIL), H2 radial-vs-tangential decomposition of the `4.87×/5.07×` KL drop, H3 held-out KL table (`RAW` vs `ACT_DIAG` vs `KRON_SIGMA` vs `TANG_KRON` vs `SHUFFLED_SIGMA` null, `B` & `I`, PASS/FAIL vs 3% gate), arithmetic preservation check, and SHA-256!
