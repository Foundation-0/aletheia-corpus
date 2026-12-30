# VIBE-ASTRA14-WEFT-SHIP: Ship `ASTRA-14-GPU` Study to `Moissanite-Labs/weft-loom` (Zero GPU, Zero Lean, Strict `apros 0/0`)

## Mandatory First Step
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting any `README.md` or PR body.

## Source & Target
- **Source directory (read-only; do NOT modify source files):**
  `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra14_gpu_braid/`
- **Target repo:** `Moissanite-Labs/weft-loom`
- **Branch:** `feat/signed-eq-graph-observer-braid`
- **Study folder:** `studies/signed-eq-graph-observer-braid/`
- **Stage clone:** `$HOME/.cache/pr_stage/astra14_weft_ship/` (NEVER `/tmp`; delete after verification!)

## Exact Packaging Rules
1. Clone `Moissanite-Labs/weft-loom` into `$HOME/.cache/pr_stage/astra14_weft_ship/weft-loom` and create branch `feat/signed-eq-graph-observer-braid` from `origin/main`.
2. Copy the study code, exact results, preregistration, telemetry, and report into `studies/signed-eq-graph-observer-braid/`:
   - `PREREGISTRATION.json`, `PREREGISTRATION.sha256`, `STAGE1_VERDICT.json`, `NVML_TELEMETRY.json`, `R4.json`, `E1.csv`, `E1.json`, `E2.csv`, `E2.json`, `E3.csv`, `E3.json`, `ENERGY.csv`
   - All `.py` scripts (`runtime.py`, `inputs.py`, `graph_fixture.py`, `nvml_meter.py`, `verify_*.py`, `run_r4.py`, `exp*.py` — inspect what exists in `astra14_gpu_braid/` first!)
   - **EXCLUDE:** `astra14_gpu.log`, `failed/` raw logs, `__pycache__`, any `*.pt`/`*.bin`/`*.safetensors` (`WEIGHTS=0`), any `windows.json` > 1 MB if redundant (check sizes first — keep total git diff compact `< 2 MB`!).
   - **ZERO `/home/<user>` paths, ZERO internal IDs** (`ASTRA-14`, `ASTRA-9`, `ASTRA-6`, `ASTRA-4`, `EXP-Q*`, `SOP-*`, `LPI-*`, `K-06`, `CS-*`, `#45xx`), **ZERO model/vendor/CLI names** in `README.md`, code comments, JSONs, or PR body!
3. **Standalone Fresh-Clone Verification (`3× R4`, ZERO local-cache dependency!):**
   - Check whether `run_r4.py` / `verify_*.py` hardcodes external local paths (like `.cache/huggingface/...` or `../astra06_...`).
   - Provide a clean standalone verifier `verify_standalone.py` (zero bare `assert`s, stdlib Python only, zero external cache paths) that replays ALL exact algebraic identities ($\rho_\gamma^2$, $\rho_{-2} < \rho_0 \iff b/a > 2q/(1+q)$, $\Delta\text{NLL} - \Delta\text{KL} = p^\top d - d_y$), ALL gate thresholds against `E1.csv`/`E2.csv`/`E3.csv`/`ENERGY.csv`/`STAGE1_VERDICT.json`, the `PREREGISTRATION.sha256`, and `>= 30` semantic & source mutations (`100%` rejected), and passes `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout SHA-256)!
   - Also keep the original GPU runner scripts cleanly documented (stripping any literal `/home/<user>` paths to relative/env-based paths).
4. **Honest, Raz-Voice `README.md` (`apros 0/0`):**
   - Clearly present all three sealed RTX 3080 outcomes with strict Law-4 honesty (`No promotion` overall):
     * **Signed Equilibrium (`FALSIFIED`):** `+9.30%` train time, `-12.36%` train `tok/J` vs Base (`2,098` vs `2,394 tok/J`); exact modal crossover law $\rho_{-2} < \rho_0 \iff b/a > 2q/(1+q)$ (`0.19729` threshold vs learned mean `b/a = 0.19136`, while WrongSign `+2` degraded `2.9×` to `62,987` ticks). Note also the Inertial-Wave (`BAOAB`, causal delays $d=1,2,4,8$) NLL reduction (`2.3476 / 2.3308 / 2.3107` vs `2.4972 / 2.4994 / 2.4922`, `-0.150` to `-0.182` nats across `T=64/128/256`) requiring an operator-matched control.
     * **Serialization-Invariant Typed Graph Layer (`PARTIAL`):** `3,456/3,456` (`100%`) across canonical, permuted, relabeled, and interleaved queries and `1,152/1,152` (`100%`) on degree-preserving path-targeted rewiring pairs (vs Neural `18.8%`, SurfaceRouter `18.8%` stressed, BagPool `18.6%` / `<=50%` cell ceiling). Pooled text latency overhead `14.933%`, with one seed at `15.378%` vs the `15.0%` per-seed gate.
     * **Cross-Layer Spectral Observer on Frozen Quantized `LFM3-1.7B` (`PARTIAL`):** Cut forward KL a further `2.17%` beyond scale-only calibration (`0.14678 → 0.14359`) and NLL by `0.00854 nats` (`4.05812 → 4.04958`), winning `8/8` Arabic windows and `2/3` lineages, but `14/24` joint windows vs `18/24` gate; exact KL-NLL split identity $\Delta\text{NLL} - \Delta\text{KL} = p^\top d - d_y$.
     * Full real NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `2.27625 Wh` completed / `2.42401 Wh` incl. two failed early graph attempts, gross board draw without idle subtraction, hardware caveat) and honest reporting of the two excluded early failed graph attempts.
   - Gate `README.md` with `python3 -I -B $HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md` → **MUST be `0 failure(s), 0 warning(s)`!**
5. **Fresh-Clone Check, Push, Open PR, Live Body Re-Gate, Cleanup:**
   - Generate `SHA256SUMS` inside the study folder, verify `sha256sum -c SHA256SUMS` + `3× R4` on a fresh local clone (`$HOME/.cache/pr_stage/astra14_weft_ship/fresh_verify`), verify `0` `/home/` leaks and `0` forbidden IDs.
   - Commit, push `feat/signed-eq-graph-observer-braid`, draft PR body ending with `Posted via an automated research workflow on behalf of ahrazzle.`, gate staged PR body to strict `apros 0/0`, open PR via `gh pr create -R Moissanite-Labs/weft-loom`, re-fetch live PR body via `gh pr view --json body -q .body` and confirm strict `apros 0/0` on the live body!
   - Delete `$HOME/.cache/pr_stage/astra14_weft_ship/`.
6. **Receipt:** Write a concise `<= 30`-line receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra14_gpu_braid/ASTRA14_WEFT_PR_SHIP_RECEIPT.md` with live PR URL, commit SHA, `3× R4` SHA-256, mutation-kill count, and `apros 0/0` confirmation.
