# W18-S1S2-PR — Package `TANG_KRON` (RMSNorm-Tangential Fisher × Full-$\Sigma_a$ Kronecker 2-Bit Clipping) into `Moissanite-Labs/quant` PR (`vibe/mistral-5-0-nano`)

## Context (`W18-BRIDGE1` + `W18-S1S2-LIVE` — `OVERALL PROMOTED_BOTH`!)
We just proved both algebraically (`345` zero-float rational checks) and live on `Qwen2.5-1.5B` Base (`B`) & Instruct (`I`) (`probe_w18_s1s2_radial_kronecker.py`):
- Final RMSNorm's exact Jacobian is the rank-1 Woodbury–Tikhonov resolvent $J_x = \rho^{-1}(I + xx^\top/(d\varepsilon))^{-1}$, suppressing pure radial perturbations to float64 noise floor (`median KL_radial/KL_tangential = 9.22e-15` on `B`, `-1.85e-14` on `I`).
- Input-only full-$\Sigma_a$ Kronecker clipping (`KRON_SIGMA`) ALONE degrades held-out KL (`0.128243` / `0.130359` vs `ACT_DIAG` `0.123329` / `0.125367`), whereas coupling input $\Sigma_a$ with the output RMSNorm-Tangential Fisher metric (`TANG_KRON`) slashes held-out 2-bit `L27 W_down` KL to **`0.116443` (`B`, `-5.58%` vs `ACT_DIAG`, `5.30×` vs RTN)** and **`0.118210` (`I`, `-5.71%` vs `ACT_DIAG`, `5.38×` vs RTN)** — beating ALL 3 shuffled-$\Sigma_a$ matched nulls AND recovering **exact FP32 arithmetic (`140/142` `B`, `141/142` `I`)** at 2 bits with zero custom loader!

## Task (Clean Self-Contained PR on `Moissanite-Labs/quant` — Do NOT Touch Root `README.md`!)
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (`SOP-24`).
2. Read `RECEIPT_W18_S1S2_LIVE.md`, `SOP27_WHY_PEEL_W18BRIDGE1_RADIAL_KRONECKER.md`, `scripts/verify_w18bridge1_operators.py`, and `scripts/probe_w18_s1s2_radial_kronecker.py` + `w18_s1s2_radial_kronecker_results.json`.
3. Checkout fresh `Moissanite-Labs/quant` (`origin/main`) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage_w18_s1s2_quant` (NEVER `/tmp`!). Create branch `feat/tangential-kronecker-rmsnorm-clipping`.
4. Add `experiments/tangential-kronecker-l27-clipping-2026-12-20/` containing:
   - `README.md` (`apros`-voiced, exact results table, exact operator equations, honest scope & limitations, clickable link to our published AlphaXiv paper `https://www.alphaxiv.org/abs/2612.value-brake-bit-allocation-qwen25` and `Moissanite-Labs/quant#205`!)
   - `verify_exact_operators.py` (clean copy of `verify_w18bridge1_operators.py`, sanitized of any internal IDs/paths, `345` zero-float rational checks, `0` bare `assert`s)
   - `probe_radial_kronecker.py` (clean copy of `probe_w18_s1s2_radial_kronecker.py`, sanitized of any internal IDs/hardcoded `/home/` paths, `0` bare `assert`s)
   - `results_summary.json` (compact verified metrics JSON from `w18_s1s2_radial_kronecker_results.json`, `< 40 KB`, no `/home/` paths!)
   - `verify_results.py` (pure stdlib verifier checking ALL numbers, kill gates, null separations, and arithmetic preservation against `results_summary.json`, `0` bare `assert`s)
5. Run **`3× R4`** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH `verify_exact_operators.py` (`345` exact checks!) AND `verify_results.py` — ALL MUST PASS byte-identically!
6. Strict hygiene check: **ZERO internal IDs** (`W18-*`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `KG-*`, `AUDIT-*`), **ZERO `/home/` paths**, **ZERO secrets**, **WEIGHTS=0**, **ZERO bare `assert`s**, **ZERO stale `siliquant`/`transverse-interp` URLs**!
7. Commit with `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`, push `feat/tangential-kronecker-rmsnorm-clipping`, and open a clean PR on **`Moissanite-Labs/quant`** (`gh pr create`).

## Output Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_S1S2_QUANT_PR.md` in strictly **`<= 16 lines`**: PR URL, branch, commit SHA, files added, `3× R4` pass summary (`345` exact checks + results verifier), and hygiene (`0` issues).
