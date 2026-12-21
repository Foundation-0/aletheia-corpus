# W18-QUANT-PR — Package Verified `W18-A5C` Circuit-Aware Quantization Suite (`B + I`, `3× R4`) into `Moissanite-Labs/quant`

## Objective
Package our verified `B + I` `3× R4` byte-identical circuit-aware quantization suite (`W18-A5C` — isolated `L24–27` Gate vs Value, equal-bit `E2` `2^{-2b}` bit-convexity barrier & `INV` vs `SURG`, and `E3` `L27 W_down` gain-weighted Gram `G_{EΓ}` + unconstrained `0.35–1.00` 2-bit clipping rescue & `ACT_EGAMMA_CAL` logit-norm/entropy damping) into a clean, self-contained **Draft PR** on **`Moissanite-Labs/quant`** (formerly `siliquant`, renamed in `W18-R2` — NOT `interp`!).

## Strict Rules
- Clone/checkout **`Moissanite-Labs/quant`** into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage_w18_quant` (NEVER `/tmp`!).
- Inspect existing repo structure, conventions, tests, and open PRs on `Moissanite-Labs/quant` first so our folder/style integrates cleanly.
- Author/committer: `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`.
- Branch name: `circuit-aware-swiglu-l27-clipping` (check it doesn't collide).
- **Hygiene (`0` failures):**
  - ZERO internal IDs (`W18-A5*`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `KG-*`, `AUDIT-*`) in committed files or PR title/body.
  - ZERO `/home/` host paths, ZERO secrets, ZERO weights (`WEIGHTS=0`), ZERO bare `assert`s (`0` AST asserts).
  - Clean `py_compile` + run any existing repo hygiene/unit tests + verify `3× R4` JSON SHA-256 receipts match our archived artifacts (`B_sha=9d20e3acdd80...`, `I_sha=7ff0720a025a...`, `merged_sha=9bc77e74fc76...`).
  - **Self-contained script:** Make sure the committed verifier/probe script has NO broken local scratch imports (inline or cleanly import any needed helper from within the PR folder!) and document exact CPU reproduction steps (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 python3 -I -B ...`).
  - **DO NOT** re-run the 37-minute PyTorch sweep — commit the verified script + verified `w18a5c_results_complete.json` (only `191 KB`!) + clean README/writeup + fast `<5s` JSON integrity & `2^{-2b}` theoretical verifier test script that passes `3× R4`!
- Push branch and open a clean **Draft PR** on **`Moissanite-Labs/quant`** (`gh pr create --draft`).

## Source Artifacts to Read
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w18a5c_fast_cached.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/merge_w18a5c_results.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w18a5c_results_complete.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W18A5C_COMPLETE.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18A5C_COMPLETE.md`

## Outputs Required
1. Live Draft PR on `Moissanite-Labs/quant` (`branch`, `commit_sha`, `pr_url`).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_QUANT_PR.md` — strictly **`<= 18 lines`**: PR URL, commit SHA, files added, AST/hygiene/compile/3×R4-verifier pass results, and clean confirmation `0` internal IDs / `0` host paths / `WEIGHTS=0`.
