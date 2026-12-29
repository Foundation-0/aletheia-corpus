# Ship Scrubbed `Dory-2.0-4B-SphereMap-v4-LUT4-Deconv` Companion Study PR to `Moissanite-Labs/kernels` + `orda-aska` M1 Max Directive

## Goal
Ship the companion reproducible study from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/deliverable/` as a clean, public, scrubbed PR to **`Moissanite-Labs/kernels`** under `studies/dory-v4-lut4-multiband-deconv/`, linking the LIVE public Hugging Face release:
- **Live Deconv Model:** `https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv` (commit `4a4e9c3292fbaea00ede16c0b4e8dda90fcde3ab`, `model.safetensors` `2,949,579,424 B`, SHA-256 `56d8fee78a570a02758e66d3978837b986f4b8322e0fc94b54b28ec5b1fb0ef1`)
- **Live Baseline Model:** `https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4` (commit `38d42c50c71f0a4b56bd292f5ecb4bbe04f9fb3c`, `2,949,579,424 B`, exact `0 B` delta)

And include a concrete, actionable **`M1_MAX_CROSSVAL_DIRECTIVE.md`** (plus a concise pointer in the PR body and on `Moissanite-Labs/kernels`'s open breakthrough/ping-pong issue if one exists) guiding the Apple Silicon M1 Max 64 GB UMA peer team (`orda-aska`) on cross-validating zero-FLOP multi-band scale deconvolution on MLX / Metal!

## Hard Hygiene & Safety Gates
1. **Task-local clone only (NO `/tmp`):** Check `gh pr list --repo Moissanite-Labs/kernels --head study/dory-v4-lut4-multiband-deconv --json number,url,state` first so zero duplicate PRs exist. Fast-clone `Moissanite-Labs/kernels` via:
   `git clone --depth 1 --filter=blob:none --sparse --branch main https://github.com/Moissanite-Labs/kernels.git ship_work/kernels`
   under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/ship_work/kernels`, set sparse checkout to `studies/dory-v4-lut4-multiband-deconv` (also check existing folder naming under `studies/` or `experiments/` via `git ls-tree --name-only HEAD` to match repo conventions!).
2. **ZERO weights, ZERO logs/cache, ZERO `[REDACTED_SECRET:unix_home_path]`, ZERO internal IDs:**
   - Do NOT mutate the source `deliverable/` directory — copy into `ship_work/kernels/<target_dir>/` and scrub ONLY the copied files before sealing!
   - **Scrub EVERY item caught in the blinded audit note (2):**
     - Remove or scrub EVERY `[REDACTED_SECRET:unix_home_path]` path in code, README, and JSON receipts (replace hardcoded staging paths in JSON receipts with portable relative labels like `"staged/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv"` or `"baseline/Dory-2.0-4B-SphereMap-v4-LUT4"`, preserving EVERY numeric measurement and SHA-256 bit-for-bit!).
     - Remove internal IDs (`GPU_STRIKE*`, `STRIKE*`, `K-1`..`K-4`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `KG-*`, `CS-*`, `AUDIT-*`, `#45xx`) and internal report filenames (`ASTRA_GPU_STRIKE16_REPORT.md`) from README, code comments, and receipts.
     - Replace relative `../replication`, `../probe`, `../weights.before` references in `README.md` with clean self-contained instructions.
     - Exclude raw `.log` scratch files if they contain `[REDACTED_SECRET:unix_home_path]` or internal labels (or scrub them cleanly), ZERO `__pycache__/`, `*.pyc`, `.DS_Store`, `.safetensors`, `.bin`, `.pt`, `.pth`, `.gguf`.
     - Run a full recursive grep across the ENTIRE staged PR directory verifying `0` matches for `/home/`, `shahid`, `GPU_STRIKE`, `LPI-`, `SOP-`, `EXP-Q`, `Track S`, `AUDIT-`, `—` (em dash), or secrets!
3. **Prose & External Writing Gate (`apros`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE editing/writing `README.md`, `M1_MAX_CROSSVAL_DIRECTIVE.md`, PR body, or any issue comment.
   - Preserve exact measured numbers from the audited receipts (`-31.100%` WikiText-2 KL `0.05195 -> 0.03579`, PPL `20.9537 < 21.0163`, Top-1 `89.795%`; `-28.341%` GSM8K OOD KL `0.03943 -> 0.02826`, PPL `5.1321`, Top-1 `94.043%`; `-19.826%` ARC-C OOD KL `0.03182 -> 0.02551`, PPL `9.2530 < 9.3441`, Top-1 `92.773%`; `24/24` window wins, Matched Null `0/24`; cold disk reload `max_logit_diff = 0.0 / 0.0 / 0.0`; `+0.0450%` median paired decode speed `36.862` vs `36.824` tok/s; real NVML `71.758 W`, `1.9466 J/tok`, `0.5137 tok/J`, `0.1384 Wh/256 tok` + verbatim uncontrolled laptop disclaimer).
   - Include `M1_MAX_CROSSVAL_DIRECTIVE.md` inside the study directory with 3 sharp, falsifiable tasks for the Apple Silicon M1 Max 64 GB UMA peer team:
     1. **Cross-backend zero-FLOP fidelity & tile-order check on MLX/Metal:** Download `ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv` (`4a4e9c32`) and `ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4` (`38d42c50`), evaluate WikiText-2 / GSM8K / ARC-C KL + PPL + paired decode `tok/s` + `powermetrics` W / J/tok on M1 Max, and check whether Metal FP16/BF16 reduction tiling reproduces our CUDA `8192`-tile vs `9216`-tile non-associativity observation.
     2. **Adaptive per-projection shrinkage on 64 GB UMA scale (8B-32B):** Our post-mortem showed sharing one global `(lambda_alpha, lambda_eta)` index across a projection chunk degrades under 50/50 prose/code bimodal spectra. Test per-projection or per-group closed-form shrinkage on MLX 4-bit checkpoints where 64 GB unified memory lets both BF16 teacher and 4-bit student stay resident for fast multi-band ridge sweeps.
     3. **Margin-preserving final norm folding:** Test `KL + 0.05 NLL + gamma * top2_margin_hinge` on the existing final norm weight (0 extra bytes, 0 extra FLOPs) to recover greedy continuation agreement without giving back KL or PPL.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` -> `0/0` on `README.md`, `M1_MAX_CROSSVAL_DIRECTIVE.md`, staged `pr_body.md`, live fetched PR body, and any posted issue comment!
4. **Tests, Checksums, `git archive`, Commit & CI:**
   - Run `test_invariants.py` inside the scrubbed study directory in all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) -> RC=0 (fix any scrubbed-path reference in `test_invariants.py` cleanly if needed, zero skips, zero bare asserts).
   - Regenerate `SHA256SUMS` covering every file in the study directory (excluding `SHA256SUMS` itself) and confirm `sha256sum -c SHA256SUMS` 100% OK.
   - Commit on branch `study/dory-v4-lut4-multiband-deconv` with `--author="shahid arifuddin <shahid@askaconsult.com>"` and ZERO `Co-Authored-By` trailers.
   - Extract `git archive HEAD <target_dir> | tar -x -C ship_work/archive_check` and confirm `sha256sum -c SHA256SUMS` 100% OK and `test_invariants.py` passes cleanly from the archive.
   - Push branch and open PR (`gh pr create --repo Moissanite-Labs/kernels --base main --head study/dory-v4-lut4-multiband-deconv ...`).
   - Re-fetch live PR body and confirm `verify_apros_gate.py --dupes --strict` -> `0/0`.
   - Wait for GitHub Actions / CodeQL checks on the PR to pass cleanly (poll calmly up to ~3 min; fix immediately if anything flags).
   - Check `gh issue list --repo Moissanite-Labs/kernels --state open --limit 10`: if an open breakthrough tracker or Apple Silicon ping-pong issue exists, post one concise `apros 0/0` comment pointing `orda-aska` to the new PR, live HF URL, and `M1_MAX_CROSSVAL_DIRECTIVE.md` (verify live comment `apros 0/0`). Do NOT create a duplicate tracker issue if none is designated.
   - Delete `ship_work/` cleanly (`rm -rf .../ship_work`).
5. **Write Receipt:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/SHIP_DORY_DECONV_KERNELS_PR_RECEIPT.md` (<= 25 lines) with PR URL, commit SHA, target dir, `SHA256SUMS` counts (staged & archive), R4 test results, full grep leak check (`0` hits), live `apros 0/0` checks, CI/CodeQL statuses, issue comment URL (if posted), and `ship_work/` deletion confirmation.
