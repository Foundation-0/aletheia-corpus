# Fast-Ship PR Task: `Moissanite-Labs/kernels` — Uniform L-Layer Stein Depth Stability, Medium-Noise Deconvolution & Perturbation Safety
Source directory (DO NOT modify source files in place): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_inference_depth_deconv`
Target repo: `Moissanite-Labs/kernels` (public org repo — fast-ship directly!).
Target folder: `studies/inference-depth-stein-deconvolution/`
Branch: `studies/inference-depth-stein-deconvolution`

## Mandatory Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md`) before drafting `README.md` or the PR body!
2. Inspect the source directory (`ls -la`, read the 6 files in `SHA256SUMS.txt` and the 12-line receipt) to extract exact theorems (Theorem A two-sided Stein Gramian criterion for uniform depth & dwell gain, sharp settling requirement, medium-noise deconvolution coupled to reversible scratch & boundary ECC, FMM perturbation safety, exact witnesses & negative controls, and explicit `NO_FORCED_LINK` scope boundaries).
3. Fresh-clone `https://github.com/Moissanite-Labs/kernels.git` to `/tmp/ship_kernels_depth_deconv` (depth 1). Create branch `studies/inference-depth-stein-deconvolution` from `main`.
4. Copy ALL 6 sealed deliverable files from `SHA256SUMS.txt` into `studies/inference-depth-stein-deconvolution/` (rename any `SOP27_` prefix to `RECURSIVE_WHY_PEEL_` if present).
5. Write a concise, clear `README.md` in Raz's voice (`apros`: British spelling, zero em/en dashes, zero hype, concrete theorems & verified counts, explicit `NO_FORCED_LINK` separating exact finite-dimensional algebraic/deconvolution theorems from unmeasured hardware throughput or model perplexity).
6. Scrub EVERY staged `.md` and `.py` file for:
   - ZERO `/home/`, usernames, `expedition/scratch`, local workspace paths
   - ZERO internal campaign IDs (`LPI-`, `SOP-`, `SOP27`, `Track S`, `EXP-Q`, `Swarm #`, `SWARM_`, `KG-`, `CS-<digit>`, `AUDIT-`, `BLITZ`)
   - ZERO model/vendor/CLI names
   - ZERO em/en dashes (`—`, `–`) in prose/markdown.
7. Run 3-mode verification (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH staged `.py` verifiers inside the staged folder: confirm RC=0, `0 B` stderr, `PYCACHE=0`, and byte-identical stdout!
8. Generate `SHA256SUMS.txt` over all staged files (excluding itself) and verify `sha256sum -c SHA256SUMS.txt` passes 100%.
9. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on every staged `.md` file AND on your drafted PR body (0 failures, 0 warnings).
10. Commit cleanly (standard repo identity, NO agent co-author trailers), push branch, open PR on `Moissanite-Labs/kernels` via `gh pr create`, re-fetch live PR body and re-verify `verify_apros_gate.py --dupes --strict` (0/0), delete `/tmp/ship_kernels_depth_deconv`, and write receipt `<= 20L` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_KERNELS_SWARM29_DEPTH_DECONV_PR_RECEIPT.md` with PR URL, commit SHA, stdout SHA-256 digests, and verified counts!
