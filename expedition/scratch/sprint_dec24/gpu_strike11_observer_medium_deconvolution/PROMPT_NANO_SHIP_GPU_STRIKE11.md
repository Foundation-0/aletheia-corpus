# NANO SHIP: Draft PR #43 — Observer Medium Deconvolution Real-Silicon Study (Moissanite-Labs/kernels)

NEVER call `self.wait`; run synchronous bash commands only.

Ship the audited, verified, honest negative-result real-silicon package at:
- Source (READ-ONLY — do NOT modify): `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike11_observer_medium_deconvolution/deliverable`
- Target repo: `Moissanite-Labs/kernels`
- Target folder: `experiments/observer_medium_deconvolution/`
- Branch name: `experiments/observer-medium-deconvolution`
- PR type: **Draft** (`--draft`, base `main`)
- Output receipt (REQUIRED): `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike11_observer_medium_deconvolution/NANO_SHIP_GPU_STRIKE11_RECEIPT.md`

## Mandatory Steps (Execute Cleanly in `/tmp/ship_g11_kernels_pr`, CPU-only `CUDA_VISIBLE_DEVICES=""`)
1. **Clean Clone & Copy:**
   - Remove any stale `/tmp/ship_g11_kernels_pr`, `/tmp/pr_body_g11_kernels.md`, `/tmp/pr_live_g11_kernels.md`.
   - Clone `Moissanite-Labs/kernels` cleanly via `gh repo clone Moissanite-Labs/kernels /tmp/ship_g11_kernels_pr -- --depth 1` and create branch `experiments/observer-medium-deconvolution` from `main`.
   - Copy ALL files from `deliverable/` into `/tmp/ship_g11_kernels_pr/experiments/observer_medium_deconvolution/` (excluding any `__pycache__/`, `.pyc`, `.log`, `.o`, `.so`).
2. **Pre-Commit Verification inside Staged Folder:**
   - Run `(cd /tmp/ship_g11_kernels_pr/experiments/observer_medium_deconvolution && sha256sum -c --status SHA256SUMS)` — must exit 0 (53/53 OK).
   - Confirm 54 files staged (53 hashed + `SHA256SUMS`), size `~4.10 MiB`, ZERO model weights (`.safetensors/.bin/.pt/.pth/.gguf`), ZERO ELF/`.so`, ZERO `__pycache__/`, `.pyc`, `.log`, ZERO `/home/` or `/Users/` paths, ZERO em dashes (`—`), ZERO internal IDs (`GPU_STRIKE`, `LPI-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `Track S`), ZERO model-family/vendor/CLI names (`codex`, `claude`, `opus`, `astra`, `gemini`, `mistral`, `vibe`, `openai`, `anthropic` — note checkpoint names `Dory-2.0-4B` and `Qwen2.5-0.5B` are factual experimental subjects and allowed).
   - Run `python3 -I -B $HOME/Projects/expedition/scripts/verify_apros_gate.py /tmp/ship_g11_kernels_pr/experiments/observer_medium_deconvolution/README.md /tmp/ship_g11_kernels_pr/experiments/observer_medium_deconvolution/RESULTS.md --dupes --strict` — must pass `0` errors, `0` warnings.
3. **Commit & Push (Exact Author Identity, Zero Trailers):**
   - Set git user in the temp clone:
     `git config user.name "shahid arifuddin"`
     `git config user.email "shahid@askaconsult.com"`
   - Commit title: `Add real-silicon observer medium deconvolution falsification study`
   - Zero `Co-Authored-By` trailers!
   - Push branch `experiments/observer-medium-deconvolution` to `origin`.
4. **PR Body (Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST!):**
   - Write a crisp, honest, Raz-voice PR body to `/tmp/pr_body_g11_kernels.md` covering:
     - Folder `experiments/observer_medium_deconvolution/`, honest `0/3` preregistered FAIL verdict on single RTX 3080 Laptop GPU (`SM_86`, 8 GiB VRAM, offline):
       1. `Dory-2.0-4B` `SphereMap v4` single-layer (`layers.51.mixer.down_proj`) rank-8 linear output repair — **FAIL**: cut local layer MSE by `38.6%` (`0.26227 -> 0.16104`, with zero-matrix dark frame alone at `0.20367`) and reduced KL by `0.809%` (`0.05247 -> 0.05204`, `8/8` windows), yet raw PPL rose from `20.5425` to `20.6078` (`dKL = -0.000425`, `dLabel = +0.003602`, `dNLL = +0.003178`), exposing single-layer ceiling and Euclidean-vs-logit-Fisher geometry mismatch;
       2. `Qwen2.5-0.5B` last-layer symmetric 4-bit KV-Value disjoint prefix pilot — **FAIL**: transfer error ratio `1.00357` (vs `<= 0.95` gate; Head 1 `1.00563`, Head 2 `1.00160`) on tiny zero-mean rounding error (`raw KL 0.000500`, `98.54%` Top-1), confirming the uncorrelated white-noise boundary where cross-position pilot calibration cannot beat raw;
       3. 3-seed looped pointer conditional innovation stopping — **FAIL (premise failure)**: fixed 4-pass baseline `B` remained at chance (`2.66%` to `3.53%` hard accuracy across seeds `11`, `22`, `33`), failing the depth-need premise gate before stopping rules could separate;
     - Telemetry & verification: `53/53 SHA256SUMS`, `4.10 MiB`, `0` model weights, 3-mode byte-identical CPU replay (`-I -B`, `-I -O -B`, `-I -B -W error`), both `.cu` sources (`project.cu`, `dispatcher.cu`) compile warning-free under `nvcc -arch=sm_86 -Xcompiler -Wall,-Wextra,-Werror,-Wconversion`, peak board memory `3,535.19 MiB`, `0` live tensor bytes on every teardown, `2 MiB / 0%` exit; all `356` timed deployment windows and `27` timed warmups passed `>= 99 Hz` / `<= 12.41 ms` max gap, while all `6` whole-stage traces had a single `> 50 ms` startup gap (`53.5` to `70.1 ms`) outside paired intervals, invalidating whole-stage energy claims (flagged explicitly in `RESULTS.md`); uncontrolled laptop GPU board-only telemetry disclaimer noted.
   - ZERO em dashes (`—`), ZERO internal IDs, ZERO model-family/vendor/CLI names, ZERO host paths!
   - Verify `/tmp/pr_body_g11_kernels.md` with `python3 -I -B $HOME/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr_body_g11_kernels.md --dupes --strict` — must be `0` errors, `0` warnings! Revise if needed until `0/0`.
5. **Open Draft PR, Live Read-Back & 25/25 CI + CodeQL Verification:**
   - Open Draft PR (`--draft`):
     `gh pr create --repo Moissanite-Labs/kernels --base main --head experiments/observer-medium-deconvolution --draft --title "Add real-silicon observer medium deconvolution falsification study" --body-file /tmp/pr_body_g11_kernels.md`
   - Read back the LIVE PR body via `gh pr view <num> --repo Moissanite-Labs/kernels --json body --jq .body > /tmp/pr_live_g11_kernels.md` and run `verify_apros_gate.py /tmp/pr_live_g11_kernels.md --dupes --strict` (must be `0/0`!).
   - Wait for ALL CI + CodeQL checks with `gh pr checks <num> --repo Moissanite-Labs/kernels --watch` (all checks must PASS, exit 0!).
6. **Cleanup & Receipt:**
   - Delete `/tmp/ship_g11_kernels_pr`, `/tmp/pr_body_g11_kernels.md`, `/tmp/pr_live_g11_kernels.md`.
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike11_observer_medium_deconvolution/NANO_SHIP_GPU_STRIKE11_RECEIPT.md` with PR URL, PR number, branch, commit SHA, author/zero trailers, file & SHA256SUMS counts, hygiene zeros, staged + live `apros` results, full CI + CodeQL check summary, and cleanup confirmation.
