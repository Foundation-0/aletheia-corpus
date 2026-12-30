# Ship Verified RTX 3080 GPU Study (Signed Preconditioning & Spinor Alignment) to `Moissanite-Labs/weft-loom`

Work strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero GPU, zero Lean builds. Read `$HOME/.agents/skills/apros/SKILL.md` BEFORE writing `README.md` or the PR body.

Source directory (read-only reference — DO NOT modify source files):
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra09_signed_precond_align_gpu/`

## What To Ship
1. Stage a clean clone of `Moissanite-Labs/weft-loom` in `$HOME/.cache/pr_stage/weft_signed_precond_gpu` (NEVER `/tmp`), inspect PR `#91` (`gh pr view 91 --repo Moissanite-Labs/weft-loom --json title,files`) to match directory layout and conventions, and create branch `feat/signed-precond-alignment-gpu` from `main`.
2. Add directory `studies/signed-precond-alignment-gpu/` containing:
   - Exact code, preregistration, telemetry, and verification scripts from `astra09_signed_precond_align_gpu/`:
     `PREREGISTRATION.json`, `PREREGISTRATION.sha256`, `INPUT_SHA256SUMS`, `common.py`, `linear.py`, `analyze.py`, `audit_inputs.py`, `run_r4.py`, `guard.sh`, `LINEAR.csv`, `SPIN.csv`, `BOOTSTRAP.csv`, `norm_defects.svg`, `receipts/`, and any other `.py`/`.svg`/`.json` deliverable listed in source `SHA256SUMS` (EXCLUDE `astra09_gpu.log`, `__pycache__/`, and `ASTRA09_SIGNED_PRECOND_ALIGN_GPU_REPORT.md` if it has internal IDs — write a clean public `README.md` + `REPORT.md` with ZERO internal IDs!).
   - Inspect all staged `.py`, `.sh`, `.json`, `.csv`, `.md` files with `grep -rnE "ASTRA|OPUS|VIBE|SOP-|LPI-|CS-|K-06|Track |EXP-Q|/home/|shahid" studies/signed-precond-alignment-gpu/` — scrub any internal workflow IDs or `/home/<user>` paths from public prose/comments cleanly (DO NOT modify `PREREGISTRATION.json` or its `PREREGISTRATION.sha256` hash; check first whether `PREREGISTRATION.json` contains any `/home/` path or internal ID — if `PREREGISTRATION.json` has a local path or internal ID, document that honestly or check carefully before touching!).
   - Run the CPU-only exact verification (`run_r4.py` / `audit_inputs.py` / `analyze.py` — check what `run_r4.py` runs; DO NOT run GPU scripts since this worker is CPU-only!) under `3x` (`-I -B`, `-I -O -B`, `-I -B -W error`), confirming byte-identical stdout, 0 stderr, and `60/60` (`44` semantic + `16` source) mutations rejected!
   - Write `README.md` summarizing BOTH the PASS (`gamma = -2` signed preconditioning clearing 6/6 held-out comparisons, 66% worst-case tick reduction, 27.8%–77.3% setup-inclusive wall-clock reduction, `1.05e-10` FP64 adjoint gradient check, 256 NVML windows totaling `2.087 Wh`) AND the honest PARTIAL verdict (smooth alignment tilt eliminates wrong-hemisphere trapping and reduces synthetic NLL, but fails the preregistered 8x depth-drift gate; literal FP32 conformal boost precision limits), cross-referencing `Moissanite-Labs/weft-loom#91`, `Moissanite-Labs/kernels#91`, and `Moissanite-Labs/holosphere#37`.
   - Generate `SHA256SUMS` covering all files in `studies/signed-precond-alignment-gpu/` (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` RC=0.
3. **Mandatory External Writing Gate (`apros 0/0`):**
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on `README.md`, staged PR body, and re-fetched live PR body -> MUST return **`0 failure(s), 0 warning(s)`**!
   - ZERO internal IDs, ZERO em dashes, ZERO `@`-mentions, ZERO `/home/<user>` paths, ZERO model/vendor/CLI names, `WEIGHTS=0`, ZERO `.pt`/`.safetensors`/`.bin` binaries.
   - End the PR body with: `Posted via an automated research workflow on behalf of ahrazzle.`
4. Push `feat/signed-precond-alignment-gpu`, open PR on `Moissanite-Labs/weft-loom`, verify live PR body `apros 0/0`, fresh-clone verify `sha256sum -c SHA256SUMS` + `3x` CPU verifier replay in `$HOME/.cache/pr_stage/weft_signed_precond_gpu_verify`, delete both `$HOME/.cache/pr_stage/weft_signed_precond_gpu*` directories cleanly, and write compact receipt (`<= 45 lines`):
   `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra09_signed_precond_align_gpu/ASTRA09_WEFT_PR_SHIP_RECEIPT.md`.
