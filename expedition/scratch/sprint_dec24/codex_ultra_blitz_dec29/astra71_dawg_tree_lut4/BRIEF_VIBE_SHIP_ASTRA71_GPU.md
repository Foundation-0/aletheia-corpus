# Ship Honest `PARTIAL_DOMAIN_WIN` Study PR: Online DAWG Tree Speculative Decode + Batched `tree_lut4_gemm` on RTX 3080

## Mission
Package and open a clean, publication-grade Pull Request on **`Moissanite-Labs/kernels`** under `studies/dawg-tree-lut4-decode/` from the verified source study at:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra71_dawg_tree_lut4/`

And post a concise, honest summary comment on **`Moissanite-Labs/kernels#103`** linking the new PR.

## Mandatory Quality & Hygiene Gates (ALL MUST PASS)
1. **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST** and draft ALL external writing (`README.md`, PR title/body, issue `#103` comment) in Raz's voice per `apros`:
   - Zero em/en dashes (`—`, `–`), zero `@`-mentions, zero internal IDs (`ASTRA-71`, `LPI-*`, `EXP-*`, `Track S*`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`, `#45xx`), zero model/vendor/CLI names (`gpt-6.3-astra`, `codex`, `claude`, `opus`, `gemini`, `vibe`, `mistral`), zero `/home/<user>` paths.
   - Use natural British/Raz prose, dense and direct, presenting both the real domain-scoped speedups AND the honest cold-prose/RAG failure (`PARTIAL_DOMAIN_WIN`, keep OFF by default!).
   - End the PR description and `#103` comment with: `Posted via an automated research workflow on behalf of ahrazzle.`
   - Validate EVERY markdown/text body (and live posted PR/comment!) with:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` -> **0 errors, 0 warnings**!
2. **Stage in `$HOME/.cache/pr_stage/kernels_dawg_tree_lut4/` ONLY** (never leave clones in `expedition/`). Delete `$HOME/.cache/pr_stage/kernels_dawg_tree_lut4/` ONLY AFTER fresh-clone verification passes!
3. **What to Include in `studies/dawg-tree-lut4-decode/`:**
   - Clean `README.md` (derived directly from `ASTRA71_DAWG_TREE_GPU_REPORT.md` with zero internal IDs, exact verified RTX 3080 NVML numbers:
     - Bit-exact greedy parity: `0/70,590` token diffs across all `240` non-base generations (`84,708` total IDs).
     - Code (`6/6` wins): `DAWG_8` `75.45 tok/s` (`2.132x` Base `35.39`, `1.208x` `PLD8` `62.44`, `0.958 J/tok` / `1.044 tok/J`, `3,484 MiB` res).
     - Structured/Math: `DAWG_8` `41.76 tok/s` (`1.187x` Base `35.20`, `1.348x` `PLD8` `30.98`, `1.828 J/tok`, `128` tree forks).
     - Cold Prose: `34.52` vs `35.73` Base (`+3.49%` latency, failing the `1.0%` unconditional overhead ceiling -> keep OFF by default; next unlock: DAWG zero-match scalar bypass).
     - RAG: `33.73` vs `35.10` Base.
     - Overall (24 prompts): `DAWG_8` `41.66 tok/s` (`1.180x` Base `35.30`, `1.101x` `PLD8` `37.83`, `1.032x` `PLD4` `40.36`, `1.822 J/tok` vs `2.184` Base).
     - Honest NVML board-power disclaimer (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, GPU board power not wall power).
   - Source files (`src/`, `bench/`, plus clean public-named copies of the verification/benchmark scripts: e.g. `verify_dawg_prep.py`, `mutate_dawg_prep.py`, `collect_gpu_bench.py`, `mutate_gpu_bench.py`, `run_r4.py`, `run_r4_gpu.py` — renaming any internal `astra71`/`gpu71` identifiers inside filenames, imports, and text so ZERO internal IDs remain while preserving exact standalone reproducibility!), scrubbed of any `/home/<user>` paths!
   - Compact JSON receipts (`PREREGISTRATION_GPU.json`, `RUNS_GPU.json`, `R4_PARITY.json`, `R4_PARITY_GPU.json`, `GPU_TEARDOWN.json`, `receipts/`, `receipts_gpu/`) — **ZERO weights, ZERO `.tar.gz`, ZERO `.log`, ZERO `.ruff_cache`, ZERO `__pycache__`, ZERO files > 5 MiB!**
   - Fresh `SHA256SUMS.txt` covering every file in `studies/dawg-tree-lut4-decode/`, verified with `sha256sum -c SHA256SUMS.txt` RC=0!
4. **Pre-Push Checks:**
   - Run `rg -in "[REDACTED_SECRET:unix_home_path]|ASTRA-?71|LPI-|EXP-|SOP-|CS-|AUDIT-|gpt-6|codex|claude|opus|gemini|mistral|vibe|—|–" studies/dawg-tree-lut4-decode/` -> ZERO hits!
   - Confirm `WEIGHTS=0` (no `.safetensors`, `.bin`, `.pt`, `.gguf`, `.onnx`).
   - Run `python3 -I -B verify_dawg_prep.py` (or `run_r4.py`) inside the staged `studies/dawg-tree-lut4-decode/` dir (CPU-only `CUDA_VISIBLE_DEVICES=""`) to confirm standalone reproducibility!
   - Push branch `feat/dawg-tree-lut4-decode` to `Moissanite-Labs/kernels`, open PR via `gh pr create`, post summary comment on `#103` via `gh issue comment 103`, fetch live PR body & comment body via `gh` and run `verify_apros_gate.py --dupes --strict` on BOTH live bodies (0/0!), and perform a fresh-clone check of the pushed branch (`sha256sum -c SHA256SUMS.txt` RC=0).
   - Clean up all staging clones in `$HOME/.cache/pr_stage/kernels_dawg_tree_lut4/` and temp fresh clone!
5. **Write Receipt:**
   Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra71_dawg_tree_lut4/SHIP_PR_RECEIPT.md` with PR URL, head commit SHA, `#103` comment URL/ID, `apros` staged+live `0/0` confirmation, leak-scan `0`, fresh-clone `SHA256SUMS.txt` RC=0, and cleanup confirmation.
