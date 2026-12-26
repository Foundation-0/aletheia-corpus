# Task: Ship Clean Apache-2.0 Dory 2.0 4B Stage-1A + `sm_86` Kernel PRs to `Moissanite-Labs/{kernels,quant}` & Fix Stale Devin `fusion` Default

You are executing a clean PR-first GitHub capture (`SOP-11b`, `SOP-14`, `SOP-24`). Do NOT touch the GPU, `heavy_model_loader.lock`, or any files under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_e2e_crystalspec/` (another worker owns the GPU right now).

## Mandatory Pre-Read
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md` so all external READMEs and PR bodies are written cleanly in Raz's voice with zero AI stock phrasing, zero internal tracking IDs (`Track S*`, `LPI-*`, `KG-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `#8xxx`), zero `/home/<user>` paths, zero secrets, and zero weight files (`WEIGHTS=0`).

## Deliverable 1 — PR to `Moissanite-Labs/kernels`
- Clone (or reuse a clean branch in `/tmp/pr_stage_dory_kernels`) `Moissanite-Labs/kernels`, inspect existing folder layout & style, and create branch `feat/dory2-sm86-w4a16-kernels-and-suffix-draft`.
- Add a clean, self-contained directory (matching repo conventions, e.g. `dory2_sm86/` or `kernels/dory2_sm86/`) containing our verified clean-room Apache-2.0 code & receipts from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_sm86_kernels/`:
  - `dory2_w4a16_gemv_sm86.cu`
  - `suffix_draft.c`
  - `dory2_fast_draft.py`
  - Test / benchmark scripts (`bench_sm86_gemv.py`, `test_cpu_r4.py`, etc. — whatever is in `dory2_sm86_kernels/`, scrubbing any hardcoded `[REDACTED_SECRET:unix_home_path]` paths to relative/env-configurable paths and verifying `3x -I` R4 `-I -B`, `-I -O -B`, `-I -B -W error` pass with `0` bare `assert`s and `PYCACHE=0`!).
  - `GPU_SM86_BENCH.json` and `CPU_R4_RESULTS.json` (scrub any `[REDACTED_SECRET:unix_home_path]` strings cleanly if present, and regenerate `SHA256SUMS` covering all staged files so `sha256sum -c SHA256SUMS` passes `100%`).
  - A clear, concise `README.md` (clean `apros` prose, real verified RTX 3080 `sm_86` benchmarks: `369.2 GB/s` `lm_head` = `96.1%` peak, `13.71-14.54 ms` full 124L `k=4` CUDA-graphed linear body, `27.72 ms` `M=16` `G6`-WMMA, `p95 = 10.077 us` SuffixAutomaton + lossless verification `0 / 12,800` greedy mismatches, noting explicitly that W8A16 + `M=4..8` `split_k` + live E2E integration are next).
  - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on the `README.md` AND the PR body file (`exit 0` required!).
  - Check `gh api repos/Moissanite-Labs/kernels/code-scanning/default-setup --jq .state 2>/dev/null` (do NOT add duplicate codeql workflows).
  - Push branch and open PR on `Moissanite-Labs/kernels` (`> Automated posting by agentic team with human oversight.` at the bottom of the PR body).

## Deliverable 2 — PR to `Moissanite-Labs/quant`
- Clone (in `/tmp/pr_stage_dory_quant`) `Moissanite-Labs/quant`, inspect existing folder layout & style, and create branch `feat/dory2-4b-crystalspec-stage1a-automap`.
- Add a clean, self-contained directory (e.g. `dory2_4b_stage1a/`) containing our verified clean-room Apache-2.0 code & receipts from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_stage1a/`:
  - `configuration_dory2.py`, `modeling_dory2.py`, `chat_template.jinja`
  - `dory2_stream_diag.py`, `ablate_kv_gauge_bf16.py`, `dory2_quant_and_bench.py` (scrub any hardcoded `[REDACTED_SECRET:unix_home_path]` paths -> env/CLI args; verify `3x -I` R4 syntax/import/unit checks with `PYCACHE=0` and `0` bare `assert`s!)
  - `DORY2_STAGE1A_METRICS.json`, `DORY2_KV_GAUGE_ABLATION.json`, `DORY2_STAGE1A_QUANT_BENCH.json` (scrub any `[REDACTED_SECRET:unix_home_path]` paths if present; regenerate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` `OK`)
  - **ZERO `.safetensors` / `.bin` / model weights (`WEIGHTS=0`)!**
  - A clear, concise `README.md` (clean `apros` prose, zero internal IDs: standalone `auto_map` `<=1.43e-5` parity, `2.84 GiB` streaming W4A16/W8A16 native on `8 GiB` RTX 3080 at `0.72 s` load / `3.48 GiB` peak at 8K ctx, `k=4` WT2 `1.0130x`, C4 `1.0005x`, Math `0.9986x`, `L10.down_proj` `2,838.7x` outlier uniqueness, `90.04%` `relu^2` zeros, `5-GDP` seam jump `1.77x`, plus honest negative results: all 9 zero-train linear KV gauge maps failed the 20% bar, and direct logit margin `99.76% @ 2.74` beat the 1-bit sign exit probe).
  - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on the `README.md` AND PR body file (`exit 0` required!).
  - Push branch and open PR on `Moissanite-Labs/quant` (`> Automated posting by agentic team with human oversight.` at the bottom of the PR body).

## Deliverable 3 — Fix Stale Devin `fusion` Default
- Locate `ext_worker_run.py` (under `$HOME/.gemini/config/plugins/aletheia-research/scripts/` or `$HOME/Projects/expedition/scripts/`) and `devin_ro_config.json` (under `$HOME/.gemini/config/plugins/aletheia-research/data/` or `$HOME/Projects/expedition/data/`).
- Replace the retired `fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium` default with `swe-2-1` (the free active model, since `fusion` now requires a Devin Pro upgrade), and verify `python3 -I -B <path>/ext_worker_run.py --help` exits `0`.

## Hygiene & Receipt
- Verify zero `[REDACTED_SECRET:unix_home_path]` paths, zero secrets, zero internal tracking IDs, `WEIGHTS=0`, `PYCACHE=0` in both PR diffs before pushing.
- Clean up `/tmp/pr_stage_dory_kernels` and `/tmp/pr_stage_dory_quant` AFTER both PRs are confirmed open (or leave only the summary receipt).
- Write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DORY2_STAGE1A_PR_SHIP_RECEIPT.md` with exact PR URLs, commit SHAs, `verify_apros_gate.py` results, `SHA256SUMS` status, and Devin config fix diff.
