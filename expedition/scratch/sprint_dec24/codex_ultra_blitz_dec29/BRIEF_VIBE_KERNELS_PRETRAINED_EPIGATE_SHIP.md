# Ship Pretrained-Backbone 256K Graph Epistemic-Gate Study to `Moissanite-Labs/kernels`

You are packaging and opening a clean, verified PR (NOT merged, NEVER push directly to `main`) to `Moissanite-Labs/kernels` for the completed frozen-pretrained-backbone (`SmolLM2-360M` + `Qwen2.5-0.5B`) 32-slot graph-memory epistemic-gate 256K study.

Source directory (READ-ONLY — do not modify):
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra47_gpu_pretrained_graph_epigate_256k`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST and follow its prose/voice discipline strictly on EVERY markdown document (`README.md`, `REPORT.md`, `REPRODUCE.md`, and the GitHub PR body).

## Hard Packaging & Verification Gates

1. **Staging Path & Branch:**
   - Clone `Moissanite-Labs/kernels` into `$HOME/.cache/pr_stage/kernels-pretrained-epigate-256k` (NEVER `/tmp`).
   - Create branch `feat/pretrained-graph-epigate-256k` off `origin/main`.
   - Target directory inside the repo: `studies/pretrained-graph-epigate-256k/`.

2. **Payload Budget (`< 2 MiB`, `WEIGHTS=0`, Zero Raw/Log Bloat):**
   - Total `du -sb studies/pretrained-graph-epigate-256k` MUST be strictly `< 2,097,152` bytes (target `~1.0–1.7 MiB`).
   - **EXCLUDE:** `raw/` (119 MB), `build/` (1.7 MB), `*.log`, `BRIEF_*`, `.cache/`, `__pycache__/`, any `.bin`/`.pt`/`.safetensors`/`.so`/compiled binaries (`WEIGHTS=0`!).
   - **Large CSV Handling (`PREDICTIONS.csv` 2.63 MB, `SHARED_OUTPUTS.csv` 1.12 MB, `E2E_OUTPUTS.csv` 578 KB):**
     - Do NOT ship multi-megabyte per-clause dump CSVs that blow the 2 MiB budget. Instead, omit `raw/`, `build/`, `PREDICTIONS.csv`, and `SHARED_OUTPUTS.csv` (and `E2E_OUTPUTS.csv` if needed to stay safely `< 1.8 MiB`), preserve ALL compact aggregate/canonical CSVs (`SPLITS.csv`, `TOKEN_AUDIT.csv`, `FREEZE.csv`, `VALIDATION.csv`, `LAYERS.csv`, `METRICS.csv`, `MATCHED.csv`, `CATEGORIES.csv`, `CUES.csv`, `BY_CUE.csv`, `SHARED.csv`, `DECOYS.csv`, `E2E.csv`, `FIRST_MISS.csv`, `EXTRACTOR.csv`, `EDITS.csv`, `LM_READS.csv`, `OOM.csv`, `SERVING.csv`, `OVERHEAD.csv`, `CUTS.csv`, `PARITY.csv`, `LIVE.csv`, `PRESSURE.csv`, `STREAM_PARITY.csv`, `WORKERS.csv`, `CHAIN.csv`, plus `PREREGISTRATION.json`, `LOCK.json`, `TEST_OPEN.json`, `MUTATIONS.json`, `R4.json`, `PRETRAINED_GRAPH_EPIGATE_256K.svg`, `ledger47.cu`, `ledger47.py`, `design47.py`, `core47.py`, `cuts47.py`, `analysis47.py`, `derive47.py`, `paper47.py`, `audit*.py`), and record the exact raw byte count, row count, and SHA-256 of EVERY omitted file in `RAW_OMISSIONS_PROVENANCE.json` (`"weights": 0`), plus deterministic summary CSVs where needed so the standalone CPU verifier can check all published metrics and hashes cleanly!
   - **Standalone Pure-Stdlib CPU Verifier & Mutation Suite (`verify_study.py`, `mutate_study.py`):**
     - Adapt the source's `verify_astra47_gpu.py` and `mutate_astra47_gpu.py` cleanly into `verify_study.py` and `mutate_study.py` (renaming away internal `ASTRA-47`/`ASTRA-44`/`ASTRA-38` labels!) so they run with **zero GPU, zero third-party packages, zero bare `assert`s, zero external sibling paths** inside a fresh clone of `studies/pretrained-graph-epigate-256k/`, verifying:
       - `SHA256SUMS` manifest integrity (`sha256sum -c --quiet SHA256SUMS`)
       - `RAW_OMISSIONS_PROVENANCE.json` (`weights == 0`, exact raw digests)
       - Chronological seal hashes (`PREREGISTRATION.json`, `LOCK.json`, `TEST_OPEN.json`) & frozen weight digests (`FREEZE.csv`)
       - Zero split overlap across all quarantine axes (`SPLITS.csv`)
       - All headline quantitative results recomputed deterministically from the shipped CSVs (including: `SmolLM2` OOD AUROC `0.9700`, conditional OOD FPR `12.31%`, positive-contrast recall `84.38%`, retraction F1 `0.7580`, `Qwen2.5-0.5B` OOD AUROC `0.9427` / exact octets `357/576` / retraction F1 `0.8164`, historical 256K poisoned rescue `161/576 -> 533/576` with `0/4,520` historical decoys committed, learned-pointer 256K collapse `15/72 = 20.83%` with `215/216` pointer first misses, Full-KV OOM `112,236` pass / `112,237` fail vs `GATE` flat `824.73 MiB` through `256K` at `12,293 tok/s`, counterfactual prefix `0` diffs, parity `0` discrete diffs, and the honest G5 interrupted-attempt exception!)
       - Zero leaks (no `/home/`, no internal IDs, no model-vendor/CLI workflow leaks, no em/en dashes in markdown).
     - `mutate_study.py` MUST achieve **100% kill rate (`0` survivors, `>= 200` distinct semantic + integrity + manifest + hygiene mutations)**!
     - Run **3x R4 parity** (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `LC_ALL=C`) on both `verify_study.py` and `mutate_study.py`: exit `0`, `0` stderr bytes, byte-identical stdout across all 3 modes! Record exact stdout SHA-256 hashes in `R4_PARITY.json`.
     - Seal `SHA256SUMS` (`LC_ALL=C` sorted) and confirm `sha256sum -c --quiet SHA256SUMS` exits `0`.

3. **Mandatory External Writing (`apros`) & Zero-Leak Gates:**
   - Write clean `README.md`, `REPORT.md`, `REPRODUCE.md`, and the GitHub PR body in Raz's honest, direct prose (preserving ALL honest failures — `OOD conditional FPR 12.31%`, `contrast recall 84.38%`, `retraction F1 0.7580`, `learned E2E 256K 20.83%` driven by `215/216` Block-8 pointer misses, `GATE vs ROLL > 5%`, and the G5 interrupted-worker exception — right alongside the `161/576 -> 533/576` historical rescue, `0/4,520` decoys, `0.9700` OOD AUROC, and `824.73 MiB` `O(1)` VRAM vs `112,237`-token Full-KV OOM!).
   - **STRICTLY ZERO:** `ASTRA-47`, `ASTRA-44`, `ASTRA-38`, `LPI-*`, `SOP-*`, `EXP-Q*`, `CS-*`, `AUDIT-*`, `KG-*`, `Track S*`, `/home/`, `/Users/`, em dashes (`—`), spaced en dashes (` – `), prose `@`-mentions, or LLM/agent/CLI/vendor workflow names. (Scientific model checkpoint names `HuggingFaceTB/SmolLM2-360M`, `Qwen/Qwen2.5-0.5B`, and `ComplexSpinor` ARE scientific subjects of the paper and SHOULD be stated clearly!)
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on `README.md`, `REPORT.md`, `REPRODUCE.md`, AND the staged PR body — ALL MUST return `0` failures and `0` warnings!
   - End the GitHub PR body with the exact final line:
     `Posted via an automated research workflow on behalf of ahrazzle.`

4. **Push, Open PR, Fresh-Clone Verify & Clean Up:**
   - Push `feat/pretrained-graph-epigate-256k` to `origin` and open PR against `main` via `gh pr create` (NEVER merge, NEVER push to `main`).
   - Re-fetch the live PR body via `gh pr view <num> --json body --jq .body`, verify byte-exact match with staged body and `apros --dupes --strict` `0/0`.
   - Clone a brand-new fresh verification copy at `$HOME/.cache/pr_stage/kernels-pretrained-epigate-256k-verify` at the pushed commit SHA, run `sha256sum -c --quiet SHA256SUMS`, `3x R4` on `verify_study.py` & `mutate_study.py` (confirming identical stdout SHA-256s to staging), leak scan `0`, `apros 0/0`, and `du -sb < 2,097,152`.
   - Delete BOTH `$HOME/.cache/pr_stage/kernels-pretrained-epigate-256k` and `$HOME/.cache/pr_stage/kernels-pretrained-epigate-256k-verify` cleanly after verification.

## Required Receipt

Write a compact receipt (`<= 90` lines, zero host paths in headline tables) to:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/KERNELS_PRETRAINED_EPIGATE_256K_SHIP_RECEIPT.md`
Include: live PR URL, branch, head commit SHA, file count, `du -sb` staged & fresh-clone, `SHA256SUMS` count, mutation count & kill rate, `3x R4` stdout SHA-256s, `RAW_OMISSIONS_PROVENANCE.json` summary, `apros 0/0` staged & live, leak scan `0`, and cleanup confirmation.
