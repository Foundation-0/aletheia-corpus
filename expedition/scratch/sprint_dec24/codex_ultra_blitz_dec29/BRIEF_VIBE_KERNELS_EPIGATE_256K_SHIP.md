# PR Shipping Brief: ComplexSpinor Epistemic Polarity Falsification Study Through 256K (`Moissanite-Labs/kernels`)

Ship the rigorously verified, `613/613`-mutation-killed negative/falsification study on frozen `2.24M` ComplexSpinor clause-state epistemic polarity (`SPANCONF-32` clean `93.92%` vs key-poisoned `27.95%` at `256K`) to **`Moissanite-Labs/kernels`** as a clean, branch-protected PR matching `Moissanite-Labs/kernels#99` and `#100`.

## 1. Source & Target Paths
- **Source study directory (read-only reference):**
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra44_gpu_epistemic_polarity_256k`
- **Target GitHub repository:** `Moissanite-Labs/kernels`
- **Target branch:** `feat/complexspinor-epistemic-polarity-256k`
- **Target directory in repo:** `studies/complexspinor-epistemic-polarity-256k/`
- **Staging clone path (NEVER `/tmp`):** `$HOME/.cache/pr_stage/kernels-epigate-256k/`
- **Fresh-clone verification path:** `$HOME/.cache/pr_stage/kernels-epigate-256k-verify/`
- **Receipt output file:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/KERNELS_EPIGATE_256K_SHIP_RECEIPT.md`

## 2. Mandatory Skills, Voice (`apros`), & Payload Discipline (`< 2 MiB`, `WEIGHTS=0`)
1. **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE writing/editing `README.md`, `REPORT.md`, `REPRODUCE.md`, or the PR body.**
   - Frame this clearly and proudly as an **honest, rigorously verified negative result / falsification** proving that frozen `2.24M` byte-level ComplexSpinor clause hidden states do **not** yield generalizable OOD epistemic immunity against unseen denials, suppositions, attributions, counterfactuals, or retractions (motivating larger semantic backbones + decoupled write/retract authorization).
   - Match Raz's direct, concise, honest prose; **ZERO em dashes (`—`) or en dashes (`–`)**, **ZERO `@`-mentions**, **ZERO host paths (`[REDACTED_SECRET:unix_home_path]`)**, **ZERO internal IDs** (`ASTRA44`, `ASTRA-44`, `ASTRA42`, `ASTRA-42`, `ASTRA-38`, `LPI-*`, `SOP-*`, `CS-[0-9]`, `EXP-Q*`, `Track S*`, `AUDIT-*`, `KG-*`), **ZERO model/vendor/CLI names** (`Codex`, `Astra`, `Claude`, `Opus`, `Gemini`, `Mistral`, `Vibe`, `OpenAI`, `Anthropic`, `DeepMind`, `aletheia`).
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict <file>` and require **`0/0` findings** on `README.md`, `REPORT.md`, `REPRODUCE.md`, staged PR body, and re-fetched live PR body!
   - End the GitHub PR body with the exact footer:
     `Posted via an automated research workflow on behalf of ahrazzle.`
2. **Payload Budget (`< 2 MiB`) & `WEIGHTS=0`:**
   - **EXCLUDE** `raw/` (`182M`), `build/` (`1.3M`), `*.log`, `BRIEF_*.md`, `__pycache__/`, `*.pyc`, `DEVICE_OPS.csv` (`3.1M`), and ALL binary weights/tensors (`*.pt`, `*.pth`, `*.bin`, `*.safetensors`, `*.onnx`, `*.gguf`, `*.ckpt`, `*.npz`, `*.npy`).
   - **SYNTHESIZE DETERMINISTIC COMPACT SUMMARY** `DEVICE_OPS_SUMMARY.csv` replacing the `3.1M` `DEVICE_OPS.csv`, plus `RAW_OMISSIONS_PROVENANCE.json` pinning exact raw row count and raw SHA-256 of `DEVICE_OPS.csv` (and `weights: 0`).
   - **INCLUDE** all clean study scripts (`.py`, `.cu`, `.h`), `EPISTEMIC_POLARITY_256K.svg`, compact CSVs (`POISON_FAILURES.csv`, `BY_CUE.csv`, `CUTS.csv`, `LONG_SEEDS.csv`, `DISCRIMINATION.csv`, `LONG.csv`, `SERVING.csv`, `POOLED.csv`, `ARCHIVE.csv`, `G5.csv`, `GRIDS.csv`, `UPDATES.csv`, `PAIRS.csv`, `EXAMPLES.csv`, `SKELETONS.csv`, `SENSITIVITY.csv`, `DISJOINT.csv`, `FIT.csv`, `PROBES.csv`, `BOUNDS.csv`, `FREEZE.csv`, `WORKERS.csv`, `WORKER_ENERGY.csv`, `BULK.csv`, `CPU_REFERENCE.csv`, `PARITY.csv`, `SPLITS.csv`), compact JSONs (`PREREGISTRATION.json`, `LOCK.json`, `TEST_OPEN.json`, `SPLITS.json`, `MUTATIONS.json`, `DECISIONS.json`, `R4.json`), `README.md`, `REPORT.md` (renamed & scrubbed from `ASTRA44_GPU_REPORT.md`), and `REPRODUCE.md`. Verify total study size strictly **`< 2 MiB`** (`du -sb`)! If slightly over 2 MiB, summarize `POISON_FAILURES.csv` (`352K`) or `BY_CUE.csv` (`260K`) only if needed — check `du -sb` first!
   - Rename `verify_astra44_gpu.py` -> `verify_study.py` and `mutate_astra44_gpu.py` -> `mutate_study.py` (cleanly updating internal references so there are `0` `ASTRA44`/`astra44` strings anywhere!).
3. **Standalone Pure-Stdlib Verifier & Negative Mutation Suite (`3x R4` Parity):**
   - `verify_study.py` and `mutate_study.py` MUST be 100% pure Python stdlib, `0` external deps, `0` bare `assert`s, `0` GPU required, verifying ALL headline falsification numbers (`4,520/4,520` decoys committed, `2,755/2,755` exposed losses, clean `95.31%/95.40%/95.57%/93.92%` vs poisoned `25.95%/26.82%/26.13%/27.95%`, `OOD AUROC 0.6283–0.7658` vs clause-length `0.7073`, oracle-threshold OOD FPR lower bound `63.02%–80.54%`, `G0` width-1/width-3 masked-skeleton caveat, `0/288` learned retractions, `0` lost of `11,520` archived prompts, `0` discrete CUDA diffs, `342,537 tok/s` / `57.26x` / `78.23x tok/J` at `B=128` `15/15` + `5/5` wins vs `A-precast`).
   - Run **3x R4 parity** (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`: `-I -B`, `-I -O -B`, `-I -B -W error`) on BOTH `verify_study.py` and `mutate_study.py`: exit `0`, `0` stderr, byte-identical stdout, **`100%` mutation kill rate (`0` survivors)**!
4. **Seal, Push, PR, Fresh-Clone Verification, Cleanup, & Receipt:**
   - Seal `SHA256SUMS` (`LC_ALL=C sort`, `sha256sum -c` `100% OK`), leak scan `0` hits, `WEIGHTS=0`, `< 2 MiB`.
   - Push `feat/complexspinor-epistemic-polarity-256k`, open PR on `Moissanite-Labs/kernels`, fresh-clone into `$HOME/.cache/pr_stage/kernels-epigate-256k-verify/` and verify `SHA256SUMS`, `3x R4` on `verify_study.py` & `mutate_study.py`, `apros 0/0` on fresh-clone prose AND re-fetched live PR body, leak scan `0`, then delete both staging clones!
   - Write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/KERNELS_EPIGATE_256K_SHIP_RECEIPT.md`.
