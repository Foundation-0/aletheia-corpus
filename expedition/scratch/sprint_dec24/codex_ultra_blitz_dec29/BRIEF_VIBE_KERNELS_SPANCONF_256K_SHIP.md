# PR Shipping Brief: ComplexSpinor Pre-Argmax Span-Confidence Eviction Through 256K (`Moissanite-Labs/kernels`)

Ship the verified zero-retraining 256K span-confidence eviction study to **`Moissanite-Labs/kernels`** as a clean, reproducible, branch-protected PR matching the structure and engineering standard of `Moissanite-Labs/kernels#99` (`studies/complexspinor-priority-eviction-128k/`).

## 1. Source & Target Paths
- **Source study directory (read-only reference):**
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra42_gpu_span_confidence_256k`
- **Target GitHub repository:** `Moissanite-Labs/kernels`
- **Target branch:** `feat/complexspinor-span-confidence-256k`
- **Target directory in repo:** `studies/complexspinor-span-confidence-256k/`
- **Staging clone path (NEVER `/tmp`):** `$HOME/.cache/pr_stage/kernels-spanconf-256k/`
- **Fresh-clone verification path:** `$HOME/.cache/pr_stage/kernels-spanconf-256k-verify/`
- **Receipt output file:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/KERNELS_SPANCONF_256K_SHIP_RECEIPT.md`

## 2. Mandatory Skills & Quality Gates
1. **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting any public prose (`README.md`, `REPORT.md`, PR title/body).**
   - Match Raz's concise, dense, honest technical voice; British or consistent technical spelling; zero filler intros; **ZERO em dashes (`—`) or en dashes (`–`)**, **ZERO `@`-mentions**, **ZERO host paths (`[REDACTED_SECRET:unix_home_path]`)**, **ZERO internal IDs** (`ASTRA42`, `ASTRA-42`, `ASTRA-40`, `ASTRA-38`, `LPI-*`, `SOP-*`, `CS-[0-9]`, `EXP-Q*`, `Track S*`, `AUDIT-*`, `KG-*`), **ZERO model/vendor/CLI names** (`Codex`, `Astra`, `Claude`, `Opus`, `Gemini`, `Mistral`, `Vibe`, `OpenAI`, `Anthropic`, `DeepMind`).
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict <file>` and require **`0/0` findings** on `README.md`, `REPORT.md`, staged PR body, and re-fetched live PR body!
   - End the GitHub PR body with the exact footer:
     `Posted via an automated research workflow on behalf of ahrazzle.`
2. **Payload Budget (`< 2 MiB`) & `WEIGHTS=0`:**
   - **EXCLUDE** `raw/`, `.cache/`, `build/`, `*.log`, `BRIEF_*.md`, `__pycache__/`, `*.pyc`, `PR.csv` (`8.4M`), `DEVICE_OPS.csv` (`5.7M`), and ALL binary weights/tensors (`*.pt`, `*.pth`, `*.bin`, `*.safetensors`, `*.onnx`, `*.gguf`, `*.ckpt`, `*.npz`, `*.npy`).
   - **INCLUDE** all clean study source files (`.py`, `.cu`, `.h`), `SPAN_CONFIDENCE_256K.svg`, `PREREGISTRATION.json`, `MUTATIONS.json`, and all compact CSV tables (`ARCHIVE.csv`, `CUTS.csv`, `G5.csv`, `HISTOGRAM.csv`, `LONG.csv`, `LONG_SEEDS.csv`, `POOLED.csv`, `SCORES.csv`, `SERVING.csv`, `TIMING.csv`, plus any other `< 1 MiB` CSVs/JSONs present in source).
   - **SYNTHESIZE DETERMINISTIC COMPACT SUMMARIES** replacing the two multi-megabyte raw CSVs:
     - `DEVICE_OPS_SUMMARY.csv`: deterministic per-regime / per-policy aggregated summary of `DEVICE_OPS.csv` (counts, unique counts, min/median/max or exact aggregates), PLUS a companion metadata record (or JSON `RAW_OMISSIONS_PROVENANCE.json`) storing exact raw row counts and raw SHA-256 hashes of the omitted `DEVICE_OPS.csv` and `PR.csv`.
     - `PR_SUMMARY.csv`: deterministic per-policy / per-threshold precision-recall summary of `PR.csv` preserving key operating points (including selected `S5` / `TAU-SPANCONF-32` thresholds and PR-AUC / F1 checkpoints), with exact raw row count and raw SHA-256 hash recorded in `RAW_OMISSIONS_PROVENANCE.json`.
   - Scrub all copied source scripts/JSONs/SVG/CSVs cleanly of any host paths (`[REDACTED_SECRET:unix_home_path]/...`), internal IDs (`ASTRA42`/`ASTRA-42`/`LPI-*`/`SOP-*`), or model/CLI names — rename `ASTRA42_GPU_REPORT.md` -> `REPORT.md` and `mutate_astra42_gpu.py` -> `mutate_study.py` (fixing any internal filename references consistently!).
3. **Standalone Pure-Stdlib Verifier & Negative Mutation Suite (`3x R4` Parity):**
   - Provide `verify_study.py` (pure Python stdlib, ZERO external dependencies, ZERO bare `assert` statements, zero GPU requirement):
     - Verifies `SHA256SUMS` consistency (when run with `--check-sha256` or excluding `SHA256SUMS` itself), JSON/CSV schemas, exact headline metrics across `LONG.csv`, `LONG_SEEDS.csv`, `ARCHIVE.csv`, `G5.csv`, `CUTS.csv`, `SERVING.csv`, `POOLED.csv`, `SCORES.csv`, `TIMING.csv`, `DEVICE_OPS_SUMMARY.csv`, `PR_SUMMARY.csv`, `PREREGISTRATION.json`, `MUTATIONS.json`, and `RAW_OMISSIONS_PROVENANCE.json`.
     - Verifies exact key invariants: `SPANCONF-32` matches Unlimited NL5 on all `5,184` prompts across `16K`..`256K` (`16K 95.31%`, `32K 95.31%`, `64K 95.40%` `1099/1152`, `128K 95.57%` `1101/1152`, `256K 93.92%` `541/576`), `TAU-SPANCONF-32` suppresses prose writes at `256K` from `53,152` down to `98` (`542x`), zero archive regressions across all `11,520` archived `2K`..`8K` prompts (`G4`), `15/15` paired and `5/5` pooled serving wins vs `A-precast` (`348,968.7` / `350,395.2 tok/s`, `58.36x` / `58.60x`, `5,944.57` / `5,941.73 tok/J`, `43.744 MiB`), and records ALL honest negatives (`CONTGATE-32` failing `G4` by `-19`/`-21` answers / `30` distinct lost archive answers; `FIFO-128` 256K cliff falsified on `67`..`113` distinct keys `< 128`; `S5` geometry dependence + 5 overlapping WikiText sensitivity `275/292`; negation blindness).
     - Must pass **3x R4 parity** with `0` stderr and byte-identical stdout JSON:
       1. `python3 -I -B verify_study.py --json`
       2. `python3 -I -O -B verify_study.py --json`
       3. `python3 -I -B -W error verify_study.py --json`
   - Provide `mutate_study.py` (pure Python stdlib, zero bare `assert`s, no GPU required): runs a comprehensive deterministic negative mutation suite over the packaged study artifacts (corrupted hashes, altered metrics, broken archive gate, falsified serving speedup, swapped policy rows, missing honest negatives, etc.) achieving **100% mutation kill rate (`0` survivors)** across all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) while keeping the working tree completely clean (mutating only in temp copies).
4. **Honest Reporting & Completeness (Laws 3 & 4):**
   - Inspect the exact numbers in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra42_gpu_span_confidence_256k/ASTRA42_GPU_REPORT.md` and CSVs — NEVER invent or round away exact counts!
   - Clearly document BOTH the breakthrough (`SPANCONF-32` / `TAU-SPANCONF-32` zero-retraining `640 B/seq` parity with unlimited replay through `256K`, `542x` prose suppression, `58.6x` decode speedup / `79.4x tok/J` at `B=128`, `0` archive loss, `855/855` live-study mutations killed) AND every honest negative/limitation (`CONTGATE-32` failing `G4`, `FIFO-128` cliff forecast falsified on the registered sample, geometry reliance in `S5` + 5 overlapping WikiText strings audited at `275/292`, and negation blindness motivating epistemic-polarity follow-up).
   - Check `Moissanite-Labs/kernels` `main` (especially `studies/complexspinor-priority-eviction-128k/` from PR #99 if merged, or PR #99 via `gh pr view 99`) so file naming, `README.md`, and cross-references fit seamlessly. Check `git status` and ensure no unrelated files are touched.
5. **SHA256SUMS, Push, PR, Fresh-Clone Audit & Cleanup:**
   - Generate `SHA256SUMS` covering every other file in `studies/complexspinor-span-confidence-256k/` (`LC_ALL=C sort`, verified with `sha256sum -c SHA256SUMS`).
   - Run leak scan (`rg` for `/home/`, `ASTRA`, `LPI-`, `SOP-`, `EXP-Q`, `CS-[0-9]`, `AUDIT-`, `Codex`, `Claude`, `Gemini`, `Mistral`, `OpenAI`, `Anthropic`, em/en dashes, `@`-mentions, secret patterns) -> MUST return `0` hits.
   - Verify total directory size `< 2 MiB` (`du -sb`) and `WEIGHTS=0`.
   - Commit cleanly on `feat/complexspinor-span-confidence-256k`, push to `origin`, open PR with `gh pr create`.
   - **Fresh-clone verification:** clone `https://github.com/Moissanite-Labs/kernels.git` branch `feat/complexspinor-span-confidence-256k` into `$HOME/.cache/pr_stage/kernels-spanconf-256k-verify/`, run:
     - `sha256sum -c SHA256SUMS` (100% OK)
     - 3x R4 parity on `verify_study.py --json` & `mutate_study.py --json` (byte-identical, 0 stderr, 100% mutation kill)
     - Re-fetch live PR body (`gh pr view <num> --repo Moissanite-Labs/kernels --json body -q .body`) and run `verify_apros_gate.py --dupes --strict` (`0/0`!).
     - Run `apros` gate on `README.md` and `REPORT.md` inside the fresh clone (`0/0`!).
   - Delete `$HOME/.cache/pr_stage/kernels-spanconf-256k/` and `$HOME/.cache/pr_stage/kernels-spanconf-256k-verify/` completely after verification passes.
6. **Write Concise Receipt:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/KERNELS_SPANCONF_256K_SHIP_RECEIPT.md` (<= 60 lines) containing: PR URL, PR number, commit SHA, branch name, file count, total bytes (`< 2 MiB`), `WEIGHTS=0` check, `SHA256SUMS` pass count, `3x R4` verifier & mutation counts, `apros 0/0` results (staged & live), leak count (`0`), fresh-clone verification status, and staging cleanup confirmation.
