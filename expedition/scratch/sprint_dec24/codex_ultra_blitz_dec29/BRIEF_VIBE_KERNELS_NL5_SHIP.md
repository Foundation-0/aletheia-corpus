# BRIEF: Independently Audit & Ship `C+G-NL5` (`6/6 PASS`) to `Moissanite-Labs/kernels`

You are executing an independent verification, `apros 0/0` external-writing gate, and PR shipping workflow for our **`6/6 PASS`** multi-scale Equilibrium-only graph-routing breakthrough on frozen `ComplexSpinor` (`C+G-NL5`: `7,573/7,680 = 98.61%` on `4,096/8,192` archive, `7,581/7,680 = 98.71%` on `2,048/4,096` grid, `19,689` FP32 router params, `0 B` core bloat, `0/22,368` online-vs-bulk serving parity diffs, `12/12` serving wins, `0` WikiText-2 overrides, `118,627/118,627` mutations killed).

## Source Tree (READ-ONLY — do NOT modify files in place!)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra34_gpu_multiscale_eq_nl5/`

## Mandatory Skills & Rules (Read First!)
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md` if needed) BEFORE drafting any external prose (`README.md`, `REPORT.md`, `DEVELOPMENT.md`, PR body).
2. **STRICT `WEIGHTS=0`:** Do NOT commit ANY `.pt`, `.pth`, `.bin`, `.safetensors`, `.npy`, `.npz`, `.ckpt`, `.log`, `.hex`, or large binary/weight/raw-dump files (`> 2 MB`) to GitHub! Inspect every file size in the source tree before copying: include ONLY clean Python source scripts (`*.py`), polished markdown docs (`README.md`, `REPORT.md`, `DEVELOPMENT.md`), compact CSV/JSON/SVG telemetry artifacts (`<= 1.5 MB` each), and fresh `SHA256SUMS`.
3. **ZERO LEAKS (`SOP-11b` / `SOP-24`):**
   - ZERO internal IDs (`ASTRA-30`, `ASTRA-31`, `ASTRA-32`, `ASTRA-34`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `KG-*`, `Track S*`, `AUDIT-*`) in ANY committed file, script comment, CSV header/note, SVG text, or PR body! (Replace any internal labels in copied docs/CSVs/scripts cleanly with descriptive architectural names like `equilibrium-window-5`, `clause-gru`, `multiscale-contrast-nl5`, `prior-window-study`, etc. — verify `verify_astra34_gpu.py` still passes or rename cleanly to `verify_multiscale_eq_router.py` / `mutate_multiscale_eq_router.py` while keeping `SHA256SUMS` and `3x R4` 100% PASS!)
   - ZERO model, vendor, CLI, or agent names (`codex`, `astra`, `openai`, `claude`, `opus`, `gemini`, `neon`, `vibe`, `mistral`, etc.).
   - ZERO `/home/<user>` host paths, ZERO em dashes (`—`), ZERO `@`-mentions, ZERO secrets.
   - End the GitHub PR body with exact footer line: `Posted via an automated research workflow on behalf of ahrazzle.`

## Step-by-Step Protocol

### Step 1: Independent CPU Soundness & Data-Integrity Audit (Before Staging)
Inspect the source directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra34_gpu_multiscale_eq_nl5/` completely:
1. Check `SHA256SUMS` in the source directory (if present) and verify `verify_*.py` and `mutate_*.py` run cleanly on CPU (`CUDA_VISIBLE_DEVICES=""`) under all 3 strict Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with byte-identical stdout and empty stderr (`3x R4`). (Note: do NOT re-run heavy GPU training/serving — verify the deterministic CPU audit & mutation verifiers against the recorded CSV/JSON telemetry and check how `verify_*.py` / `mutate_*.py` operate.)
2. Audit the inference code (`*.py`) line-by-line to confirm:
   - ZERO hardcoded entity name lists, relation dictionaries, templates, regexes, or gold offset leaks in the inference path.
   - ZERO modifications to frozen `C` weights (`0 B` core bloat) and exact parameter count `19,689` FP32 params (`256->24`, `120->40`, `200->40`, `40->6`, `9->32->3`).
   - Exact arithmetic agreement between the raw CSV/JSON tables (`PREDICTIONS.csv`, `DECODE_POOLED.csv`, `WIKITEXT.csv`, `PHASE.csv`, `ABLATIONS_POOLED.csv`, `PIN_REPLAY.csv`, `DEVELOPMENT.csv`, `DECISIONS.json`) and every headline number reported in `ASTRA34_GPU_REPORT.md`.
   - Record any discrepancy honestly!

### Step 2: Stage Clean `Moissanite-Labs/kernels` PR
1. Clone `https://github.com/Moissanite-Labs/kernels.git` into `$HOME/.cache/pr_stage/kernels_nl5_eq_router/` (NEVER `/tmp`!). Check existing `studies/` layout and recent PR conventions (`kernels#95` or `main` directory structure) so our directory fits seamlessly.
2. Create branch `feat/complexspinor-multiscale-eq-router` from `origin/main`.
3. Create directory `studies/complexspinor-multiscale-eq-router/` containing:
   - `README.md` (crisp, Raz's voice per `apros`, overview, key results table `G1`-`G6`, exact architecture summary, reproduction instructions, honest trade-offs — including `B=1` latency overhead and WikiText-2 spurious-write count with `0` overrides — and citation to frozen-core protocol).
   - `REPORT.md` (full technical report adapted cleanly from `ASTRA34_GPU_REPORT.md` with ALL internal IDs/host paths/em dashes stripped, preserving every exact number, table, `G4` root-cause isolation table, both `4096/8192` and `2048/4096` grids, `G1`/`G3`/`G4`/`G5`/`G6` evidence, and honest limitations).
   - `DEVELOPMENT.md` (cleaned dev-selection rule doc).
   - Clean, self-contained Python source scripts (`*.py`) + compact CSV/JSON/SVG evidence files (`<= 1.5 MB` each; strictly **`WEIGHTS=0`**; confirm total PR payload is compact and clean, e.g. `< 5 MB`, zero `.pt`/`.bin`/`.log`/`.hex` dumps!).
   - Verify that the staged verifier + mutation scripts run cleanly INSIDE the staged directory on CPU with `3x R4` byte-identical stdout, `0` stderr, and `100%` mutation kill rate (`0` survivors)! (If any script references an excluded large `.hex`/weight file, ensure the staged verifier cleanly verifies the committed self-contained artifacts OR document clearly which checks are offline-artifact checks vs GPU-replay checks — NEVER ship a broken verifier!)
   - Generate fresh `SHA256SUMS` covering every file in `studies/complexspinor-multiscale-eq-router/` except `SHA256SUMS` itself.

### Step 3: Mandatory `apros 0/0` & Leak Gate
1. Run `verify_apros_gate.py --dupes --strict` (locate via `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/` or `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/`) on `README.md`, `REPORT.md`, `DEVELOPMENT.md`, AND your staged `PR_BODY.md` — require **`0` failures / `0` warnings (`0/0` PASS)** on EVERY file!
2. Run a strict regex leak check across the entire staged directory + `PR_BODY.md` for:
   - `/home/`, `shahid`, `ASTRA-`, `astra3`, `LPI-`, `SOP-`, `CS-`, `EXP-`, `KG-`, `codex`, `claude`, `opus`, `gemini`, `neon`, `mistral`, `vibe`, `openai`, em dash (`—`), `@` mentions.
   - Require **ZERO hits**!
3. Check `git status` and largest file in the staged commit (`WEIGHTS=0`, zero binary checkpoints).

### Step 4: Push Branch, Open PR, Fresh-Clone Verify & Clean Up
1. Push `feat/complexspinor-multiscale-eq-router` to `origin` and open a clean PR on `Moissanite-Labs/kernels` via `gh pr create`.
2. Re-fetch the LIVE PR body via `gh pr view <num> --repo Moissanite-Labs/kernels --json body --jq .body` and run `verify_apros_gate.py --dupes --strict` on the LIVE fetched body (`0/0` PASS) + leak check (`0` hits).
3. Perform a **fresh clone** of the pushed branch into `$HOME/.cache/pr_stage/kernels_nl5_fresh_verify/` and verify:
   - `sha256sum -c SHA256SUMS` (`100%` OK)
   - `3x R4` byte-identical stdout + `0` stderr on staged verification & mutation scripts (`0` survivors)
   - `0` leaks, `WEIGHTS=0`.
4. Delete BOTH `$HOME/.cache/pr_stage/kernels_nl5_eq_router/` AND `$HOME/.cache/pr_stage/kernels_nl5_fresh_verify/` cleanly!
5. Write concise receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/KERNELS_NL5_SHIP_RECEIPT.md` with:
   - Live PR URL, commit SHA, branch name, file count, total size (`WEIGHTS=0`)
   - Exact independent CPU audit & CSV cross-check verdict
   - Fresh-clone `SHA256SUMS`, `3x R4` SHA-256 digests, and mutation kill count
   - `apros 0/0` verdicts (staged docs + re-fetched live PR body) and `0` leaks confirmation
   - Cleanup confirmation (all staging dirs deleted).

## Guardrails
- CPU-only (`CUDA_VISIBLE_DEVICES=""`). Do NOT touch GPU or Lean locks.
- Do NOT modify any file inside `astra34_gpu_multiscale_eq_nl5/`.
