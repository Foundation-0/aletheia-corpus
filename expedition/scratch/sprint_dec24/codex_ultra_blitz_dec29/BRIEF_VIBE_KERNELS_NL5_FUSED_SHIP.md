# Task: Verify, Gate, and Ship Fused Single-Kernel CUDA NL5 (`nl5.cu`) Study to `Moissanite-Labs/kernels`

You are a CPU-only verification, prose-gating, and PR-shipping worker. Do NOT run any GPU workloads (`CUDA_VISIBLE_DEVICES=""` at all times).

## Source Study Directory
- Source: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra36_gpu_fused_nl5_32k/`
- Target GitHub repository: `Moissanite-Labs/kernels`
- Target branch: `feat/complexspinor-fused-nl5-cuda-kernel`
- Target study folder in repo: `studies/complexspinor-fused-nl5-cuda-kernel/`
- Related prior PR (reference naturally in README/PR body without `@`-mentions): `Moissanite-Labs/kernels#96` (unfused multi-scale equilibrium router study).
- Receipt to write on completion: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/KERNELS_NL5_FUSED_SHIP_RECEIPT.md`

## Mandatory Skills & Rules
1. **READ `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST** before drafting or editing any public markdown or PR body. Follow its register, voice, British/concise cadence, and clean-writing rules strictly.
2. **WEIGHTS=0**: NEVER stage or commit any model weights, binaries, shared libraries, logs, or raw dumps (`.pt`, `.pth`, `.bin`, `.safetensors`, `.ckpt`, `.npz`, `.npy`, `.so`, `.o`, `.a`, `.log`, `build/`, `raw/`). Every single staged file must be `<= 2 MB`. Total staged study size should be compact and clean (prefer excluding `DEVICE_OPS.csv` if `> 1 MB` or keeping only compact CSVs/JSONs/SVGs/source code — verify the exact file list!).
3. **ZERO LEAKS (strict fail-closed)**: Across ALL staged files (code, comments, markdown, CSVs, JSONs, SVGs, SHA256SUMS) AND the PR title/body, there must be ZERO occurrences of:
   - Host paths (`/home/`, `/Users/`, username)
   - Internal sprint/track/agent/model/vendor/CLI names (`ASTRA`, `OPUS`, `CLAUDE`, `CODEX`, `GEMINI`, `VIBE`, `MISTRAL`, `SWARM`, `EXP-Q`, `LPI-`, `SOP-`, `CS-`, `AUDIT-`, `kaizen`, `aletheia`, `sprint_dec24`, `codex_ultra_blitz`)
   - Em dashes (`—`) or en dashes (`–`) in prose/markdown/PR body (use hyphens `-`, commas, colons, or parentheses)
   - GitHub `@`-mentions (`@username`) anywhere in files or PR body
4. **Honest Scientific Accounting (Law 4)**:
   - Clearly distinguish the three arms reported in the source study:
     1. **Gate-qualified `NL5` (fused single-kernel `nl5.cu`)**: `6/6` original quality/parity gates PASS, `15/15` strict serving wins across ALL five batch sizes `B = 1, 8, 32, 64, 128` (`3,905.9 tok/s` at `B=1` / `+7.27 us` vs bare `C` / `2.58x` unfused / `1.45x` Attention `A`; `317,083.1 tok/s` at `B=128` / `53.36x` `A` / `39.83 MiB` vs `4,132 MiB` / `5,131.63 tok/J` vs `74.54`), `0` decision parity diffs (`0/22,368` greedy/copy/action, `0/699` spans, `0/7,680` probes, `0/315` cross-batch, `0/2,654,964` streaming positions), `16K` `94.88%` (`1,093/1,152`) and `32K` `91.84%` (`1,058/1,152`) vs `0%` for `A` and bare `C`.
     2. **Exploratory `NL5-cal`**: WikiText-2 train-split negative-sentence + title-case name-diversification calibration cut WikiText-2 test spurious writes from `664` to `1` (queries `61` to `0`, off-gold writes `12,654` to `38`), eliminated all `106/106` `32K` FIFO evictions, lifted `16K` to `96.79%` (`1,115/1,152`) and `32K` to `95.83%` (`1,104/1,152`, 4-hop `186/192 = 96.88%`), and passed `10/10` on `2K/4K` (`97.54%`), while explicitly missing the `692/768` per-cell floor on `8K passive` (`690/768`, `9/10` on `4K/8K`, pooled `97.38%`) and bundling two recipe changes. Report this honestly as exploratory — NOT gate-qualified.
     3. **Pre-cast BF16 diagnostic (`PRECAST.csv`)**: Caching BF16 copies of frozen affine weights (`4.34 MB`) dropped `B=1` GPU step time from `246.2 us` to `183.8 us` and `B=128` from `384.6 us` to `312.1 us` with byte-identical outputs (`6/6`), reported strictly as a diagnostic not used in the `15/15` serving table.
   - Note explicitly that the staged CPU verifier checks sealed manifests, CSV/JSON arithmetic consistency, parity counts, power/energy derivations, split SHA-256 provenance, and source static checks; full GPU re-execution requires an NVIDIA GPU (`sm_89`/Ampere+ CUDA toolchain) as documented in `REPRODUCE.md`.

## Step-by-Step Procedure

### Step 1: Independent Source-Tree Audit (CPU-Only)
In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra36_gpu_fused_nl5_32k/`:
1. Verify `sha256sum -c SHA256SUMS` passes completely.
2. Run 3x R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH `verify_astra36_gpu.py` and `mutate_astra36_gpu.py` (with `CUDA_VISIBLE_DEVICES=""`), confirming byte-identical stdout digests and `0` stderr bytes matching `ASTRA36_GPU_REPORT.md` (`44c8beed...` and `6b013541...`).
3. Audit `nl5.cu`, `fused.py`, `decode.py`, `online.py`, `router.py`, `memory.py`, `inference.py`, `calibration.py` to confirm zero hardcoded entity lists, relation dictionaries, templates, regexes, or gold offsets, and exact `19,689`-parameter FP32 router structure (`0 B` core bloat).
4. Cross-check every reported headline number in `ASTRA36_GPU_REPORT.md` directly against `SERVING.csv`, `ARCHIVE.csv`, `LONG.csv`, `LONG_SEEDS.csv`, `LONG_TIMING.csv`, `CALIBRATION.csv`, `PARITY.csv`, `PRECAST.csv`, `PROFILE.csv`, `TRAIN.csv`, `TRAIN_CHECK.csv`, `WORKERS.csv`, `DECISIONS.json`, `R4.json`, and `MUTATIONS.json`. Record exact verified figures.

### Step 2: Stage Clean PR Tree in `$HOME/.cache/pr_stage/kernels_nl5_fused/`
NEVER use `/tmp`! Use `$HOME/.cache/pr_stage/kernels_nl5_fused/`.
1. `rm -rf "$HOME/.cache/pr_stage/kernels_nl5_fused"` and clone `https://github.com/Moissanite-Labs/kernels.git` (or `gh repo clone Moissanite-Labs/kernels "$HOME/.cache/pr_stage/kernels_nl5_fused"`).
2. Inspect `studies/complexspinor-multiscale-eq-router/` on `main` (if merged) or `origin/feat/complexspinor-multiscale-eq-router` to match repo conventions cleanly.
3. Create branch `feat/complexspinor-fused-nl5-cuda-kernel` off `main`.
4. Stage files into `studies/complexspinor-fused-nl5-cuda-kernel/`:
   - All CUDA/Python/shell study source files needed to reproduce the kernel, serving, calibration, long-horizon streaming, and pre-cast diagnostic (sanitizing any internal identifiers like `astra36`/`ASTRA36` or `[REDACTED_SECRET:unix_home_path]` paths cleanly without breaking any Python imports or `nl5.cu`!).
   - All compact result artifacts: `SERVING.csv`, `SERVING_NL5.svg`, `ARCHIVE.csv`, `ATEN.csv`, `CALIBRATION.csv`, `CAUSAL.csv`, `DECISIONS.json`, `LONG.csv`, `LONG_SEEDS.csv`, `LONG_TIMING.csv`, `PARITY.csv`, `POOLED.csv`, `PRECAST.csv`, `PREREGISTRATION.json`, `PREREGISTRATION.sha256`, `PROBES.csv`, `PROFILE.csv`, `R4.json`, `SPLITS.csv`, `STREAMING.csv`, `TRAIN.csv`, `TRAIN_CHECK.csv`, `WORKERS.csv`. (Check if `SERVING_NL5.svg` or any JSON/CSV contains any internal IDs, host paths, or `astra36` strings — sanitize cleanly if found, and verify `MUTATIONS.json` size; if `MUTATIONS.json` or `DEVICE_OPS.csv` is `> 1 MB` or has internal IDs/host paths, either omit or include only if `< 1.5 MB` and 100% leak-free; `WEIGHTS=0`, ZERO files `> 2 MB`.)
   - Write self-contained, pure-stdlib, zero-bare-`assert` CPU verifiers tailored to the staged directory ONLY:
     - `verify_fused_nl5_cuda_kernel.py` (verifies CSV/JSON numerical integrity, serving win counts `15/15`, speedup/VRAM/energy ratios, `0` parity diffs, `2K/4K/8K/16K/32K` accuracy sums, split SHA-256 distinctness, `nl5.cu` & Python static checks for zero hardcoded lexicons/gold offsets, `19,689` param formula, and `SHA256SUMS` consistency).
     - `mutate_fused_nl5_cuda_kernel.py` (runs comprehensive deterministic fault injections across CSVs, JSONs, parity counts, serving numbers, split hashes, and `nl5.cu`/Python source invariants in a temporary directory — NOT mutating working files — confirming `100%` kill rate, `0` survivors).
   - Write public prose files following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`:
     - `README.md`
     - `REPORT.md`
     - `CALIBRATION.md`
     - `REPRODUCE.md`
   - Generate `SHA256SUMS` (sorted `LC_ALL=C`, relative paths inside `studies/complexspinor-fused-nl5-cuda-kernel/`, covering all staged files except `SHA256SUMS` itself).

### Step 3: Mandatory Verification & `apros 0/0` Gate (Pre-Push)
1. Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on EVERY staged `.md` file (`README.md`, `REPORT.md`, `CALIBRATION.md`, `REPRODUCE.md`) AND on a staged `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/kernels_nl5_fused_pr_body.md` file. Fix every single finding until **0/0** on all files.
2. Run 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on BOTH `verify_fused_nl5_cuda_kernel.py` and `mutate_fused_nl5_cuda_kernel.py`, confirming byte-identical stdout digests, `0` stderr bytes, `0` bare `assert`s (AST check), and `100%` mutation kill rate.
3. Verify `sha256sum -c SHA256SUMS` passes `100%`.
4. Run strict zero-leak regex scan (`rg -inE '/home/|/Users/|shahid|ASTRA|OPUS|CLAUDE|CODEX|GEMINI|VIBE|MISTRAL|SWARM|EXP-Q|LPI-|SOP-|CS-|AUDIT-|kaizen|aletheia|sprint_dec|codex_ultra|—|–'`) across the ENTIRE `studies/complexspinor-fused-nl5-cuda-kernel/` directory — confirm `0` hits! Also check `@[a-zA-Z0-9_-]+` (excluding `@torch` / Python decorators in `.py` files, `0` hits in `.md` files and PR body!).
5. Confirm `WEIGHTS=0`, zero forbidden extensions (`.pt`, `.pth`, `.bin`, `.safetensors`, `.ckpt`, `.npz`, `.npy`, `.so`, `.o`, `.log`), and zero files `> 2 MB`.
6. Check `git status` — ONLY `studies/complexspinor-fused-nl5-cuda-kernel/` modified/added.

### Step 4: Push Branch, Open PR, Re-Fetch Live PR Body & Fresh-Clone Verify
1. Commit with a clean, leak-free commit message (no internal IDs, no model names, no em dashes), push `origin feat/complexspinor-fused-nl5-cuda-kernel`.
2. Open PR on `Moissanite-Labs/kernels` with `gh pr create --base main --head feat/complexspinor-fused-nl5-cuda-kernel --title "..." --body-file "$HOME/.cache/pr_stage/kernels_nl5_fused_pr_body.md"`.
   - The PR body MUST end with the exact line:
     `Posted via an automated research workflow on behalf of ahrazzle.`
3. Re-fetch the LIVE PR body via `gh pr view <num> --repo Moissanite-Labs/kernels --json body --jq .body > "$HOME/.cache/pr_stage/live_pr_body.md"` and run `verify_apros_gate.py --dupes --strict` + leak scan on `live_pr_body.md` -> confirm `0/0`!
4. Fresh-clone verify into `$HOME/.cache/pr_stage/kernels_nl5_fused_verify/` (`git clone --branch feat/complexspinor-fused-nl5-cuda-kernel ...`):
   - `sha256sum -c SHA256SUMS` -> 100% OK
   - `3x R4` on `verify_fused_nl5_cuda_kernel.py` and `mutate_fused_nl5_cuda_kernel.py` -> exact matching SHA-256 digests, `0` stderr
   - Zero-leak scan + zero forbidden extensions + `WEIGHTS=0` -> PASS
5. Clean up ALL temporary staging folders (`rm -rf "$HOME/.cache/pr_stage/kernels_nl5_fused" "$HOME/.cache/pr_stage/kernels_nl5_fused_verify" "$HOME/.cache/pr_stage/kernels_nl5_fused_pr_body.md" "$HOME/.cache/pr_stage/live_pr_body.md"`).

### Step 5: Write Compact Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/KERNELS_NL5_FUSED_SHIP_RECEIPT.md` recording:
- Live PR URL, branch, commit SHA, directory, file count, total size, `WEIGHTS=0`
- Source-tree 3x R4 digests & verification summary
- Staged verifier 3x R4 digests & mutation kill count
- Fresh-clone verification results
- `apros 0/0` gate results on every staged `.md`, staged PR body, and re-fetched live PR body
- Confirmation that all staging directories were removed cleanly.
