# Task: Ship Audited 512K Sparse-Prompt Epistemic Gate Study to `Moissanite-Labs/kernels`

## Scope & Objective
Package and publish the verified 512K bounded-memory compositional epistemic gate study from:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra52_gpu_sparse_prompt_epigate_512k/`

to public GitHub repository **`Moissanite-Labs/kernels`** under directory:
- `studies/sparse-prompt-epigate-512k/`

on a new branch `feat/sparse-prompt-epigate-512k`, and open a clean, `apros 0/0`-gated, zero-leak, fresh-clone-verified Pull Request.

Note: This study supersedes and embeds the archived Full-KV OOM bracket (`50,986` pass / `50,987` OOM) and historical linear baseline comparison from our prior 512K biaffine run (`OOM_ARCHIVE.csv`, `ARCHIVE_LINEAR.csv`), while reporting ALL pass AND fail gates with complete scientific honesty (Law 4).

---

## Step-by-Step Requirements

### 1. Inspect Source & Build Lean `WEIGHTS=0` Release Bundle
1. Inspect the source directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra52_gpu_sparse_prompt_epigate_512k/`:
   - Identify every file listed in `SHA256SUMS` and read by `verify_study52.py` and `mutate_study52.py`, plus their sizes (`du -sh`, largest files).
   - **NEVER copy** `*.log`, `BRIEF_*`, `.cache/`, `build/`, `__pycache__/`, `*.pyc`, or any weight/checkpoint binaries (`WEIGHTS=0`: zero `.pt`, `.pth`, `.safetensors`, `.bin`, `.ckpt`, `.gguf`).
   - Check total size of the release files. If any raw trace files in `raw/` are huge (`> 5 MiB` total for the study), check whether compressing large JSON traces or keeping only verifier-required compact artifacts is cleaner — **HOWEVER**, if you keep the exact verified bundle as-is and it fits comfortably (`<= 10-15 MiB` total after excluding `.log`/`.cache`/`build`), prefer preserving exact provenance while scrubbing internal identifiers cleanly! Wait: check `du -sh` of `raw/` vs the rest first. If `raw/` has >15 MiB of redundant verbose traces not strictly required, or if it's compact (`< 10 MiB` compressed), handle cleanly so the PR stays lightweight and git-friendly while keeping **100% of `verify_study52.py` + `mutate_study52.py` (`851/851` killed) + `3x R4` + `SHA256SUMS` passing**!
2. Stage a clean clone of `Moissanite-Labs/kernels` inside:
   - `$HOME/.cache/pr_stage/kernels_sparse_prompt_epigate_512k/` (NEVER `/tmp`!).
   - Inspect existing `studies/` layout (e.g. `studies/` from recent PRs like `#102` on `main`) so naming, `README.md` conventions, and formatting match cleanly.
   - Create branch `feat/sparse-prompt-epigate-512k` from `origin/main`.
   - Copy the release bundle into `studies/sparse-prompt-epigate-512k/`.

### 2. Zero-Leak Hygiene & Identifier Scrubbing (CRITICAL)
Before finalizing `SHA256SUMS`, scrub ALL internal workflow identifiers, host paths, and model/CLI harness names across EVERY file in `studies/sparse-prompt-epigate-512k/` (including code, CSV/JSON/SVG/markdown, and filenames):
- Rename `ASTRA52_GPU_REPORT.md` -> `STUDY_REPORT.md` (and update any verifier/report references so `verify_study52.py` and `mutate_study52.py` verify `STUDY_REPORT.md` cleanly and pass 100%!).
- Replace internal run IDs (`ASTRA-52`, `ASTRA52`, `ASTRA-48`, `ASTRA48`, `study52` is fine or rename references in prose to "current 512K sparse-prompt study" / "prior 512K linear baseline") so **ZERO** occurrences of `\b(ASTRA|ASTRA48|ASTRA52|OPUS|LPI-|SOP-|CS-|EXP-Q|Track S|claude|codex|anthropic|openai|gemini|neon|carbon|helium|vibe|mistral|hermes|opencode|deepseek|devin)\b` (case-insensitive) appear in ANY file! (Legitimate pretrained model identifiers `Qwen/Qwen2.5-1.5B-Instruct` and `Qwen/Qwen2.5-1.5B` MUST be preserved!)
- **ZERO `/home/<user>` host paths** anywhere in any file (replace any `$HOME/.venvs/aletheia-gpu/bin/python3` or `[REDACTED_SECRET:unix_home_path]/...` with generic relative/placeholder instructions like `python3 -I -B` or `<gpu-venv>/bin/python3`).
- **ZERO em dashes (`—`, U+2014), en dashes (`–`, U+2013), or `@`-mentions** in `README.md`, `STUDY_REPORT.md`, or the PR body!
- Re-run `verify_study52.py` (with any path/filename alignment needed for `STUDY_REPORT.md`), `mutate_study52.py`, `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`, `0` stderr bytes, byte-identical stdout per script), regenerate sorted `SHA256SUMS`, and verify `sha256sum -c SHA256SUMS` exits `0`!

### 3. Mandatory `apros` External Writing Gate (`0/0` — SOP-24)
1. First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` so every public-facing document (`studies/sparse-prompt-epigate-512k/README.md`, `STUDY_REPORT.md`, and the GitHub PR body) follows Raz's prose register (direct, dense, clear, British/plain spelling consistent with repo, honest about both passes and failures, zero hype, zero filler, zero em/en dashes, zero `@`-mentions, zero internal IDs).
2. Be brutally honest about ALL results in `README.md` and the PR body:
   - **Passed gates:** `G0` (`0` split/prompt leaks), `G2b` (`0` discrepancies across `511,904` unmemoized direct byte replay steps / `35` branches), **`G3` (`3,212.19 MiB` flat PyTorch peak through `524,288` tokens, `10.28x` beyond the `50,987`-token Full-KV OOM limit, at `5,612.08 tok/s`, `+4.19%` time and `+4.44%` board energy vs `LOCAL`, plus `64`-fact high-density check at `+4.15%` time / `+4.02%` energy with real NVML disclaimer)**, `G4` (`0` causality diffs across `1,985,280` prefix bits and `36,004,244` grid replay steps), plus CPU verification (`851/851` mutations killed, `3x R4` parity).
   - **Key structural discovery:** In the 4-way controlled same-input ablation on frozen `Qwen2.5-1.5B-Instruct` vs `Qwen2.5-1.5B`, sparse prompting (`PROMPT-EPIGATE`) solved the double-negative polarity XOR wall in ranking (`72/72` double-negative assertions vs `4/72` single-negative errors, `0.99769` two-frame AUROC, `+0.40688` OOD AUROC gain from instruction tuning, plus `53/72` `formerly` and `71/72` `longer` retractions), while `NONLINEAR-MLP` achieved the highest retraction F1 (`0.8340` Instruct, `0.8571` base with `0.56%` FPR).
   - **Failed gates (reported plainly):** `G1a` (validation threshold calibration chose `a = -2.5`, inflating prompt false assertions from `98/1,224` to `641/1,224` including `72/72` `"fantasy"`, and hybrid calibration chose `w = 2` on linear logits, drowning out prompt double-negative flips; locked hybrid AUROC `0.98352`, conditional FPR `6.27%`), `G1b` (`SPAN-PTR` clean extraction `89.67%` = `5,165/5,760` with `586` missing proposals vs `9` reversed, below `95%` target), `G2a` (`512K` retrieval `54/72` clean / `54/72` poisoned / `44/72` varied, worst live deletion `58.46%` with `formerly` at `4/78`, overwrite `73.13%`, `0` off-target collateral), and `G5` strict GPU teardown hygiene (one intermediate worker interrupted with status `143` during initial byte replay before the clean retry; final GPU idle at `2 MiB`).
3. Run:
   ```sh
   python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict <file>
   ```
   on `README.md`, `STUDY_REPORT.md` (prose), and the staged PR body file — **ALL MUST PASS `0` failures and `0` warnings (`0/0`)**!
4. End the GitHub PR body with the exact line:
   `Posted via an automated research workflow on behalf of ahrazzle.`

### 4. Push, Open PR & Fresh-Clone Verify
1. Commit on branch `feat/sparse-prompt-epigate-512k`, push to `Moissanite-Labs/kernels`, and open the PR via `gh pr create --repo Moissanite-Labs/kernels ...` (standalone command, verify live PR URL & HEAD commit SHA).
2. Re-fetch the LIVE PR body via `gh pr view <num> --repo Moissanite-Labs/kernels --json body -q .body` into a temp check file and re-run `verify_apros_gate.py --dupes --strict` (`0/0`) + leak scan (`0` hits) on the LIVE PR body!
3. Perform a **fresh shallow clone** of `Moissanite-Labs/kernels` at branch `feat/sparse-prompt-epigate-512k` into `$HOME/.cache/pr_stage/kernels_epigate_512k_fresh/`:
   - Verify `git status` clean, `WEIGHTS=0`, `0` leak hits across all files in `studies/sparse-prompt-epigate-512k/`,
   - Verify `sha256sum -c SHA256SUMS` exits `0`,
   - Run `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`) on `verify_study52.py` and `mutate_study52.py` (confirm `0` exit, `0` stderr, byte-identical stdout, `851/851` mutations killed)!
4. Clean up BOTH staging directories under `$HOME/.cache/pr_stage/` after fresh-clone verification passes.
5. Write a concise, complete ship receipt to:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/KERNELS_EPIGATE_512K_SHIP_RECEIPT.md`
   including live PR URL, branch, exact HEAD SHA, file count, repo payload size, `SHA256SUMS` count, `3x R4` & mutation counts, `apros 0/0` staged+live results, leak scan `0`, and staging cleanup confirmation!
