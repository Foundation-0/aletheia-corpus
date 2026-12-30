# Task: Package, Clean, Verify, and Ship Guided Capacity Expansion `Trap 5` & `W_mem` Scaling Falsification Study to `Moissanite-Labs/kernels`

You are a meticulous ML systems release engineer shipping a preregistered, honest negative/mixed RTX 3080 empirical study to `Moissanite-Labs/kernels` (matching the scientific rigour and structure of `Moissanite-Labs/kernels#87`). Do NOT run GPU training or Lean here (CPU-only verification of archived receipts & static checks). Stage ONLY inside `$HOME/.cache/pr_stage/kernels_trap5_study` (NEVER `/tmp`). Delete the staging directory after the PR is opened.

## 1. Source Artifacts
Source directory (read-only reference):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door56_trap5_cure_rtx3080`

Core verified findings (preserve faithfully — ZERO spin, ZERO softening of negative results):
- **57 real RTX 3080 GPU runs** (`895.2 MiB` peak VRAM, `2 MiB` post-exit, exact SHA-256 preregistered kill gates before execution):
  - **Zero-shock isometric expansion & one-way active channel wake-up (`PASS`):** `3.44e-7` zero-shock loss delta and `742.7x` immediate step-1 wake-up gradient factor.
  - **Differential-LR Birth Schedule (`FALSIFIED`):** Raising newborn learning-rate exposure `4.13x` closed only `1.70%` of the validation-loss gap against from-scratch baselines, falsifying the hypothesis that late-cosine LR starvation alone explains the short-race validation gap.
  - **Non-Abelian Percolation Threshold (`FALSIFIED` as LR-schedule effect):** Both `+4` head schedules hit `100%` accuracy at `L=32`, while `+2` heads stalled at `2.531%`, confirming mass/symmetry threshold rather than LR schedule.
  - **Linear `W_mem` Weight-Decay Scaling `wd_q ∝ D` (`FALSIFIED`):** Linearly scaling salience weight decay hurt unseen paraphrase recall by `-11.46 pp` at `D=1024` compared to fixed decay (`91.93%`), explained by effective degrees of freedom $\mathrm{df} = \sum s_i(K)/(s_i(K)+\lambda)$ over-shrinking signal when Gram eigenvalues do not scale linearly with width $D$.

## 2. Clean Staging & Naming (ZERO Internal IDs / Host Paths / Logs / Weights)
1. Clone `Moissanite-Labs/kernels` cleanly to `$HOME/.cache/pr_stage/kernels_trap5_study`. Create branch `feat/guided-expansion-trap5-falsification-study`.
2. Inspect top-level layout and recent PRs (`gh pr list --repo Moissanite-Labs/kernels --limit 6`, especially `#87`) to match directory conventions (e.g. `benchmarks/guided_expansion_trap5_study/` or `experiments/guided_expansion_trap5_study/`).
3. Copy clean code, preregistration, mathematical notes, `results/`, `R4.txt`, and reports (`DOOR56_TRAP5_CURE_REPORT.md` -> `README.md`). EXCLUDE `astra_ultra_door56.log`, `.deps/`, any `.pt`/`.safetensors`/`.bin` weight binaries (`WEIGHTS=0`), any `.pyc`/`__pycache__`, and `STAGING.md`.
4. Scrub EVERY occurrence of:
   - Internal IDs (`Door 56`, `door56`, `Door56`, `KG-1..KG-5` -> replace with plain descriptive names like `Gate 1 (Zero-Shock)`, `Gate 2 (Differential-LR Cure)`, etc., `LPI-*`, `SOP-*`, `CS-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`)
   - Local host paths (`[REDACTED_SECRET:unix_home_path]`, `shahid`, `expedition/scratch`)
   - Model, vendor, CLI, or agent names (`codex`, `astra`, `vibe`, `mistral`, `gemini`, `claude`, `opus`)
   - Em dashes and `@`-mentions.

## 3. Mandatory Verification (Static/CPU R4 + Apros Prose Gate)
1. Run syntax & offline verification checks (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` on `build_results.py` / offline result verifier / `py_compile` across all `.py` files, ensuring 0 bare `assert`s in verification checks and zero GPU invocation: `CUDA_VISIBLE_DEVICES=""`). Refresh `SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% pass).
2. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and run `verify_apros_gate.py --dupes --strict` on `README.md` and PR description until `0/0` findings.
3. Verify zero secrets, zero model weights, zero host paths, zero internal IDs (`rg -n "/home/|shahid|Door 56|door56|LPI-|SOP-|KG-[0-9]|codex|astra|vibe|mistral|gemini|claude" .` -> 0 hits).

## 4. Push, Open PR, Cleanup, and Receipt
1. Commit cleanly, push branch, and open PR on `Moissanite-Labs/kernels` via `gh pr create`.
2. Delete `$HOME/.cache/pr_stage/kernels_trap5_study` (`rm -rf`).
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door56_trap5_cure_rtx3080/KERNELS_DOOR56_PR_RECEIPT.md` with live PR URL, commit SHA, staged directory path, R4/py_compile status, `sha256sum -c` result, `verify_apros_gate.py --dupes --strict` result, grep count (`0`), and cleanup confirmation.
