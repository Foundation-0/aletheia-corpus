# Mission: Complete Lean Replay & Ship 651 Pure-`Init` Lean `v4.37.1` Theorems (Z21/F20/F21/O24/O28 Rank Bound + All-Rank Coxeter Prime Cutoff + E6/E7/E8) to `Foundation-0/math0`

Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door29_lean_door25_door21/`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST before writing any README, commit message, or PR description!

## Hard Rules (Non-Negotiable)
1. **External Writing Gate (`apros` / SOP-24):** EVERY README, PR title, and PR body MUST pass:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` with `0` errors and `0` warnings.
   - ZERO em dashes (`—`), ZERO stock AI phrasing, Raz's voice, British spelling where natural.
   - ZERO internal IDs (`Door 21`, `Door 25`, `Door 29`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `CLOUD-*`), ZERO `/home/<user>` paths, ZERO secrets, ZERO model/vendor/CLI/agent names in committed files, diffs, or PR body.
2. **NO GPU usage (`CUDA_VISIBLE_DEVICES=""`).**
3. **Host Guard for Lean (`K-06`):** Wrap EVERY `lake build` and `leanchecker --fresh` call with:
   `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 8 --timeout-seconds 1200 -- <cmd>`
4. **DO NOT use `/tmp` for git staging** (`/tmp` tmpfs quota can saturate). Stage inside `$HOME/.cache/pr_stage/math0-door29-lean/` and delete it cleanly once pushed!

## Execution Steps
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door29_lean_door25_door21/lean_project/` and `receipts/` (`build.exit`, `build.log`, `clean-build.log`, `axioms.exit`, `axioms.log`, `replay/`).
2. Clone `Foundation-0/math0` into `$HOME/.cache/pr_stage/math0-door29-lean` (shallow or standard) and inspect existing pure-`Init` Lean study conventions (e.g. `studies/` or recent PR `#453` `ShtukaExtVisibility`) so the module name, `lakefile.toml`/`lakefile.lean`, `lean-toolchain` (`v4.37.1`), and directory placement match `Foundation-0/math0` cleanly!
3. Rename the Lean library namespace from `Door29` to a clean domain-native mathematical name (e.g. `TensorRankCoxeter` or `BilinearRankAndCoxeter`), verify zero internal IDs (`Door29`, `Door25`, `Door21`, `LPI-`, `SOP-`, `/home/`) exist in any `.lean`, `lakefile.*`, or `README.md` file!
4. Run `lake build` AND full `leanchecker --fresh` across ALL modules in the staged study directory (wrapped in `host_resource_guard.py --exec --pool lean --min-mem-gib 8`) + verify exact theorem count (`651`), zero `sorry`, zero `axiom`, zero custom axioms, warning-free build, and zero `unsafe`/`implemented_by`!
5. Write a clean `apros 0/0` `README.md` + `SHA256SUMS`, gate `README.md` and PR body with `verify_apros_gate.py --dupes --strict` (`0/0`), commit, push branch `feat/lean-bilinear-rank-and-coxeter-cutoff`, open PR on `Foundation-0/math0`, and delete `$HOME/.cache/pr_stage/math0-door29-lean/`.

## Deliverable Receipt
Write receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door29_lean_door25_door21/MATH0_DOOR29_LEAN_PR_RECEIPT.md`
Include: PR URL, branch, commit SHA, exact theorem count, `lake build` exit code & warning count (`0`), `leanchecker --fresh` exit code across all modules, axiom audit summary, hygiene grep (`0` hits), `apros 0/0` confirmation, and cleanup confirmation.
