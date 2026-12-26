Package two independently verified zero-import, zero-axiom Lean 4 formalization studies into two separate clean branches of `Foundation-0/math0` using NVMe worktrees under `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/` (NEVER `/tmp`). Do NOT run `git push` or `gh pr create` — only create the clean local commits, PR body files, and verification receipt.

First inspect `[REDACTED_SECRET:unix_home_path]/Projects/math0`:
- Fetch `origin` (`git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 fetch origin main`) and inspect `.github/workflows/matmul-rank-sparsity-ci.yml` on `origin/feat/matmul-rank-sparsity-zero-import` (or `origin/feat/delsarte-kissing-lp-zero-import`) so your CI workflows match the exact passing CI conventions (Lean 4.36.0 + 3-mode R4 Python checks).
- Strictly follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for ALL markdown prose (READMEs and PR bodies):
  - ZERO em dashes (`U+2014`) and ZERO en dashes (`U+2013`) in ANY file (`.md`, `.lean`, `.py`, `.yml`).
  - ZERO internal tracking IDs (`LPI-*`, `SOP-*`, `Track S*`, `CS-*`, `EXP-Q*`, `KG-*`, `AUDIT-*`), ZERO model/vendor/CLI names, ZERO host paths (`[REDACTED_SECRET:unix_home_path]`).
  - Honest scope accounting: BOTH problems (Frankl's union-closed sets conjecture and Conway's 99-graph problem) remain OPEN as of Dec 2026. Never claim they are solved. State precisely what is proved formally (`0` imports, `0` sorry, `0` axioms — literally `[]`!) and what the exact integer/rational Python verification scripts check.

### Study 1: `feat/frankl-union-closed-zero-axiom`
- Source files:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/frankl/FranklUnionClosed.lean`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/frankl/probe_frankl_open.py`
  - Reference for context & prior art: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/frankl/REPORT_LPI274C_FRANKL.md` and `PRIOR_ART_FRANKL_274C.md`.
- Worktree: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_frankl_wt` from `origin/main` on new branch `feat/frankl-union-closed-zero-axiom`.
- Target directory: `studies/frankl-union-closed-zero-axiom/`
  - `FranklUnionClosed.lean` (scrub any em/en dashes or internal IDs in comments only if present; do NOT weaken any theorem or `#guard_msgs`!)
  - `probe_frankl_open.py` (ensure clean standalone execution with relative paths, zero host paths, zero bare `assert`s, zero floats, zero em/en dashes, deterministic stdout across `-I -B`, `-I -O -B`, `-I -B -W error`).
  - `README.md` (concise, grounded `apros` prose explaining the exact theorems proved — all-`n` `weighted_averaging`, `poonen_sufficiency` over `[m]+[k]`, exact small-`n` minimizers & FC thresholds, exact verification commands, and honest open-problem scope citing prior art without claiming to settle Frankl).
  - `.github/workflows/frankl-union-closed-ci.yml` (triggers on push/PR touching `studies/frankl-union-closed-zero-axiom/**` and the workflow itself; runs Lean `v4.36.0` on `FranklUnionClosed.lean` + 3-mode R4 Python parity on `probe_frankl_open.py`).
- Verify:
  - Lean `v4.36.0` (via `elan run v4.36.0 lean` or exact installed toolchain matching `math0#302` CI) AND default Lean `lean` BOTH exit `0`, zero warnings, zero `sorry`, zero custom `axiom`, `#guard_msgs` confirms all theorems depend on `[]` (no axioms).
  - 3-mode Python R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) identical SHA-256 stdout.
  - Write `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_frankl_pr_body.md` and run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on BOTH `studies/frankl-union-closed-zero-axiom/README.md` and `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_frankl_pr_body.md` -> MUST be `0 FAIL / 0 WARN`.
  - Clean any `__pycache__` / stray files and commit cleanly with:
    `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`.

### Study 2: `feat/conway99-obstructions-zero-axiom`
- Source files:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/conway99/Conway99Obstructions.lean`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/conway99/probe_conway99_obstructions.py`
  - Reference for context: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/conway99/REPORT_LPI274B_CONWAY99.md`.
- Worktree: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_conway99_wt` from `origin/main` on new branch `feat/conway99-obstructions-zero-axiom`.
- Target directory: `studies/conway99-obstructions-zero-axiom/`
  - `Conway99Obstructions.lean` (scrub any em/en dashes or internal IDs in comments only if present; do NOT weaken any theorem or `#guard_msgs`!)
  - `probe_conway99_obstructions.py` (clean standalone execution, zero host paths, zero bare `assert`s, zero floats, zero em/en dashes, deterministic stdout across `-I -B`, `-I -O -B`, `-I -B -W error`; verify runtime is CI-friendly, e.g. `<60s`!).
  - `README.md` (concise `apros` prose explaining exact zero-axiom theorems proved, subconstituent/spectral obstructions, exact Python verification, and honest open-problem scope).
  - `.github/workflows/conway99-obstructions-ci.yml` (runs Lean `v4.36.0` on `Conway99Obstructions.lean` + 3-mode R4 Python parity on `probe_conway99_obstructions.py`).
- Verify Lean `v4.36.0` + default Lean BOTH `rc=0`, 3-mode Python R4 parity identical SHA-256, `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_conway99_pr_body.md` + `README.md` both pass `verify_apros_gate.py --dupes` `0 FAIL / 0 WARN`, zero `__pycache__`, clean commit with Ahraz Arifuddin author/committer.

### Output Receipt
Write a compact `<=25`-line summary to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/MATH0_FRANKL_CONWAY_RECEIPT.md` listing BOTH branch names, commit SHAs, worktree paths, Lean 4.36.0 & default Lean exit codes & axiom counts, 3-mode R4 SHA-256 & runtimes, and `apros` gate counts.
