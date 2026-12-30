# Mission: Ship 43 Exact Fast Matrix Multiplication World-Record Certificates Over Q (32 Formats, Including <9,13,16> in 1,143 Products) to `Foundation-0/math0`

Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door35_fmm_records_q/`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST before writing any README, commit message, or PR description!

## Hard Rules (Non-Negotiable)
1. **External Writing Gate (`apros` / SOP-24):** EVERY README, PR title, and PR body MUST pass:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` with `0` errors and `0` warnings.
   - ZERO em dashes (`—`), ZERO stock AI phrasing, Raz's voice, British spelling where natural.
   - ZERO internal tracking IDs (`Door 35`, `Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `CLOUD-*`), ZERO `/home/<user>` paths, ZERO secrets, ZERO model/vendor/CLI/agent names in committed files, diffs, or PR body.
2. **NO GPU usage and NO Lean builds** (`CUDA_VISIBLE_DEVICES=""`).
3. **DO NOT use `/tmp` for git staging** (`/tmp` tmpfs quota can saturate). Stage in `$HOME/.cache/pr_stage/math0-fmm-q/` and remove cleanly after push!

## Execution Steps
1. Inspect `DOOR35_FMM_RECORDS_Q_REPORT.md`, `results/bounds.csv`, `schemes/`, `circuits/`, `literature/`, `verify_door35_fmm.py`, `construct.py`, `run_r4.sh`, and check total size of `schemes/` + `circuits/` + `results/` + `literature/` (DO NOT commit `door35_fmm_records_q.tar.gz`, `astra_ultra_door35.log`, or `__pycache__/`).
2. Clone `Foundation-0/math0` into `$HOME/.cache/pr_stage/math0-fmm-q` and create branch `feat/exact-fmm-records-q` from `origin/main`.
3. Stage `studies/exact-fmm-records-q/` containing:
   - Clean `README.md` (`apros 0/0`) highlighting `<9, 13, 16>` in `1,143` rational products (`{0, ±1, ±1/2}`, `8,059` shared additions — beating `1,167` by `-24` products) and `1,164` integer products (`{0, ±1}`, `6,305` shared additions), plus the full table of all **43 verified certificates across 32 matrix formats** (including the 6 CRT-assisted schemes), audited live against `fmm.univ-lille.fr` + recursive composition bounds, with exact exhaustive tensor entry count (`228,417,504`) and corruption test count (`660/660`).
   - Clean renamed verifier (`verify_fmm.py`, zero bare `assert`s, zero internal IDs/host paths), `construct.py`, `results/bounds.csv`, `schemes/*.json.gz` (all 43 verified certificates), `circuits/` (shared-addition DAGs), `literature/` (pinned prior-art receipts), and `SHA256SUMS`.
4. Run full R4 3/3 verification INSIDE `$HOME/.cache/pr_stage/math0-fmm-q/studies/exact-fmm-records-q/` (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical PASS across all 43 certificates and corruption tests!
5. Run hygiene grep (`0` hits for `Door 35|door35|LPI-|SOP-|CS-|KG-|/home/`) and `verify_apros_gate.py --dupes --strict` (`0/0` clean) on `README.md` and PR body.
6. Commit, push, open PR on `Foundation-0/math0`, and delete `$HOME/.cache/pr_stage/math0-fmm-q/`.

## Deliverable Receipt
Write receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door35_fmm_records_q/MATH0_DOOR35_FMM_PR_RECEIPT.md`
Include PR URL, branch, commit SHA, file count & total size, R4 3/3 output, exact count of verified certificates (`43` across `32` formats), hygiene grep (`0` hits), `apros 0/0` confirmation, and cleanup confirmation.
