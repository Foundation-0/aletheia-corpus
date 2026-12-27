# Fix Pre-Ship Blockers & Ship 34-Point Line-All-Even Record to `Foundation-0/math0`

You are a careful PR-shipping engineer. Your sole task is to apply ALL pre-ship remediations from the independent audit and open ONE clean, CI-passing PR to `Foundation-0/math0`.

## Mandatory First Read (`SOP-24` External Writing Gate)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE editing any markdown or writing the PR body. Every user-facing markdown file AND the PR body MUST pass:
`python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict`
with **0 failures**, zero em-dashes (U+2014), zero `/home/` paths, and zero internal IDs (`LPI-*`, `Track S*`, `SOP-*`, `CS-*`, `EXP-*`, `KG-*`).

## Source Material
- Deliverable to copy & remediate (DO NOT mutate this source directory; make all edits in your fresh `/tmp/ship_math0_line_even_34` clone!):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v4_open_conjectures/deliverable/`
- Audit verdict listing exact pre-ship blockers:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v4_open_conjectures/audit/AUDIT_LINE_EVEN_34_VERDICT.md`

## Step-by-Step Procedure
1. **Fresh Clone & Branch:**
   - Clone `Foundation-0/math0` cleanly into `/tmp/ship_math0_line_even_34` (`gh repo clone Foundation-0/math0 /tmp/ship_math0_line_even_34 -- --depth=20`).
   - Check existing `studies/` layout (`ls studies/ | head -n 20`) and `.github/workflows/`.
   - Create branch `study/line-all-even-r3-34` off `main`, target directory `studies/line-all-even-r3-34/`.
2. **Copy Deliverable Cleanly & Fix ALL Pre-Ship Blockers:**
   - Copy all files from `deliverable/` into `studies/line-all-even-r3-34/` (NO `.lake/`, NO `.olean`, NO `__pycache__/`).
   - **Blocker 1 — ZERO Bare `assert`s (`R4` `-I -O -B` parity):**
     - Read lines 41–114 of `AUDIT_LINE_EVEN_34_VERDICT.md` and scan EVERY `.py` file in `studies/line-all-even-r3-34/` (including `verify_conjecture_result.py`, `check_minors.py`, `check_structure.py`, `direction_table.py`, `layers.py`, `run_all.py`, and `exploration/*.py`) using Python's `ast` module for `ast.Assert`!
     - Replace EVERY bare `assert cond[, msg]` with an explicit helper `def require(cond: bool, msg: str) -> None:` raising `RuntimeError(msg)` (and remove any `if not __debug__: raise ...` guard so `-I -O -B` executes EVERY check identically!).
     - Verify via AST scan that **0 `ast.Assert` nodes** remain across ALL `.py` files in `studies/line-all-even-r3-34/`!
   - **Blocker 2 — `apros` A4 Violation & Hygiene:**
     - Fix the `apros` A4 failure at `PROOF_AND_THEOREM.md:43` (and check every `.md` file in `studies/line-all-even-r3-34/` with `verify_apros_gate.py <file> --dupes --strict` until ALL pass with **0 failures**!).
     - Grep the entire `studies/line-all-even-r3-34/` tree for `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `KG-`, and em-dashes (`\u2014`) -> MUST be **0 matches**!
   - **DO NOT touch `LineEven34.lean`** (keep its verified Lean source exact and untouched so its kernel replay matches `LEAN_AUDIT.txt`!).
3. **Full 3-Mode R4 Re-Verification & Checksum Re-Seal:**
   - Run `run_all.py`, `verify_conjecture_result.py`, `check_minors.py`, `check_structure.py`, `direction_table.py`, and `layers.py` under ALL THREE interpreter modes:
     - `python3 -I -B`
     - `python3 -I -O -B`
     - `python3 -I -B -W error`
     confirming exit 0 and byte-identical stdout across all 3 modes for every script!
   - Confirm `verify_conjecture_result.py` rejects a negative control / perturbation under `-I -O -B` as well (checks are genuinely active under `-O`!).
   - Regenerate `SHA256SUMS` covering all files in `studies/line-all-even-r3-34/` (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` exits 0!
4. **Commit, Push, Open PR & Verify Live:**
   - Draft the PR body in `/tmp/ship_line_even_34_pr_body.md` following `apros`:
     - Use the **exact upstream occupied-lines wording**: *"in every direction, an even number of parallel lines meet the point set $S$"* (Kalmanovich and Nivasch, arXiv:2612.11566 Problem 5.1; improves the 38-point / 36-point prior upper bounds to **34 points** in $\mathbb{R}^3$!).
     - Cite the Lean 4 formalization (`LineEven34.lean`, `upper_bound` and `minimum_le_34`, standard axioms only, fresh `leanchecker` replay), the exhaustive grid check (minimum 34, 2 minimizers), 3-mode R4 parity with 0 bare asserts, and the 411,444-check independent audit.
     - Zero em-dashes, zero internal IDs, ending with `> Automated posting by agentic team with human oversight.` on its own line.
   - Run `verify_apros_gate.py /tmp/ship_line_even_34_pr_body.md --dupes --strict` -> 0 failures!
   - Commit, push branch to `origin`, open PR with `gh pr create --repo Foundation-0/math0 --base main --head study/line-all-even-r3-34 ...`.
   - Read back the live PR body (`gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/live_line_even_34_pr_body.md`) and verify `verify_apros_gate.py --dupes --strict` -> 0 failures!
   - Check CI status (`gh pr checks <num> --repo Foundation-0/math0`, wait up to 90s if queued).
   - Remove `/tmp/ship_math0_line_even_34`, `/tmp/ship_line_even_34_pr_body.md`, and `/tmp/live_line_even_34_pr_body.md` before finishing.
5. **Write Receipt:**
   Write a concise shipping receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v4_open_conjectures/NANO_SHIP_LINE_EVEN_34_RECEIPT.md`
   containing: PR URL, branch, commit SHA, target path, count of bare asserts eliminated (`0` remaining by AST scan), 3-mode parity hashes, `SHA256SUMS` count, `apros` local + live read-back results, and CI status.
