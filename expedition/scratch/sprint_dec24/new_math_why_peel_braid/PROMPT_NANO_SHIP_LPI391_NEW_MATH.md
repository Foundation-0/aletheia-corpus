# Task: Ship Audited Cutoffs, Line Parity & Spectral Lifting Study to `Foundation-0/math0`

You are a focused single-PR shipping worker. Ship ONE clean, verified PR to `Foundation-0/math0` (`base: main`, branch: `study/cutoffs-line-parity-spectral-lifting`, target directory: `studies/cutoffs-line-parity-spectral-lifting/`) and write the shipping receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_math_why_peel_braid/NANO_SHIP_LPI391_NEW_MATH_RECEIPT.md`

## Hard Safety Rules
- **NEVER** run `pkill` or `killall` (sibling workers share this host).
- **NEVER** run `leanchecker --help` (loads full Mathlib).
- **NEVER** edit files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_math_why_peel_braid/deliverable/` directly — copy into `/tmp/ship_lpi391_new_math/` and apply the audited hygiene fixes inside the clean repo clone.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before editing prose or drafting the PR body.
- Cap every shell command with `timeout 60` (or `timeout 120` for Lean replay).
- ZERO em-dashes (U+2014), ZERO internal IDs (`LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), ZERO `/home/` or `shahid` paths, ZERO AI model/vendor/CLI names, ZERO internal sibling filenames (`WHY_PEEL_AND_THEOREMS.md`, `AntiPriorChartObstruction.lean`, `ANTI_PRIOR_SUB34_REPORT.md`, `PAPER2_PAPER8_SEAMS_REPORT.md`).

## Exact Steps
1. Clone cleanly into `/tmp/ship_lpi391_new_math`:
   `timeout 60 git clone --depth 1 https://github.com/Foundation-0/math0.git /tmp/ship_lpi391_new_math`
   Check existing `studies/` layout, then create branch `study/cutoffs-line-parity-spectral-lifting` from `main`.
2. Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_math_why_peel_braid/deliverable/` into `/tmp/ship_lpi391_new_math/studies/cutoffs-line-parity-spectral-lifting/`, EXCLUDING `.lake/`, `*.olean`, `__pycache__/`, `*.pyc`.
3. Apply the audited pre-ship hygiene fixes inside `studies/cutoffs-line-parity-spectral-lifting/`:
   - Rename `NewMathWhyPeelBedrock.lean` -> `NewMathBedrock.lean` and `verify_why_peel_bedrock.py` -> `verify_bedrock.py` (and update every reference to those two filenames in `replay_lean.sh`, `check.sh`, `README.md`, `NEW_MATH_BEDROCK_REPORT.md`, `FINDINGS.md`, and inside `NewMathBedrock.lean` if it has a namespace/module header).
   - In `NEW_MATH_BEDROCK_REPORT.md` around lines 17-19 (the inputs table): replace `` `WHY_PEEL_AND_THEOREMS.md` `` and the internal sibling filenames (`AntiPriorChartObstruction.lean`, `ANTI_PRIOR_SUB34_REPORT.md`, `PAPER2_PAPER8_SEAMS_REPORT.md`) with clean self-contained descriptions of the prior mathematical studies (e.g., "Zeckendorf maximal-count bijection study", "Problem 5.1 central-symmetry and anti-prior chart study", "Walsh/Reed-Muller sign-lifting and Holonomy twist seams study").
   - In `NEW_MATH_BEDROCK_REPORT.md` at lines 46 and 214: fix the two `apros` A4 (`frame:action-frame`) failures ("Here is the source of the factorization..." and "Here is a rank criterion that separates...") by rewriting them as direct declarative statements without changing a single mathematical claim or number.
   - Check `rg -ni 'why.?peel|AntiPriorChartObstruction|ANTI_PRIOR_SUB34|PAPER2_PAPER8'` across the whole study directory -> must be 0 hits!
4. Re-run ALL verifiers inside `studies/cutoffs-line-parity-spectral-lifting/` (with `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`):
   - Re-run `timeout 120 bash replay_lean.sh` (note: Lean imports only `Init`, no Mathlib — should take <30s; confirm exit 0 and clean up any `.olean`/temp build artifacts if created inside the study folder, updating `lean_replay.txt` if `replay_lean.sh` writes it).
   - Re-run 3-mode Python parity:
     `timeout 60 python3 -I -B verify_bedrock.py`
     `timeout 60 python3 -I -O -B verify_bedrock.py`
     `timeout 60 python3 -I -B -W error verify_bedrock.py`
     Confirm all 3 exit 0, empty stderr, byte-identical stdout, and `1,046,902` checks + `22/22` controls rejected! Update `python_replay.txt` and `receipt.json` if `check.sh` regenerates them (check `check.sh` first so `receipt.json` and `python_replay.txt` match `verify_bedrock.py`!).
   - Regenerate `SHA256SUMS` covering every tracked file in `studies/cutoffs-line-parity-spectral-lifting/` (excluding `SHA256SUMS`, `.lake/`, `*.olean`, `__pycache__/`, compiled C++ binaries if any) sorted with `LC_ALL=C`, and confirm `sha256sum -c SHA256SUMS` exits 0!
   - Confirm bare `assert` scan (`rg -n '^\s*assert\b' *.py`) = 0 hits, forbidden strings (`/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `why_peel`, `WhyPeel`, `WHY_PEEL`, em-dash U+2014) = 0 hits.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `NEW_MATH_BEDROCK_REPORT.md` -> ALL MUST EXIT 0 with 0 failures!
5. Ensure ZERO untracked binaries/caches (`.lake/`, `*.olean`, `__pycache__/`, compiled `a.out`/`box`/`layers`), commit cleanly on branch `study/cutoffs-line-parity-spectral-lifting`, and push:
   `timeout 60 git push -u origin study/cutoffs-line-parity-spectral-lifting`
6. Draft `/tmp/pr_body_lpi391_new_math.md` in Raz's concise direct style (`apros`), summarizing the verified classification theorems (binary factorial languages, Ostrowski charts, $k$-bonacci cutoffs, 2D Gram identity, reflected Laver endomorphism masks, affine-involution iff & $16d-14$ $\Theta(d)$ line-all-even construction, octahedral $\ge 48$ / icosahedral $\ge 60$ bounds, vertex-gauge invariance of $T$, $\mathbb{F}_2^{2^k}/\mathrm{RM}(1,k)\simeq B^2_{\mathrm{norm}}$, nearest-integer Walsh projection), 42 Lean theorems (`Init`-only, 0 sorry/custom axioms, `leanchecker --fresh` pass), and 1,046,902 exact checks (22/22 controls rejected), ending with exactly one line:
   `> Automated posting by agentic team with human oversight.`
   Verify `/tmp/pr_body_lpi391_new_math.md` with `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr_body_lpi391_new_math.md --dupes --strict` (0 failures!).
7. Open PR against `Foundation-0/math0` (`base: main`) via:
   `timeout 60 gh pr create --repo Foundation-0/math0 --base main --head study/cutoffs-line-parity-spectral-lifting --title "Add cutoff classifications, line-all-even bounds, and spectral sign lifting study" --body-file /tmp/pr_body_lpi391_new_math.md`
8. Live read-back gate: fetch live PR body via `gh pr view <NUM> --repo Foundation-0/math0 --json body -q .body > /tmp/live_pr_body_lpi391.md` and run `verify_apros_gate.py /tmp/live_pr_body_lpi391.md --dupes --strict` (must exit 0, 0 failures!).
9. Check CI status via `timeout 90 gh pr checks <NUM> --repo Foundation-0/math0 --watch` (or `gh pr checks <NUM>` if already completed).
10. Clean up `/tmp/ship_lpi391_new_math`, `/tmp/pr_body_lpi391_new_math.md`, `/tmp/live_pr_body_lpi391.md`, and write the complete receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_math_why_peel_braid/NANO_SHIP_LPI391_NEW_MATH_RECEIPT.md`.
