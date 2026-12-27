# Task: Ship Audited Avian Minimal-Latency Continuum & Compute/Inference Study to `Moissanite-Labs/weft-loom`

You are a focused single-PR shipping worker. Ship ONE clean, verified PR to `Moissanite-Labs/weft-loom` (`base: main`, branch: `study/avian-continuum-latency-compute`, target directory: `studies/avian-continuum-latency-compute/`) and write the shipping receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/NANO_SHIP_LPI393_AVIAN_RECEIPT.md`

## Hard Safety Rules
- **NEVER** run `pkill` or `killall` (sibling workers share this host).
- **NEVER** run `leanchecker --help` (loads full Mathlib).
- **NEVER** edit files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/deliverable/` directly — copy into `/tmp/ship_lpi393_avian/` and apply the single pre-ship fix inside the clean repo clone.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before drafting any prose (`README.md` or PR body).
- Use `timeout 60` on every shell command that could hang (git/gh/python).
- ZERO em-dashes (U+2014 `—`), ZERO internal IDs (`LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`), ZERO `/home/` or `shahid` paths, ZERO AI model/vendor/CLI names in any shipped file or PR title/body. (Note: factual Python library versions `NumPy`, `SciPy`, `PyTorch` in the report are fine to keep.)

## Exact Steps
1. Clone cleanly into `/tmp/ship_lpi393_avian`:
   `git clone --depth 1 https://github.com/Moissanite-Labs/weft-loom.git /tmp/ship_lpi393_avian`
   Check `git status` and existing `studies/` layout (`ls studies/`), then create branch `study/avian-continuum-latency-compute` from `main`.
2. Copy deliverable into `/tmp/ship_lpi393_avian/studies/avian-continuum-latency-compute/`, EXCLUDING any `.lake/`, `*.olean`, `__pycache__/`, `*.pyc`:
   Source: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/deliverable/`
3. Apply the audited pre-ship fix inside `studies/avian-continuum-latency-compute/`:
   - Rename `AVIAN_CONTINUUM_WHY_PEEL_REPORT.md` -> `AVIAN_CONTINUUM_REPORT.md`.
   - Search with `rg -n "WHY_PEEL"` across `studies/avian-continuum-latency-compute/` and replace `AVIAN_CONTINUUM_WHY_PEEL_REPORT.md` with `AVIAN_CONTINUUM_REPORT.md` in `FINDINGS.md` (and any other file referencing it, e.g. `verify_exact_oracle.py` if present).
   - Add a crisp, plain-spoken `README.md` (following `apros` / Raz's concise technical style, zero em-dashes, zero hype, clear scope & exact reproduction commands).
   - Regenerate `SHA256SUMS` inside `studies/avian-continuum-latency-compute/` covering every file in that directory (and `lean/*`) except `SHA256SUMS` itself, sorted deterministically (`LC_ALL=C`), and verify `sha256sum -c SHA256SUMS` exits 0!
4. Run full pre-ship verification inside `studies/avian-continuum-latency-compute/`:
   - `sha256sum -c SHA256SUMS` (all OK, exit 0)
   - Bare `assert` scan on `.py` (`rg -n '^\s*assert\b' *.py` -> 0 hits)
   - Forbidden string scan (`rg -n '/home/|shahid|LPI-|SOP-|Track S|CS-|EXP-Q|AUDIT-|WHY_PEEL|—' .` -> 0 hits; note em-dash check via python `'\u2014'`).
   - 3-mode Python parity check (with `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`):
     - `python3 -I -B verify_exact_oracle.py`
     - `python3 -I -O -B verify_exact_oracle.py`
     - `python3 -I -B -W error verify_exact_oracle.py`
     (Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` if system python lacks numpy/scipy; confirm exact exit 0 and byte-identical stdout across all 3 modes!)
   - Run the mandatory external prose gate on every markdown file (`README.md`, `FINDINGS.md`, `AVIAN_CONTINUUM_REPORT.md`):
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict`
     Must exit 0 with 0 failures!
5. Commit cleanly on branch `study/avian-continuum-latency-compute` (confirm `git status` has zero untracked caches/bytecode) and push:
   `git push -u origin study/avian-continuum-latency-compute`
6. Draft `/tmp/pr_body_lpi393_avian.md` in Raz's concise direct style (`apros`), summarizing the verified findings, exact numbers, falsified claims/obstructions, Lean 4 theorem count (`29` theorems, zero sorry/custom axioms), 3-mode Python parity, and Holm-adjusted p-values, ending with exactly one line:
   `> Automated posting by agentic team with human oversight.`
   Verify `/tmp/pr_body_lpi393_avian.md` with:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr_body_lpi393_avian.md --dupes --strict` (0 failures!).
7. Open PR against `Moissanite-Labs/weft-loom` (`base: main`) via `gh pr create --repo Moissanite-Labs/weft-loom --base main --head study/avian-continuum-latency-compute --title "Add avian minimal-latency continuum and compute operator study" --body-file /tmp/pr_body_lpi393_avian.md`.
8. Live read-back gate:
   Fetch the live PR body via `gh pr view <NUM> --repo Moissanite-Labs/weft-loom --json body -q .body > /tmp/live_pr_body_lpi393_avian.md` and run `verify_apros_gate.py /tmp/live_pr_body_lpi393_avian.md --dupes --strict` (must exit 0, 0 failures!).
9. Check CI status via `gh pr checks <NUM> --repo Moissanite-Labs/weft-loom` (wait briefly with `gh pr checks --watch` bounded by `timeout 90` if checks are running, or record exact check results).
10. Clean up `/tmp/ship_lpi393_avian`, `/tmp/pr_body_lpi393_avian.md`, `/tmp/live_pr_body_lpi393_avian.md`, and write the complete receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/NANO_SHIP_LPI393_AVIAN_RECEIPT.md` (PR URL, number, branch, commit SHA, file count, checksum verification, 3-mode parity, apros gate local+live results, CI checks, cleanup confirmation).
