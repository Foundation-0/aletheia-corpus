# Task: Package, Clean, Verify, and Ship High-Distance CSS qLDPC Exact-Distance Study (`15` Pareto-Advancing Codes) to `Foundation-0/math0`

You are a meticulous release engineer shipping a verified quantum-coding exact-distance study to `Foundation-0/math0`. Do NOT use GPU or Lean. Stage ONLY inside `$HOME/.cache/pr_stage/math0_qldpc_high_d` (NEVER `/tmp`). Delete the staging directory after the PR is opened.

## 1. Source Artifacts
Source directory (read-only reference):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door57_qldpc_wave3_high_d`

Headline verified results to preserve faithfully (zero exaggeration, explicit scope: code distances $d_X = d_Z = d$, two-layer locality radius 7, no circuit fault distance claimed):
- **`15` exact-certified Pareto-advancing CSS codes** (`12` at $d \ge 9$, `9` exceeding $kd^2/n > 10$, `6` meeting both):
  - `[[150, 30, 11]]` ($w=8, q=7, kd^2/n = 24.2000$)
  - `[[160, 32, 10]]` ($w=7, q=6, kd^2/n = 20.0000$)
  - `[[128, 32, 8]]` ($w=7, q=6, kd^2/n = 16.0000$)
  - `[[63, 13, 8]]` ($w=8, q=8, kd^2/n = 13.2063$)
  - `[[144, 18, 10]]` ($w=6, q=6, kd^2/n = 12.5000$)
  - `[[136, 14, 11]]` ($w=7, q=7, kd^2/n = 12.4559$)
  - `[[140, 20, 9]]` ($w=6, q=6, kd^2/n = 11.5714$)
  - `[[79, 17, 7]]` ($w=7, q=7, kd^2/n = 10.5443$)
  - `[[118, 10, 11]]` ($w=7, q=7, kd^2/n = 10.2542$)
  - `[[113, 10, 9]]` ($w=6, q=6$), `[[122, 6, 9]]` ($w=5, q=5$), and four $w=5$ cyclic lifted products `[[132, 2, 14]]`, `[[120, 2, 13]]`, `[[90, 2, 11]]`, `[[78, 2, 10]]`.
- Exact C ladder (`0.907350` CPU-s across all `30` minima) + independent Python verification + `15/15 rc=0` official verifier receipts.

## 2. Clean Staging & Scrub (ZERO Internal IDs / Host Paths / Logs / Zip Archives)
1. Clone `Foundation-0/math0` cleanly to `$HOME/.cache/pr_stage/math0_qldpc_high_d`. Create branch `feat/high-distance-css-qldpc-exact-certificates`.
2. Check recent PRs on `Foundation-0/math0` (`gh pr list -R Foundation-0/math0 --limit 6`) to match the exact directory convention.
3. Copy clean source scripts (`exact_css_dist.c`, `layout.c`, `audit.py`, `groups.py`, `css_io.py`, `official.py`, `package.py`, etc.), `PROOF.md`, `DOOR57_QLDPC_WAVE3_REPORT.md` -> `README.md`, `candidates/`, `results/`, `recipes/` (if present). EXCLUDE `astra_ultra_door57.log`, `door57_evidence.zip`, `door57_submissions.zip`, compiled binaries (`*.o`, executables), `__pycache__`, `.pyc`.
4. Scrub EVERY occurrence of:
   - Internal IDs (`Door 57`, `door57`, `Door57`, `Wave 3`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`)
   - Local host paths (`[REDACTED_SECRET:unix_home_path]`, `shahid`, `expedition/scratch`)
   - Model/vendor/CLI names (`codex`, `astra`, `vibe`, `mistral`, `gemini`, `claude`, `opus`)
   - Em dashes and `@`-mentions.

## 3. Verification (R4 3-Flag Parity + `SHA256SUMS` + `apros --dupes --strict`)
1. Run offline exact verification (`audit.py` / verifier script) inside the staged repo under ALL THREE R4 modes with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""` (`-I -B`, `-I -O -B`, `-I -B -W error`), confirm exit `0`, zero bare `assert`s in verification logic, regenerate `SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK).
2. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `PROOF.md`, PR title, and PR body until `0/0` findings.
3. Verify zero scrub grep hits (`git grep -iE 'door.?57|wave.?3|LPI-|SOP-|CS-[0-9]|Track S|KG-|/home/|shahid|codex|astra|vibe|mistral|gemini|claude|opus'` -> 0 hits).

## 4. Push, Open PR, Cleanup, Receipt
1. Commit cleanly, push branch, open PR on `Foundation-0/math0` via `gh pr create`.
2. Delete `$HOME/.cache/pr_stage/math0_qldpc_high_d` completely (`rm -rf`).
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door57_qldpc_wave3_high_d/MATH0_DOOR57_PR_RECEIPT.md` with live PR URL, commit SHA, staged directory path, R4 3-flag results, `sha256sum -c` result, `apros --dupes --strict 0/0` result, scrub grep `0`, and cleanup confirmation.
