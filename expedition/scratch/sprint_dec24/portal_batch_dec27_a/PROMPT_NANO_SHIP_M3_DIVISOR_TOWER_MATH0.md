# Ship Cross-Family Audited Divisor Tower & Matrix Lift Bounds Study to `Foundation-0/math0`

You are shipping a cross-family verified pure-mathematics study (`deliverable/` + independent zero-shared-code `audit/`) to `Foundation-0/math0` via a clean branch PR.

## Mandatory Prerequisites
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing or editing ANY external prose (`README.md`, `FINDINGS.md`, `divisor_tower.md`, `matrix_bounds.md`, `open_conjectures_triage.md`, `AUDIT_REPORT.md`, and the PR body).
2. ZERO internal tracking IDs anywhere in committed files or PR body (no `M3`, `Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#45xx`, or model/vendor/CLI names like GPT/Astra/Qwen/Mistral/Opus/Claude/Gemini/Codex/Vibe).
3. ZERO `/home/` local paths, ZERO secrets, ZERO em-dashes (`—`, U+2014) in external prose.
4. Preserve ALL honest scope caveats from `audit/FINDINGS.md` verbatim in natural prose (Lean formalizes the arithmetic layer only while curve/RR/GS/AS-Hurwitz proofs are written arguments citing published theorems; standard Lean axioms `{propext, Classical.choice, Quot.sound}`; priority unverified against all unpublished preprints; unbounded Conjectures 24 & 26 remain open; T2 base genus for `m >= 4` is cited while `m = 2` is re-derived).

## Source Directories
- Deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_a/m3_research/deliverable/`
- Independent Audit: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_a/m3_research/audit/`

## Exact Steps
1. Clone `Foundation-0/math0` fresh into `/tmp/ship_divisor_tower_math0` (`gh repo clone Foundation-0/math0 /tmp/ship_divisor_tower_math0 -- --depth 1`), create branch `study/high-dim-divisor-tower-and-matrix-bounds`.
2. Copy all files from `deliverable/` into `studies/high-dim-divisor-tower-and-matrix-bounds/` and all files from `audit/` into `studies/high-dim-divisor-tower-and-matrix-bounds/audit/` (skip any `__pycache__` or `.pyc`).
3. Audit every markdown file and script in the staged study folder for:
   - Zero `/home/` paths, zero internal IDs, zero model/CLI/vendor names, zero em-dashes (replace U+2014 with clean commas, colons, parentheses, or hyphens in prose, never altering code/math semantics).
   - Ensure `README.md` clearly documents reproduction commands, both the deliverable and the independent `audit/audit_m3.py` zero-shared-code verifier, and all scope caveats.
   - Re-verify `run_all.py`, `verify_divisor_tower.py`, `verify_conjecture_strike.py`, and `audit/audit_m3.py` under `-I -B`, `-I -O -B`, and `-I -B -W error` (exact 0 exit code, clean stderr, byte-identical deterministic outputs).
   - Regenerate `SHA256SUMS` cleanly inside `studies/high-dim-divisor-tower-and-matrix-bounds/` (covering all files in the study directory and `audit/` except `SHA256SUMS` itself; remove the nested `audit/SHA256SUMS` if superseded or keep both valid — verify `sha256sum -c SHA256SUMS` exits 0!).
4. Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on EVERY markdown file in the staged study directory AND on `/tmp/pr_body_divisor_tower.md`. Every file MUST pass with `0` failures and `0` warnings!
   - Include the exact once-per-thread footer at the bottom of the PR body:
     `> Automated posting by agentic team with human oversight.`
5. Commit cleanly (no `--no-verify`, no `__pycache__`), push branch to `origin`, and open a PR against `Foundation-0/math0` `main` using `gh pr create --body-file /tmp/pr_body_divisor_tower.md`.
6. Read back the LIVE PR body via `gh pr view <num> --repo Foundation-0/math0 --json body -q .body > /tmp/pr_body_live.md` and run `verify_apros_gate.py /tmp/pr_body_live.md --dupes --strict` (must be `0/0`).
7. Wait up to 180s for GitHub Actions CI checks (`gh pr checks <num> --repo Foundation-0/math0`) to complete and record their exact statuses.
8. Clean up `/tmp/ship_divisor_tower_math0` and temp files under `/tmp/pr_body_*`.
9. Write a concise `<=20`-line receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_a/NANO_SHIP_M3_DIVISOR_TOWER_RECEIPT.md`
   including exact PR URL, branch, commit SHA, file count, 3-flag parity result, `sha256sum -c` result, `apros` gate live read-back result, and CI check statuses.
