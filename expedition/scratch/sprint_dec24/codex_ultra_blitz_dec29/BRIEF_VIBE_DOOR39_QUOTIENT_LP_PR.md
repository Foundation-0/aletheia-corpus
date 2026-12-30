# Task: Ship Door 39 Exact Ternary Linear-Code Upper Bounds & Exact Values Study PR to `Foundation-0/quotient-lp-bounds`

You are a clean, meticulous PR packaging and verification worker. Ship the verified exact-rational ternary linear-code upper-bound certificates (`485` strict Grassl reductions, `100` `N1` candidates beyond located prior work, `5` exact optimal values including `4` `N1` exact dimensions with enumerated witnesses) from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door39_ternary_lp_duals/` as a clean, self-contained PR to `Foundation-0/quotient-lp-bounds`.

## Mandatory Constraints (Zero Exceptions)
1. **Stage ONLY inside `$HOME/.cache/pr_stage/quotient-lp-door39/`** — NEVER clone or stage in `/tmp` (tmpfs quota is tight!). Clean up (`rm -rf "$HOME/.cache/pr_stage/quotient-lp-door39"`) AFTER the PR is open and verified live.
2. **Read `DOOR39_TERNARY_LP_DUALS_REPORT.md` around `### PR staging for Foundation-0/quotient-lp-bounds`** (around line 325) first to see the exact file list recommended by the study.
3. **Exclude bulky or third-party files:**
   - Do NOT include `astra_ultra_door39.log`, `__pycache__`, or raw third-party downloaded PDFs/HTML from `prior_art/` (keep compact SHA-256 receipts, CSV/JSON metadata, and citations only; verify `prior_art/` contents before deciding what to include so zero copyrighted third-party binaries/PDFs enter git).
   - Check file sizes (`frontier.jsonl.gz` is 8.2 MB, well under GitHub's 50 MB warning / 100 MB hard limit; keep all certificates needed for the standalone verifier to pass 100%!).
4. **Target path & branch:**
   - Clone `Foundation-0/quotient-lp-bounds` (`origin/main`) into `$HOME/.cache/pr_stage/quotient-lp-door39/`.
   - Check existing studies layout in `Foundation-0/quotient-lp-bounds` (e.g., `studies/` or top-level convention; check recent commits/PR #32 style so we match cleanly!).
   - Branch name: `feat/ternary-linear-code-residue-lp-bounds`
   - Staged directory: `studies/ternary-linear-code-residue-lp-bounds/` (or match repo convention if different).
5. **External Writing & Hygiene Gate (SOP-24 `apros` + Law 4):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and follow Raz's voice for `README.md`, report edits (if any), and the PR title/body:
     - **ZERO internal IDs** anywhere in committed files, filenames, commit message, or PR body: scrub `Door 39`, `door39`, `LPI-`, `SOP-`, `CS-`, `KG-`, `Track S`, `EXP-Q`, `sprint_dec`, `codex_ultra_blitz`, `astra`, `ultra`, `codex`, `vibe`, `blitz`, `gemini`, `claude`, `opus`. (Rename `verify_door39_ternary_duals.py` to `verify_ternary_duals.py` and `DOOR39_TERNARY_LP_DUALS_REPORT.md` to `REPORT.md` or `README.md`, updating internal references & `SHA256SUMS` cleanly!)
     - **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`).
     - **ZERO em dashes (`—`) or double hyphens (`--`) used as prose dashes**, ZERO stock hype ("groundbreaking", "revolutionary", "delve"), British/Raz phrasing, crisp quantitative prose, honest `N0`/`N1` accounting (`485` strict Grassl reductions: `385` `N0` independently reproduced + `100` `N1` beyond located prior work; `5` exact optimal values: `4` `N1` + `1` `N0`, exact-rational oracle, zero floats in verifier).
   - Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on the PR body AND on `README.md` / `REPORT.md` — require **0/0** errors!
6. **Independent Verification on the Final Staged Tree (R4 3/3 Byte-Identical PASS):**
   - Inside the staged directory in the git clone, run the renamed verifier (`verify_ternary_duals.py` and/or `verification/run_checks.py`) in all 3 R4 modes:
     1. `python3 -I -B verify_ternary_duals.py` (with appropriate flags from the study)
     2. `python3 -I -O -B verify_ternary_duals.py`
     3. `python3 -I -B -W error verify_ternary_duals.py`
   - Verify all 3 exit `0`, produce byte-identical stdout, verify mutation rejection (`7/7`), and regenerate `SHA256SUMS` covering all shipped files (with `sha256sum -c SHA256SUMS` passing `0` failures).
   - Run a hygiene grep across the entire staged tree confirming **0 hits** for internal IDs, model/CLI names, `/home/`, and `__pycache__`.
7. **Push & Open PR:**
   - Commit cleanly on `feat/ternary-linear-code-residue-lp-bounds`, push to `origin`, and open the PR on `Foundation-0/quotient-lp-bounds` via `gh pr create` (standalone commands).
   - After `gh pr view` confirms the live PR URL, clean up `$HOME/.cache/pr_stage/quotient-lp-door39/`.
8. **Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door39_ternary_lp_duals/QUOTIENT_LP_DOOR39_PR_RECEIPT.md` containing:
     - Live PR URL, branch, commit SHA, staged file count & total size
     - Exact R4 3/3 verification outputs & `sha256sum -c` result
     - `verify_apros_gate.py --dupes --strict` `0/0` receipt on PR body & README/REPORT
     - Hygiene grep `0` hits receipt
     - Cleanup confirmation (`$HOME/.cache/pr_stage/quotient-lp-door39` removed)
