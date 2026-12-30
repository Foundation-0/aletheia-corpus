# Vibe Flash PR Shipper Brief: Ship Door 48 (Exact Binary Stabilizer Quantum Code Bounds Through Length 256 — 1,430 Upper Reductions, 132 Constructions, 137 Exact Distances Including 46 New Candidates) to `Foundation-0/quotient-lp-bounds`

**Model:** `vibe mistral-5-0-flash`. **Zero Gemini tokens.** Follow `apros` (`~/.agents/skills/apros/SKILL.md`, `verify_apros_gate.py --dupes --strict` MUST exit `0` with `0` failures and `0` warnings on PR title, staged PR body, live re-fetched PR body, `README.md`, and `REPORT.md`!).

## Source Directory & Manifest
Source dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door48_quantum_codetables_shadow_lp`
- Read `STAGING.md` and `SHA256SUMS` first.
- **Stage into:** `studies/binary-stabilizer-shadow-lp-bounds/` in a fresh clone of `Foundation-0/quotient-lp-bounds` at **`$HOME/.cache/pr_stage/quotient-lp-door48`** (NEVER `/tmp`!).
- **EXCLUDE:** `door48-pr.zip` (duplicate zip archive), `astra_ultra_door48.log`, `vibe_*.log`, `__pycache__`, `.pyc`, any raw HTML/PDF/copyrighted files (verify `data/` and `prior_art/` contain only clean numerical CSV/JSON/code/receipts/upstream license!).
- **Renames for public cleanliness (ZERO internal IDs!):**
  - `DOOR48_QUANTUM_CODETABLES_REPORT.md` -> `REPORT.md`
  - `verify_door48_quantum_codes.py` -> `verify_quantum_codes.py`
  - Add clean `README.md` (passing `apros --dupes --strict 0/0`).
  - Update internal references in `REPORT.md`, `STAGING.md`, `verification/replay.sh`, and regenerate `SHA256SUMS` in the staged study directory so `sha256sum -c SHA256SUMS` exits `0` with `100% OK`!
  - Scrub any occurrence of `Door 48`, `door48`, `LPI-`, `SOP-`, `CS-[0-9]`, `Track S`, `[REDACTED_SECRET:unix_home_path]`, or model/vendor/CLI names across `README.md`, `REPORT.md`, `STAGING.md`, `PR_BODY.md`, and script headers/comments (while keeping all verification data & hashes 100% intact!).

## Verification Required INSIDE the Final Staged Git Clone
1. Run `python3 -I -B verify_quantum_codes.py`, `python3 -I -O -B verify_quantum_codes.py`, and `python3 -I -B -W error verify_quantum_codes.py` — confirm ALL 3 exit `0` with byte-identical stdout! Save/update `verification/` outputs cleanly and ensure `sh verification/replay.sh` exits `0`!
2. Run `sha256sum -c SHA256SUMS` — MUST exit `0` with every listed file `OK`!
3. Check file sizes (`find . -size +15M` empty) and check zero `[REDACTED_SECRET:unix_home_path]` or forbidden internal IDs across the staged study directory.
4. Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on PR title, staged PR body, `README.md`, and `REPORT.md` — MUST exit `0` with **`0` failures, `0` warnings**!
   - Remember: NO `@`-mentions, NO em dashes, NO internal IDs (`Door 48`, `KG-*`, `LPI-*`, `SOP-*`), NO host paths, crisp Raz voice, accurate Law-4 novelty tags (`1,430` strict upper reductions: `1,363 N0` + `67 N1` candidates; `132` constructive increases `N0`; `137` distinct exact closures: `91 N0` + `46 N1` candidates including `d_Q(39,30)=3`, `d_Q(58,44)=4`, `d_Q(118,100)=5`, `d_Q(168,151)=4`, `d_Q(69..81, n-10)=3`, `d_Q(139..167, n-11)=3`).

## Open PR & Cleanup
1. Branch: `feat/binary-stabilizer-shadow-lp-bounds` (base `main`).
2. Push branch and open PR on `Foundation-0/quotient-lp-bounds` via `gh pr create`.
3. Re-fetch live PR title & body via `gh pr view <num> --json title,body` and re-run `verify_apros_gate.py --dupes --strict` on the live body -> `0/0`!
4. Delete `$HOME/.cache/pr_stage/quotient-lp-door48` cleanly after live verification.
5. Write `QUOTIENT_LP_DOOR48_PR_RECEIPT.md` in the current working directory (`door48_quantum_codetables_shadow_lp/`) with PR URL, branch, commit SHA, file count & size, R4 3-mode verification summary, `sha256sum -c` result, `apros` 0/0 confirmation, and staging cleanup confirmation.
