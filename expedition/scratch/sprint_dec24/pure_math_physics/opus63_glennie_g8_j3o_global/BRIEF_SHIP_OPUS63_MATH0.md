# Ship Build-in-Public PR to `Foundation-0/math0`: Global Supremum `4/27` of the Glennie $G_8$ Invariant on Spin-1 Triples in $J_3(\mathbb{O})$

Source directory (READ-ONLY — do NOT modify files here except writing your final receipt `SHIP_PR_RECEIPT.md`):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus63_glennie_g8_j3o_global`

## Mandatory Skills & Rules (Read First!)
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`, and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`.
2. Every external-facing prose file (`README.md`, `MANUSCRIPT.md`, PR title/body, and `Foundation-0/math0#54` tracker comment) MUST be in Raz's voice (`apros`) and pass:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict <files...>`
   with **`0/0` errors/warnings** BOTH staged AND after live fetch via `gh pr view` / `gh api`!
3. **Zero Leaks & Zero Internal IDs:** Strip ALL occurrences of `OPUS-63`, `OPUS63`, `OPUS-59`, `LPI-*`, `EXP-*`, `SOP-*`, `Track S*`, `CS-*`, `KG-*`, `AUDIT-*`, `claude`, `anthropic`, `codex`, `astra`, `gemini`, `mistral`, `vibe`, `[REDACTED_SECRET:unix_home_path]`, em-dashes (`—`), en-dashes (`–`), and `@`-mentions from every committed file, PR body, and tracker comment!
4. **End every GitHub PR body and issue comment** with the exact standalone footer line:
   `Posted via an automated research workflow on behalf of ahrazzle.`
5. **Staging & Cleanup Hygiene:**
   - Clone `Foundation-0/math0` ONLY into `$HOME/.cache/pr_stage/math0_glennie_g8_j3o/` (never inside `expedition/`!).
   - Inspect existing `Foundation-0/math0` directory conventions (e.g. `studies/` or `cert/` or `docs/` — match the repo's recent merged/open Python certificate studies cleanly, e.g. `studies/glennie-g8-j3o-global/`).
   - Delete `$HOME/.cache/pr_stage/math0_glennie_g8_j3o/` completely AFTER fresh-clone verification & live `apros` check succeed!

## Exact Deliverables to Stage in `Foundation-0/math0`
Branch: `feat/glennie-g8-j3o-global`
Directory: match `Foundation-0/math0` convention (e.g., `studies/glennie-g8-j3o-global/`).
Include ONLY clean, leak-free, reproducible files:
1. `README.md` (concise Raz-voice overview: exact theorems `G1`–`G5`, global supremum `4/27`, Vandermonde frame bound `|V(A)V(B)V(C)|/54`, two signed `F_4`-orbits & trivial stabilisers, Morse-Bott Hessian inertia `(0, 20, 52)`, exact reproduction commands, Law-4 honest novelty & scope accounting (`N2_provisional` pending full-text literature review; note prior 7-parameter family context neutrally without internal IDs)).
2. `MANUSCRIPT.md` (cleaned from source `MANUSCRIPT.md`: zero internal IDs, zero em/en dashes, zero model/CLI names, zero host paths; verify every single number/theorem matches `verify_glennie_global_j3o.py` verbatim!).
3. `verify_glennie_global_j3o.py` (exact copy from source; verify zero leaks/paths/internal IDs — if any internal string appears only in comments/docstrings, clean cleanly and re-run `run_r4.py` inside the staged directory so `R4_PARITY.json`, `verify_report.json`, `mutation_report.json`, and `SHA256SUMS.txt` match the committed bytes 100%!).
4. `mutate_glennie_global_j3o.py`
5. `run_r4.py` (note: ensure `run_r4.py` does NOT reference `OPUS63_GLENNIE_G8_J3O_REPORT.md` if that internal-named file is omitted — only reference the committed files!).
6. `verify_report.json`, `mutation_report.json`, `R4_PARITY.json`, and `SHA256SUMS.txt` covering ALL committed files in the directory.

## Mandatory Verification Sequence (BEFORE AND AFTER Push)
1. **Local leak scan** across the entire staged directory:
   `rg -in "opus.?6[0-9]|opus.?5[0-9]|claude|anthropic|codex|astra|gemini|mistral|vibe|[REDACTED_SECRET:unix_home_path]|aletheia|LPI-|EXP-|SOP-|KG-|CS-|AUDIT-|\u2014|\u2013" <dir>` -> MUST return empty!
2. **Staged `apros` gate:** run `verify_apros_gate.py --dupes --strict` on `README.md`, `MANUSCRIPT.md`, staged PR body file, and staged `#54` comment file -> MUST be `0/0`!
3. **Run `verify_glennie_global_j3o.py` (102/102 checks, 0 fail), `run_r4.py` (`3x R4` byte-identical, `101/101` mut killed, `0` stderr), and `sha256sum -c SHA256SUMS.txt` inside the staged directory** (only re-run `run_r4.py` if any file was edited for leak/filename cleanup; otherwise verify `verify_glennie_global_j3o.py` + `sha256sum -c SHA256SUMS.txt` RC=0!).
4. **Push branch & open PR** (`git push -u origin feat/glennie-g8-j3o-global` standalone, then `gh pr create --repo Foundation-0/math0 ...`).
5. **Post breakthrough tracker comment** on `Foundation-0/math0#54` (concise Raz voice, exact numbers, PR link, footer).
6. **Fresh-clone verification & LIVE `apros` verification:**
   - Clone into `$HOME/.cache/pr_stage/math0_glennie_g8_j3o_verify`, checkout `feat/glennie-g8-j3o-global`, verify `sha256sum -c SHA256SUMS.txt` RC=0 and `python3 -I -B verify_glennie_global_j3o.py` (`102/102` checks, `0` fail) + `3x R4` parity check.
   - Fetch live PR body (`gh pr view <num> --repo Foundation-0/math0 --json body -q .body`) and live `#54` comment (`gh api ...`) to temp files and run `verify_apros_gate.py --dupes --strict` -> MUST be `0/0`!
   - Delete both `$HOME/.cache/pr_stage/math0_glennie_g8_j3o` and `$HOME/.cache/pr_stage/math0_glennie_g8_j3o_verify` (`rm -rf`) and confirm gone!
7. **Write Receipt:** Save `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus63_glennie_g8_j3o_global/SHIP_PR_RECEIPT.md` with exact PR URL, branch, head commit SHA, `#54` comment URL, file list + count, leak scan `0`, staged + live `apros` `0/0`, fresh-clone verification results (`102/102`, `101/101`, `SHA256SUMS` RC=0), and `STAGING_DELETED_OK`.
