# SHIP PR RECEIPT — Glennie G8 global supremum 4/27 (J3(O) spin-1 triples)

Date: 2026-12-30 (UTC). Source directory treated read-only except for this receipt.

## Published artifacts

- PR URL: https://github.com/Foundation-0/math0/pull/519
- PR title: Global supremum 4/27 of the Glennie G8 invariant on spin-1 triples in J3(O)
- Branch: `feat/glennie-g8-j3o-global` (base `main`)
- Head commit SHA: `a6e3baf0b8ccf6295743564f1df5208f1f9d6ae4`
- Tracker comment on Foundation-0/math0#54:
  https://github.com/Foundation-0/math0/issues/54#issuecomment-8241733431
- Footer line present as standalone last line in both PR body and #54 comment:
  `Posted via an automated research workflow on behalf of ahrazzle.`

## Committed files (9, all under `studies/glennie-g8-j3o-global/`)

1. `README.md` (Raz voice; results G1-G5 mapped to manuscript Theorems 7, A, B, C, D; reproduction commands; Law-4 scope and N2_provisional novelty accounting)
2. `MANUSCRIPT.md` (cleaned from source: 5 en dashes replaced with ASCII hyphens, 12 over-long paragraphs split at sentence/bullet boundaries, whitespace-insensitive content diff vs source = identical, all numbers/theorems unchanged)
3. `verify_glennie_global_j3o.py` (byte-identical to source, sha256 1d4be635...2766fa2)
4. `mutate_glennie_global_j3o.py` (byte-identical to source, sha256 b9c1ac71...67684d8)
5. `run_r4.py` (byte-identical to source, sha256 c6c27c7e...560c86340; references only the committed files, no internal-named report)
6. `verify_report.json` (regenerated in staging, byte-identical to source, sha256 6c49e303...b8992)
7. `mutation_report.json` (regenerated in staging, byte-identical to source, sha256 fdc2e595...76ae8)
8. `R4_PARITY.json` (regenerated in staging, byte-identical to source, sha256 7e2927c0...567b)
9. `SHA256SUMS.txt` (freshly generated, covers the other 8 committed files; the internal-named source report is omitted)

## Gate results

- Local leak scan (`rg -in "opus.?6[0-9]|opus.?5[0-9]|claude|anthropic|codex|astra|gemini|mistral|vibe|[REDACTED_SECRET:unix_home_path]|aletheia|LPI-|EXP-|SOP-|KG-|CS-|AUDIT-|U+2014|U+2013"`) over the staged study directory: **0 hits** (also 0 hits on the fresh-clone copy and on the live-fetched PR body and comment; separate `@`-mention and `Track S` scans: 0 hits).
- Staged apros gate `verify_apros_gate.py --dupes --strict` on `README.md`, `MANUSCRIPT.md`, staged PR body, staged #54 comment: **0 failures, 0 warnings** (exit 0).
- Live apros gate on fetched PR body (`gh pr view 519 --json body`) and fetched #54 comment (`gh api .../issues/comments/8241733431`): **0 failures, 0 warnings** (exit 0). Live text matches staged text (only a trailing newline added by `gh` output).

## Verification results

Staged directory (pre-push):
- `python3 -I -B verify_glennie_global_j3o.py`: **102/102 checks passed, 0 failed**, exit 0, 0 bytes stderr.
- `python3 -I -B run_r4.py`: **R4 PASS**, 3 interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`), rc 0, 0 bytes stderr, stdout and JSON byte-identical across modes; verifier 102/102, mutants **101/101 killed** (73 mathematical, 28 completeness guards), 0 survived/misattributed/crashed/invalid; exit 0.
- `sha256sum -c SHA256SUMS.txt`: **RC=0**, all 8 files OK.

Fresh clone (`$HOME/.cache/pr_stage/math0_glennie_g8_j3o_verify`, branch `feat/glennie-g8-j3o-global`):
- `sha256sum -c SHA256SUMS.txt`: **RC=0** (before and after re-running run_r4.py, confirming the reports regenerate byte-identically from the committed bytes).
- `python3 -I -B verify_glennie_global_j3o.py`: **102/102 checks passed, 0 failed**, exit 0, 0 bytes stderr.
- `python3 -I -B run_r4.py`: **R4 PASS**, 3 modes byte-identical, **101/101 mutants killed**, exit 0.

## Cleanup

- `$HOME/.cache/pr_stage/math0_glennie_g8_j3o`: deleted (`rm -rf`), confirmed gone.
- `$HOME/.cache/pr_stage/math0_glennie_g8_j3o_verify`: deleted (`rm -rf`), confirmed gone.
- **STAGING_DELETED_OK**

## Notes

- The three Python scripts and three JSON reports are byte-identical to the source directory; only `MANUSCRIPT.md` (dash/paragraph cleaning), `README.md` (new) and `SHA256SUMS.txt` (regenerated) differ from the source set, and no script reads any markdown file, so the certified reports remain valid for the committed bytes.
- `MANUSCRIPT.md` cleaning was verified content-preserving: whitespace-insensitive diff against the source is empty apart from the five en-dash to hyphen substitutions; no number, theorem statement or formula changed.
- Novelty is recorded publicly as N2_provisional pending full-text literature review; the prior 7-parameter family context is stated neutrally in README, PR body and tracker comment without internal IDs.
