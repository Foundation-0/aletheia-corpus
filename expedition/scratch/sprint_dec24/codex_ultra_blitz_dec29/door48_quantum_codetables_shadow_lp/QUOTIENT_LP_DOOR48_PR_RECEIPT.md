# PR receipt: exact binary stabilizer code bounds study

- **PR:** https://github.com/Foundation-0/quotient-lp-bounds/pull/36 (OPEN)
- **Repo:** `Foundation-0/quotient-lp-bounds`, base `main`
- **Branch:** `feat/binary-stabilizer-shadow-lp-bounds`
- **Commit:** `e35c347fc354d6216023281d400bb5c9095c1100`
- **Staged path:** `studies/binary-stabilizer-shadow-lp-bounds/`
- **Files:** 64 committed (63 listed in `SHA256SUMS` plus `SHA256SUMS` itself), 3,197,241 bytes (3.2 MiB)

## Results shipped

- 1,430 strict upper reductions (1,363 N0 + 67 N1 candidates)
- 132 strict constructive increases (all N0)
- 137 distinct exact closures (91 N0 + 46 N1 candidates), including
  d_Q(39,30)=3, d_Q(58,44)=4, d_Q(118,100)=5, d_Q(168,151)=4,
  d_Q(69..81, n-10)=3 and d_Q(139..167, n-11)=3

## R4 three-mode verification (run inside the final staged clone)

- `python3 -I -B verify_quantum_codes.py` exit 0
- `python3 -I -O -B verify_quantum_codes.py` exit 0
- `python3 -I -B -W error verify_quantum_codes.py` exit 0
- All three stdout streams byte-identical (`cmp` clean), SHA-256
  `4e1a5a998cccadba140aa7588679a24b91423ce69926fe7f61191a9c09a4c2c5`
- `sh verification/replay.sh` exit 0 (re-runs all three modes, compares
  stdout, refreshes `verification/*.txt`)
- Verifier output confirms: 1430 strict upper (1363 N0, 67 N1), 132 strict
  lower (132 N0), 137 two-sided closures (91 N0, 46 N1), 23/23 adversarial
  mutations rejected
- Python 3.14.8

## Checksums

- `sha256sum -c SHA256SUMS` exit 0, 63/63 files `OK` (re-confirmed after
  `replay.sh` refreshed the recorded outputs)

## Hygiene checks (staged study directory)

- `find . -size +15M` empty
- Zero occurrences of internal IDs (`Door 48`, `door48`, `Door 39`, `LPI-`,
  `SOP-`, `CS-<digit>`, `Track S`, `KG-`), host paths (`[REDACTED_SECRET:unix_home_path]`,
  `/Users/`) or model/vendor/CLI names across the staged directory
- `data/` and `prior_art/` contain only CSV/JSON/Python/Markdown/receipts
  and upstream license files; no HTML, PDF or other copyrighted raw files
- Excluded from staging: `door48-pr.zip`, `astra_ultra_door48.log`,
  `vibe_*.log`, `__pycache__`, `.pyc`

## apros prose gate (`verify_apros_gate.py --dupes --strict`)

Exit 0 with 0 failures and 0 warnings on each of:

- PR title (staged and live re-fetched)
- PR body (staged `PR_BODY.md` and live re-fetched body; live body matches
  the staged file byte-for-byte)
- `README.md`
- `REPORT.md`

## Renames and scrubs applied

- `DOOR48_QUANTUM_CODETABLES_REPORT.md` -> `REPORT.md`
- `verify_door48_quantum_codes.py` -> `verify_quantum_codes.py`
- Internal references updated in `REPORT.md`, `STAGING.md`,
  `verification/replay.sh`, `verification/package.py`,
  `construction/README.md`; verifier docstring and PASS line scrubbed
- `SHA256SUMS` regenerated in the staged directory after all edits
- Recorded verifier stdout hash in `REPORT.md` updated to the new
  byte-identical three-mode output hash (the PASS line text changed during
  scrubbing); all proof data, certificates and numeric files are byte-identical
  to the source manifest

## Staging cleanup

- Fresh clone lived at `$HOME/.cache/pr_stage/quotient-lp-door48` (never
  `/tmp`); deleted after live PR verification. Confirmed absent.
