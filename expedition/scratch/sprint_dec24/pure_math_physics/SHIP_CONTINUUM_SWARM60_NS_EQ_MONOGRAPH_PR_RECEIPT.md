# Ship receipt: resolution horizon equilibrium monograph

- PR: https://github.com/Foundation-0/continuum/pull/111
- Branch: `studies/2026-trophy-ns-equilibrium-monograph`
- Commit: `4f9841ce6f5fafb507a736edef5b850654356c1c`
- Folder: `studies/2026-trophy-ns-equilibrium-monograph/`
- Files: 9 total; `SHA256SUMS.txt` covers the other 8 files.

- Primary verifier stdout SHA-256: `6ce72637c03ddfda5356d5cd4e6099eb2562c366b5e2c4df1d51b54f2a3effae` (216 B).
- Independent verifier stdout SHA-256: `748ff3ce2c3e7721a055ef0b2ab8a59d004da87ce1421b04e013e62b22f4ceb9` (223 B).

- Modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`.
- Verifiers: RC=0 in every mode; byte-identical stdout per verifier; stderr 0 B; PYCACHE=0.
- Checksums: `sha256sum -c SHA256SUMS.txt` passed 8/8.

- Prose gate: all 5 study Markdown files passed with 0 failures and 0 warnings.
- Live PR body: 0 failures, 0 warnings; prohibited-token scan 0 hits.

- Formal scope: Lean source preserved byte for byte as `uncompiled_source`; no project build or kernel check run.
- Cleanup: temporary clone and verification outputs removed.
