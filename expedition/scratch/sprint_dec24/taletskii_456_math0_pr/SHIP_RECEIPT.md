# Ship receipt: Taletskii {4,5,6} V5-V6 seam closure

- PR: https://github.com/Foundation-0/math0/pull/361 (OPEN), branch `feat/taletskii-456-v5v6-seam-closure` off origin/main, commit f3c7ed9.
- Companion to #354 (left OPEN, untouched, cross-linked once in the PR body).
- Study placed at `studies/taletskii-456-v5v6-seam/`, 20 files committed (18 from source SHA256SUMS + README.md + SHA256SUMS).
- Hygiene fixes in sealed files (SHA256SUMS regenerated, 19/19 OK): 5 `search_provenance/*.py` had absolute `/home/` paths, now relative (`../`); `PROOF_V5V6_CLOSURE.md` section 8 title dropped the internal ID `(SOP-27)`.
- `r4_*.out` are covered by repo `.gitignore` (`*.out`); force-added so all three saved runs ship.
- R4 re-verified in the study dir: `-I -B`, `-I -O -B`, `-I -B -W error` all rc=0, stdout SHA-256 `7dbf4a24067e211397d0a23f1928efaed231cecba09f7bade25f143a6e7c5c21` all three, byte-identical to saved outputs.
- Sweeps clean: zero `/home/`, zero secrets, zero internal IDs, zero `__pycache__`.
- apros gate `--dupes --strict`: README.md 0/0, staged PR body 0/0, live PR body (read back via `gh pr view 361`) 0/0.
- Law-4 honesty stated in README.md, PR title, and PR body: {4,5,6} case proved exactly; full connected k=4 conjecture NOT proved (degrees <=3 and >=7 open, no Lean, no peer review).
- Worktree `wt_math0` removed after push; local branch kept tracking origin.
