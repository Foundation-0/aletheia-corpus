# SHIP RECEIPT: [REDACTED_SECRET:private_org_ref] Dec 31 Convergence PR

- PR: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/67 (OPEN), title "Add Dec 31 operator convergence and rotated contraction study"
- Branch: `studies/dec31-operator-convergence-and-rotated-contraction`, commit `73a0548`, base `main`
- Fresh clone at `/tmp/ship_definition_dec31_conv` (deleted after push); `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]` untouched
- Staged in `studies/dec31-operator-convergence-and-rotated-contraction/`: `README.md` (new), `OPERATOR_CONVERGENCE_ATLAS.md`, `RECURSIVE_WHY_PEEL_CONVERGENCE.md`, `verify_operator_convergence.py`, `SHA256SUMS.txt`
- Renames: `DEFINITION_DEC31_CONVERGENCE_ATLAS.md` -> `OPERATOR_CONVERGENCE_ATLAS.md`; `SOP27_WHY_PEEL_DEFINITION_CONVERGENCE.md` -> `RECURSIVE_WHY_PEEL_CONVERGENCE.md` (no SOP27 prefix); `verify_definition_dec31_convergence.py` -> `verify_operator_convergence.py`
- Scrub: 0 hits for `/home/`, usernames, `expedition/scratch`, campaign IDs (LPI-, SOP-, Track S, EXP-Q, Swarm, KG-, CS-<digit>, AUDIT-, OPUS56, neon tags), vendor/CLI names; `openai/math` retained only as upstream provenance (commit `a2bbc6fd`); 0 em/en dashes in every staged file; one em dash in a .py comment replaced (stdout unchanged)
- Kept deliberately: `studies/physics-axiom-deletion` and `studies/stellarator-coil-tradeoffs/AUDIT_FINDINGS.md` are verified public repo names (branch / PR #42 file), not campaign IDs; gate patterns (`CS-\d`, `\bAUDIT-`) do not match them
- apros gate `verify_apros_gate.py --dupes --strict`: PASS 0 failures / 0 warnings on all 3 staged .md files, on the PR body pre-post, and on the re-fetched live PR body
- 3-mode verification (`-I -B`, `-I -O -B`, `-I -B -W error`): identical stdout SHA-256 `76ef19d52ae33be79f45415446b8aeb2052fcdc078ce83b506ae961cbc11aa2b`, 0 B stderr, PYCACHE=0; `TOTAL_CHECKS=82311 NULL_CONTROLS=80971 FAILURES=0`
- `SHA256SUMS.txt` over the 4 staged files (excluding itself); `sha256sum -c` all OK
- Commit authored with the repo-convention identity; agent co-author trailer omitted to honour the zero-exception vendor-name scrub of the public PR
