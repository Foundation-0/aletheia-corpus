# SHIP RECEIPT: HASM equilibrium geometry certs

- PR: https://github.com/aska-physical/works/pull/51 (OPEN, base main)
- Branch: `feat/hasm-equilibrium-geometry-certs`
- Commit: `73cb35f952566592706ab4400e85b858d7617225`
- Folder: `certs/processes/hasm-equilibrium-geometry/` (6 files: verify script, README.md, THEOREMS_AND_DESIGN.md, SHA256SUMS, LICENSE, .gitignore)
- R4 stdout SHA-256 (3x byte-identical, `-I -B` / `-I -O -B` / `-I -B -W error`, all exit 0, SymPy 1.14.0): `04f405173dd5b85a6c9d7d45727cdb54110f2b67ebe5b5b25f8469e7ecdb2805`
- Checks: 28 exact, 23 symbolic, 5 float witnesses, 12 negative controls, VERDICT ALL PASS
- `sha256sum -c SHA256SUMS`: all files OK
- apros gate `--dupes --strict`: README.md 0/0, THEOREMS_AND_DESIGN.md 0/0, PR body 0/0
- Live PR body read back via `gh pr view --json body`: gate PASS 0 failures, 0 warnings; footer `*Automated posting by agentic team with human oversight.*` present exactly once
- Leak scan of all added files: zero `/home/`, zero internal IDs (SOP-/LPI-/CS-/EXP-Q/Track S/AUDIT-/KG-), zero secrets, zero `__pycache__`, zero bare asserts, zero em/en dashes, zero `_vendor`
- Code-scanning default setup on repo: `not-configured`; no workflows added
- Env: `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `WEIGHTS=0`
