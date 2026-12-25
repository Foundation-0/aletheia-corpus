# PR Ship Brief: `opus56_d4_schureig_lean` -> `Foundation-0/math0` (`studies/d4-orbit-quotient-and-schur-bounds/`)

You are executing a clean, mechanical build-in-public PR ship (`SOP-11b`, `SOP-14`, `SOP-24` `apros`) of the verified Lean 4 study at `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_d4_schureig_lean/` into `Foundation-0/math0` at path `studies/d4-orbit-quotient-and-schur-bounds/`.

## Hard Guardrails
- ZERO GPU usage.
- DO NOT read or touch `$HOME/chabi/`, `.env`, SSH keys, or Meta private files.
- ZERO `/home/<user>` paths, ZERO internal IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#45xx`, `opus56`, model/CLI names) in ANY committed file, README, commit message, or PR body!
- `WEIGHTS=0`, `__pycache__=0`, `.lake/` build caches MUST NOT be committed (check `.gitignore` and `git status --ignored`).
- MUST read `$HOME/.agents/skills/apros/SKILL.md` first and run `verify_apros_gate.py --dupes` (`exit 0`) on ALL public prose (`README.md` if edited, and the PR body!). Include the exact closing footnote on the PR body:
  `> Automated posting by agentic team with human oversight.`

## Steps
1. Read `$HOME/.agents/skills/apros/SKILL.md` and inspect `$HOME/Projects/expedition/scratch/sprint_dec24/OPUS56_D4_SCHUREIG_LEAN_RECEIPT.md` + `opus56_d4_schureig_lean/` layout.
2. Check existing `Foundation-0/math0` studies layout (clone fresh or use a clean worktree from `origin/main` inside `$HOME/Projects/expedition/scratch/sprint_dec24/ship_d4_schureig_wt/` — DO NOT disturb any dirty working tree in `repos/math0` if another task is touching it!).
3. Copy all source/oracle/doc/certificate/SHA256SUMS files (excluding `.lake/`, `__pycache__/`, any temp mutant files) from `opus56_d4_schureig_lean/` into `studies/d4-orbit-quotient-and-schur-bounds/`.
4. Scrub any `/home/<user>` paths, internal IDs, or model/CLI names from `README.md` or source comments (if any exist — check with `rg`), ensure `README.md` passes `apros` (`verify_apros_gate.py --dupes`), and re-verify `sha256sum -c SHA256SUMS` (regenerating `SHA256SUMS` if README was adjusted cleanly).
5. Run the Python oracle `3x` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) inside the target study folder to confirm `rc=0` and byte-identical output, and confirm zero `__pycache__`, zero bare `assert`s, zero secrets.
6. Create branch `feat/study-d4-orbit-quotient-schur-bounds` off fresh `origin/main`, commit cleanly, push to `Foundation-0/math0`, and open a live PR via `gh pr create` with an `apros`-verified PR description summarizing the 165 named theorems (424 declarations), exact `leanchecker` replay, exact Python oracle + mutant kills, and honest mathematical qualifications (`64 -> 10` on invariant subspace vs `528`-parameter lossless 5-block decomposition, exact $N^3$ op ratios `24.7x`/`40.2x`, finite-group $\mathbb{C}$ / $D_4$ $\mathbb{R}$ scope).
7. Write a concise receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/OPUS3_D4_MATH0_PR_SHIP_RECEIPT.md` containing the live PR URL, commit SHA, branch name, `SHA256SUMS` check, and `verify_apros_gate.py` result.
