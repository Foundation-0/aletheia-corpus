# PR Receipt — DAZE Conserved-Current Confinement & Schur-Inlet Obstruction

- **PR:** https://github.com/Foundation-0/math0/pull/197
- **Branch:** `feat/daze-conserved-current-obstruction` (from `origin/main` @ 094890e)
- **Commit:** `16d44fa` (3 files, +649)
- **Staged files (SHA-256):**
  - `studies/daze-conserved-current/lean/DazeConservedCurrent.lean` — `27dc2ac297533183641460fb262b30fb71ceee10ff6384b1391b673bd02c6052` (header internal ID stripped; re-verified)
  - `studies/daze-conserved-current/scripts/verify_daze_local_confinement.py` — `339fd34cf34a70eac85c56a728dabc2c2d0cc62f101ea5bce772602e17fd19c8` (verbatim)
  - `studies/daze-conserved-current/README.md` — `45bf74e815890aaea08af0c83b197ccf7f311594f3c9b89b0c757c23bac9d26a`
- **Lean receipts (re-run on shipped file):** Lean v4.36.0 elaboration exit 0; `leanchecker -v` exit 0; `#print axioms` all nine theorems exactly `[propext, Classical.choice, Quot.sound]`; 0 sorry/admit/custom axiom/native_decide.
- **Python 3× R4:** `-I -B` / `-I -O -B` / `-I -B -W error` — all exit 0 (567+264+81+8+4 = 924 checks/run); zero bare `assert`s.
- **Leak scan:** `rg -i '(/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-Q|KG-|AUDIT-|codex|astra|vibe|mistral|gemini|claude|aletheia-research)'` on shipped tree — **0 matches**. No `.olean`/`.lake`/`__pycache__` staged.
- **Worktree:** `/tmp/wt_math0_daze_confinement` removed.
