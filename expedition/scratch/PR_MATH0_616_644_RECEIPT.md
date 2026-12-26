# PR Receipt — math0 Erdős #616 & #644

- **PR:** https://github.com/Foundation-0/math0/pull/188 (branch `feat/erdos-616-644-lean-theorems` -> `main`)
- **Commit:** `0bbf57d` (8 files, all under `studies/erdos-open-progress/erdos-616-644/`)
- **Lean:** `lean/Erdos616And644.lean` (2330L, pure `Init`, Lean 4.36.0), 13 main theorems; `lake build` RC=0; `leanchecker --fresh Erdos616And644` RC=0; forbidden scan sorry/admit/axiom/native_decide/unsafe = 0; `#print axioms` on all 57 declarations: only `[propext, Classical.choice, Quot.sound]`.
- **Oracle A** (`oracle_a_616_644.py`, Fraction): 3/3 R4 runs (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) RC=0, identical stdout SHA-256 `bbc024981b675d24de8e3c8ed9cf1b139fc070e6d58053a7087519a2b6248657`.
- **Oracle B** (`oracle_b_616_644.py`, pure int): 3/3 R4 runs RC=0, identical stdout SHA-256 `94b34a615c7fc467c8f62fc9e0a3cee729edb49689a9274d8dfedc44e34adf75`. 0 bare asserts, 0 `__pycache__` both.
- **Leak scan** (`/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-|Track S|AUDIT_LOG|aletheia-corpus`): 0 hits. `git status`: only the 8 intended files (0 `.lake/`, 0 `__pycache__`).
- **Worktree removed:** YES (`wt_math0_616_644` gone from `git worktree list`).
