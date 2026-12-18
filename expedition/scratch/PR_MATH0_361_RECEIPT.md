# PR MATH0-361 RECEIPT

- PR: https://github.com/Foundation-0/math0/pull/187 (base `main`, head `feat/erdos-361-involution-reduction`)
- Commit: `05db5a27ec43048da790daf394a57c4cdb4a9340` (8 files, all under `studies/erdos-open-progress/erdos-361/`, +1954/-0)
- Lean: `lean/Erdos361Involution.lean` (+ lakefile.toml, lake-manifest.json, lean-toolchain v4.36.0);
  `lake build` RC=0; `leanchecker --fresh Erdos361Involution` RC=0;
  `#print axioms` = only `propext`, `Classical.choice`, `Quot.sound` (all 3 theorems);
  0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`.
- `verify_erdos361_wall.py` (chmod 644, leaks cleaned: W2-3 strings removed, no math checks touched):
  3x R4 (`-I -B` / `-I -O -B` / `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) all RC=0,
  stdout SHA-256 identical: `f20cc04184377a1f1ea017ee134fce11a3fce6451709759ddd19ef5933869065`;
  gates 9,696 passed / 0 failed; 0 bare asserts; 0 `__pycache__`.
- `verify_q3_and_neighbors.py` (chmod 644, SOP-22 strings removed):
  3x R4 all RC=0, stdout SHA-256 identical: `96ecdf99757c6a44cae7a3fe63c4ea4d715941920d4f1e8797183446a2519466`;
  gates 43 passed / 0 failed; 0 bare asserts; 0 `__pycache__`.
- Leak scan `rg '/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-|Track S|AUDIT_LOG|aletheia-corpus'` on erdos-361/: 0 hits.
- `git status` pre-commit: only `studies/erdos-open-progress/erdos-361/` untracked; `.lake/` ignored via new `.gitignore` (also `__pycache__/`).
- Worktree removed: YES (`git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree remove --force .../wt_math0_361`; path gone, `worktree list` clean).
