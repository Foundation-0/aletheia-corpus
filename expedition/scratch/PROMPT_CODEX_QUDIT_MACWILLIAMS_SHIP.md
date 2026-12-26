You are finishing and shipping the already-compiled Pure-Init Lean v4.36.0 + exact-Z/Q PR to `Foundation-0/gfq-codes` from `/tmp/gfq_qudit_macwilliams`.

The Lean module `studies/qudit-quantum-macwilliams/lean/QuditQuantumMacWilliams.lean` (81/81 `[]` axioms, `leanchecker --fresh` passed!) and exact Python verifier (`verify_qudit_macwilliams.py`, `QUDIT_MACWILLIAMS_CERT.json`) are ALREADY built in `/tmp/gfq_qudit_macwilliams/studies/qudit-quantum-macwilliams/`.

Execute these exact ship steps cleanly and fast:
1. Ensure clean branch `feat/qudit-quantum-macwilliams` off `origin/main` in `/tmp/gfq_qudit_macwilliams`, `chmod 644 studies/qudit-quantum-macwilliams/verify_qudit_macwilliams.py`, and remove any temporary audit/scratch scripts so `git status` is spotless (`.lake/` gitignored).
2. Under `flock /tmp/lean_build.lock` in `studies/qudit-quantum-macwilliams/lean/`:
   - Confirm `lake build` RC 0 (0 warnings, 0 errors; NO `-j 1`).
   - Confirm `lake env "$HOME/.local/bin/leanchecker" --fresh QuditQuantumMacWilliams` RC 0.
   - Confirm EVERY theorem/lemma reports `[]` axioms (0 `propext`, 0 `Classical.choice`, 0 `Quot.sound`, 0 `Lean.ofReduceBool`, 0 `sorry`, 0 `native_decide`), then delete temporary audit `.lean` if created.
3. Verify `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `studies/qudit-quantum-macwilliams/verify_qudit_macwilliams.py` (all 3 identical checks, `failures=0`, identical `QUDIT_MACWILLIAMS_CERT.json` SHA-256), AND run existing `Foundation-0/gfq-codes` tests (e.g. `pytest` / `unittest` if present) to confirm zero regressions.
4. Ensure `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/qudit_macwilliams_receipt.txt` exists (copy/write concise Stage-1 receipt if missing).
5. Write/verify `studies/qudit-quantum-macwilliams/README.md` in crisp, direct technical prose (author: Ahraz Arifuddin, British spelling where natural, dense causal exposition, NO stock intros, NO internal tracking IDs like Track/EXP/LPI/SOP/CS/AUDIT/Rank, NO `[REDACTED_SECRET:unix_home_path]` paths, NO AI/model/CLI names). State exact scope, universal arbitrary-D results, exact stabilizer enumerators, universal Farkas LP infeasibility witnesses, and exact non-Singleton qubit wall.
6. Generate `studies/qudit-quantum-macwilliams/SHA256SUMS` covering all tracked files in `studies/qudit-quantum-macwilliams/` (excluding `SHA256SUMS` and `.lake/`) and verify `sha256sum -c SHA256SUMS` PASS.
7. Run `$HOME/.local/bin/aletheia audit-check studies/qudit-quantum-macwilliams` (PASS, 0 leaks, 0 unix_home_path, 0 secrets).
8. Commit cleanly on `feat/qudit-quantum-macwilliams` (NO AI/Co-Authored-By trailers!), push `git push -q -u origin feat/qudit-quantum-macwilliams` (NO `--force-with-lease`), open PR on `Foundation-0/gfq-codes` via `gh pr create` (clean direct prose, 0 internal IDs/host paths/AI names), and write concise receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/qudit_macwilliams_gfq_lean_pr_receipt.txt` (PR URL, branch, commit SHA, Lean `N/N []`, `leanchecker` RC, `3x -I` checks & cert SHA-256, repo tests, `SHA256SUMS`, `audit-check`, and concise mathematical summary).
