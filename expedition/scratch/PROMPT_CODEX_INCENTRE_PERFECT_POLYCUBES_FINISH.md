# Continuation Task: Finish & Ship `studies/perfect-polycube-cycle-obstruction` in `Foundation-0/incentre-lattices`

You are in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/incentre_perfect_polycubes` on branch `feat/perfect-polycube-cycle-obstruction-lean`.
Your previous pass already wrote `verify_perfect_polycube_obstruction.py`, `PERFECT_POLYCUBE_OBSTRUCTION_CERT.json`, and most of `lean/PerfectPolycubeCycleObstruction/` before hitting the 600s timeout!

## Finish These Remaining Steps Cleanly
1. Inspect existing files under `studies/perfect-polycube-cycle-obstruction/lean/` and complete the remaining proofs (height-dependency digraph, acyclic source-elimination factorization, 2-color & 3-color cycle volume obstructions, Kurz p. 55 obstruction + Kurz p. 56 acyclic counterexample, matched nulls) and `Audit.lean`.
   - Target `>= 95` non-vacuous, nontrivial `[]`-axiom theorems (zero `sorry`, zero `axiom`, zero `native_decide`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `Classical.choice`, zero `propext`, zero `Quot.sound` — every theorem `#print axioms` MUST report `does not depend on any axioms`!).
2. Build & verify under `flock /tmp/lean_build.lock` (NO `-j 1` on Lean `v4.36.0`!):
   ```bash
   flock /tmp/lean_build.lock bash -lc 'cd studies/perfect-polycube-cycle-obstruction/lean && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh PerfectPolycubeCycleObstruction && lake env "$HOME/.local/bin/leanchecker" --fresh PerfectPolycubeCycleObstruction.Audit'
   ```
   Confirm `0` warnings and `RC=0` from `leanchecker --fresh`!
3. Verify `verify_perfect_polycube_obstruction.py` passes 3x `-I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with identical `CERT_SHA256`, `FAILURES=0`, zero floats, zero bare `assert`s, zero internal IDs or host paths.
4. Write crisp, restrained `README.md` (author: **Ahraz Arifuddin**; properly cite Kurz `arXiv:2612.18485v1` §§II.5/II.11 and `mgpai22/math` `perfect-polycubes`; zero internal IDs, zero AI/model/CLI names, zero host paths) and `SHA256SUMS` (excluding `lean/.lake` and `SHA256SUMS`, confirm `sha256sum -c SHA256SUMS` PASS). Add `.gitignore` for `.lake/` and `__pycache__/` if needed so neither is committed.
5. Run `$HOME/.local/bin/aletheia audit-check studies/perfect-polycube-cycle-obstruction` -> MUST report `PASS`.
6. Commit cleanly on `feat/perfect-polycube-cycle-obstruction-lean` (NO `Co-Authored-By`, NO AI/model names, NO internal IDs), push `git push -q -u origin feat/perfect-polycube-cycle-obstruction-lean`, and open PR on `Foundation-0/incentre-lattices` using `--body-file - <<'EOF'`.
7. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/incentre_perfect_polycubes_pr_receipt.txt`:
   ```
   PR_URL=<url>
   COMMIT_SHA=<full 40-char sha>
   THEOREM_COUNT=<N>
   AXIOMS_NONEMPTY=0
   LEANCHECKER_FRESH=RC0
   PY_CHECKS=<N>
   PY_FAILURES=0
   CERT_SHA256=<sha256>
   PY_3X_PARITY=PASS
   SHA256SUMS=PASS
   AUDIT_CHECK=PASS
   ```
