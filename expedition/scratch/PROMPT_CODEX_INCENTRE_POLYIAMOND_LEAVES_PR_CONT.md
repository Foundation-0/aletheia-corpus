CONTINUATION TASK — Finish, verify, and ship `Foundation-0/incentre-lattices` study `studies/polyiamond-leaf-defect-exact` on existing branch `feat/polyiamond-leaf-defect-exact-lean` in `$HOME/.cache/aletheia-work/incentre_polyiamond_leaves`.

The previous pass already created `verify_polyiamond_leaf_defect.py`, `POLYIAMOND_LEAF_DEFECT_CERT.json`, `lean/lakefile.toml`, `lean/lean-toolchain`, and 7 Lean modules (`Arithmetic.lean`, `Fan.lean`, `Chain.lean`, `Apex.lean`, `Potential.lean`, `Counts.lean`, `Support.lean`) under `studies/polyiamond-leaf-defect-exact/lean/PolyiamondLeafDefect/`.

Complete the remaining ~25% cleanly (DO NOT rewrite already-working modules from scratch unless a tiny fix is needed):
1. Inspect existing files under `studies/polyiamond-leaf-defect-exact/` and review `$HOME/Projects/expedition/scratch/PROMPT_CODEX_INCENTRE_POLYIAMOND_LEAVES_PR.md` for all exact requirements.
2. Complete the leaf-deletion induction theorem(s) (including $D \ge \nu - 6$, Lemma 3 singleton unit saving, exact 13-cell equality witness, and 8-cell Kurz obstruction / minimal counterexample!), wire up root module `PolyiamondLeafDefect.lean` exporting all theorems, and verify ZERO `sorry`, ZERO `axiom`, ZERO `propext`, ZERO `Classical.choice`, ZERO `Quot.sound` (`#print axioms` MUST report `[]` for EVERY theorem!).
3. Build and verify under `flock /tmp/lean_build.lock`:
   - `flock /tmp/lean_build.lock lake build` (`v4.36.0`, NO `-j 1`, zero warnings).
   - `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh PolyiamondLeafDefect` -> MUST exit `0`.
4. Verify Python script `verify_polyiamond_leaf_defect.py`:
   - ZERO bare `assert`s; exact integer / `fractions.Fraction` arithmetic only.
   - `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) byte-identical, `0` failures.
   - Regenerate `POLYIAMOND_LEAF_DEFECT_CERT.json` and `SHA256SUMS` (and verify `sha256sum -c SHA256SUMS` passes).
5. Write concise, direct `README.md` (author **Ahraz Arifuddin**, Raz's direct technical prose, cite `mgpai22/math` `polyiamond-leaves` `REVIEW.md`, ZERO internal IDs like `HWI-*`/`LPI-*`/`SOP-*`/`EXP-*`/`Track S*`, ZERO host paths, ZERO AI/vendor/CLI names or `Co-Authored-By`).
6. Run `$HOME/.local/bin/aletheia audit-check studies/polyiamond-leaf-defect-exact` -> MUST `PASS`.
7. Commit on branch `feat/polyiamond-leaf-defect-exact-lean`, push (`git push -q -u origin feat/polyiamond-leaf-defect-exact-lean`), and open the PR on `Foundation-0/incentre-lattices` with `gh pr create --body-file - <<'EOF'`.
8. Write a concise `<=15` line receipt to `$HOME/Projects/expedition/scratch/incentre_polyiamond_leaves_pr_receipt.txt`:
   - `PR_URL=...`
   - `COMMIT_SHA=...`
   - `LEAN_THMS=...` (all `[]`)
   - `LEANCHECKER_FRESH=RC0`
   - `PY_CHECKS=...`
   - `PY_3X_PARITY=PASS`
   - `CERT_SHA256=...`
   - `SHA256SUMS=PASS`
   - `AUDIT_CHECK=PASS`
   - `KEY_THEOREMS=...`
