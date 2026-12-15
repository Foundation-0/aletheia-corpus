# Task: Package, Verify & Ship `studies/f1-hypercar-operators` PR to `aska-physical/optifab`

Working directory: `$HOME/.cache/aletheia-work/optifab_f1_hypercar` (already on branch `feat/f1-hypercar-operators-lean`).
Source study directory (read-only): `$HOME/Projects/expedition/studies/f1-hypercar-operators-v1/`

## Goal
Package and verify the existing Pure-`Init` Lean `v4.36.0` (`[]`-axiom) + exact-$\mathbb{Z}/\mathbb{Q}$ Python study `f1-hypercar-operators-v1` cleanly into `studies/f1-hypercar-operators/` of `aska-physical/optifab`, scrub all internal project tags/host paths, pass every deterministic verification gate, push the branch, and open a PR on `aska-physical/optifab`.

## Exact Requirements
1. Inspect existing style in `studies/schur-metrology-closure/` or `studies/campus-dispatch/` to match repository conventions.
2. Copy the clean source deliverables from `$HOME/Projects/expedition/studies/f1-hypercar-operators-v1/` into `studies/f1-hypercar-operators/`:
   - `lean/F1HypercarOperators.lean`, `lean/VerifyAxioms.lean`, `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain`
   - Exact Python oracle/verifier/runner files (`f1_hypercar_oracle.py`, `f1_hypercar_runner.py`, `f1_hypercar_verify.py`, plus any test files if present — inspect first; do NOT copy `interposition_turn0.json`, internal expedition preregistration/report files containing internal IDs, `.lake/`, or `__pycache__/`).
3. **Mandatory Public Hygiene Scrub:**
   - Remove ANY internal tracking IDs (`LPI-*`, `HWI-*`, `EXP-*`, `Track S*`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`, `#45xx`), ANY `[REDACTED_SECRET:unix_home_path]` or machine-local paths, ANY AI/model/CLI names, and ANY bare `assert` statements (`if not ...: raise RuntimeError(...)` instead) from every `.lean`, `.py`, and `.md` file in `studies/f1-hypercar-operators/`.
   - Ensure `lean/lean-toolchain` is `leanprover/lean4:v4.36.0` and `lean/lakefile.toml` builds Pure-`Init` (`0` external dependencies).
4. Write a concise, direct `studies/f1-hypercar-operators/README.md` (start directly with the exact physical/control operators proved—no stock preamble, no internal IDs, honest scope, exact reproduction commands, British/international spelling where natural).
5. **Mandatory Verification (ALL Lean commands under `flock /tmp/lean_build.lock`!):**
   - `flock /tmp/lean_build.lock bash -lc 'cd studies/f1-hypercar-operators/lean && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh F1HypercarOperators && lake env lean VerifyAxioms.lean'`
   - Confirm: `0` warnings, `0` errors, `leanchecker --fresh` exit `0`, AND **EVERY theorem depends on `[]` (ZERO axioms — `AXIOMS_NONEMPTY=0`)**. If any theorem uses an axiom or warning, fix it cleanly without weakening the statement.
   - Run `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on the Python verifier(s) and capture exact check count, `FAILURES=0`, and certificate SHA-256.
   - Generate `studies/f1-hypercar-operators/SHA256SUMS` covering all committed files in `studies/f1-hypercar-operators/` (excluding `.lake/`, `__pycache__/`, and `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS`.
   - Run `"$HOME/.local/bin/aletheia" audit-check studies/f1-hypercar-operators` and confirm `0` failures (`path_findings_count: 0`, `0` bare asserts, `0` leaks).
6. **Commit, Push & Open PR:**
   - Ensure `git status` has ZERO `.lake`, `__pycache__`, or stray files.
   - Commit cleanly (NO `Co-Authored-By` trailers!).
   - Push standalone: `git push -q origin feat/f1-hypercar-operators-lean`
   - Open PR on `aska-physical/optifab` via `gh pr create --repo aska-physical/optifab --head feat/f1-hypercar-operators-lean --base main --title "..." --body-file - <<'EOF'` (direct, concrete prose, zero internal IDs, zero AI mentions, exact verified counts & commands).
7. Write a concise receipt to `$HOME/Projects/expedition/scratch/lpi02_f1_hypercar_pr_receipt.txt`:
   ```
   PR_URL=...
   COMMIT_SHA=...
   THEOREM_COUNT=...
   AXIOMS_NONEMPTY=0
   LEANCHECKER_FRESH=RC0
   PY_CHECKS=...
   PY_FAILURES=0
   CERT_SHA256=...
   PY_3X_PARITY=PASS
   SHA256SUMS=PASS
   AUDIT_CHECK=PASS
   ```
