# Task: Package, Verify & Ship `studies/horology-operators` PR to `Foundation-0/bayt-al-hikma`

Working directory: `$HOME/.cache/aletheia-work/bayt_horology` (already on branch `feat/horology-operators-lean`).
Source study directory (read-only): `$HOME/Projects/expedition/studies/horology-operators-v1/`

## Goal
Package and verify the existing Pure-`Init` Lean `v4.36.0` (`[]`-axiom) + exact-$\mathbb{Z}/\mathbb{Q}$ Python study `horology-operators-v1` (classical mechanical timekeeping & Islamicate precision instrument operators: Tourbillon orbit averaging, Stern-Brocot mediants, Airy symmetrical spherical impulse, and Harrison gridiron compensation including the exact quadratic Middle-Temperature Error `MTE = 51/8000000000` and 3-term quadratic cure) cleanly into `studies/horology-operators/` of `Foundation-0/bayt-al-hikma`, scrub all internal project tags/host paths, pass every deterministic verification gate, push the branch, and open a PR on `Foundation-0/bayt-al-hikma`.

## Exact Requirements
1. Inspect existing style in `studies/` (and `heritage-exact-operators/` if helpful) to match repository conventions.
2. Copy the clean source deliverables from `$HOME/Projects/expedition/studies/horology-operators-v1/` into `studies/horology-operators/`:
   - `lean/HorologyOperators.lean`, `lean/VerifyAxioms.lean`, `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain`
   - Exact Python oracle/verifier/benchmark/test files (`horology_oracle.py`, `horology_benchmarks.py`, `horology_verify.py`, `test_horology.py` — inspect first; do NOT copy `interposition_turn0.json`, internal expedition preregistration/report files containing internal IDs, `.lake/`, or `__pycache__/`).
3. **Mandatory Public Hygiene Scrub:**
   - Remove ANY internal tracking IDs (`LPI-*`, `HWI-*`, `EXP-*`, `Track S*`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`, `Portal *`, `#45xx`), ANY `[REDACTED_SECRET:unix_home_path]` or machine-local paths, ANY AI/model/CLI names, and ANY bare `assert` statements (`if not ...: raise RuntimeError(...)` instead) from every `.lean`, `.py`, and `.md` file in `studies/horology-operators/`.
   - Ensure `lean/lean-toolchain` is `leanprover/lean4:v4.36.0` and `lean/lakefile.toml` builds Pure-`Init` (`0` external dependencies).
4. Write a concise, direct `studies/horology-operators/README.md` (start directly with the exact operators proved—Tourbillon orbit average, Stern-Brocot mediant, Airy symmetric impulse, Harrison 2-material quadratic residual & 3-material cure—no stock preamble, no internal IDs, honest scope, exact reproduction commands, natural technical prose).
5. **Mandatory Verification (ALL Lean commands under `flock /tmp/lean_build.lock`!):**
   - `flock /tmp/lean_build.lock bash -lc 'cd studies/horology-operators/lean && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh HorologyOperators && lake env lean VerifyAxioms.lean'`
   - Confirm: `0` warnings, `0` errors, `leanchecker --fresh` exit `0`, AND **EVERY theorem depends on `[]` (ZERO axioms — `AXIOMS_NONEMPTY=0`)**. If any theorem uses an axiom or warning, fix it cleanly without weakening the statement.
   - Run `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `horology_verify.py` and `test_horology.py`, capturing exact check count, `FAILURES=0`, and deterministic certificate SHA-256.
   - Generate `studies/horology-operators/SHA256SUMS` covering all committed files in `studies/horology-operators/` (excluding `.lake/`, `__pycache__/`, and `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS`.
   - Run `"$HOME/.local/bin/aletheia" audit-check studies/horology-operators` and confirm `0` failures (`path_findings_count: 0`, `0` bare asserts, `0` leaks).
6. **Commit, Push & Open PR:**
   - Ensure `git status` has ZERO `.lake`, `__pycache__`, or stray files.
   - Commit cleanly (NO `Co-Authored-By` trailers!).
   - Push standalone: `git push -q origin feat/horology-operators-lean`
   - Open PR on `Foundation-0/bayt-al-hikma` via `gh pr create --repo Foundation-0/bayt-al-hikma --head feat/horology-operators-lean --base main --title "..." --body-file - <<'EOF'` (direct, concrete prose, zero internal IDs, zero AI mentions, exact verified counts & commands).
7. Write a concise receipt to `$HOME/Projects/expedition/scratch/lpi01_horology_pr_receipt.txt`:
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
   Keep stdout concise.
