Task: Ship a self-contained Pure-Init Lean 4 (`v4.36.0`, `[]`-axiom, `leanchecker --fresh RC=0`, `0` warnings) + exact-Z/Q Python verifier PR to `Foundation-0/math0` under `studies/dual-apery-reciprocity-polynomials/`.

### Ground-Truth Source Files (Read First!)
Read our verified clean-room probe, summary, and receipt at:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal680_dual_apery_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal680_dual_apery_tomography/PORTAL680_SUMMARY.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal680_dual_apery_tomography/verify_portal680_dual_apery.py`
(Note: clean-room exact algebraic formalization of dual Apery binomial-harmonic identities, mod-$p^3$ telescoping congruences, and sharp Morita crossing-pole obstruction witnesses; ZERO third-party code copied!)

### Workspace & Git Hygiene (STRICT)
1. Clone `https://github.com/Foundation-0/math0.git` into `$HOME/.cache/aletheia-work/math0_dual_apery_lean` (NEVER `/tmp` tmpfs, NEVER SSH).
2. Configure git identity: `git config user.name "Ahraz Arifuddin"` and `git config user.email "shahid@askaconsult.com"`.
3. Create branch `studies/dual-apery-reciprocity-polynomials` from `main`.
4. Match `studies/` layout, `lakefile.lean`, `lean-toolchain` (`leanprover/lean4:v4.36.0`), `README.md`, `SHA256SUMS`.
5. ZERO internal IDs (`LPI-*`, `EXP-*`, `Portal 68*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), ZERO `/home/` host paths, ZERO AI/model/CLI names or `Co-Authored-By` trailers anywhere.

### Required Formalization Scope (Pure-Init `v4.36.0`, `0` Mathlib, `[]` Axioms!)
Organize under `studies/dual-apery-reciprocity-polynomials/DualAperyReciprocity/`:
1. **Dual-Number Polynomial & Binomial Reciprocity Algebra (`DualBinomial.lean`):**
   - Exact ring of dual numbers $R[\varepsilon]/(\varepsilon^2)$ over `Int` / `RatPair` (`Dual.add`, `Dual.mul`, exact associativity, commutativity, distributivity, derivative Leibniz rule `eps1 (a * b) = a.eps0 * b.eps1 + a.eps1 * b.eps0`).
   - Exact dual-binomial perturbation identity $\binom{n + \varepsilon}{k}$ / $\binom{-1/2 + \varepsilon}{k}$ and harmonic-sum derivative extraction (matching the exact verified identities in `verify_portal680_dual_apery.py`!).
2. **Exact Telescoping & Mod-$p^2$ / Mod-$p^3$ Congruence Operators (`Telescoping.lean`):**
   - Formalize the exact telescoping sum identity and exact `eps1` harmonic bridge (`dual_eps1_harmonic_equals_AlogU_mod_p2` structure) on finite exact integer/rational congruences, plus exact `eps0` mod-$p^3$ telescoping laws for concrete prime witnesses ($p \in \{5, 7, 11\}$ proved in Lean `[]` axioms, with full $p \in [5..43]$ all $0 \le n < p$ verified in the accompanying exact-$\mathbb{Q}$ Python verifier).
3. **Sharp Morita Crossing-Pole & Transcribed-$F_1$ Obstruction Certificates (`Obstructions.lean`):**
   - Formally prove in Pure-Init (`[]` axioms!) the sharp obstructions discovered in `PORTAL680_SUMMARY.md`:
     - Exact crossing-pole floor-staircase discontinuity vs continuous $\varepsilon$-expansion at the minimal boundary witness;
     - Exact discrepancy `-35` on the transcribed $y^2$ coefficient witness (`transcribed_F1_fails_y2_by_-35`) distinguishing the true operator from the mis-transcribed variant.
4. **`Audit.lean`:** `#print axioms` verifying `[]` for every theorem.

### Required Python Exact Verifier & Verification Gates
1. Include clean standalone `studies/dual-apery-reciprocity-polynomials/verify_dual_apery_reciprocity.py` (0 bare `assert`s, `fractions.Fraction`/`int`, deterministic JSON cert) reproducing all `7,136/7,136` checks cleanly.
2. Run 3x parity: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — bit-exact SHA-256 parity, `0` failures.
3. Build and verify Lean under `flock /tmp/lean_build.lock`:
   - `flock /tmp/lean_build.lock bash -lc 'cd "$HOME/.cache/aletheia-work/math0_dual_apery_lean/studies/dual-apery-reciprocity-polynomials" && lake build'`
   - `flock /tmp/lean_build.lock bash -lc 'cd "$HOME/.cache/aletheia-work/math0_dual_apery_lean/studies/dual-apery-reciprocity-polynomials" && lake env "$HOME/.local/bin/leanchecker" --fresh DualAperyReciprocity'`
   - Confirm `0` warnings, `0` `sorry`, `AXIOMS_NONEMPTY=0`, `LEANCHECKER_FRESH=RC0`.
4. Generate & verify `SHA256SUMS` (`sha256sum -c SHA256SUMS`) and run `$HOME/.local/bin/aletheia audit-check` (`PASS`).
5. Push branch `studies/dual-apery-reciprocity-polynomials` (`git push -q -u origin ...`) and open PR via `gh pr create --body-file - <<'EOF'` in crisp technical prose (British/natural register, zero hype, zero internal IDs, zero AI mentions).
6. Immediately remove `$HOME/.cache/aletheia-work/math0_dual_apery_lean` post-PR.
7. Write compact receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_dual_apery_pr_receipt.txt`:
   `PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THMS=...`, `AXIOMS_NONEMPTY=0`, `LEAN_WARNINGS=0`, `LEANCHECKER_FRESH=RC0`, `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `KEY_THEOREMS=...`.
