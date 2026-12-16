FINISH AND SHIP the Pure-`Init` Lean 4 (`v4.36.0`, `[]`-axiom, `leanchecker --fresh RC=0`, `0` warnings) + exact-$\mathbb{Z}/\mathbb{Q}$ study already ~85% built in `$HOME/.cache/aletheia-work/incentre_upper_missing119/studies/polycube-upper-cover-and-prime-gaps`!

DO NOT rebuild from scratch! Inspect the existing Lean files in `studies/polycube-upper-cover-and-prime-gaps/` (`Polycube.lean`, `Polycube/`, `VerifyAxioms.lean`, `axioms.log` — 88 named theorems already report `[]`!) and complete ONLY the remaining steps cleanly:
1. **Finish any pending `143` / `839` / non-vacuity theorems** in `Polycube/` (if still incomplete — ensure EVERY theorem reports `[]` in `#print axioms`, ZERO `sorry`, ZERO `axiom`, ZERO `propext`, ZERO `Classical.choice`, ZERO `Quot.sound`, ZERO warnings). Remove any temporary/unneeded `axioms.log` before committing (or keep only clean tracked study files matching sibling studies like `studies/polyiamond-leaf-defect-exact` and `studies/odd-polygon-spectral-stability`!).
2. **Standalone Exact Python Verifier (`verify_polycube_upper_cover_prime_gaps.py`):**
   - ZERO bare `assert`s, ZERO floats, deterministic JSON cert `POLYCUBE_UPPER_COVER_PRIME_GAPS_CERT.json` + `SHA256SUMS` covering:
     - Full `143..1024` upper-spectrum zero-gap cover (including `144..511` transition range),
     - Full `12..100,000` triple-prime sweep (`49` exceptions, all `>= 119` and `≡ 23 (mod 24)`; first two `119, 839`; `143` achievable via `49 = 7^2`).
   - Verify `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `0` failures.
3. **Documentation & Hygiene:**
   - Write crisp `README.md` in Raz's direct technical voice (author **Ahraz Arifuddin**, citing `mgpai22/math` `upper-spectrum` & `missing-119`, ZERO internal IDs, ZERO host paths, ZERO AI/vendor names, ZERO `Co-Authored-By`).
   - Run `flock /tmp/lean_build.lock lake build` (NO `-j 1`, zero warnings) and `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh Polycube` -> `RC=0` (also check `VerifyAxioms`!).
   - Generate clean `SHA256SUMS` covering tracked study files (`sha256sum -c SHA256SUMS` PASS).
   - Run `$HOME/.local/bin/aletheia audit-check studies/polycube-upper-cover-and-prime-gaps` -> MUST `PASS`.
4. **Commit, Push & Open PR:**
   - Ensure ONLY clean study files under `studies/polycube-upper-cover-and-prime-gaps/` are staged (`git status -s`; ensure `.lake/` and temp logs are NOT tracked!).
   - Commit on branch `feat/polycube-upper-cover-and-prime-gaps-lean`, push (`git push -q -u origin feat/polycube-upper-cover-and-prime-gaps-lean`), and open PR on `Foundation-0/incentre-lattices` via `gh pr create --body-file - <<'EOF'` (author Ahraz Arifuddin, Raz's voice, zero internal IDs/host paths/AI names/Co-Authored-By).
5. **Write Receipt (`<=15` lines)** to `$HOME/Projects/expedition/scratch/incentre_upper_missing119_pr_receipt.txt`:
   - `PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THMS=... (all [])`, `AXIOMS_NONEMPTY=0`, `LEANCHECKER_FRESH=RC0`, `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `KEY_THEOREMS=...`.
