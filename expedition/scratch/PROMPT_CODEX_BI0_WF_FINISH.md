FINISH AND SHIP our **56th Pure-`Init` Lean 4 PR** on **`Foundation-0/bi0`** (`studies/wf-folded-quartic-kernel`) from the existing worktree `$HOME/.cache/aletheia-work/bi0_wf_lean`.

All 8 Lean modules (`WFFolded/{Base,Binomial,Impossibility,Kernel,Moments,Poly,Statistic}.lean`, `WFFolded.lean`, `VerifyAxioms.lean`) and `python/verify_wf_folded_kernel.py` + `WF_FOLDED_KERNEL_CERT.json` are ALREADY written!

## Fast Finish Checklist
1. Finish any remaining small proofs in `WFFolded/Impossibility.lean` / `WFFolded/Statistic.lean` / `VerifyAxioms.lean`, ensuring ZERO `sorry`, ZERO `axiom`, ZERO custom axioms, ZERO compiler warnings.
2. Run inside `studies/wf-folded-quartic-kernel/lean`:
   - `flock /tmp/lean_build.lock lake build`
   - Verify EVERY exported theorem prints `depends on axioms: []` via `VerifyAxioms.lean` (`0` non-empty axioms!)
   - `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh WFFolded` (and `VerifyAxioms`, exiting `0`; NEVER pass `-j 1`!).
3. Run `3x` Python `-I -B`, `-I -O -B`, `-I -B -W error` bit-exact parity checks on `python/verify_wf_folded_kernel.py` (verify 0 bare `assert`s, 0 floats, 0 internal IDs/host paths, deterministic `WF_FOLDED_KERNEL_CERT.json`).
4. Write concise `studies/wf-folded-quartic-kernel/README.md` (direct technical prose, author **Ahraz Arifuddin**, citing `PALOMAR-2026-12-15-000072` cleanly, ZERO internal IDs / AI names / host paths / `Co-Authored-By` trailers) and `studies/wf-folded-quartic-kernel/SHA256SUMS` covering all tracked study files (`sha256sum -c SHA256SUMS` PASS). (Optionally add a crisp `check.sh` matching `studies/sleep-consolidation-operators/check.sh`.)
5. Run `"$HOME/.local/bin/aletheia" audit-check studies/wf-folded-quartic-kernel` -> verify `PASS` (`0` path findings, `0` bare asserts, `0` non-regular files). Ensure `.lake/` and `__pycache__/` are gitignored and NOT tracked.
6. Set `git config user.name "Ahraz Arifuddin"` and `git config user.email "shahid@askaconsult.com"`, commit on branch `studies/wf-folded-quartic-kernel`, push (`git push -u origin studies/wf-folded-quartic-kernel`), and open the PR via `gh pr create --title "..." --body-file - <<'EOF'`.
7. Write receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/bi0_wf_lean_pr_receipt.txt` with exact lines:
   `PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THMS=...`, `AXIOMS_NONEMPTY=0`, `LEAN_WARNINGS=0`, `LEANCHECKER_FRESH=RC0`, `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `KEY_THEOREMS=...`.
