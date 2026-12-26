Finish & verify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p674_qudit_qec_lp/` (where `verify_p674_qudit_lp.py` [16 KB], `P674_QUDIT_LP_CERT.json` [13 KB], and `lean/QuditMacWilliamsLP.lean` [41 KB] are ALREADY written!), AND immediately open a clean `V0` 1-Pass PR to `Foundation-0/gfq-codes` (branch `feat/qudit-macwilliams-rains-lp`, targeting `main`).

Exact steps:
1. In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p674_qudit_qec_lp/lean/`, run under `flock /tmp/lean_build.lock`:
   - `lake build` (RC=0 — fix any small compile/axiom issue so EVERY theorem has `#print axioms` = `[]`, ZERO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`).
   - `lake env "$HOME/.local/bin/leanchecker" --fresh QuditMacWilliamsLP` (RC=0).
   - Verify `#print axioms` = `[]` for every theorem in `QuditMacWilliamsLP.lean`.
2. In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p674_qudit_qec_lp/`, run `verify_p674_qudit_lp.py` in all 3 R4 isolated parity modes (`-I -B`, `-I -O -B`, `-I -B -W error`), confirming exit 0, `0` floats, `0` bare asserts, `all_checks_passed: true`, and bit-identical `P674_QUDIT_LP_CERT.json` SHA-256 across all 3 runs.
3. Write compact `FINDINGS.md` (`<=30` lines) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p674_qudit_qec_lp/FINDINGS.md`.
4. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`, then clone `https://github.com/Foundation-0/gfq-codes.git` cleanly into `/tmp/gfq_codes_qudit_v0` (`origin/main`).
5. Package cleanly under `projects/qudit-macwilliams-rains-lp/`:
   - `README.md` (Raz's composed research prose, author: Ahraz Arifuddin; proposition-first, British spelling where natural, zero internal IDs like `P674`/`P673`/`LPI-*`/`SOP-*`, zero host paths, zero AI/CLI mentions; exact statement of the non-binary qudit $[[n,k,d]]_q$ MacWilliams–LP Farkas bounds beating Quantum Singleton, positive achievability witnesses proving non-vacuity, and exact binary-vs-odd-$q$ Rains shadow sign obstruction).
   - `lean/` (`lean-toolchain`, `lakefile.toml`, `QuditMacWilliamsLP.lean`) — re-run `lake build` + `leanchecker --fresh` under `flock /tmp/lean_build.lock` inside the repo clone.
   - `verify_qudit_macwilliams_lp.py` and `QUDIT_MACWILLIAMS_LP_CERT.json` (stripped of internal IDs/host paths; re-run `3× -I` parity inside the repo clone).
6. Run `$HOME/.local/bin/aletheia audit-check --safety-scan <file>` individually on every staged file in the PR (all MUST PASS!).
7. Commit cleanly on `feat/qudit-macwilliams-rains-lp`, run standalone `git push -u origin feat/qudit-macwilliams-rains-lp`, and open the PR via standalone `gh pr create -R Foundation-0/gfq-codes ...`.
8. Write a concise <=10-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v0_gfq_qudit_lp_pr_receipt.txt` with PR URL, commit SHA, exact qudit impossibility bounds + achievability witnesses + odd-$q$ shadow finding, Lean theorem/axiom/leanchecker counts, 3× `-I` SHA-256, and `audit-check` pass count.
