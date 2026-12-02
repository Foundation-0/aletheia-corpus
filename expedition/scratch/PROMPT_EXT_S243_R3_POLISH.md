Apply final public-release polish (Round-3 hygiene & L1-L9 closures) to `$HOME/Projects/expedition/track-s243-schur-steklov-pi-galois/` (pure mathematics & Lean 4.36.0 — zero ML/RL/inference), based on `$HOME/Projects/expedition/verification/reports/AUDIT-S243-R2-PEER-A.md` and `AUDIT-S243-R2-PEER-B.md`.

TASKS:
1. Read `AUDIT-S243-R2-PEER-A.md` and `AUDIT-S243-R2-PEER-B.md`.
2. Close M1 (public-release hygiene) completely:
   - Remove all internal tracking references (`Closes H1/H2/H3`, `M1/M2`, `R1/R2`, `STRIKE0`, `r5`, `--max-mutants 0`, etc.) from Lean docstrings, comments, Python scripts, README, and receipt.
   - Rename `verify_strike0.py` -> `verify_schur_steklov.py`, `test_strike0_r5.py` -> `test_schur_steklov_controls.py`, and `STRIKE0_RECEIPT.md` -> `VERIFICATION_RECEIPT.md` (updating internal script/README references consistently; remove old filenames).
3. Close all 9 Low findings cleanly (`scanner #eval/open Classical/Std`, 8-step/UNIQUE docstrings, `N=22`, test float-selfcheck, `Wait:` comment, ATTRIBUTION URL/A17/refs, 10-term `sin^2`, Peer-B L1).
4. Re-verify everything cleanly:
   - `lake build` (0 warnings, `"packages": []`, Lean 4.36.0 pure-Init, 0 Mathlib, 0 sorry, 0 Classical.choice, 0 native_decide, 0 by_cases).
   - Live `VerifyAxioms.lean` RC=0 (ALL exported public theorems strictly `<= [propext, Quot.sound]`).
   - `3x -I -B` byte-identical PASS on `verify_schur_steklov.py` + `test_schur_steklov_controls.py`.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check ... --safety-scan --include-host-hygiene --lean-audit --allow-project-import SchurSteklov` on clean snapshot `$HOME/.cache/aletheia-snaps/s243_r3_audit/` -> 0 findings!
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate ... --test-cmd "python3 -I -B test_schur_steklov_controls.py" --max-mutants 0` -> 100% killed (0 survivors)!
5. On the clean snapshot `$HOME/.cache/aletheia-snaps/s243_r3_audit/`, run ONE blinded confirmation pass using `$HOME/.local/bin/vibe --model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` (ZERO model/vendor/CLI/ID names in prompt), save report to `$HOME/Projects/expedition/verification/reports/AUDIT-S243-R3-PEER-B.md`, append concise R3 line to `verification/AUDIT_LOG.md`, and delete+`rmdir` the snapshot (`chmod -R u+w`).
6. Write <=10-line receipt to `$HOME/Projects/expedition/scratch/EXT_S243_R3_RECEIPT.md` (zero raw home paths).
