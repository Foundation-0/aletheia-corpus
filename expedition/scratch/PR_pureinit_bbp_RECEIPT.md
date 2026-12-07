# Shipper Receipt: `Foundation-0/wc-spec` (`0ce4143fbb05`)

- **Repository:** `Foundation-0/wc-spec` (`isPrivate=true`, `main`)
- **Commit:** `0ce4143fbb054a1d1f942f352854bed954109d40` (base `b815d13a05b08fdc072fb9857f12bec6892ba3c5`)
- **Issue #1 Signpost:** https://github.com/Foundation-0/wc-spec/issues/1#issuecomment-7394836498
- **Staged Directories (`36` files total, `DIFF_R15=0`, `WEIGHTS=0`, `PYCACHE=0`, `.lake=0`):**
  1. `experiments/pure_init_axiom_tomography/` (`20` files): `91/91` Pure-`Init` Lean `4.36.0` thms (`verify_study.py --live-lean --check` `overall_pass=True`, `leanchecker --fresh RC=0`, `0` Choice/sorry), `3x -I -B` bit-identical (`test_pure_init_tomo.py` + `verify_study.py --check`), `audit-check --safety-scan --lean-audit --allow-project-import PureInitTomo --include-host-hygiene` `PASS` (`0` findings).
  2. `experiments/certified_rank_growth_sihlq/` (`16` files): `86/86` Pure-`Init` Lean `4.36.0` thms (isolated `lake build -R`, `-DwarningAsError`, `VerifyAxioms.lean` `86/86` `bad=0`, `leanchecker --fresh RC=0` on `Hy4SihlqBbp` & `VerifyAxioms`), `SHA256SUMS` `15/15 OK`, pure-stdlib `src/certified_rank_growth.py` `PURE_STDLIB_OK`, `3x -I -B` bit-identical (`test_hy4_sihlq_bbp.py`), `audit-check --safety-scan --lean-audit --allow-project-import Hy4SihlqBbp --include-host-hygiene` `PASS` (`0` findings).
- **Repo Regression & Readiness:** `check_submission_readiness.py` `PASS` (`172` files, `0` errors, `weights_in_git=0`), `test_spec_v1.py`, `test_spec_synth_v2.py`, `test_spec_converge_v3.py`, `test_spec_portal_harden.py`, `test_round4_t2_recovery.py`, `test_round5.py` (`7/7`), and `experiments/round_05_stage4_cispo_bbp/verify.py --skip-live-r5` (`PASS`).
