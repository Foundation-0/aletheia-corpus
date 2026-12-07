# S256 Arm A (pure-Init Lean 4.36.0) — Receipt
- Theorems machine-checked: 31 (all listed in VerifyAxioms.lean, namespace S256Resistance): PosRat.{le_refl,lt_imp_le,eq_imp_le,eq_symm,le_trans,eq_of_num_den_eq}; series_comm, parallel_comm, series_assoc, parallel_assoc; parallel_lt_left/right, parallel_le_left/right, series_gt_left/right; series_mono, parallel_mono, series_strict_mono_left/right, parallel_strict_mono_left/right; effRes_mono; effRes_strict_raise, backpressure_strict_and, backpressure_strict_and_right, backpressure_lyapunov_or, backpressure_lyapunov_or_right; add_or_branch_strict_drop, physarum_erosion_strict_drop, leaf_erosion_drop
- Live lean rc=0 on S256Resistance.lean and VerifyAxioms.lean (plain `lean`, no lakefile; olean built in a temp dir, deleted; no .lake/.olean/__pycache__ left)
- Live `#print axioms`: 6 theorems axiom-free, 25 depend on exactly [propext]; union = {propext}. 0 sorryAx, 0 ofReduceBool, 0 trustCompiler, 0 Mathlib (token scan 0 hits)
- R5 negative control: `PosRat.le (series a b) a` REJECTED by live Lean (rc!=0, "type mismatch"); parallel-form positive control accepted
- Fraction oracle: 50 seeded random AND-OR trees (seed 256), Lean `#eval effRes` num/den == Fraction oracle, 0 mismatches
- `python3 test_arm_a_lean.py` 3x -I: `-I -B` 6/6 OK, `-I -O -B` 6/6 OK, `-I -B -W error` 6/6 OK (3/3 modes)
- aletheia audit-check --safety-scan: status=PASS, rc=0, safety_findings=0, leak_count=0, path_findings=0
- No fixes were needed; all checks passed on the first run.
SHA-256:
- S256Resistance.lean  e7d16f896d9fa4540b79235f6b4f1cb783f7acde6e1d4bedfc5dc2136fe65404
- VerifyAxioms.lean    9077d0940287583eb6ad9d656cf0090a041f918d2ae9358c1beb87f8f9747ca5
- test_arm_a_lean.py   80ee4c3b6fe744ec09c8048d9933f265bb1d251561ea10fe6248ffab0ca1d731
- ARM_A_VERDICT.json   bf4250311639f6ea52177bea43c2b1fabf36bf354b4109a836c69077ec5cb0ec
- ARM_A_REPORT.md      4c074553d32f8dcefdba9a9e6323c01d835cfe2c5d8f94d01ec452c7d0a2bfdf
