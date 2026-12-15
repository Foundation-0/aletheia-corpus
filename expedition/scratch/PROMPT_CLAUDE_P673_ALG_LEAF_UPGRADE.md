# Task: Add Algebraic-Leaf Soundness Rule to QEDistFarkasCertificates.lean (24/24 100% Python-to-Lean Parity on Foundation-0/gfq-codes#25)

You are working purely on **finite-field discrete coding theory and Pure-Init Lean 4.36.0** (`--scope pure-lean`) inside `/tmp/gfq_codes_qedist_v0` on existing branch `feat/qedist-gfq-farkas-certificates` (already PR `Foundation-0/gfq-codes#25`!).

## Concrete Goal (Super Fast, ~3–4 minutes!)
In PR `#25`, 21/24 CSS code distances are already kernel-verified in Pure-Init Lean 4.36.0 (`[]` axioms, `leanchecker --fresh RC=0`). The ONLY remaining 3 distances (`shor9_q2`, `shor9_q3`, `shor9_q5` $d_Z = 3$) were Python-only solely because their 3 proof leaves are **algebraic (`"a"`) leaves** (`L_l|_{F1} ∈ rowspan(R|_{F1})` mod `q`, where `|F1| = d - 1` or `|F1| + |F0| = n`!).

## Exact Mathematical Rule to Formalize (Pure `Init`, ZERO Axioms `[]`, ZERO `native_decide`, ZERO `sorry`!)
At a branch-and-bound node `(F1, F0)` with `C.Good e` (`AllZ q e R`, `rem q (dot (L_l) e) ≠ 0`, `AllOne q e F1`, `AllZero q e F0`, and `wt q e ≤ d'` where `d' = d - 1`):
- Notice if `|F1| = d'` (with `F1` duplicate-free and all `< n`, so `|F1| = d'` coordinates of `e` are already nonzero!) OR `|F1| + |F0| = n` (every coordinate `< n` is in `F1 ∪ F0`), then **EVERY coordinate `j ∉ F1` MUST satisfy `rem q (getE e j) = 0`**!
  - Why? If `wt q e ≤ d'` and `F1` already has `d'` distinct nonzero coordinates of `e`, then NO other coordinate outside `F1` can be nonzero (otherwise `wt q e ≥ d' + 1 > d'`!).
  - And if `|F1| + |F0| = n` (covering all `0..n-1`), any `j ∉ F1` is in `F0`, where `AllZero` already forces `rem q (getE e j) = 0`!
- Therefore, if the certificate supplies a row-combination vector `lam : List Nat` such that **on every `j ∈ F1`**,
  $$\operatorname{rem}_q\Big(\sum_r \lambda_r R_{r, j}\Big) = \operatorname{rem}_q(L_{l, j}),$$
  then multiplying by `e_j` and summing over ALL `j < n` (since `e_j ≡ 0 (mod q)` for every `j ∉ F1`!) gives:
  $$\operatorname{rem}_q(L_l \cdot e) = \operatorname{rem}_q\Big(\sum_r \lambda_r (R_r \cdot e)\Big) = 0,$$
  **CONTRADICTING `rem q (dot L_l e) ≠ 0`!!**
- Note: That works for **ANY modulus `q > 0`** (even without `NoZeroDiv q`!) and is ~25–40 lines of Pure-Init Lean 4.36.0!

## Exact Steps
1. Extend `Tree` in `/tmp/gfq_codes_qedist_v0/projects/qedist-gfq-farkas/lean/QEDistFarkasCertificates.lean` with a constructor `| alg (lam : List Nat)` and prove `checkAlg_sound` + update `checkTree_sound` (strictly Pure-Init, ZERO axioms `[]`, ZERO `sorry`, ZERO `native_decide`!).
2. Update `export_lean_distcerts.py` (if present) or export the 3 missing `shor9_{2,3,5}` $d_Z = 3$ `DistCert` instances from `QEDIST_GFQ_FARKAS_CERT.json` and add the 3 kernel-checked (`decide`) distance theorems `shor9_q2_dZ`, `shor9_q3_dZ`, `shor9_q5_dZ` (bringing the certified suite to **24/24 = 100% Python-to-Lean parity** across all 12 CSS codes!).
3. Update `VerifyAxioms.lean` to `#print axioms` on the new algebraic-leaf soundness theorem AND all 3 `shor9_*_dZ` theorems, and update `README.md` cleanly (removing the Python-only caveat for `shor9 dZ`, keeping `apros` prose, zero internal IDs, zero host paths, zero AI/vendor names!).
4. Run serialized Lean build & check:
   ```bash
   flock /tmp/lean_build.lock bash -lc 'cd /tmp/gfq_codes_qedist_v0/projects/qedist-gfq-farkas/lean && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh QEDistFarkasCertificates'
   ```
   and confirm **100% of theorems report `does not depend on any axioms` (`[]`)**!
5. Run `"$HOME/.local/bin/aletheia" audit-check <file> --safety-scan` on every modified file (`0` failures, `0` leaks!).
6. Commit cleanly on `feat/qedist-gfq-farkas-certificates`, push standalone (`git -C /tmp/gfq_codes_qedist_v0 push origin feat/qedist-gfq-farkas-certificates`), and update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p673_qedist_gfq_farkas/FINDINGS.md` + write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p673_alg_leaf_upgrade_receipt.txt` (commit SHA, total axiom-checked theorems, `leanchecker --fresh RC=0`, `audit-check` PASS).
