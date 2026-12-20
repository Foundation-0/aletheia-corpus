# Dyadic Schatten power equality and block Hankel kernels
Branch: `feat/schatten-cycle-equality-and-block-hankel-rigidity` | Commit: `222d5e5b0e8872ebf6f3956c2cd8f6e4cd157fb4` (local only, not pushed)
Suggested PR title: Equality laws for dyadic Schatten power locks and block Hankel kernels
Theorems (q = 2^(m+1), all n, all m, over Q):
- `power_lock`/`power_equality`: tr(A^q) <= tr((A^T A)^(q/2)), equality iff A^T A = A A^T and A^(q/2) symmetric
- `pair_lock`/`pair_equality`: 2 tr((YW)^(q/2)) <= tr Y^q + tr W^q (Y,W symmetric); equality iff Y = W (Gram)
- `gram_root`/`dyadic_root`: Gram U,V with U^(2^m) = V^(2^m) are equal; `equality_monotone`, `power_gap`
- `hankel_psd`, `kernel_law`, `recursively_generated`, `stieltjes_shift`: v^T H_d v = |Krylov(v)|^2; ker H_d = Krylov annihilators
- Sharpness: `J_gap`, `R_depth` (equality iff q >= 8), `signed_pair_depth`, `flat_obstruction` (1,0,0,0,1), `sign_not_gram`, `quarter_turn_indefinite`
Lean: 4.36.0, Init only, 122 theorems (Algebra 47, DyadicRigidity 22, KrylovHankel 28, Witnesses 25); -DwarningAsError=true clean
Axioms: 113 [propext, Classical.choice, Quot.sound], 4 [propext, Quot.sound], 3 [propext], 2 none; no sorry/axiom/partial/native_decide
leanchecker: `-v` exit 0 and `--fresh` exit 0 on all 5 modules (Algebra, DyadicRigidity, KrylovHankel, Witnesses, CheckAxioms); ./verify.sh exit 0
Python: 1,302,712 exact checks, 32 negative controls; byte-identical under -I -B, -I -O -B, -I -B -W error
SHA-256:
- Algebra.lean `1f493966551aa83c99e7ec932b494cdc19e64f0371e433f014bb42569d0ab8cd`
- DyadicRigidity.lean `23134afea8b9bf6510098b5953113a5f9362924586f1c493d896b28b8a560705`
- KrylovHankel.lean `dd3aaba92a8285c86598ee0f0cb2e39da232e2c446aa59dc4aeb6c421d1d773d`
- Witnesses.lean `2960b93a6b6e9ffa99efa4b59b37ec1ea76eb4cc3c6d17070eba16639637fa4d`
- CheckAxioms.lean `99030f134611334a3d728fe0fa0eca7835af5c41b129efda895086430dcf181e`
- verify.py `dd8c7e95c6dfa40bac047159c2966b337f3a5ed4fa3f567b4128b998d82cb508`
- README.md `b141aac37ce2545b16626159a9a21b1ebb7e1eb0202ccd47a6c7f03a0efbe4bf`
- manifest.json `5984150c9d1966671f938913504de06b255c5f45db950eb8d40a601d8f0c8911`
Artifacts: PR_BODY.md, HEADLINER_ENTRY.json, verify_run.log (full verify.sh transcript) in this directory
