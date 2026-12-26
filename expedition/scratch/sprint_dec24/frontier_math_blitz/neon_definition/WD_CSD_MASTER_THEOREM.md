# Woodbury-Dial Certified Sparse-Delta (`WD-CSD`) Formal Verification Suite

**Artifacts (Pure-`Init` Lean `4.36.0` + Zero-Shared-Code Exact-`Fraction` Oracle, CPU-Only, `$0.00`):**
- Formal Lean 4 proof (`packages = []`, `0` Mathlib, `0` Std, `0` `sorry`, `0` `native_decide`, `0` custom axioms): `WdCsdMasterTheorem.lean` (`20` universal + concrete theorem groups across 7 sections).
- Independent stdlib exact `int`/`Fraction` verifier (`0` floats, `0` bare `assert`s): `verify_wd_csd_theorem.py` (`10/10` positive checks PASS, `9/9` planted faults caught, 3-mode R4 bit-identical stdout SHA-256 `5aa0e4fb474bdba16513de627616443b0c0382cc0a5399841f22e08dc1f2cb50`).

## Theorem Map (`WdCsdMasterTheorem.lean`)

1. **Part I (`Thms 1 to 4`): Exact Arbitrary-`n` Dot-Product Congruence Invariance**
   - `dot_adjoint_eq`, `matVec_matMul_eq`, `dot_congruence_invariant`, and `cluster_deviation_congruence_eq`: for every `n : Nat` and every invertible pair `(L, Linv)` satisfying `L * Linv = I_n`, `(L^T q)^T (Linv k) = q^T k` and `q^T k - q^T c = (L^T q)^T (Linv (k - c))` identically.
2. **Part II (`Thms 5 to 8`): Constructive Cauchy-Schwarz & Certified Zero-Violation Cluster Pruning**
   - `lagrange_cauchy_schwarz_identity` and `cauchy_schwarz_rat`: arbitrary-`n` Lagrange identity `2 (||u||^2 ||v||^2 - (u . v)^2) = sum_{i,j} (u_i v_j - u_j v_i)^2 >= 0` over `Rat`.
   - `certified_cluster_pruning_sound` and `minimax_enclosure_pruning_sound`: proves `q^T k <= tau` with zero false prunes and zero square roots whenever `q^T c <= tau` and `min(||q||^2 r_raw^2, ||L^T q||^2 r_tilde^2) <= (tau - q^T c)^2`.
3. **Part III (`Thms 9 to 10`): Arbitrary-`n` Diagonal SPD Kubo-Ando Geometric Mean Optimality**
   - `diag_kubo_ando_lagrange_identity` and `diag_kubo_ando_optimal`: exact rational SOS `2 ((sum m_i a_i^2)(sum b_i^2 / m_i) - (sum a_i b_i)^2) = sum_{i,j} (m_i a_i b_j - m_j a_j b_i)^2 / (m_i m_j) >= 0` for all `m_i > 0`.
   - `diag_kubo_ando_equality_iff`, `diag_1d_scale_invariant`, and `diag_kubo_ando_explicit_attainment`: proves equality holds if and only if `m_i = t * (b_i / a_i) = t * sqrt(k_i / q_i)` up to a single positive scalar `t`.
4. **Part IV (`Thms 11 to 14`): Arbitrary-`n` General Non-Commuting SPD Kubo-Ando Optimality**
   - `kubo_ando_frobenius_invariance` and `frob_cauchy_schwarz_rat`: for any `n, d`, any factor `W_Q` (`Sigma_Q = W_Q W_Q^T`), any Riccati matrix `G` (`W_K = G W_Q`, `Sigma_K = G Sigma_Q G^T`), and any invertible congruence `R * Rinv = I_n`, `<R^T W_Q, Rinv W_K>_F = tr(G Sigma_Q)` is invariant in `R`.
   - `kubo_ando_general_spd_optimal` and `kubo_ando_general_spd_attainment`: proves `(tr(G Sigma_Q))^2 <= tr(M Sigma_Q) tr(M^{-1} Sigma_K)` for every `M = R R^T`, with exact equality at `M = t G` (`Minv G = (1/t) I_n`), with zero square roots.
5. **Part V (`Thms 15 to 16`): Concrete Exact-`Rat` Separation Witnesses**
   - `wd_csd_diagonal_witness`: on `alpha = (1/100, 16), beta = (100, 1/4)`, proves `J(M*) = 9 < 10 = J(Sigma_K) = J(Sigma_Q^{-1}) < 642001/400 = J(I)` (`> 178x` vs raw) and pointwise slack shrink `> 28x` on signal queries and `> 20x` on oblique queries.
   - `wd_csd_noncommuting_2x2_spd_witness`: on strictly non-commuting SPD `Sigma_Q = diag(1, 4)`, `G = [[5, 1], [1, 1]]`, `Sigma_K = [[29, 9], [9, 5]]` (`(Sigma_Q Sigma_K)_{0,1} = 9 != 36 = (Sigma_K Sigma_Q)_{0,1}`), proves global infimum `J(M) >= 81` attained at `M* = G`, beating raw `I` (`170`), `Sigma_K` (`98`), `Sigma_Q^{-1}` (`98`), and EVERY positive diagonal metric `diag(d_0, d_1)` (`J(diag) > 97 > 81` via `(5 d_0 - 24 d_1)^2 + 4 d_1^2 > 0`).
6. **Part VI (`Thms 17 to 20`): Zero-FLOP RoPE Centralizer, `b_k` Decoupling, Post-QK-Norm Folding, & Approximate-Inverse Residual Bound**
   - `rope_equivariant_centralizer_comm` and `rope_block_wd_csd_invariant`: proves `c * I_2` commutes with every algebraic `2x2` rotation `[[a, -b], [b, a]]`, giving exact arbitrary-`2p` block-diagonal RoPE logit invariance at zero runtime FLOPs.
   - `bk_bias_decoupling_zero_slack`: proves `q^T (k + b) - q^T (mu + b) = q^T (k - mu) = (L^T q)^T (Linv (k - mu))`, so constant key bias `b_k` adds identically zero cluster enclosure slack.
   - `post_qknorm_gain_vector_folding_invariant`: proves folding `(c, c^{-1})` into post-RMS `q_norm.weight` and `k_norm.weight` preserves exact RoPE dot products (while `F9` in `verify_wd_csd_theorem.py` confirms pre-norm non-uniform folding breaks invariance).
   - `matVec_normSq_le_frob` and `approx_congruence_residual_bound`: proves for any approximate inverse with defect `E = L * Linv - I_n`, `((L^T q)^T (Linv d) - q^T d)^2 <= ||q||^2 ||E||_F^2 ||d||^2`, formally certifying the exact residual margin `||E||_F ||q|| ||d||`.
