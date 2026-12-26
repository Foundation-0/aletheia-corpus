# Independent Blinded Referee Audit: Spherical Woodbury-Schur x Quotient-LP Duality

- **Environment:** Read-only CPU audit (`CUDA_VISIBLE_DEVICES=""`) of `$HOME/.cache/aletheia-snaps/spherical_schur_audit/` (`SphericalSchurLP.lean`, `SphericalSchurLPReport.md`, `verify_oracle.py`). Do NOT search outside this directory and do NOT modify files.
- **Role:** Ruthless mathematical referee for *Combinatorica* / *Discrete & Computational Geometry* / *SIAM J. Matrix Anal. Appl.*.

## Mandatory Audit Checklist
1. **Definition & Statement Fidelity (`SphericalSchurLP.lean`):**
   - Check every key theorem (`gram_frame_det`, `block_chain`, `block_fischer`, `resolvent_trace`, `frame_deficit`, `det_upper_eq_iff`, `det_lower_window`, `coherence_det_lower`, `lp_master_identity`, `lp_bound`, `lp_det_pinch`, `orthoplex_identity`, `crosspolytope_rigid`, `crosspolytope_stable`, `turan_det_upper`, `blocks_det_lower`, `nested_blocks_lower`, `crossPoly_det`, `five_obtuse_in_R3`).
   - Are there ANY hidden hypotheses, vacuous definitions, `sorry`, custom `axiom`, `native_decide`, or mismatches between `SphericalSchurLPReport.md` claims (T1–T6) and what is actually proved in `SphericalSchurLP.lean`?
2. **Mathematical Proof Verification of T4 & T6 (`SphericalSchurLPReport.md`):**
   - Verify **T4 (Main Claim):** For `N = d + k` (`1 <= k <= d`) unit vectors in `R^d` with pairwise inner products `<= 0`, does `spec(S)` truly lie in majorization order between `k` balanced mutually orthogonal regular simplices and orthogonal antipodal pairs? Check ALL edge cases (`k=1`, `k=d`, `d=2,3,4`, non-divisible `d mod k`) and equality cases! Try to construct a counterexample!
   - Verify **T6 (Smallest Rank-vs-LP Gap):** For `(d, N, s) = (3, 5, 0)` (5 unit vectors in `R^3` with all pairwise inner products `<= 0`), independently verify BOTH claims: (a) true minimum of `tr(S^2)` is `17/2` (is it attained? e.g. orthogonal `K_2` + regular triangle in `R^2`? Check `2^2 + (3/2)^2 + (3/2)^2 = 4 + 9/4 + 9/4 = 17/2`! Wait: check if ANY 5 obtuse vectors in `R^3` beat `17/2`!), AND (b) pair Delsarte LP of EVERY degree only gives `tr(S^2) >= 25/3`!
   - Check **T3** (ETF minus 1 vector sharpness under `|⟨u_i, u_j⟩| <= s`) and **T2** (Delsarte LP slack pinching `det(I + lambda G)`).
3. **Oracle Integrity (`verify_oracle.py`):**
   - Check zero bare `assert`s, exact arithmetic / mutant checks, and `E8` determinant verification.
4. **Verdict Output:**
   - Return a crisp `<=50L` referee report directly in your final response starting with one exact line: `VERDICT: PASS`, `VERDICT: PASS_WITH_MINOR_NOTES`, or `VERDICT: FAIL`, citing exact file and line numbers. Do NOT write files.
