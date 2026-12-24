# LPI-163B · DAZE Why? peel and Lean receipts (2026-12-19)

**Lean exports** (all from Mathlib-only imports, p>1, σ=Re s):
- `half_density_norm_eq_one_iff`: ‖p^(1/2−s)‖=1 ↔ σ=1/2.
- `half_density_norm_lt_one_iff`, `half_density_norm_gt_one_iff`: norm<1 ↔ σ>1/2, norm>1 ↔ σ<1/2.
- `julia_cell_mobius_defect`: −1<r<1, 1−rz≠0 ⇒ 1−‖(z−r)/(1−rz)‖²=(1−r²)(1−‖z‖²)/‖1−rz‖².
- `julia_cell_half_density_defect`: 1−p^(−s)≠0 ⇒ 1−‖Θₚ‖²=(1−p⁻¹)(1−p^(1−2σ))/‖1−p^(−s)‖².
- `summable_current_balance_confinement`: summable defect, ∃p ηₚ≠0, ∑'ₚ(1−p^(1−2σ))‖ηₚ‖²=0 ⇒ σ=1/2.
- `conserved_current_confinement`: finite index, W square-norm-preserving, η≠0, WZ(s)η=η ⇒ σ=1/2.
- `schur_inlet_zero_division_obstruction`: (B−Q)x=(E₀b*)e₀, b*=0 ⇒ (B−Q)x=0 ∧ (x≠0 ⇒ ker(B−Q)≠⊥).
- `schur_inlet_injective_zero`: same inlet, b*=0, injective B−Q ⇒ x=0.

**Receipts.** Lean v4.36.0, prebuilt portal Mathlib LEAN_PATH. Compiled local `DazeConservedCurrent.olean` (exit 0), `leanchecker -v DazeConservedCurrent` (exit 0).
- `timeout 60 leanchecker --fresh -v DazeConservedCurrent`: exit 124 (>60 s, transitive Mathlib replay). Fresh replay completion unverified.
- `#print axioms`: all nine exactly [propext, Classical.choice, Quot.sound]. 0 sorry, 0 admit, 0 custom axiom, 0 native_decide, 0 Theorems.* imports.
- Python 3× R4 PASS: `python3 -I -B` / `python3 -I -O -B` / `python3 -I -B -W error` (each with verifier): exit 0/0/0. AST bare asserts=0.
- Each Python run: 567 Julia, 264 prime Julia/seam, 81 current-sign, 8 Cayley/propagation, 4 Schur checks PASS.

**Henriksson–Selberg litmus verdict**
- Unconditional degree-25 strict-right zero with unit-circle factors refutes any universal Selberg-only zero-to-nonzero-current-state implication (9/16 localization belongs to the constructed branch).
- Integral P_t in the strict tail forces t=0, collapsing the continuous perturbation. Li–Zhang twists and HasFullNorm supply structural rigidity models with separate hypotheses.
- Archimedean ξ reflection/preload are sound at their stated roles. Milestones 13–14 need zero-safe arithmetic-to-state globalization and a distinguishing hypothesis.

**Question for Arvidsson.** At b*(ρ)=0, how does the normalized inlet survive (B−Q)xρ=E₀b*(ρ)e₀ with finite E₀ and injective B−Q, and which zeta-specific step blocks Henriksson's test?

**SHA-256**
- `DazeConservedCurrent.lean` — `d8460c2c398006bf6f283f111c0abb42c3b682a01de14b58a36fde0944a5fdd7`
- `verify_daze_local_confinement.py` — `339fd34cf34a70eac85c56a728dabc2c2d0cc62f101ea5bce772602e17fd19c8`
- `SOP27_WHY_PEEL_LPI163_DAZE.md` — `3620744b8e22a7099b102d468ccd26d852e547732ee597065c372500a45e8b71`
