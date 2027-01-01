import Ising.Shared.Criticality.InfraredBounds.Definitions
import Ising.PaperII.Pressure.TreeExpansion.Occ
import Ising.PaperII.Numerics.TreeBounds.Sys
import Ising.PaperII.Numerics.TreeBounds.TreeCount

/-!
# Order-34 speed-up S4: the parity-ordered tree-graph bound on the even torus (II.4-II.6)

Statements from the design of 17 December 2026
(`IsingNonDFinite_data/evidence/paper2_2026_12_17/design_bounds/`, `PLAN.md` section 3): a
sharper tree-graph bound on the moment polynomials whose coefficient bound shows that five CRT
primes suffice for the order-34 computation of the hand-off repository.

The proof is assembled from `BndTreeWeights` (weights, Penrose's identity), `BndTreeSurvive`
(surviving trees are admissible; regrouping by the root site), `BndTreeLabelled`,
`BndTreeDecomp`, `BndTreeEgf` and `BndTreeCount` (the count of admissible trees):
`|H_m| = |V|⁻¹ (m-1)!⁻¹ |connSum| ≤ |V|⁻¹ (m-1)!⁻¹ Σ_s cnt(s) ≤ |V|⁻¹ Σ_s [x^m] B_{par(s)}
= ([x^m] B_L + [x^m] B_H)/2 = Maj_m(z)`.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

noncomputable section

/-- **The parity-ordered tree-graph bound on the even torus.** For `L` even, `L ≥ 4`, `|q| ≤ 1`,
`m ≥ 1`: `|H_m^occ(q)| ≤ Maj_m(|q - 1|)`. Proof: Penrose's identity `p2K_treesum` for each
position vector `x` with weights `w_x` (coincident pairs on even sites > coincident pairs on odd
sites > all other pairs); a tree survives only if (a) no coincident pair is joined by a tree path
whose stay edges are all lighter, (b) it restricts to a Penrose tree of `K_r` on every stay
cluster (`(r-1)!` of them); counting labelled trees with these local conditions gives the system.
Compare `p2K_treebound_torus` (`m^{m-2}/(m-1)! (1 + 6|q-1|)^{m-1}`). -/
theorem bnd_treebound_parity (L : ℕ) [NeZero L] (hL : 4 ≤ L) (hLe : Even L) (q : ℂ)
    (hq : ‖q‖ ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    ‖aeval q (p2K_Hocc (infraEdges L) m)‖ ≤ aeval (‖q - 1‖ : ℝ) (bnd_maj m) := by
  have hz : (0 : ℝ) ≤ ‖q - 1‖ := norm_nonneg _
  have hE := p2K_torus_loopless L (by omega)
  -- the connected sum is bounded by the counts, one per root site
  have hconn : ‖p2K_connSum (p2K_Fq (infraEdges L) q) Finset.univ m‖ ≤
      ((m - 1).factorial : ℝ) * (((L : ℝ) ^ 3 / 2) *
        (PowerSeries.coeff m (bnd_BH ‖q - 1‖) + PowerSeries.coeff m (bnd_BL ‖q - 1‖))) := by
    refine (bnd_connSum_le_cnt L hL hLe q hq m hm).trans ?_
    refine (Finset.sum_le_sum fun s _ ↦ bnd_cnt_root_le L hL hLe hz m hm s).trans_eq ?_
    rw [← Finset.mul_sum, ← bnd_sum_parity L hL hLe]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> rfl
  -- the first Mayer theorem, as in `p2K_treebound`
  rw [bnd_maj_aeval, p2K_Hocc_aeval, ← p2K_Qpair_Fq _ hE,
    p2K_H_connected _ (p2K_Fq_diag _ q) m hm, norm_mul, norm_inv, Complex.norm_natCast,
    Algebra.smul_def, norm_mul]
  have h2 : ‖algebraMap ℚ ℂ ((m - 1).factorial : ℚ)⁻¹‖ = ((m - 1).factorial : ℝ)⁻¹ := by
    rw [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
  have hV : (Fintype.card (InfraSite L) : ℝ) = (L : ℝ) ^ 3 := by
    rw [bulkModTwo_card_site]
    push_cast
    rfl
  rw [h2, hV]
  have hfac : (0 : ℝ) < ((m - 1).factorial : ℝ) := by exact_mod_cast (m - 1).factorial_pos
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 3 := by
    have : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    positivity
  calc ((L : ℝ) ^ 3)⁻¹ * (((m - 1).factorial : ℝ)⁻¹ *
        ‖p2K_connSum (p2K_Fq (infraEdges L) q) Finset.univ m‖)
      ≤ ((L : ℝ) ^ 3)⁻¹ * (((m - 1).factorial : ℝ)⁻¹ * (((m - 1).factorial : ℝ) *
          (((L : ℝ) ^ 3 / 2) * (PowerSeries.coeff m (bnd_BH ‖q - 1‖) +
            PowerSeries.coeff m (bnd_BL ‖q - 1‖))))) := by gcongr
    _ = (PowerSeries.coeff m (bnd_BL ‖q - 1‖) + PowerSeries.coeff m (bnd_BH ‖q - 1‖)) / 2 := by
        field_simp
        ring

end

end Ising3D
